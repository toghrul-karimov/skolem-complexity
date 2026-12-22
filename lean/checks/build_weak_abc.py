"""Reproduce the weak many-term abc proof. Run inside a compatible Lake environment.

fetch   Download the hash-pinned public inputs into an ignored local cache.
replay  Recompile the frame lemmas, kernel-replay the full solution export,
        then compile and audit the local mathematical proofs.
check   Recompile and audit the local proofs against an existing replay cache.
source  Use the original P.* imports in a built readable project 11 checkout.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REV = "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
PROJECT = "projects/11-abc-roth-subspace-class-groups"
RAW = f"https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/{REV}/{PROJECT}"
PARSER = "https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/LeanExport/Parse.lean"
MIT = "https://math.mit.edu/~drew/alpoge-anon-claude/exports/11-abc-roth-subspace-class-groups"
EXPORT = "EffectiveSubspaceProved.solution.ndjson"
EXPORT_SHA = "403dd8f32dc5c03330f523631f70d1401d2feb4cf7e578d82cc50f8c216443df"
PARSER_SHA = "93eb2df13abd809e8ec040acc544d0030a01024cd47e7d2c27455f8debb97972"
ZSTD_SHA = "0f85a8f7a15cb08a37298381953d0c0be204f731df2f696c89263cc0a72743fe"
P_IMPORT = "import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.EffectiveSubspace"
LOCAL = ["WeakAbc", "SharpAlternative", "WeakManyTermAbc", "WeakAbcAudit"]


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def verify(path, expected):
    if not path.is_file() or sha(path) != expected:
        raise SystemExit(f"Missing or mismatched file {path}. Expected SHA-256 {expected}")


def inputs():
    yield "P11Parse.lean", PARSER, PARSER_SHA
    yield EXPORT + ".zst", MIT + "/" + EXPORT + ".zst", ZSTD_SHA
    for name, digest in json.loads((HERE / "project11-sources.json").read_text()).items():
        yield name, RAW + "/" + name, digest


def replay_sources(cache):
    # Only import lines differ from the ordinary source build.
    for mod in LOCAL:
        src = (HERE / (mod + ".lean")).read_text()
        if mod == "SharpAlternative":
            assert src.startswith(P_IMPORT + "\n")
            src = src.replace(P_IMPORT + "\n", "import Project11Replay\n", 1)
        elif mod == "WeakAbc":
            imports, body = src.split("\n\n", 1)
            assert all(line.startswith("import P.") for line in imports.splitlines())
            src = "import Project11Frames\n\n" + body
        (cache / (mod + ".lean")).write_text(src)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument("mode", choices=["fetch", "replay", "check", "source"])
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--inputs", type=Path, help="Cache of the hash-pinned downloads")
    args = parser.parse_args()
    base = HERE.parent / ".lake"
    cache = (args.cache or base / ("abc-source" if args.mode == "source" else "abc-replay")).resolve()
    cache.mkdir(parents=True, exist_ok=True)
    data = args.inputs.resolve() if args.inputs else cache / "inputs"
    if args.mode in ("fetch", "replay"):
        for name, url, expected in inputs():
            path = data / name
            if args.mode == "fetch" and not path.exists():
                path.parent.mkdir(parents=True, exist_ok=True)
                print("Downloading", name)
                part = path.with_suffix(path.suffix + ".part")
                subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--retry", "3",
                                "--output", str(part), url], check=True)
                verify(part, expected)
                part.replace(path)
            verify(path, expected)
        if args.mode == "fetch":
            print("All pinned inputs verified")
            return

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(cache)] + [
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p
    ])

    def run(*cmd, **kwargs):
        print("+", *cmd, flush=True)
        subprocess.run(cmd, check=True, cwd=cache, env=env, **kwargs)

    def build(mod, *opts):
        run("lean", "-s", "65536", *opts, "-o", mod + ".olean", mod + ".lean")

    # Retain the active toolchain after changing into the cache directory.
    if "ELAN_TOOLCHAIN" not in env:
        env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.34.1"
    run("lean", "--version")
    if args.mode == "replay":
        export = data / EXPORT
        if not export.exists():
            part = export.with_suffix(".ndjson.part")
            run("zstd", "-d", "-f", data / (EXPORT + ".zst"), "-o", part)
            verify(part, EXPORT_SHA)
            part.replace(export)
        else:
            verify(export, EXPORT_SHA)
        target = cache / EXPORT
        if not target.exists():
            target.symlink_to(export)
        if target.resolve() != export.resolve():
            raise SystemExit("Unexpected export path in replay directory")
        shutil.copyfile(data / "P11Parse.lean", cache / "P11Parse.lean")
        shutil.copyfile(HERE / "Project11Replay.lean", cache / "Project11Replay.lean")
        with (cache / "Project11Frames.lean").open("w") as out:
            run(sys.executable, HERE / "isolate_weak_abc.py", data, "--upstream-only", stdout=out)
        build("Project11Frames")
        build("P11Parse", "-c", "P11Parse.c")
        lib = cache / ("libP11Parse.dylib" if sys.platform == "darwin" else "libP11Parse.so")
        run("leanc", "-O3", "-DLEAN_EXPORTING", "-shared", "-fPIC", "-o", lib, "P11Parse.c")
        build("Project11Replay", "--load-dynlib=" + str(lib))
    if args.mode == "source":
        for mod in LOCAL:
            shutil.copyfile(HERE / (mod + ".lean"), cache / (mod + ".lean"))
    else:
        if not (cache / "Project11Replay.olean").is_file():
            raise SystemExit("Missing Project11Replay.olean. Run replay first.")
        replay_sources(cache)

    for mod in LOCAL[:-1]:
        build(mod)
    # A separate import forces the axiom audit to run on serialized declarations.
    build("WeakAbcAudit")


if __name__ == "__main__":
    main()

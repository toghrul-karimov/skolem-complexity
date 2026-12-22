"""Build the local proof graph in dependency order, audit it, and replay every module."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WORK = Path(sys.argv[1]).resolve()
BUILD, REPLAY = WORK / "proofs", WORK / "replay"
WORKERS = int(os.environ.get("LEAN_JOBS", "3"))
ENV = dict(os.environ, LEAN_PATH=os.pathsep.join(
    (str(BUILD), str(REPLAY), os.environ["LEAN_PATH"])))
SOURCES = {p.stem: p for p in HERE.glob("*.lean")}
SOURCES["Audit"] = ROOT / "Audit.lean"
PREBUILT = {"WeakAbc", "SharpAlternative", "WeakManyTermAbc",
            "Project11Replay", "WeakAbcAudit"}


def digests():
    return {name: sha256(path.read_bytes()).hexdigest() for name, path in SOURCES.items()}


def dependencies():
    # The five prebuilt files were compiled in a new directory in stage three.
    for name in sorted(PREBUILT):
        if not (REPLAY / (name + ".olean")).is_file():
            raise SystemExit("Missing compiled module " + name)
        original = SOURCES[name].read_text()
        actual = (REPLAY / SOURCES[name].name).read_text()
        if name in {"SharpAlternative", "WeakAbc"}:
            original, actual = [text.split("\n\n", 1)[1] for text in (original, actual)]
        if actual != original:
            raise SystemExit("Replay source differs from " + name)
    graph = {}
    for name, path in SOURCES.items():
        if name in PREBUILT:
            continue
        imports = set(re.findall(r"^import (\w+)\s*$", path.read_text(), re.M))
        imports -= PREBUILT | {"Mathlib"}
        if imports - SOURCES.keys():
            raise SystemExit(f"Unknown imports in {name}: {imports - SOURCES.keys()}")
        graph[name] = imports
    return graph


def run(*cmd):
    proc = subprocess.run(cmd, env=ENV, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        proc.check_returncode()
    return proc.stdout


def build(name):
    src = SOURCES[name]
    return run("lean", "-s", "65536", "-R", src.parent, "-o",
               BUILD / (name + ".olean"), src)


def compile_all(graph, log):
    remaining = set(graph)
    running = {}
    with ThreadPoolExecutor(max_workers=WORKERS) as pool:
        while remaining or running:
            blocked = remaining | set(running.values())
            ready = sorted(n for n in remaining if not graph[n] & blocked)
            for name in ready[:WORKERS - len(running)]:
                running[pool.submit(build, name)] = name
                remaining.remove(name)
            if not running:
                raise RuntimeError("Cyclic imports " + repr(remaining))
            for job in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(job)
                output = job.result()
                log.write(f"\n--- {name} ---\n{output}")
                log.flush()
                if name == "Audit":
                    print(output)
                elif name.endswith("Audit") or (len(graph)-len(remaining)-len(running)) % 10 == 0:
                    print(f"Built {len(graph)-len(remaining)-len(running)}/{len(graph)} including {name}")


def replay(name):
    return run("leanchecker", "-v", name)


def main():
    BUILD.mkdir()  # Never read existing project .oleans from a previous build.
    hashes = digests()
    graph = dependencies()
    with (WORK / "audit.log").open("x") as log:
        log.write(run("lean", "--version"))
        for name in sorted(hashes):
            log.write(f"{hashes[name]}  {SOURCES[name].relative_to(ROOT)}\n")
        compile_all(graph, log)
        print("[5/5] Replaying the saved modules with leanchecker")
        # Run the large export separately to limit peak memory.
        names = sorted((set(SOURCES) | {"Project11Frames", "P11Parse"}) - {"Project11Replay"})
        log.write(replay("Project11Replay"))
        print("Replayed Project11Replay")
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            for i, output in enumerate(pool.map(replay, names), 1):
                log.write(output)
                if i % 10 == 0:
                    print(f"Replayed {i+1}/{len(names)+1} modules")
        if hashes != digests():
            raise SystemExit("The source files changed during verification.")
        summary = f"All {len(hashes)} Lean source digests agree. Kernel replay passed for {len(names)+1} modules."
        print(summary)
        log.write(summary + "\n")


if __name__ == "__main__":
    main()

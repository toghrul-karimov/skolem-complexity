"""Prepare the pinned Project 11 inputs. Lake compiles all Lean sources."""
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / ".lake" / "project11"
REV = "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
PROJECT = "projects/11-abc-roth-subspace-class-groups"
RAW = f"https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/{REV}/{PROJECT}"
PARSER = "https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/LeanExport/Parse.lean"
MIT = "https://math.mit.edu/~drew/alpoge-anon-claude/exports/11-abc-roth-subspace-class-groups"
EXPORT = "EffectiveSubspaceProved.solution.ndjson"
EXPORT_SHA = "403dd8f32dc5c03330f523631f70d1401d2feb4cf7e578d82cc50f8c216443df"
PARSER_SHA = "93eb2df13abd809e8ec040acc544d0030a01024cd47e7d2c27455f8debb97972"
ZSTD_SHA = "0f85a8f7a15cb08a37298381953d0c0be204f731df2f696c89263cc0a72743fe"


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


def prepare():
    for name, url, expected in inputs():
        path = DATA / name
        if not path.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            part = path.with_suffix(path.suffix + ".part")
            subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                            "--retry", "3", "--output", part, url], check=True)
            verify(part, expected)
            part.replace(path)
        else:
            verify(path, expected)

    export = DATA / EXPORT
    if not export.exists():
        part = export.with_suffix(".ndjson.part")
        subprocess.run(["zstd", "-qdf", DATA / (EXPORT + ".zst"), "-o", part], check=True)
        verify(part, EXPORT_SHA)
        part.replace(export)
    else:
        verify(export, EXPORT_SHA)


# Extract the definitions and lemmas shared by the proof export and WeakAbc.
heights = "AbcPolynomialMethod/SubspaceTheoremHeights"
estimates = "AbcPolynomialMethod/SubspaceTheoremEstimates"
forms = "EffectiveHeightBounds/FormHeights"


def source(folder, name):
    return (DATA / "src" / "P" / folder / (name + ".lean")).read_text()


def frames():
    parts = []
    emit = parts.append

    def include(folder, name, stop=None):
        text = source(folder, name)
        if stop:
            text = text[:text.index(stop)] + "end ExplicitBounds.SubspaceTheorem\n"
        emit("\n".join(line for line in text.splitlines() if not line.startswith("import ")))
        if "noncomputable section" in text:
            emit("end\nend")

    emit(f"-- Project 11 export SHA-256: {EXPORT_SHA}")
    emit("import Mathlib")
    for name in ["InfiniteNorm", "ComputableComputableCondition", "Kappa40"]:
        include(forms, name)
    include(heights, "SingleBound")
    include(heights, "ProjectiveVarietiesGeneralTypeCase")
    include(heights, "MatrixIdentity", "theorem matrixIdentity_99 ")
    emit("namespace ExplicitBounds.SubspaceTheorem\nopen Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace _root_.NumberField")
    for name, decl in [("ArithmeticRoth", "NumberFieldFinrankCondition_261"),
                       ("ComputableConditionCondition", "NumberFieldSubmoduleCondition_12")]:
        text = source(heights, name)
        start = text.index("def " + decl + " ")
        emit(text[start:text.index("\n\n", start)])
    emit("end ExplicitBounds.SubspaceTheorem")
    include(heights, "SuccEmbMemUniv")
    include(heights, "FinitePlaceMult")
    for name in ["SingletonNonemptyCard", "HaveISucc", "ListHeightUnfold"]:
        include(estimates, name)
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    prepare()
    path = DATA / "Project11Frames.lean"
    content = frames()
    if not path.exists() or path.read_text() != content:
        path.write_text(content)

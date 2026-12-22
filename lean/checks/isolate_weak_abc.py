"""Print the project 11 fragment needed to test WeakAbc without a complete build.
Use the readable release at 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14.
"""
import sys
from pathlib import Path

root = Path(sys.argv[1]) / "src" / "P"
heights = "AbcPolynomialMethod/SubspaceTheoremHeights"
estimates = "AbcPolynomialMethod/SubspaceTheoremEstimates"
forms = "EffectiveHeightBounds/FormHeights"


def source(folder, name):
    return (root / folder / (name + ".lean")).read_text()


def include(folder, name, stop=None):
    text = source(folder, name)
    if stop:
        assert stop in text
        text = text[:text.index(stop)] + "end ExplicitBounds.SubspaceTheorem\n"
    print("\n".join(line for line in text.splitlines() if not line.startswith("import ")))
    if "noncomputable section" in text:
        print("end\nend")


print("import Mathlib")
for name in ["InfiniteNorm", "ComputableComputableCondition", "Kappa40"]:
    include(forms, name)
include(heights, "SingleBound")
include(heights, "ProjectiveVarietiesGeneralTypeCase")
include(heights, "MatrixIdentity", "theorem matrixIdentity_99 ")
print("namespace ExplicitBounds.SubspaceTheorem\nopen Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace _root_.NumberField")
for name, decl in [("ArithmeticRoth", "NumberFieldFinrankCondition_261"),
                   ("ComputableConditionCondition", "NumberFieldSubmoduleCondition_12")]:
    text = source(heights, name)
    start = text.index("def " + decl + " ")
    print(text[start:text.index("\n\n", start)])
print("end ExplicitBounds.SubspaceTheorem")
include(heights, "SuccEmbMemUniv")
include(heights, "FinitePlaceMult")
for name in ["SingletonNonemptyCard", "HaveISucc", "ListHeightUnfold"]:
    include(estimates, name)

# The export replay builds the upstream declarations before any local theorems.
if sys.argv[2:] != ["--upstream-only"]:
    local = Path(__file__).with_name("WeakAbc.lean").read_text()
    print("\n".join(line for line in local.splitlines() if not line.startswith("import ")))

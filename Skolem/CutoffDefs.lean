import Skolem.LrsRadical

/-! Natural-number constants for the exceptional-zero cutoff. -/

namespace Skolem

/-- The constant term R₅ in the logarithmic inequality for the index. -/
def cutoffR5 (k L : ℕ) : ℕ :=
  2 * abcConstant k k.factorial * L ^ 2 *
    (weightBase k L + 8 * k.factorial * k * L ^ 3)

/-- The coefficient c₅ of log(n + 1). -/
def cutoffC5 (k L : ℕ) : ℕ :=
  2 * abcConstant k k.factorial * k.factorial * k * L ^ 3

/-- The explicit exceptional-zero cutoff H₅. -/
def cutoffH5 (k L : ℕ) : ℕ :=
  2 * cutoffR5 k L + 2 * cutoffC5 k L * nu (2 * cutoffC5 k L)

end Skolem

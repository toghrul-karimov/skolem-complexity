import Skolem.SharpAlternative
import Skolem.WeakAbc

/-!
Quantitative weak many-term abc for the exceptional-zero bound.
The height in Mathlib is relative to K. Division by the degree converts
it to the absolute logarithmic height used by project 11 and the paper.
-/

namespace Skolem
open Arithmetic.Roth.Subspace NumberField ExplicitBounds.SubspaceTheorem
open ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial

variable {K : Type} [Field K] [NumberField K] {r k : ℕ}

private theorem twoTermHeight (y : Fin (1 + 1) → K)
    (hs : ∑ i, y i = 0) (hm : NoVanishingSubsum y) (i j : Fin (1 + 1)) :
    Height.logHeight₁ (y i / y j) = 0 := by
  have hn : y 1 ≠ 0 := by simpa using hm {1} (by simp) (by decide)
  have he : y 0 = -y 1 := eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_two] using hs)
  fin_cases i <;> fin_cases j <;>
    simp [he, hn, Height.logHeight₁_neg, Height.logHeight₁_one]

/-- Every pair in a minimal zero sum over a number field, including the two-term case.
There is no exceptional set. -/
theorem weakManyTermAbc (hr : 1 ≤ r)
    (y : Fin (r + 1) → K) (hs : ∑ i, y i = 0) (hm : NoVanishingSubsum y)
    (i j : Fin (r + 1)) :
    Height.logHeight₁ (y i / y j) / (Module.finrank ℚ K : ℝ) ≤
      (singleBound r (r + 1) (Module.finrank ℚ K) 0 : ℝ) * abcWeight y := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [twoTermHeight y hs hm, zero_div]
    exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_abcWeight y))
  · exact weakAbcPair skolemStructuredAlternative h y hs hm i j

/-- Projective height of a minimal zero sum with at least three entries. -/
theorem weakManyTermAbcProjective (hr : 2 ≤ r)
    (y : Fin (r + 1) → K) (hs : ∑ i, y i = 0) (hm : NoVanishingSubsum y) :
    affineHeight y ≤
      (singleBound r (r + 1) (Module.finrank ℚ K) 0 : ℝ) * abcWeight y + Real.log r :=
  (haveISucc K r (by omega) y hs hm).2.trans
    (add_le_add_left (weakAbcTail skolemStructuredAlternative hr y hs hm) _)

/-- The parameter bound in the paper. The constant absorbs the entire factor
associated with separation in degree at most k!. -/
theorem weakManyTermAbcSkolem (hr : 1 ≤ r) (hk : r + 1 ≤ k)
    (hd : Module.finrank ℚ K ≤ k.factorial)
    (y : Fin (r + 1) → K) (hs : ∑ i, y i = 0) (hm : NoVanishingSubsum y)
    (i j : Fin (r + 1)) :
    ((2 * k.factorial * 64 ^ k.factorial : ℕ) : ℝ) *
      (Height.logHeight₁ (y i / y j) / (Module.finrank ℚ K : ℝ)) ≤
      (abcConstant k k.factorial : ℝ) * abcWeight y := by
  refine le_trans (mul_le_mul_of_nonneg_left (weakManyTermAbc hr y hs hm i j)
    (Nat.cast_nonneg _)) ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (singleBound_zero_with_separation hk hd))
    (zero_le_one.trans (one_le_abcWeight y))

/-- An elementary double-exponential envelope, with explicit constant 512.
For positive k, Nat.log 2 k + 1 is the binary length of k. -/
theorem abcConstant_le_double_exp (hk : 1 ≤ k) :
    abcConstant k k.factorial ≤ 2 ^ (2 ^ (512 * k * (Nat.log 2 k + 1))) := by
  let n := Nat.log 2 k + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hx : k + 1 ≤ 2 ^ n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hb : 32 * (k + 1) ≤ 2 ^ (6 * n) := by
    calc
      _ ≤ 2 ^ 5 * 2 ^ n := Nat.mul_le_mul_left 32 hx
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (32 * (k + 1)) ^ (3 * k + 70) ≤ 2 ^ (438 * (k * n)) := by
    calc
      _ ≤ (2 ^ (6 * n)) ^ (73 * k) :=
        (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hf : k.factorial ≤ 2 ^ (k * n) := by
    refine (Nat.factorial_le_pow k).trans ?_
    rw [mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.le_succ k).trans hx) _
  have hpos : 1 ≤ k * n := Nat.mul_pos hk hn
  have hd : k.factorial + 1 ≤ 2 ^ (2 * (k * n)) := by
    calc
      _ ≤ 2 ^ (k * n) * 2 := by
        have : 0 < 2 ^ (k * n) := by positivity
        omega
      _ = 2 ^ (k * n + 1) := (pow_succ 2 (k * n)).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : Nat.log 2 (k.factorial + 1) + 1 ≤ 2 ^ (2 * (k * n)) :=
    le_trans (Nat.log_lt_self 2 (Nat.succ_ne_zero k.factorial)) hd
  unfold abcConstant
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hd 7)
    (Nat.pow_le_pow_left hl 7))).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_assoc 512]
  change 438 * (k * n) + (2 * (k * n) * 7 + 2 * (k * n) * 7) ≤ 512 * (k * n)
  omega

/-- A version showing only the dependence on k, with no factorial in the bound. -/
theorem weakManyTermAbcDoubleExp (hr : 1 ≤ r) (hk : r + 1 ≤ k)
    (hd : Module.finrank ℚ K ≤ k.factorial)
    (y : Fin (r + 1) → K) (hs : ∑ i, y i = 0) (hm : NoVanishingSubsum y)
    (i j : Fin (r + 1)) :
    Height.logHeight₁ (y i / y j) / (Module.finrank ℚ K : ℝ) ≤
      ((2 ^ (2 ^ (512 * k * (Nat.log 2 k + 1))) : ℕ) : ℝ) * abcWeight y := by
  refine (weakManyTermAbc hr y hs hm i j).trans ?_
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_abcWeight y))
  apply Nat.cast_le.mpr
  have hp : 0 < 2 * k.factorial * 64 ^ k.factorial :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos k)) (by positivity)
  exact (Nat.le_mul_of_pos_left _ hp).trans
    ((singleBound_zero_with_separation hk hd).trans (abcConstant_le_double_exp (by omega)))

end Skolem

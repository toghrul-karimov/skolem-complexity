import Skolem.CutoffDefs

/-!
Scalar inequalities for the exceptional-zero bound. The weight absorbs the
coefficient and remainder terms before we solve the logarithmic inequality.
-/

namespace Skolem
open Arithmetic.Roth.Subspace

/-- The factor from height separation is covered by the abc constant. -/
theorem separationFactor_le_abcConstant {k : ℕ} (hk : 2 ≤ k) :
    2 * k.factorial * 64 ^ k.factorial ≤ abcConstant k k.factorial := by
  refine (Nat.le_mul_of_pos_right _ ?_).trans
    (singleBound_zero_with_separation (r := 1) hk (Nat.le_refl k.factorial))
  unfold singleBound
  positivity

/-- W₀ pays for the remainder terms and D k X for the two coefficients. -/
theorem coeff_and_remainders_le_weight {k : ℕ} (hk : 2 ≤ k) (L n : ℕ) :
    2 * coeffHeightBound L n + 2 * (L : ℝ) ^ 2 ≤
      (weightBase k L : ℝ) + k.factorial * k * coeffHeightBound L n := by
  have hd := Nat.factorial_pos k
  have hdk : 2 ≤ k.factorial * k := hk.trans (Nat.le_mul_of_pos_left _ hd)
  have hw : 2 * L ^ 2 ≤ weightBase k L := by
    have hk' : 0 < k := by omega
    unfold weightBase
    exact (Nat.mul_le_mul_right (L ^ 2) (Nat.le_mul_of_pos_right 2 (pow_pos hk' 2))).trans
      (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
        ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left _ _)))
  rw [add_comm]
  exact add_le_add (by exact_mod_cast hw)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hdk) (coeffHeightBound_nonneg _ _))

/-- A logarithm with integer coefficient can be absorbed at unit linear cost.
Using a + 1 in the denominator covers the case a = 0 as well. -/
theorem mul_log_add_one_le (a n : ℕ) :
    (a : ℝ) * Real.log ((n : ℝ) + 1) ≤ (a : ℝ) * nu a + n := by
  have ha : 0 < (a : ℝ) + 1 := by positivity
  have ht : 0 ≤ (n : ℝ) / (a + 1) := by positivity
  have hl : Real.log ((n : ℝ) + 1) ≤ (nu a : ℝ) + n / (a + 1) := by
    refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul (add_one_le_exp_nu a) (Real.add_one_le_exp _)
      (by positivity) (Real.exp_pos _).le)
    rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one]
    exact add_le_add_right (le_add_of_nonneg_left (Nat.cast_nonneg a)) _
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)).trans ?_
  rw [mul_add]
  exact add_le_add_right ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) ht).trans_eq (mul_div_cancel₀ _ ha.ne')) _

/-- Solve n ≤ R + c log(n+1) with the explicit binary-length cutoff. -/
theorem index_le_log_cutoff {n R c : ℕ}
    (hn : (n : ℝ) ≤ R + c * Real.log ((n : ℝ) + 1)) :
    n ≤ 2 * R + 2 * c * nu (2 * c) := by
  have ht := mul_log_add_one_le (2 * c) n
  push_cast at ht
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [hn, ht]

private theorem pair_to_weight {n L x P C X W : ℝ} (hP : 0 ≤ P) (hX : 0 ≤ X)
    (hPC : P ≤ C) (hW : 2 * X + 2 * L ^ 2 ≤ W)
    (hx : P * x ≤ C * W + 2 * P * X)
    (hn : n ≤ P * L ^ 2 * (x + 2 * L ^ 2)) :
    n ≤ 2 * C * L ^ 2 * W := by
  have he : P * (2 * X + 2 * L ^ 2) ≤ C * W :=
    mul_le_mul hPC hW (by positivity) (hP.trans hPC)
  calc
    n ≤ P * L ^ 2 * (x + 2 * L ^ 2) := hn
    _ = L ^ 2 * (P * x + 2 * P * L ^ 2) := by ring
    _ ≤ L ^ 2 * (2 * C * W) :=
      mul_le_mul_of_nonneg_left (by linarith only [hx, he]) (sq_nonneg _)
    _ = 2 * C * L ^ 2 * W := by ring

/-- Substitution of the coefficient bound into 2 Cₖ L² W. -/
theorem cutoff_weight_eq (k L n : ℕ) :
    2 * (abcConstant k k.factorial : ℝ) * (L : ℝ) ^ 2 *
        ((weightBase k L : ℝ) + k.factorial * k * coeffHeightBound L n) =
      (cutoffR5 k L : ℝ) + cutoffC5 k L * Real.log ((n : ℝ) + 1) := by
  unfold cutoffR5 cutoffC5 coeffHeightBound
  push_cast
  ring

/-- The ratio estimate and the height separation step imply the exact
exceptional-zero cutoff H₅. Here x is the height of the class-power ratio. -/
theorem cutoffH5_of_pair {k L n : ℕ} (hk : 2 ≤ k) (x : ℝ)
    (hx : ((2 * k.factorial * 64 ^ k.factorial : ℕ) : ℝ) * x ≤
      (abcConstant k k.factorial : ℝ) *
        ((weightBase k L : ℝ) + k.factorial * k * coeffHeightBound L n) +
      2 * ((2 * k.factorial * 64 ^ k.factorial : ℕ) : ℝ) * coeffHeightBound L n)
    (hn : (n : ℝ) ≤ ((2 * k.factorial * 64 ^ k.factorial : ℕ) : ℝ) *
      (L : ℝ) ^ 2 * (x + 2 * (L : ℝ) ^ 2)) :
    n ≤ cutoffH5 k L := by
  unfold cutoffH5
  apply index_le_log_cutoff
  rw [← cutoff_weight_eq]
  exact pair_to_weight (Nat.cast_nonneg _) (coeffHeightBound_nonneg L n)
    (Nat.cast_le.mpr (separationFactor_le_abcConstant hk))
    (coeff_and_remainders_le_weight hk L n) hx hn

end Skolem

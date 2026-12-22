import Skolem.BasisDiscriminant

/-!
Numerical estimates for the determinant and scaled sum, and conversion
from complex embedding bounds to absolute logarithmic Weil height.
-/

namespace Skolem
open NumberField

/-- An algebraic integer with all conjugates bounded by exp H has absolute
logarithmic Weil height at most H, including when it is zero. -/
theorem absHeight_le_of_integral {K : Type} [Field K] [NumberField K] {x : K}
    (hi : IsIntegral ℤ x) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ Real.exp H) :
    Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤ H := by
  have hf (w : FinitePlace K) : Real.posLog (w x) = 0 := by
    rw [Real.posLog_eq_zero_iff, ← w.norm_embedding_eq, abs_of_nonneg (norm_nonneg _)]
    exact FinitePlace.norm_le_one K w.maximalIdeal (⟨x, hi⟩ : 𝓞 K)
  have ha (w : InfinitePlace K) : Real.posLog (w x) ≤ H := by
    rw [← w.norm_embedding_eq, Real.posLog_eq_log_max_one (norm_nonneg _)]
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    exact max_le (Real.one_le_exp hH) (h w.embedding.toRatAlgHom)
  rw [div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos), NumberField.logHeight₁_eq]
  simp only [hf, finsum_zero, add_zero]
  calc
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * H :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ha v) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_comm]

/-- Determinant estimate for either initial-value matrix. -/
theorem det_norm_le_exp {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    (A : Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ i j, ‖A i j‖ ≤ Real.exp (2 * (L : ℝ) ^ 2)) :
    ‖A.det‖ ≤ Real.exp ((L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 3) := by
  have hL : (N : ℝ) ≤ L := by exact_mod_cast hNL
  have ht : (N : ℝ) ≤ Real.exp L := hL.trans <|
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  calc
    _ ≤ ((N : ℝ) * Real.exp (2 * (L : ℝ) ^ 2) ^ 2) ^ N :=
      norm_det_sq_le_of_entry_bound hN A ha
    _ ≤ (Real.exp L * Real.exp (2 * (L : ℝ) ^ 2) ^ 2) ^ N := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ (L : ℝ) + 2 * (2 * (L : ℝ) ^ 2)
        by positivity)]

theorem norm_pow_le_exp_mul {x : ℂ} {k L : ℕ} {H : ℝ} (hk : k ≤ L) (hH : 0 ≤ H)
    (hx : ‖x‖ ≤ Real.exp H) : ‖x ^ k‖ ≤ Real.exp ((L : ℝ) * H) := by
  rw [norm_pow]
  calc
    _ ≤ Real.exp H ^ k := pow_le_pow_left₀ (norm_nonneg x) hx k
    _ = _ := (Real.exp_nat_mul H k).symm
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hH)

theorem norm_pow_le_exp {x : ℂ} {k L : ℕ} (hk : k ≤ L)
    (hx : ‖x‖ ≤ Real.exp (L : ℝ)) : ‖x ^ k‖ ≤ Real.exp ((L : ℝ) ^ 2) := by
  rw [sq]
  exact norm_pow_le_exp_mul hk (Nat.cast_nonneg _) hx

/-- Uniform estimate for the scaled Cramer sum at one complex embedding. -/
theorem norm_scaled_sum_le {N L : ℕ} (hL : 1 ≤ L) (hNL : N ≤ L) (s : Finset (Fin N))
    (n : ℕ) (D : ℂ) (d a ζ : Fin N → ℂ) (q : Fin N → ℕ) (r t : ℕ)
    (hD : ‖D‖ ≤ Real.exp ((L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 3))
    (hd : ∀ i, ‖d i‖ ≤ Real.exp ((L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 3))
    (ha : ∀ i, ‖a i‖ ≤ Real.exp (L : ℝ)) (hz : ∀ i ∈ s, ‖ζ i‖ = 1)
    (hq : ∀ i, q i ≤ L) (hr : r ≤ L) :
    ‖∑ i ∈ s, D * d i * (n : ℂ) ^ q i * a i ^ r * ζ i ^ t‖ ≤
      Real.exp (8 * (L : ℝ) ^ 3 + (L : ℝ) * Real.log ((n : ℝ) + 1)) := by
  let B := (L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 3
  let P := (L : ℝ) * Real.log ((n : ℝ) + 1)
  have hn (i : Fin N) : ‖(n : ℂ) ^ q i‖ ≤ Real.exp P := by
    refine norm_pow_le_exp_mul (hq i) (Real.log_nonneg (by simp)) ?_
    rw [Real.exp_log (by positivity), Complex.norm_natCast]
    exact le_add_of_nonneg_right zero_le_one
  have hc : (s.card : ℝ) ≤ Real.exp L := by
    have hc' : s.card ≤ L := (show s.card ≤ N by simpa using Finset.card_le_univ s).trans hNL
    exact (Nat.cast_le.mpr hc').trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc
    _ ≤ ∑ i ∈ s, ‖D * d i * (n : ℂ) ^ q i * a i ^ r * ζ i ^ t‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, Real.exp (B + B + P + (L : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow (ζ i), hz i hi, one_pow, mul_one, norm_mul, norm_mul, norm_mul,
        Real.exp_add, Real.exp_add, Real.exp_add]
      have hdi := hd i
      have hai := norm_pow_le_exp hr (ha i)
      have hni := hn i
      gcongr
    _ = (s.card : ℝ) * Real.exp (B + B + P + (L : ℝ) ^ 2) := by simp
    _ ≤ Real.exp L * Real.exp (B + B + P + (L : ℝ) ^ 2) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h : (1 : ℝ) ≤ L := by exact_mod_cast hL
      dsimp [B, P]
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (L : ℝ))]

end Skolem

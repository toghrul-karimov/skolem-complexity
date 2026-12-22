import Skolem.ScaledCoefficientHeight

/-!
Keep the order N separate from the size L in the Cramer estimates.
The determinant contributes at most 3N²L to the logarithm, while each
power of n has exponent at most N, independently of the input heights.
-/

namespace Skolem
open scoped Classical
noncomputable section

private theorem det_norm_linear {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    (A : Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ i j, ‖A i j‖ ≤ Real.exp (2 * ((N : ℝ) * L))) :
    ‖A.det‖ ≤ Real.exp (3 * (N : ℝ) ^ 2 * L) := by
  have ht : (N : ℝ) ≤ Real.exp L := (Nat.cast_le.mpr hNL).trans <|
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  calc
    _ ≤ ((N : ℝ) * Real.exp (2 * ((N : ℝ) * L)) ^ 2) ^ N :=
      norm_det_sq_le_of_entry_bound hN A ha
    _ ≤ (Real.exp L * Real.exp (2 * ((N : ℝ) * L)) ^ 2) ^ N := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        Real.exp_le_exp]
      push_cast
      have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (N : ℝ) * L by positivity),
        show 0 ≤ (N : ℝ) ^ 2 * L by positivity]

private theorem norm_scaled_sum_linear {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    (s : Finset (Fin N)) (n : ℕ) (D : ℂ) (d a ζ : Fin N → ℂ) (q : Fin N → ℕ) (r t : ℕ)
    (hD : ‖D‖ ≤ Real.exp (3 * (N : ℝ) ^ 2 * L))
    (hd : ∀ i, ‖d i‖ ≤ Real.exp (3 * (N : ℝ) ^ 2 * L))
    (ha : ∀ i, ‖a i‖ ≤ Real.exp (L : ℝ)) (hz : ∀ i ∈ s, ‖ζ i‖ = 1)
    (hq : ∀ i, q i ≤ N) (hr : r ≤ N) :
    ‖∑ i ∈ s, D * d i * (n : ℂ) ^ q i * a i ^ r * ζ i ^ t‖ ≤
      Real.exp (8 * (N : ℝ) ^ 2 * L + (N : ℝ) * Real.log ((n : ℝ) + 1)) := by
  let B := 3 * (N : ℝ) ^ 2 * L
  let P := (N : ℝ) * Real.log ((n : ℝ) + 1)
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
    _ ≤ ∑ _i ∈ s, Real.exp (B + B + P + (N : ℝ) * L) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow (ζ i), hz i hi, one_pow, mul_one, norm_mul, norm_mul, norm_mul,
        Real.exp_add, Real.exp_add, Real.exp_add]
      have hdi := hd i
      have hai := norm_pow_le_exp_mul hr (Nat.cast_nonneg _) (ha i)
      have hni := hn i
      gcongr
    _ = (s.card : ℝ) * Real.exp (B + B + P + (N : ℝ) * L) := by simp
    _ ≤ Real.exp L * Real.exp (B + B + P + (N : ℝ) * L) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
      dsimp [B, P]
      nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
        mul_le_mul_of_nonneg_right h (show 0 ≤ (N : ℝ) * L by positivity)]

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ)

private theorem initialMatrix_norm_linear (σ : lrsSplittingField E →+* ℂ) (j i : Fin E.order) :
    ‖σ (initialMatrix E j i)‖ ≤ Real.exp (2 * ((E.order : ℝ) * lrsSize E u)) := by
  have hj : j.val ≤ lrsSize E u := j.isLt.le.trans (order_le_lrsSize E u)
  have hj' : ‖(j.val : ℂ)‖ ≤ Real.exp (lrsSize E u) := by
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr hj).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  rw [initialMatrix_apply, map_mul, map_pow, map_natCast, map_pow, norm_mul,
    two_mul, Real.exp_add]
  exact mul_le_mul (norm_pow_le_exp_mul (columnPower_lt E i).le (Nat.cast_nonneg _) hj')
    (norm_pow_le_exp_mul j.isLt.le (Nat.cast_nonneg _) (columnRoot_norm_le E u σ i))
    (norm_nonneg _) (Real.exp_pos _).le

variable (hN : 0 < E.order)
include hN

private theorem delta_norm_linear (σ : lrsSplittingField E →+* ℂ) :
    ‖σ (delta E)‖ ≤ Real.exp (3 * (E.order : ℝ) ^ 2 * lrsSize E u) := by
  rw [delta, RingHom.map_det, RingHom.mapMatrix_apply]
  exact det_norm_linear hN (order_le_lrsSize E u) _ (initialMatrix_norm_linear E u σ)

private theorem replacedDelta_norm_linear (σ : lrsSplittingField E →+* ℂ) (i : Fin E.order) :
    ‖σ (replacedDelta E u i)‖ ≤ Real.exp (3 * (E.order : ℝ) ^ 2 * lrsSize E u) := by
  rw [replacedDelta, RingHom.map_det, RingHom.mapMatrix_apply]
  refine det_norm_linear hN (order_le_lrsSize E u) _ ?_
  intro j k
  rw [Matrix.map_apply, Matrix.updateCol_apply]
  split
  · rw [initialData, map_intCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
    refine (Nat.cast_le.mpr (initial_le_lrsMagnitude E u j)).trans
      ((lrsMagnitude_le_exp_size E u).trans (Real.exp_le_exp.mpr ?_))
    have h : (1 : ℝ) ≤ E.order := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (lrsSize E u) : (0 : ℝ) ≤ _)]
  · exact initialMatrix_norm_linear E u σ j k

variable (hc : E.coeffs ⟨0, hN⟩ ≠ 0) (hu : E.IsSolution u)
  {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E)
include hc

/-- Linear dependence on L at fixed order N, with arbitrary multiplicities. -/
theorem scaledCoeff_height_linear (n : ℕ) :
    Height.logHeight₁ (scaledCoeff E u hu hC n) / (Module.finrank ℚ (lrsClassField E) : ℝ) ≤
      8 * (E.order : ℝ) ^ 2 * (lrsSize E u : ℝ) +
        (E.order : ℝ) * Real.log ((n : ℝ) + 1) := by
  have hn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
  refine absHeight_le_of_integral (scaledCoeff_integral E u hu hC hN hc n) (by positivity) ?_
  intro σ
  obtain ⟨τ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E := lrsSplittingField E) σ
  change ‖τ (scaledCoeff E u hu hC n : lrsSplittingField E)‖ ≤ _
  rw [scaledCoeff_eq_sum E u hu hC hN hc, map_sum]
  simp only [map_mul, map_pow, map_natCast]
  refine norm_scaled_sum_linear hN (order_le_lrsSize E u) _ n (τ (delta E))
    (fun i => τ (replacedDelta E u i)) (fun i => τ (columnRoot E i))
    (fun i => τ (columnRoot E i ^ C.card / classProduct C))
    (columnPower E) (n % C.card) (n / C.card)
    (delta_norm_linear E u hN τ.toRingHom) (replacedDelta_norm_linear E u hN τ.toRingHom)
    (columnRoot_norm_le E u τ.toRingHom) ?_
    (fun i => (columnPower_lt E i).le) ?_
  · intro i hi
    have ht := class_twist_torsion E hC hN hc (Finset.mem_filter.mp hi).2
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    apply IsOfFinOrder.norm_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, he, map_one]⟩
  · exact (Nat.mod_lt n (lrsClass_card_pos E hC)).le.trans
      ((Finset.card_le_card (class_subset hC)).trans (lrsRoots_card_le E))

end
end Skolem

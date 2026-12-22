import Skolem.ScaledCoefficient
import Skolem.CoefficientHeight

/-!
Explicit estimates for the initial matrix, Cramer determinants and the
absolute logarithmic Weil height of the scaled coefficient in the class field.
-/

namespace Skolem
open scoped Classical
noncomputable section

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ)

theorem order_le_lrsSize : E.order ≤ lrsSize E u :=
  (Nat.le_add_right _ 2).trans (Nat.le_add_right _ _)

theorem lrsMagnitude_le_exp_size : (lrsMagnitude E u : ℝ) ≤ Real.exp (lrsSize E u) := by
  refine (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp_nu _).trans ?_)
  exact Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_add_left _ _))

theorem columnRoot_norm_le (σ : lrsSplittingField E →+* ℂ) (i : Fin E.order) :
    ‖σ (columnRoot E i)‖ ≤ Real.exp (lrsSize E u) := by
  refine (charRoot_norm_le E (columnRoot_mem E i) σ (coeff_le_lrsMagnitude E u)).trans
    ((add_one_le_exp_nu _).trans ?_)
  exact Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_add_left _ _))

theorem initialMatrix_norm_le (σ : lrsSplittingField E →+* ℂ) (j i : Fin E.order) :
    ‖σ (initialMatrix E j i)‖ ≤ Real.exp (2 * (lrsSize E u : ℝ) ^ 2) := by
  have hj : j.val ≤ lrsSize E u := j.isLt.le.trans (order_le_lrsSize E u)
  have hj' : ‖(j.val : ℂ)‖ ≤ Real.exp (lrsSize E u) := by
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr hj).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  have hq := (columnPower_lt E i).le.trans (order_le_lrsSize E u)
  rw [initialMatrix_apply, map_mul, map_pow, map_natCast, map_pow, norm_mul,
    two_mul, Real.exp_add]
  exact mul_le_mul (norm_pow_le_exp hq hj') (norm_pow_le_exp hj (columnRoot_norm_le E u σ i))
    (norm_nonneg _) (Real.exp_pos _).le

theorem initialData_norm_le (σ : lrsSplittingField E →+* ℂ) (j : Fin E.order) :
    ‖σ (initialData E u j)‖ ≤ Real.exp (2 * (lrsSize E u : ℝ) ^ 2) := by
  rw [initialData, map_intCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]
  refine (Nat.cast_le.mpr (initial_le_lrsMagnitude E u j)).trans
    ((lrsMagnitude_le_exp_size E u).trans (Real.exp_le_exp.mpr ?_))
  have hL : (1 : ℝ) ≤ lrsSize E u := by
    exact_mod_cast (show 1 ≤ lrsSize E u from by unfold lrsSize; omega)
  nlinarith

variable (hN : 0 < E.order)
include hN

theorem delta_norm_le (σ : lrsSplittingField E →+* ℂ) :
    ‖σ (delta E)‖ ≤ Real.exp ((lrsSize E u : ℝ) ^ 2 + 2 * (lrsSize E u : ℝ) ^ 3) := by
  rw [delta, RingHom.map_det, RingHom.mapMatrix_apply]
  exact det_norm_le_exp hN (order_le_lrsSize E u) _ (initialMatrix_norm_le E u σ)

theorem replacedDelta_norm_le (σ : lrsSplittingField E →+* ℂ) (i : Fin E.order) :
    ‖σ (replacedDelta E u i)‖ ≤
      Real.exp ((lrsSize E u : ℝ) ^ 2 + 2 * (lrsSize E u : ℝ) ^ 3) := by
  rw [replacedDelta, RingHom.map_det, RingHom.mapMatrix_apply]
  refine det_norm_le_exp hN (order_le_lrsSize E u) _ ?_
  intro j k
  rw [Matrix.map_apply, Matrix.updateCol_apply]
  split
  · exact initialData_norm_le E u σ j
  · exact initialMatrix_norm_le E u σ j k

variable (hc : E.coeffs ⟨0, hN⟩ ≠ 0) (hu : E.IsSolution u)
  {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E)
include hc

theorem scaledCoeff_norm_le (n : ℕ) (σ : lrsClassField E →ₐ[ℚ] ℂ) :
    ‖σ (scaledCoeff E u hu hC n)‖ ≤
      Real.exp (8 * (lrsSize E u : ℝ) ^ 3 + (lrsSize E u : ℝ) * Real.log ((n : ℝ) + 1)) := by
  obtain ⟨τ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E := lrsSplittingField E) σ
  change ‖τ (scaledCoeff E u hu hC n : lrsSplittingField E)‖ ≤ _
  rw [scaledCoeff_eq_sum E u hu hC hN hc, map_sum]
  simp only [map_mul, map_pow, map_natCast]
  have hNL := order_le_lrsSize E u
  refine norm_scaled_sum_le (hN.trans_le hNL) hNL _ n (τ (delta E))
    (fun i => τ (replacedDelta E u i)) (fun i => τ (columnRoot E i))
    (fun i => τ (columnRoot E i ^ C.card / classProduct C))
    (columnPower E) (n % C.card) (n / C.card)
    (delta_norm_le E u hN τ.toRingHom) (replacedDelta_norm_le E u hN τ.toRingHom)
    (columnRoot_norm_le E u τ.toRingHom) ?_
    (fun i => (columnPower_lt E i).le.trans hNL) ?_
  · intro i hi
    have ht := class_twist_torsion E hC hN hc (Finset.mem_filter.mp hi).2
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    apply IsOfFinOrder.norm_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, he, map_one]⟩
  · exact (Nat.mod_lt n (lrsClass_card_pos E hC)).le.trans
      ((Finset.card_le_card (class_subset hC)).trans ((lrsRoots_card_le E).trans hNL))

/-- The project uses the absolute height, obtained by dividing Mathlib's
relative logarithmic height by the degree of the class field. -/
theorem scaledCoeff_height (n : ℕ) :
    Height.logHeight₁ (scaledCoeff E u hu hC n) / (Module.finrank ℚ (lrsClassField E) : ℝ) ≤
      8 * (lrsSize E u : ℝ) ^ 3 + (lrsSize E u : ℝ) * Real.log ((n : ℝ) + 1) := by
  have hn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
  exact absHeight_le_of_integral (scaledCoeff_integral E u hu hC hN hc n)
    (by positivity) (scaledCoeff_norm_le E u hN hc hu hC n)

open NumberField

/-- The integral coefficient as an element of the ring of integers,
for subsequent applications of the field norm and prime divisibility. -/
def scaledCoeffInRing (n : ℕ) : 𝓞 (lrsClassField E) :=
  ⟨scaledCoeff E u hu hC n, scaledCoeff_integral E u hu hC hN hc n⟩

/-- The three estimates together, with the scaling identity in K.
The only recurrence assumptions are positive order, nonzero constant
coefficient and the original integer solution. -/
theorem scaledCoefficient_estimates :
    deltaSq E ≠ 0 ∧ (deltaSq E : lrsSplittingField E) = delta E ^ 2 ∧
    ∀ C, ∀ hC : C ∈ lrsClasses E, ∀ n : ℕ,
      let a := scaledCoeff E u hu hC n
      let L := lrsSize E u
      a * classBase E hC ^ (n / C.card) =
        (deltaSq E : lrsClassField E) * classTerm E u hu hC n ∧
      IsIntegral ℤ a ∧
      Height.logHeight₁ a / (Module.finrank ℚ (lrsClassField E) : ℝ) ≤
        8 * (L : ℝ) ^ 3 + (L : ℝ) * Real.log ((n : ℝ) + 1) := by
  refine ⟨deltaSq_ne_zero E hN hc, deltaSq_cast E, ?_⟩
  intro C hC n
  exact ⟨scaledCoeff_mul_pow E u hu hC hN hc n,
    scaledCoeff_integral E u hu hC hN hc n, scaledCoeff_height E u hN hc hu hC n⟩

end
end Skolem

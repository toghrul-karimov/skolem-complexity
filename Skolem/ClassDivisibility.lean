import Skolem.ScaledCoefficient

namespace Skolem
open Polynomial
open scoped Classical

variable (E : LinearRecurrence ℤ)

theorem classBase_integral {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E) :
    IsIntegral ℤ (classBase E hC) := by
  let f := (lrsClassField E).val.restrictScalars ℤ
  apply (isIntegral_algHom_iff f f.injective).mp
  change IsIntegral ℤ (∏ x ∈ C, x)
  exact IsIntegral.prod _ fun a ha => charRoot_integral E (class_subset hC ha)

private theorem lrsPolynomial_coeff_zero (hN : 0 < E.order) :
    (lrsPolynomial E).coeff 0 = -(E.coeffs ⟨0, hN⟩ : lrsSplittingField E) := by
  have hz : E.charPoly.coeff 0 = -E.coeffs ⟨0, hN⟩ := by
    rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial, finsetSum_coeff,
      Finset.sum_eq_single (⟨0, hN⟩ : Fin E.order)]
    · simp [Nat.ne_of_gt hN]
    · intro j _ hj
      have h : (j : ℕ) ≠ 0 := fun he => hj (Fin.ext he)
      simp [coeff_monomial, h]
    · simp
  rw [lrsPolynomial, coeff_map, hz, map_neg, Int.coe_castRingHom]

/-- After removing each distinct root of a class once from the full multiset,
the remaining product, up to sign, is the quotient of c₀ by the class product. -/
theorem classBase_dvd_coeff (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
    {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E) :
    ∃ t : lrsClassField E, IsIntegral ℤ t ∧
      (E.coeffs ⟨0, hN⟩ : lrsClassField E) = classBase E hC * t := by
  have hb := classBase_ne_zero E hC hN hc
  refine ⟨(E.coeffs ⟨0, hN⟩ : lrsClassField E) / classBase E hC, ?_,
    (mul_div_cancel₀ _ hb).symm⟩
  let f := (lrsClassField E).val.restrictScalars ℤ
  apply (isIntegral_algHom_iff f f.injective).mp
  rw [map_div₀, map_intCast]
  change IsIntegral ℤ ((E.coeffs ⟨0, hN⟩ : lrsSplittingField E) / classProduct C)
  let p := lrsPolynomial E
  let R := p.roots - C.val
  have hsub : C.val ≤ p.roots := Finset.val_le_iff_val_subset.mpr fun _ hx =>
    Multiset.mem_toFinset.mp (class_subset hC hx)
  have hprod : p.roots.prod = R.prod * classProduct C := by
    calc
      _ = (R + C.val).prod := congrArg Multiset.prod (tsub_add_cancel_of_le hsub).symm
      _ = _ := by rw [Multiset.prod_add, Finset.prod_val]; rfl
  have hi : IsIntegral ℤ R.prod := by
    refine IsIntegral.multiset_prod fun a ha => charRoot_integral E ?_
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
  have hp : p.coeff 0 = (-1) ^ p.natDegree * p.roots.prod :=
    (charPoly_map_splits E).coeff_zero_eq_prod_roots_of_monic (charPoly_map_monic _ E)
  rw [show p.coeff 0 = _ from lrsPolynomial_coeff_zero E hN, hprod, ← mul_assoc] at hp
  rw [neg_eq_iff_eq_neg.mp hp, neg_div,
    mul_div_cancel_right₀ _ (lrsClassProduct_ne_zero E hC hN hc)]
  exact (((isIntegral_one.neg).pow _).mul hi).neg

end Skolem

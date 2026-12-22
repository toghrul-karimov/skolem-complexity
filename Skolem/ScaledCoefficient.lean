import Skolem.LrsVandermonde

/-!
The scaling identity and integrality. The coefficient is defined in the
class field, with Cramer's expansion proved in the splitting field.
-/

namespace Skolem
open scoped Classical
noncomputable section

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)
  {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E)

/-- The rational integer Δ². Its sign is unrestricted. -/
def deltaSq : ℤ := (delta_sq_integer E).choose

theorem deltaSq_cast : (deltaSq E : lrsSplittingField E) = delta E ^ 2 :=
  (delta_sq_integer E).choose_spec

def classBase : lrsClassField E := ⟨classProduct C, classProduct_mem hC⟩

def classTerm (n : ℕ) : lrsClassField E := ⟨z E u hu C n, z_mem E u hu hC n⟩

/-- Each class uses its own quotient and remainder. -/
def scaledCoeff (n : ℕ) : lrsClassField E :=
  (deltaSq E : lrsClassField E) * classTerm E u hu hC n / classBase E hC ^ (n / C.card)

theorem scaledCoeff_cast (n : ℕ) :
    (scaledCoeff E u hu hC n : lrsSplittingField E) =
      delta E ^ 2 * z E u hu C n / classProduct C ^ (n / C.card) := by
  simp [scaledCoeff, classTerm, classBase, deltaSq_cast]

include hC in
theorem lrsClass_card_pos : 0 < C.card := by
  obtain ⟨a, ha, rfl⟩ := mem_rootClasses_iff.mp hC
  exact rootClass_card_pos ha

variable (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
include hN hc

theorem deltaSq_ne_zero : deltaSq E ≠ 0 := by
  intro h
  exact pow_ne_zero 2 (delta_ne_zero E hN hc) (by rw [← deltaSq_cast, h, Int.cast_zero])

include hC in
theorem lrsClassProduct_ne_zero : classProduct C ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a ha =>
    lrsRoots_ne_zero E hN hc a (class_subset hC ha)

theorem classBase_ne_zero : classBase E hC ≠ 0 := by
  intro h
  exact lrsClassProduct_ne_zero E hC hN hc (congrArg Subtype.val h)

theorem scaledCoeff_mul_pow (n : ℕ) :
    scaledCoeff E u hu hC n * classBase E hC ^ (n / C.card) =
      (deltaSq E : lrsClassField E) * classTerm E u hu hC n :=
  div_mul_cancel₀ _ (pow_ne_zero _ (classBase_ne_zero E hC hN hc))

include hC in
theorem class_twist_torsion {a : lrsSplittingField E} (ha : a ∈ C) :
    IsOfFinOrder (a ^ C.card / classProduct C) := by
  apply (samePower_iff_isOfFinOrder_div (lrsClassProduct_ne_zero E hC hN hc)).mp
  have ht := samePower_classProduct (lrsRoots E) a
  rw [class_eq_of_mem hC ha] at ht
  exact ht

omit hN hc in
private theorem scale_term {F : Type} [Field F] (D c a b : F)
    (n q s : ℕ) :
    D ^ 2 * (c * ((n : F) ^ q * a ^ n)) / b ^ (n / s) =
      D * (D * c) * (n : F) ^ q * a ^ (n % s) * (a ^ s / b) ^ (n / s) := by
  have hp : a ^ n = (a ^ s) ^ (n / s) * a ^ (n % s) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hp, div_pow]
  ring

/-- Cramer's formula for the scaled coefficient. The index set is a subset
of Fin N even when the class has roots of different multiplicities. -/
theorem scaledCoeff_eq_sum (n : ℕ) :
    (scaledCoeff E u hu hC n : lrsSplittingField E) =
      ∑ i : Fin E.order with columnRoot E i ∈ C,
        delta E * replacedDelta E u i * (n : lrsSplittingField E) ^ columnPower E i *
        columnRoot E i ^ (n % C.card) *
        (columnRoot E i ^ C.card / classProduct C) ^ (n / C.card) := by
  obtain ⟨c, hinit, hexp⟩ := lrs_confluent_expansion E hN hc u hu
  rw [scaledCoeff_cast, hexp C hC n, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [replacedDelta_eq E u hinit i]
  exact scale_term _ _ _ _ _ _ _

theorem scaledCoeff_integral (n : ℕ) : IsIntegral ℤ (scaledCoeff E u hu hC n) := by
  let f := (lrsClassField E).val.restrictScalars ℤ
  apply (isIntegral_algHom_iff f f.injective).mp
  change IsIntegral ℤ (scaledCoeff E u hu hC n : lrsSplittingField E)
  rw [scaledCoeff_eq_sum E u hu hC hN hc]
  refine IsIntegral.sum _ fun i hi => ?_
  have hroot := charRoot_integral E (columnRoot_mem E i)
  have ht := class_twist_torsion E hC hN hc (Finset.mem_filter.mp hi).2
  obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have hb : IsIntegral ℤ (columnRoot E i ^ C.card / classProduct C) :=
    IsIntegral.of_pow hm (by rw [he]; exact isIntegral_one)
  exact ((((delta_integral E).mul (replacedDelta_integral E u i)).mul
    ((isIntegral_natCast _).pow _)).mul (hroot.pow _)).mul (hb.pow _)

end
end Skolem

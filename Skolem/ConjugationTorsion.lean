import Skolem.ConjugationSpectrum
import Skolem.RecurrenceBounds
import Skolem.RootQuotientBounds

/-! Specialisation to conjugation and the finite rational test for torsion. -/

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

/-- Rational test polynomial, with a bound on the number of distinct roots
as the parameter. In particular, the supplied order N can be used. -/
def torsionTest (M : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.Icc 1 (2 * M ^ 4), (X ^ j - 1)

theorem torsionTest_monic (M : ℕ) : (torsionTest M).Monic := by
  apply monic_prod_of_monic
  intro j hj
  exact monic_X_pow_sub_one (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)

theorem isRoot_torsionTest_iff {F : Type} [Field F] [CharZero F] (M : ℕ) (z : F) :
    ((torsionTest M).map (algebraMap ℚ F)).IsRoot z ↔
      ∃ j : ℕ, 0 < j ∧ j ≤ 2 * M ^ 4 ∧ z ^ j = 1 := by
  simp only [torsionTest, IsRoot.def, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_pow, map_X, Polynomial.map_one, eval_prod, eval_sub, eval_pow, eval_X,
    eval_one, Finset.prod_eq_zero_iff, Finset.mem_Icc, sub_eq_zero, and_assoc]
  rfl

theorem isRoot_torsionTest_iff_of_degree {F : Type} [Field F] [CharZero F] {M : ℕ}
    {z : F} (hd : (minpoly ℚ z).natDegree ≤ M ^ 2) :
    ((torsionTest M).map (algebraMap ℚ F)).IsRoot z ↔ IsOfFinOrder z :=
  (isRoot_torsionTest_iff M z).trans (torsion_iff_bounded_power hd).symm

variable (E : LinearRecurrence ℤ) (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
local notation "F" => lrsSplittingField E
local notation "T" => companionConjugation E hN hc (F)
local notation "p" => Polynomial.map (algebraMap ℚ (F))
  (LinearMap.charpoly (companionConjugation E hN hc ℚ))

/-- The uniform degree and order bounds for every eigenvalue of conjugation. -/
theorem conjugation_torsion_bounds {z : F} (hz : (T).HasEigenvalue z) :
    let m := (lrsRoots E).card
    z ≠ 0 ∧ (minpoly ℚ z).natDegree ≤ m ^ 2 ∧
      (IsOfFinOrder z → 0 < orderOf z ∧ orderOf z ≤ 2 * m ^ 4) := by
  obtain ⟨a, b, rfl⟩ := (companionConjugation_hasEigenvalue_iff E hN hc z).mp hz
  exact rootQuotient_bounds E a.property b.property hN hc

/-- A root of the rational characteristic polynomial has degree at most m². -/
theorem conjugation_root_degree_le {z : F} (hz : (p).IsRoot z) :
    (minpoly ℚ z).natDegree ≤ (lrsRoots E).card ^ 2 := by
  obtain ⟨a, b, rfl⟩ := (isRoot_companionConjugation_charpoly_iff E hN hc z).mp hz
  exact rootQuotient_degree_le E a.property b.property

/-- With M = N the test is independent of the splitting field and of m. -/
theorem conjugation_root_torsion_iff {z : F} (hz : (p).IsRoot z) :
    IsOfFinOrder z ↔ ((torsionTest E.order).map (algebraMap ℚ (F))).IsRoot z :=
  (isRoot_torsionTest_iff_of_degree ((conjugation_root_degree_le E hN hc hz).trans
    (Nat.pow_le_pow_left (lrsRoots_card_le E) 2))).symm

/-- Raising the rational test to N² supplies at least N² copies of each
torsion linear factor, while introducing no nontorsion root of conjugation. -/
theorem conjugation_root_torsion_test_pow {z : F} (hz : (p).IsRoot z) :
    let q := ((torsionTest E.order) ^ (E.order ^ 2)).map (algebraMap ℚ (F))
    (IsOfFinOrder z → (X - C z) ^ (E.order ^ 2) ∣ q) ∧
      (q.IsRoot z ↔ IsOfFinOrder z) := by
  have he := conjugation_root_torsion_iff E hN hc hz
  dsimp only
  rw [Polynomial.map_pow]
  constructor
  · intro ht
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (he.mp ht)) _
  · rw [he, IsRoot.def, IsRoot.def, eval_pow, pow_eq_zero_iff (pow_ne_zero _ hN.ne')]

/-- Every product of two torsion eigenvalues has order dividing the same P.
This is the period needed after taking a tensor square. -/
theorem conjugation_torsion_product_period {z w : F}
    (hz : (T).HasEigenvalue z) (hw : (T).HasEigenvalue w)
    (htz : IsOfFinOrder z) (htw : IsOfFinOrder w) :
    orderOf (z * w) ∣ torsionPeriod (lrsRoots E).card := by
  have dz := (conjugation_torsion_bounds E hN hc hz).2.1
  have dw := (conjugation_torsion_bounds E hN hc hw).2.1
  rw [orderOf_dvd_iff_pow_eq_one, mul_pow, (torsion_iff_period_pow_eq_one dz).mp htz,
    (torsion_iff_period_pow_eq_one dw).mp htw, one_mul]

end
end Skolem

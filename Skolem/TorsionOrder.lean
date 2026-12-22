import Skolem.TotientBound
import Skolem.TorsionPeriod

/-! Exact cyclotomic degree and explicit bounds on the order of a torsion element. -/

namespace Skolem
open Polynomial

variable {F : Type} [Field F] [CharZero F] {z : F}

/-- The degree over the rationals of a root of unity is the totient of its
exact order. The positivity hypothesis for the cyclotomic polynomial follows
from finite order, including for z = 1. -/
theorem torsion_degree_eq_totient (ht : IsOfFinOrder z) :
    (minpoly ℚ z).natDegree = Nat.totient (orderOf z) := by
  rw [← cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf z) ht.orderOf_pos,
    natDegree_cyclotomic]

/-- Every root of unity of rational degree at most d has order at most 2d². -/
theorem torsion_order_le {d : ℕ} (ht : IsOfFinOrder z)
    (hd : (minpoly ℚ z).natDegree ≤ d) : orderOf z ≤ 2 * d ^ 2 := by
  rw [torsion_degree_eq_totient ht] at hd
  exact (le_twice_totient_sq _).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2))

theorem torsion_order_le_fourth {m : ℕ} (ht : IsOfFinOrder z)
    (hd : (minpoly ℚ z).natDegree ≤ m ^ 2) : orderOf z ≤ 2 * m ^ 4 := by
  simpa only [← pow_mul] using torsion_order_le ht hd

/-- A bounded search for a positive power equal to one suffices. -/
theorem torsion_iff_bounded_power {m : ℕ} (hd : (minpoly ℚ z).natDegree ≤ m ^ 2) :
    IsOfFinOrder z ↔ ∃ j : ℕ, 0 < j ∧ j ≤ 2 * m ^ 4 ∧ z ^ j = 1 := by
  constructor
  · intro ht
    exact ⟨orderOf z, ht.orderOf_pos, torsion_order_le_fourth ht hd, pow_orderOf_eq_one z⟩
  · rintro ⟨j, hj, _, he⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨j, hj, he⟩

/-- The order divides the common period exactly when z is torsion. -/
theorem torsion_iff_order_dvd_period {m : ℕ} (hd : (minpoly ℚ z).natDegree ≤ m ^ 2) :
    IsOfFinOrder z ↔ orderOf z ∣ torsionPeriod m := by
  constructor
  · intro ht
    exact dvd_torsionPeriod ht.orderOf_pos (torsion_order_le_fourth ht hd)
  · intro h
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_, torsionPeriod_pos m, orderOf_dvd_iff_pow_eq_one.mp h⟩

theorem torsion_iff_period_pow_eq_one {m : ℕ} (hd : (minpoly ℚ z).natDegree ≤ m ^ 2) :
    IsOfFinOrder z ↔ z ^ torsionPeriod m = 1 :=
  (torsion_iff_order_dvd_period hd).trans orderOf_dvd_iff_pow_eq_one

end Skolem

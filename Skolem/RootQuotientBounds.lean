import Skolem.RootQuotientDegree
import Skolem.TorsionOrder

/-!
The degree and order bounds in the paper. All root sets discard multiplicity.
The hypotheses refer only to the recurrence and the roots, never to the
initial vector or to a choice of Jordan form.
-/

namespace Skolem
open scoped Classical

variable (E : LinearRecurrence ℤ) {a b : lrsSplittingField E}
  (ha : a ∈ lrsRoots E) (hb : b ∈ lrsRoots E)

include ha hb

/-- Count only distinct nonzero roots even if the input has not been shifted. -/
theorem nonzero_rootQuotient_bounds (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) :
    let m := ((lrsRoots E).erase 0).card
    (minpoly ℚ (a / b)).natDegree ≤ m ^ 2 ∧
      (IsOfFinOrder (a / b) → 0 < orderOf (a / b) ∧ orderOf (a / b) ≤ 2 * m ^ 4) := by
  have hd := rootQuotient_degree_le_nonzero E ha hb ha₀ hb₀
  exact ⟨hd, fun ht => ⟨ht.orderOf_pos, torsion_order_le_fourth ht hd⟩⟩

/-- The order bound for an individual torsion quotient. -/
theorem rootQuotient_order_le (ht : IsOfFinOrder (a / b)) :
    orderOf (a / b) ≤ 2 * (lrsRoots E).card ^ 4 :=
  torsion_order_le_fourth ht (rootQuotient_degree_le E ha hb)

/-- For distinct roots the diagonal pairs can be omitted from the orbit count. -/
theorem rootQuotient_order_le_of_ne (hne : a ≠ b) (ht : IsOfFinOrder (a / b)) :
    let m := (lrsRoots E).card
    orderOf (a / b) ≤ 2 * (m * (m - 1)) ^ 2 :=
  torsion_order_le ht (rootQuotient_degree_le_of_ne E ha hb hne)

variable (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
include hN hc

/-- Both estimates for the input convention of the paper. Every root
is nonzero, and m is the number of distinct characteristic roots. -/
theorem rootQuotient_bounds :
    let m := (lrsRoots E).card
    let z := a / b
    z ≠ 0 ∧ (minpoly ℚ z).natDegree ≤ m ^ 2 ∧
      (IsOfFinOrder z → 0 < orderOf z ∧ orderOf z ≤ 2 * m ^ 4) := by
  have h := lrsRoots_ne_zero E hN hc
  exact ⟨div_ne_zero (h a ha) (h b hb), rootQuotient_degree_le E ha hb,
    fun ht => ⟨ht.orderOf_pos, rootQuotient_order_le E ha hb ht⟩⟩

/-- Torsion classes are exactly the fibres of the common power map. -/
theorem mem_rootClass_iff_period_pow_eq :
    let P := torsionPeriod (lrsRoots E).card
    a ∈ rootClass (lrsRoots E) b ↔ a ^ P = b ^ P := by
  intro P
  rw [mem_lrsRootClass E hN hc hb, and_iff_right ha,
    torsion_iff_period_pow_eq_one (rootQuotient_degree_le E ha hb),
    div_pow, div_eq_one_iff_eq (pow_ne_zero _ (lrsRoots_ne_zero E hN hc b hb))]

end Skolem

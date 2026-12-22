import Skolem.IntegerSquares
import Skolem.RowDetection

/-! The integer recurrence for the simultaneous zeros of the supplied LRS. -/

namespace Skolem
open Polynomial
open scoped Classical

/-- The order bound is in the supplied order, while the period involves
only distinct roots. The original LRS need not be minimal or simple. -/
theorem exists_detection_recurrence (E : LinearRecurrence ℤ) (u : ℕ → ℤ)
    (hu : E.IsSolution u) (hN : 0 < E.order) (hc : E.coeffs ⟨0,hN⟩ ≠ 0) :
    ∃ (R : LinearRecurrence ℤ) (w : ℕ → ℤ),
      0 < R.order ∧ R.order ≤ E.order ^ 4 ∧ R.IsSolution w ∧
      R.charPoly ∣ (X ^ torsionPeriod (lrsRoots E).card - 1) ^ (2 * E.order ^ 2) ∧
      (∀ n, 0 ≤ w n) ∧ (∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) := by
  obtain ⟨R, w, _, hR, hdeg, hw, hd, _, _, hpos, hz⟩ :=
    integer_squares_recurrence (companionConjugation E hN hc ℚ) (detectionInput E u hN hc)
      (rowRead E hN) (torsionPeriod (lrsRoots E).card) (E.order ^ 2)
      (by rw [end_finrank]; exact pow_pos hN _) (torsionPeriod_pos _) (pow_pos hN _)
      (detectionInput_period E u hN hc)
  rw [end_finrank, ← pow_mul] at hdeg
  refine ⟨R, w, hR, hdeg, hw, hd, hpos, ?_⟩
  intro n
  rw [hz, ← detectionRow_zero_iff E u hu hN hc n]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

end Skolem

import Skolem.ExceptionalCutoff
import Skolem.CutoffGrowth
import Skolem.CompanionDescent

/-!
The uniform exceptional-zero theorem. All data come from the integer recurrence
and its solution. No choice of a vanishing subsum or number field is required.
-/

namespace Skolem

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)
  (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
include hu hN hc

/-- Every exceptional zero of an integer recurrence of positive order with
nonzero constant coefficient satisfies the explicit fifth-power bound.
Here F(k) = 80 (Cₖ k! k)² and ν(k) is the binary length of k. -/
theorem exceptional_zero_bound (n : ℕ) (hz : u n = 0)
    (hn : ∃ C ∈ lrsClasses E, z E u hu C n ≠ 0) :
    let k := (lrsClasses E).card
    let L := lrsSize E u
    2 ≤ k ∧ n ≤ cutoffH5 k L ∧ cutoffH5 k L ≤ cutoffF k * L ^ 5 ∧
      cutoffF k ≤ 2 ^ (2 ^ (513 * k * nu k)) := by
  obtain ⟨hk, hindex⟩ := exceptional_zero_le_H5 E u hu hN hc n hz hn
  exact ⟨hk, hindex, cutoffH5_le hk (hN.trans_le (order_le_lrsSize E u)), cutoffF_le hk⟩

/-- Equivalent formulation for the spectral contributions ℓ Aⁿ E_C v of the
standard companion operator, including repeated characteristic roots. -/
theorem exceptional_zero_bound_companion (n : ℕ) (hz : u n = 0)
    (hn : ∃ C, ∃ hC : C ∈ lrsClasses E, companionZ E u hN hC n ≠ 0) :
    let k := (lrsClasses E).card
    let L := lrsSize E u
    2 ≤ k ∧ n ≤ cutoffH5 k L ∧ cutoffH5 k L ≤ cutoffF k * L ^ 5 ∧
      cutoffF k ≤ 2 ^ (2 ^ (513 * k * nu k)) := by
  obtain ⟨C, hC, h⟩ := hn
  apply exceptional_zero_bound E u hu hN hc n hz
  exact ⟨C, hC, by rw [z_eq_companion E u hN hu hC n]; exact h⟩

end Skolem

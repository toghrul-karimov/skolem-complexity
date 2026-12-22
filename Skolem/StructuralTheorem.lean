import Skolem.DetectionRecurrence
import Skolem.ExceptionalBound
import Skolem.TorsionWitness

/-! Simultaneous and exceptional zeros of an invertible integer recurrence. -/
namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

/-- At most one class requires no exceptional search. -/
def searchCutoff (k L : ℕ) := if 2 ≤ k then cutoffH5 k L else 0

theorem searchCutoff_le (k L : ℕ) (hL : 1 ≤ L) :
    searchCutoff k L ≤ 2 ^ (2 ^ (513 * k * nu k)) * L ^ 5 := by
  unfold searchCutoff
  split_ifs with hk
  · exact (cutoffH5_le hk hL).trans (Nat.mul_le_mul_right _ (cutoffF_le hk))
  · exact Nat.zero_le _

/-- Every characteristic root has order dividing the exhibited period. -/
theorem period_root {R : LinearRecurrence ℤ} {P e : ℕ}
    (hd : R.charPoly ∣ (X ^ P - 1) ^ e)
    (L : Type) [Field L] (a : L) (ha : (castRecurrence R L).charPoly.IsRoot a) :
    a ^ P = 1 := by
  rw [castRecurrence_charPoly] at ha
  have hh := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans
    (Polynomial.map_dvd (Int.castRingHom L) hd))
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
    IsRoot.def, eval_pow, eval_sub, eval_pow, eval_X, eval_one] at hh
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh)

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)

/-- Exact point test with the exceptional scan truncated at H. -/
theorem detector_point_iff (hN : 0 < E.order) (hc : E.coeffs ⟨0,hN⟩ ≠ 0)
    (w : ℕ → ℤ) (hz : ∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0)
    (n : ℕ) :
    u n = 0 ↔ (n ≤ searchCutoff (lrsClasses E).card (lrsSize E u) ∧ u n = 0) ∨ w n = 0 := by
  rw [hz]
  refine ⟨fun h => ?_, Or.rec And.right (zero_of_all_classes E u hu n)⟩
  by_cases hn : ∀ C ∈ lrsClasses E, z E u hu C n = 0
  · exact Or.inr hn
  · push Not at hn
    obtain ⟨hk, hle⟩ := exceptional_zero_le_H5 E u hu hN hc n h hn
    exact Or.inl ⟨by rwa [searchCutoff, ite_eq_left hk], h⟩

/-- The structural theorem, with exact characteristic polynomial divisibility
and a uniform cutoff for arbitrary multiplicities and initial data. -/
theorem structural_theorem (hN : 0 < E.order) (hc : E.coeffs ⟨0,hN⟩ ≠ 0) :
    let k := (lrsClasses E).card
    let P := torsionPeriod (lrsRoots E).card
    let H := searchCutoff k (lrsSize E u)
    H ≤ 2 ^ (2 ^ (513 * k * nu k)) * (lrsSize E u) ^ 5 ∧
    ∃ (R : LinearRecurrence ℤ) (w : ℕ → ℤ),
      0 < R.order ∧ R.order ≤ E.order ^ 4 ∧ R.IsSolution w ∧
      R.charPoly ∣ (X ^ P - 1) ^ (2 * E.order ^ 2) ∧
      (∀ a : ℂ, (castRecurrence R ℂ).charPoly.IsRoot a → a ^ P = 1) ∧
      (∀ n, 0 ≤ w n) ∧
      (∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) ∧
      (∀ n, w n = 0 → u n = 0) ∧
      (k ≤ 1 → ∀ n, u n = 0 ↔ w n = 0) ∧
      {n | u n = 0} = {n | n ≤ H ∧ u n = 0} ∪ {n | w n = 0} := by
  intro k P H
  obtain ⟨R,w,hR,hdeg,hw,hd,hpos,hz⟩ := exists_detection_recurrence E u hu hN hc
  refine ⟨searchCutoff_le _ _ (hN.trans_le (order_le_lrsSize E u)), R, w, hR, hdeg, hw, hd,
    period_root hd ℂ, hpos, hz, fun n h => zero_of_all_classes E u hu n ((hz n).mp h), ?_, ?_⟩
  · intro hk n
    exact (zero_iff_all_classes_of_card_le_one E u hu hN hc hk n).trans (hz n).symm
  · exact Set.ext (detector_point_iff E u hu hN hc w hz)

end
end Skolem

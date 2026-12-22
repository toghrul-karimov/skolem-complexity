import Skolem.LinearZeroSet
import Skolem.TorsionWitness

/-!
# A finite search interval for the Skolem problem

Here `u` is the part of the input sequence left after removing the zero roots.
The first coefficient of its recurrence is nonzero. We use `w` to detect the
indices at which every root class contributes zero. The exceptional-index
bound controls the other zeros of `u`.

Why can a bounded search decide existence? A zero beyond the exceptional
interval is a zero of `w`. The short witness theorem supplies a possibly
earlier zero of `w` with few binary digits. It is also a zero of `u`.
-/

namespace Skolem

open Polynomial
open scoped Classical

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)
  (hd : 0 < E.order) (hc : E.coeffs ⟨0, hd⟩ ≠ 0)

include hd hc

private theorem modular_tail_counts :
    (lrsRoots E).card = distinctCount E ∧ (lrsClasses E).card = classCount E :=
  tail_parameters E E 0 (by simp) (lrsRoots_ne_zero E hd hc)

/-- The zero set is the union of the zeros in the prefix and all detector zeros. -/
theorem detector_point_iff_linear (w : ℕ → ℤ)
    (hz : ∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) (n : ℕ) :
    u n = 0 ↔ (n ≤ linearPrefix (classCount E) E.order (lrsSize E u) ∧ u n = 0) ∨
      w n = 0 := by
  rw [hz]
  refine ⟨fun h => ?_, Or.rec And.right (zero_of_all_classes E u hu n)⟩
  by_cases hn : ∀ C ∈ lrsClasses E, z E u hu C n = 0
  · exact Or.inr hn
  · push Not at hn
    obtain ⟨hk, hle, _⟩ := exceptional_zero_linear E u hu hd hc n h hn
    rw [← (modular_tail_counts E hd hc).2, linearPrefix, ite_eq_left hk]
    exact Or.inl ⟨hle, h⟩

/-- To check an index beyond the prefix we need only evaluate the detector. -/
theorem point_test_by_detector_linear (w : ℕ → ℤ)
    (hz : ∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) (n : ℕ) :
    (if n ≤ linearPrefix (classCount E) E.order (lrsSize E u) then u n else w n) = 0 ↔
      u n = 0 := by
  split_ifs with h
  · rfl
  · simpa only [h, false_and, false_or] using
      (detector_point_iff_linear E u hu hd hc w hz n).symm

section Detector

variable (R : LinearRecurrence ℤ) (w : ℕ → ℤ) (hw : R.IsSolution w)
  (hdiv : R.charPoly ∣ (X ^ torsionPeriod (distinctCount E) - 1) ^ (2 * E.order ^ 2))
  (hz : ∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0)
  (b : ℕ) (hb : R.order ≤ b) (hcoeff : ∀ i, (R.coeffs i).natAbs ≤ 2 ^ b)
  (hinit : ∀ i : Fin R.order, (w i).natAbs ≤ 2 ^ b)
  (hp : torsionPeriod (distinctCount E) ≤ 2 ^ b)

include hw hdiv hz hb hcoeff hinit hp

/-- A zero in the prefix or a short index for the detector suffices. -/
theorem short_search_by_detector_linear :
    (∃ n, u n = 0) ↔
      (∃ n ≤ linearPrefix (classCount E) E.order (lrsSize E u), u n = 0) ∨
      ∃ n : ℕ, n.size ≤ 5 * b ^ 2 + 4 * b + 1 ∧ w n = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    rcases (detector_point_iff_linear E u hu hd hc w hz n).mp hn with h | h
    · exact Or.inl ⟨n, h⟩
    · obtain ⟨m, _, hm, hsize⟩ := torsion_short_zero R w hw hb hcoeff hinit
        (torsionPeriod_pos _) hp hdiv h
      exact Or.inr ⟨m, hsize, hm⟩
  · rintro (⟨n, _, hn⟩ | ⟨n, _, hn⟩)
    · exact ⟨n, hn⟩
    · exact ⟨n, zero_of_all_classes E u hu n ((hz n).mp hn)⟩

/-- Convert the bound on the number of binary digits into an inclusive
search interval for the sequence itself. -/
theorem modular_horizon_of_detector :
    (∃ n, u n = 0) ↔
      ∃ n ≤ max (linearPrefix (classCount E) E.order (lrsSize E u))
        (2 ^ (5 * b ^ 2 + 4 * b + 1)), u n = 0 := by
  refine ⟨fun h => ?_, fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩
  rcases (short_search_by_detector_linear E u hu hd hc R w hw hdiv hz b hb hcoeff hinit hp).mp h
      with ⟨n, hn, hzero⟩ | ⟨n, hn, hzero⟩
  · exact ⟨n, hn.trans (le_max_left _ _), hzero⟩
  · exact ⟨n, (Nat.size_le.mp hn).le.trans (le_max_right _ _),
      zero_of_all_classes E u hu n ((hz n).mp hzero)⟩

end Detector

/-- Every positive-order tail admits a detector and a finite search interval.
Choose any `b` bounding the detector order, with `2^b` at least the period and
the magnitudes of all detector coefficients and initial terms. -/
theorem modular_horizon :
    let P := torsionPeriod (distinctCount E)
    let H := linearPrefix (classCount E) E.order (lrsSize E u)
    ∃ (R : LinearRecurrence ℤ) (w : ℕ → ℤ),
      0 < R.order ∧ R.order ≤ E.order ^ 4 ∧ R.IsSolution w ∧
      R.charPoly ∣ (X ^ P - 1) ^ (2 * E.order ^ 2) ∧
      (∀ n, 0 ≤ w n) ∧ (∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) ∧
      ∀ b : ℕ, R.order ≤ b → (∀ i, (R.coeffs i).natAbs ≤ 2 ^ b) →
        (∀ i : Fin R.order, (w i).natAbs ≤ 2 ^ b) → P ≤ 2 ^ b →
        ((∃ n, u n = 0) ↔ ∃ n ≤ max H (2 ^ (5 * b ^ 2 + 4 * b + 1)), u n = 0) := by
  intro P H
  obtain ⟨R, w, hr, horder, hw, hdiv, hpos, hz⟩ := exists_detection_recurrence E u hu hd hc
  rw [(modular_tail_counts E hd hc).1] at hdiv
  exact ⟨R, w, hr, horder, hw, hdiv, hpos, hz,
    modular_horizon_of_detector E u hu hd hc R w hw hdiv hz⟩

end Skolem

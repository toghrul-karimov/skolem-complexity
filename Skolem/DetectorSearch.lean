import Skolem.StructuralTheorem

/-! No residue enumeration is needed for either the point test or the short witness. -/
namespace Skolem
open Polynomial
open scoped Classical

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)
  (hN : 0 < E.order) (hc : E.coeffs ⟨0,hN⟩ ≠ 0)

include hN hc

/-- After the scan, a single evaluation of the detector suffices. -/
theorem point_test_by_detector (w : ℕ → ℤ)
    (hz : ∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) (n : ℕ) :
    (if n ≤ searchCutoff (lrsClasses E).card (lrsSize E u) then u n else w n) = 0 ↔ u n = 0 := by
  split_ifs with h
  · rfl
  · have he := detector_point_iff E u hu hN hc w hz n
    simpa only [h, false_and, false_or] using he.symm

/-- s bounds the detector order, data bit lengths and period bit length.
An existential search can use the polynomial bit bound after the prefix scan. -/
theorem short_search_by_detector (R : LinearRecurrence ℤ) (w : ℕ → ℤ) (hw : R.IsSolution w)
    (hd : R.charPoly ∣ (X ^ torsionPeriod (lrsRoots E).card - 1) ^ (2 * E.order^2))
    (hz : ∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0)
    (s : ℕ) (hs : R.order ≤ s) (hcoeff : ∀ i, (R.coeffs i).natAbs ≤ 2 ^ s)
    (hinit : ∀ i : Fin R.order, (w i).natAbs ≤ 2 ^ s)
    (hp : torsionPeriod (lrsRoots E).card ≤ 2 ^ s) :
    (∃ n, u n = 0) ↔
      (∃ n ≤ searchCutoff (lrsClasses E).card (lrsSize E u), u n = 0) ∨
      ∃ n : ℕ, n.size ≤ 5*s^2 + 4*s + 1 ∧ w n = 0 := by
  constructor
  · rintro ⟨n,hn⟩
    rcases (detector_point_iff E u hu hN hc w hz n).mp hn with h | h
    · exact Or.inl ⟨n,h⟩
    · obtain ⟨m,_,hm,hsize⟩ := torsion_short_zero R w hw hs hcoeff hinit
        (torsionPeriod_pos _) hp hd h
      exact Or.inr ⟨m,hsize,hm⟩
  · rintro (⟨n,_,h⟩ | ⟨n,_,h⟩)
    · exact ⟨n,h⟩
    · exact ⟨n,zero_of_all_classes E u hu n ((hz n).mp h)⟩

end Skolem

import Skolem.ClassDescent
import Skolem.HeightSeparation

/-! Height separation for the actual class products of an integer recurrence. -/

namespace Skolem

/-- Apply the elementary separation lemma inside K to the quotient of
cross-powered products of any two different classes. -/
theorem lrsClassRatio_height (E : LinearRecurrence ℤ) (hN : 0 < E.order)
    (hc : E.coeffs ⟨0, hN⟩ ≠ 0) {A B : Finset (lrsSplittingField E)}
    (hA : A ∈ lrsClasses E) (hB : B ∈ lrsClasses E) (hne : A ≠ B) :
    let D := (lrsClasses E).card.factorial
    let β := classRatio hA hB
    1 / ((2 * D * 64 ^ D : ℕ) : ℝ) ≤
      Height.logHeight₁ β / (Module.finrank ℚ (lrsClassField E) : ℝ) := by
  obtain ⟨h₀, ht⟩ := classRatio_nontorsion (lrsRoots_ne_zero E hN hc) hA hB hne
  exact heightSeparationOfNeZero (lrsClassField_finrank_le E) h₀ ht

end Skolem

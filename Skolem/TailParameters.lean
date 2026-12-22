import Skolem.ZeroRootTail
import Skolem.RecurrenceBounds

/-! Removing zero roots preserves both parameters measured on the distinct
nonzero roots of the input. We embed the splitting field of the tail into
that of the input, without identifying their Lean types. -/

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

/-- A field embedding preserves and reflects equality of positive powers. -/
theorem rootClasses_card_image {L K : Type} [Field L] [Field K]
    (f : L →+* K) (S : Finset L) : (rootClasses (S.image f)).card = (rootClasses S).card := by
  have he : rootClasses (S.image f) = (rootClasses S).image (Finset.image f) := by
    unfold rootClasses
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro a _
    ext z
    simp only [Function.comp_apply, mem_rootClass, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, n, hn, h⟩
      exact ⟨b, ⟨hb, n, hn, f.injective (by rw [map_pow, map_pow, h])⟩, rfl⟩
    · rintro ⟨b, ⟨hb, n, hn, h⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, n, hn, by rw [← map_pow, ← map_pow, h]⟩
  rw [he, Finset.card_image_of_injective _ (Finset.image_injective f.injective)]

theorem tail_no_zero (R : LinearRecurrence ℤ)
    (h : R.order = 0 ∨ ∃ h : 0 < R.order, R.coeffs ⟨0,h⟩ ≠ 0) :
    ∀ a ∈ lrsRoots R, a ≠ 0 := by
  rcases h with h | ⟨h, hc⟩
  · intro a ha
    exact False.elim ((Finset.card_pos.mpr ⟨a, ha⟩).not_ge ((lrsRoots_card_le R).trans_eq h))
  · exact lrsRoots_ne_zero R h hc

theorem tail_parameters (E R : LinearRecurrence ℤ) (s : ℕ)
    (h : E.charPoly = X^s * R.charPoly) (hr : ∀ a ∈ lrsRoots R, a ≠ 0) :
    (lrsRoots R).card = ((lrsRoots E).erase 0).card ∧
    (lrsClasses R).card = (rootClasses ((lrsRoots E).erase 0)).card := by
  let L := lrsSplittingField E
  let p := R.charPoly.map (Int.castRingHom L)
  have he : lrsPolynomial E = X ^ s * p := by
    unfold lrsPolynomial p
    refine (congrArg (Polynomial.map (Int.castRingHom L)) h).trans ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X]
  have hs : p.Splits := (charPoly_map_splits E).of_dvd (charPoly_map_ne_zero _ E)
    ⟨X ^ s, he.trans (mul_comm _ _)⟩
  have hs' : ((R.charPoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits := by
    rw [Polynomial.map_map, show (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L
      by exact Subsingleton.elim _ _]
    exact hs
  let f : lrsSplittingField R →+* L := (SplittingField.lift _ hs').toRingHom
  have hm : (lrsRoots R).image f = p.roots.toFinset := by
    unfold lrsRoots lrsPolynomial p
    rw [← Multiset.toFinset_map, ← (charPoly_map_splits R).roots_map f, Polynomial.map_map,
      show f.comp (Int.castRingHom _) = Int.castRingHom L by exact Subsingleton.elim _ _]
  have ht : (lrsRoots R).image f = (lrsRoots E).erase 0 := by
    have hz : (0 : lrsSplittingField R) ∉ lrsRoots R := fun h0 => hr 0 h0 rfl
    rw [← Finset.erase_eq_of_notMem hz, Finset.image_erase f.injective, map_zero, hm]
    ext a
    have hp : p ≠ 0 := charPoly_map_ne_zero _ R
    have hn : lrsPolynomial E ≠ 0 := charPoly_map_ne_zero _ E
    simp only [lrsRoots, Finset.mem_erase, Multiset.mem_toFinset, mem_roots hp, mem_roots hn]
    apply and_congr_right
    intro ha
    rw [he, IsRoot.def, IsRoot.def, eval_mul, eval_pow, eval_X, mul_eq_zero,
      or_iff_right (pow_ne_zero _ ha)]
  rw [← ht, Finset.card_image_of_injective _ f.injective, rootClasses_card_image]
  exact ⟨rfl, rfl⟩

end
end Skolem

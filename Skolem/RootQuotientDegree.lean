import Skolem.ClassDescent

/-!
The degree bound counts distinct roots, regardless of their multiplicities.
The finite Galois orbit of a quotient is contained in the image of the
ordered pairs under division. For distinct roots we omit the diagonal.
-/

namespace Skolem
open scoped Classical IntermediateField

section Orbits

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {S : Finset F} {a b : F}

/-- A Galois-stable family of pairs bounds the degree of every quotient
coming from it, even when different pairs give the same quotient. -/
private theorem quotient_degree_le_pairs (R : Finset (F × F))
    (hR : ∀ σ : F ≃ₐ[ℚ] F, ∀ x ∈ R, (σ x.1, σ x.2) ∈ R)
    (hab : (a, b) ∈ R) :
    (minpoly ℚ (a / b)).natDegree ≤ R.card := by
  let f := fun x : F × F => x.1 / x.2
  have hs : GaloisStable (R.image f) := by
    intro σ y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, hR σ x hx, (map_div₀ σ x.1 x.2).symm⟩
  exact (natDegree_minpoly_le_card hs (Finset.mem_image_of_mem f hab)).trans
    Finset.card_image_le

theorem GaloisStable.quotient_degree_le (hS : GaloisStable S) (ha : a ∈ S) (hb : b ∈ S) :
    (minpoly ℚ (a / b)).natDegree ≤ S.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  apply quotient_degree_le_pairs _ _ (Finset.mem_product.mpr ⟨ha, hb⟩)
  intro σ x hx
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hx
  exact Finset.mem_product.mpr ⟨hS σ _ h₁, hS σ _ h₂⟩

theorem GaloisStable.quotient_degree_le_of_ne (hS : GaloisStable S)
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    (minpoly ℚ (a / b)).natDegree ≤ S.card * (S.card - 1) := by
  rw [Nat.mul_sub_one, ← Finset.offDiag_card]
  apply quotient_degree_le_pairs _ _ (Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩)
  intro σ x hx
  obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_offDiag.mp hx
  exact Finset.mem_offDiag.mpr ⟨hS σ _ h₁, hS σ _ h₂, σ.injective.ne h₃⟩

omit [IsGalois ℚ F] in
/-- Removing zero does not change Galois stability. -/
theorem GaloisStable.erase_zero (hS : GaloisStable S) : GaloisStable (S.erase 0) := by
  intro σ x hx
  obtain ⟨h, hx'⟩ := Finset.mem_erase.mp hx
  exact Finset.mem_erase.mpr ⟨(map_ne_zero_iff σ σ.injective).mpr h, hS σ x hx'⟩

end Orbits

variable (E : LinearRecurrence ℤ) {a b : lrsSplittingField E}
  (ha : a ∈ lrsRoots E) (hb : b ∈ lrsRoots E)
include ha hb

/-- The parameter m for the supplied polynomial is its number of distinct roots. -/
theorem rootQuotient_degree_le :
    (minpoly ℚ (a / b)).natDegree ≤ (lrsRoots E).card ^ 2 :=
  (lrsRoots_stable E).quotient_degree_le ha hb

theorem rootQuotient_finrank_le :
    Module.finrank ℚ ℚ⟮a / b⟯ ≤ (lrsRoots E).card ^ 2 := by
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ (a / b))]
  exact rootQuotient_degree_le E ha hb

theorem rootQuotient_degree_le_of_ne (hne : a ≠ b) :
    (minpoly ℚ (a / b)).natDegree ≤ (lrsRoots E).card * ((lrsRoots E).card - 1) :=
  (lrsRoots_stable E).quotient_degree_le_of_ne ha hb hne

/-- Before preprocessing, count only the distinct nonzero roots. -/
theorem rootQuotient_degree_le_nonzero (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) :
    (minpoly ℚ (a / b)).natDegree ≤ ((lrsRoots E).erase 0).card ^ 2 :=
  (lrsRoots_stable E).erase_zero.quotient_degree_le
    (Finset.mem_erase.mpr ⟨ha₀, ha⟩) (Finset.mem_erase.mpr ⟨hb₀, hb⟩)

end Skolem

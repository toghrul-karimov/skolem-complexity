import Skolem.ConjugationTorsion

/-! Spectral class projectors and their action on primary matrix blocks. -/

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

variable (E : LinearRecurrence ℤ)
local notation "F" => lrsSplittingField E
local notation "A" => companionOp E (F)
local notation "Mat" => Module.End (F) (Fin E.order → (F))
variable {C D : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E) (hD : D ∈ lrsClasses E)

/-- The spectral projector for the whole root-of-unity class C. -/
def companionClass : Mat :=
  classProjector (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E) (charPoly_map_splits E)
    (aeval_tupleSucc_charPoly E _) C (class_subset hC)

theorem sum_companionClass :
    (∑ C : lrsClasses E, companionClass E C.property) = 1 := by
  apply LinearMap.ext
  intro v
  have hv : aeval (A) (lrsPolynomial E) v = 0 := by
    change aeval (castRecurrence E (F)).tupleSucc (lrsPolynomial E) v = 0
    rw [show aeval (castRecurrence E (F)).tupleSucc (lrsPolynomial E) = 0 from
      aeval_tupleSucc_charPoly E _]
    rfl
  let f := primaryParts (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) v hv
  rw [LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr (g := fun D : lrsClasses E => ∑ a ∈ D.val, f a)
    rfl (fun D _ => ?_)) ?_
  · exact classProjector_apply (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
      (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) D (class_subset D.property) v
  exact (Finset.sum_coe_sort (lrsClasses E) (fun C => ∑ a ∈ C, f a)).trans
    ((sum_rootClasses (lrsRoots E) f).trans (primaryParts_sum _ _ _ _ _ _))

theorem companionClass_commute : Commute (A) (companionClass E hC) := by
  unfold companionClass classProjector
  exact Commute.sum_right _ _ _ fun _ _ => primaryProjector_commute _ _ _ _ _ _ _

theorem companionClass_mul_primary {a : F} (ha : a ∈ lrsRoots E) :
    companionClass E hC * companionPrimary E ha =
      if a ∈ C then companionPrimary E ha else 0 := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply]
  have hv : companionPrimary E ha v ∈ (A).maxGenEigenspace a :=
    (A).genEigenspace_le_maximal a _ (primaryProjector_mem _ _ _ _ _ _ ha v)
  refine Eq.trans (classProjector_on_primary (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) C (class_subset hC) ha hv) ?_
  split <;> rfl

theorem companionPrimary_mul_class {a : F} (ha : a ∈ lrsRoots E) :
    companionPrimary E ha * companionClass E hC =
      if a ∈ C then companionPrimary E ha else 0 := by
  have h : Commute (companionClass E hC) (companionPrimary E ha) :=
    primaryProjector_commute_of_commute _ _ _ _ _ _ _ (companionClass_commute E hC)
  rw [← h.eq, companionClass_mul_primary]

theorem companionClass_mul :
    companionClass E hC * companionClass E hD =
      if C = D then companionClass E hC else 0 := by
  have he : companionClass E hD = ∑ a ∈ D.attach,
      companionPrimary E (class_subset hD a.property) := rfl
  by_cases h : C = D
  · subst D
    rw [ite_eq_left rfl]
    conv_lhs => rhs; rw [he]
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun a _ => (companionClass_mul_primary E hC
      (class_subset hD a.property)).trans (ite_eq_left a.property)).trans he.symm
  · rw [ite_eq_right h, he, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [companionClass_mul_primary, ite_eq_right]
    intro ha
    exact h ((class_eq_of_mem hC ha).symm.trans (class_eq_of_mem hD a.property))

theorem companionClass_ne_zero (hN : 0 < E.order) {C : Finset (lrsSplittingField E)}
    (hC : C ∈ lrsClasses E) : companionClass E hC ≠ 0 := by
  obtain ⟨a, ha, e⟩ := mem_rootClasses_iff.mp hC
  have hmem : a ∈ C := by rw [← e, mem_rootClass]; exact ⟨ha, samePower.refl _⟩
  have hv := companionOp_hasEigenvector E hN a ha
  have he := classProjector_on_primary (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) C (class_subset hC) ha
    (Module.End.eigenspace_le_maxGenEigenspace hv.1)
  rw [ite_eq_left hmem] at he
  intro hz
  unfold companionClass at hz
  rw [hz, LinearMap.zero_apply] at he
  exact hv.2 he.symm

/-- Keeping exactly the diagonal class blocks keeps a primary matrix block
precisely when its root quotient is torsion. -/
theorem sum_companionClass_block (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
    {a b : F} (ha : a ∈ lrsRoots E) (hb : b ∈ lrsRoots E) (Y : Mat) :
    let Z := companionPrimary E ha * Y * companionPrimary E hb
    (∑ C : lrsClasses E, companionClass E C.property * Z * companionClass E C.property) =
      if IsOfFinOrder (a / b) then Z else 0 := by
  let D : lrsClasses E := ⟨rootClass (lrsRoots E) b, mem_rootClasses_iff.mpr ⟨b, hb, rfl⟩⟩
  have hd : b ∈ D.val := mem_rootClass.mpr ⟨hb, samePower.refl _⟩
  have he : a ∈ D.val ↔ IsOfFinOrder (a / b) := by
    rw [show D.val = rootClass (lrsRoots E) b from rfl, mem_lrsRootClass E hN hc hb]
    exact and_iff_right ha
  dsimp only
  rw [Finset.sum_eq_single D]
  · rw [← mul_assoc, ← mul_assoc, companionClass_mul_primary, mul_assoc _ (companionPrimary E hb),
      companionPrimary_mul_class, ite_eq_left hd, ← he]
    split <;> simp
  · intro C _ hne
    have h : b ∉ C.val := fun hbC => hne (Subtype.ext (class_eq_of_mem C.property hbC).symm)
    rw [← mul_assoc, mul_assoc _ (companionPrimary E hb), companionPrimary_mul_class, ite_eq_right h,
      mul_zero]
  · simp

end
end Skolem

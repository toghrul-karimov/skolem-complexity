import Skolem.ConjugationBlock
import Skolem.CompanionExtension

/-!
The block theorem for the companion of the supplied integer recurrence.
Even if the given recurrence is nonminimal, every root gives an eigenvector
of this operator. All blocks indexed by its roots are therefore nonzero.
-/

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

variable (E : LinearRecurrence ℤ) (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)

/-- The conjugation action on N-by-N matrices in linear-map form. -/
def companionConjugation (L : Type) [Field L] [CharZero L] :
    Module.End L (Module.End L (Fin E.order → L)) :=
  conjugation (companionOp E L) (companionInv E L hN hc)

/-- The action over the splitting field extends the rational conjugation. -/
theorem extendEnd_companionConjugation (L : Type) [Field L] [CharZero L]
    (X : Module.End ℚ (Fin E.order → ℚ)) :
    extendEnd L E.order (companionConjugation E hN hc ℚ X) =
      companionConjugation E hN hc L (extendEnd L E.order X) :=
  extendEnd_companion_conj E L hN hc X

local notation "F" => lrsSplittingField E
local notation "A" => companionOp E (F)
local notation "B" => companionInv E (F) hN hc

theorem companionConjugation_baseChange (L : Type) [Field L] [CharZero L] :
    (isBaseChange_extendEnd L E.order).endHom (companionConjugation E hN hc ℚ) =
      companionConjugation E hN hc L := by
  apply (isBaseChange_extendEnd L E.order).algHom_ext
  intro X
  rw [IsBaseChange.endHom_comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
  exact extendEnd_companionConjugation E hN hc L X

include hN in
/-- The state vector (1,a,...,a^(N-1)) is an eigenvector at every root a. -/
theorem companionOp_hasEigenvector (a : F) (ha : a ∈ lrsRoots E) :
    (A).HasEigenvector a (fun i => a ^ i.val) := by
  let R := castRecurrence E (F)
  have hg : R.IsSolution (fun n => a ^ n) := by
    apply (R.geom_sol_iff_root_charPoly a).mpr
    rw [show R = castRecurrence E (F) by rfl, castRecurrence_charPoly]
    exact (mem_roots (charPoly_map_ne_zero _ E)).mp (Multiset.mem_toFinset.mp ha)
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    funext i
    have h := tupleSucc_pow_solution R _ hg 1 i
    rw [pow_one] at h
    exact h.trans (by rw [pow_add, pow_one]; rfl)
  · intro h
    have he := congrFun h ⟨0, hN⟩
    exact one_ne_zero ((pow_zero a).symm.trans he)

/-- Primary projection at a distinct root of the input polynomial. -/
def companionPrimary {a : F} (ha : a ∈ lrsRoots E) :
    Module.End (F) (Fin E.order → (F)) :=
  primaryProjector (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) a ha

/-- The block of maps from the b-primary component to the a-primary component. -/
def companionBlock {a b : F} (ha : a ∈ lrsRoots E) (hb : b ∈ lrsRoots E) :
    Submodule (F) (Module.End (F) (Fin E.order → (F))) :=
  primaryBlock (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) a ha b hb

variable {a b : lrsSplittingField E} (ha : a ∈ lrsRoots E) (hb : b ∈ lrsRoots E)

theorem mem_companionBlock (Y : Module.End (F) (Fin E.order → (F))) :
    Y ∈ companionBlock E ha hb ↔ ∃ X, companionPrimary E ha * X * companionPrimary E hb = Y :=
  Iff.rfl

include hN in
theorem companionBlock_ne_bot : companionBlock E ha hb ≠ ⊥ :=
  primaryBlock_ne_bot (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) a ha b hb
    (Module.End.hasEigenvalue_of_hasEigenvector (companionOp_hasEigenvector E hN a ha))
    (Module.End.hasEigenvalue_of_hasEigenvector (companionOp_hasEigenvector E hN b hb))

theorem companionBlock_invariant :
    ∀ Y ∈ companionBlock E ha hb, companionConjugation E hN hc (F) Y ∈ companionBlock E ha hb :=
  primaryBlock_invariant (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) a ha b hb (B)
    (companionOp_mul_inv E _ hN hc) (companionInv_mul_op E _ hN hc)

/-- The actual restriction of conjugation to the block. -/
def companionBlockAction : Module.End (F) (companionBlock E ha hb) :=
  (companionConjugation E hN hc (F)).restrict (companionBlock_invariant E hN hc ha hb)

/-- The explicit annihilating power, stated in the full matrix space. -/
theorem companion_block_pow_sub (X : Module.End (F) (Fin E.order → (F))) :
    ((companionConjugation E hN hc (F) - (a / b) • 1) ^
      ((lrsPolynomial E).roots.count a + (lrsPolynomial E).roots.count b - 1))
      (companionPrimary E ha * X * companionPrimary E hb) = 0 := by
  have hm := primaryBlock_le_genEigenspace (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) a ha b hb (B)
    (companionOp_mul_inv E _ hN hc) (companionInv_mul_op E _ hN hc)
    (lrsRoots_ne_zero E hN hc b hb)
  exact LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp
    (hm ((mem_companionBlock E ha hb _).mpr ⟨X, rfl⟩)))

/-- The restriction has exactly the eigenvalue a/b, for arbitrary root
multiplicities and also a = b. The full nilpotence bound is given above. -/
theorem companion_block_spectrum (t : F) :
    Module.End.HasEigenvalue (M := companionBlock E ha hb) (R := F)
      (companionBlockAction E hN hc ha hb) t ↔ t = a / b := by
  have h₀ := lrsRoots_ne_zero E hN hc b hb
  exact primaryBlockAction_hasEigenvalue_iff (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) a ha b hb (B)
    (companionOp_mul_inv E _ hN hc) (companionInv_mul_op E _ hN hc) h₀
    (Module.End.hasEigenvalue_of_hasEigenvector (companionOp_hasEigenvector E hN a ha))
    (Module.End.hasEigenvalue_of_hasEigenvector (companionOp_hasEigenvector E hN b hb)) t

end
end Skolem

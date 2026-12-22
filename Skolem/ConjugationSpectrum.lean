import Skolem.CompanionBlock

/-!
Grouping the blocks by quotient. Distinct ordered pairs can give the same
eigenvalue, so the generalized eigenspace can contain several whole blocks.
-/

namespace Skolem
open Polynomial
open scoped Classical

section General

variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]
  (A B : Module.End L V) (hAB : A * B = 1) (hBA : B * A = 1)
  (p : L[X]) (hp : p ≠ 0) (hs : p.Splits) (hA : aeval A p = 0)
  (h₀ : ∀ a ∈ p.roots.toFinset, a ≠ 0)

include hAB hBA h₀

/-- All the blocks with a common quotient contribute to the same generalized
eigenspace. Projection onto each block preserves that eigenspace. -/
theorem mem_conjugation_maxGenEigenspace_iff (X : Module.End L V) (t : L) :
    X ∈ (conjugation A B).maxGenEigenspace t ↔
      ∀ a b : p.roots.toFinset, a.val / b.val ≠ t →
        primaryProjector A p hp hs hA a a.property * X *
          primaryProjector A p hp hs hA b b.property = 0 := by
  let P := fun a : p.roots.toFinset => primaryProjector A p hp hs hA a a.property
  have hblock (a b : p.roots.toFinset) :
      P a * X * P b ∈ (conjugation A B).maxGenEigenspace (a.val / b.val) :=
    (conjugation A B).genEigenspace_le_maximal _ _
      (primaryBlock_le_genEigenspace A p hp hs hA a a.property b b.property B hAB hBA
        (h₀ _ b.property) (show P a * X * P b ∈
          primaryBlock A p hp hs hA a a.property b b.property from ⟨X, rfl⟩))
  constructor
  · intro hx a b hne
    have hcomm : Commute (conjugation A B) (conjugation (P a) (P b)) :=
      LinearMap.ext (conjugation_primary_block A p hp hs hA a a.property b b.property B hAB hBA)
    exact Submodule.disjoint_def.mp ((conjugation A B).disjoint_genEigenspace hne ⊤ ⊤)
      _ (hblock a b) (Module.End.mapsTo_maxGenEigenspace_of_comm hcomm t hx)
  · intro h
    rw [← sum_primary_blocks A p hp hs hA X]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.sum_mem
    intro b _
    by_cases he : a.val / b.val = t
    · exact he ▸ hblock a b
    · rw [h a b he]
      exact Submodule.zero_mem _

include hA hs hp in
theorem quotient_of_conjugation_hasEigenvalue (t : L) (ht : (conjugation A B).HasEigenvalue t) :
    ∃ a b : p.roots.toFinset, a.val / b.val = t := by
  obtain ⟨X, hX, hne⟩ := ht.exists_hasEigenvector
  have h := (mem_conjugation_maxGenEigenspace_iff A B hAB hBA p hp hs hA h₀ X t).mp
    (Module.End.eigenspace_le_maxGenEigenspace hX)
  by_contra! hno
  apply hne
  rw [← sum_primary_blocks A p hp hs hA X]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => h a b (hno a b)

end General

variable (E : LinearRecurrence ℤ) (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)

/-- The characteristic polynomial over an extension is the rational one
with coefficients mapped into that field. -/
theorem companionConjugation_charpoly (L : Type) [Field L] [CharZero L] :
    (companionConjugation E hN hc L).charpoly =
      (companionConjugation E hN hc ℚ).charpoly.map (algebraMap ℚ L) := by
  let j := isBaseChange_extendEnd L E.order
  rw [← LinearMap.charpoly_baseChange, ← j.equiv.charpoly_conj]
  congr 1
  apply j.algHom_ext
  intro X
  rw [LinearEquiv.conj_apply_apply, j.equiv_symm_apply, LinearMap.baseChange_tmul,
    j.equiv_tmul, one_smul]
  exact (extendEnd_companionConjugation E hN hc L X).symm

local notation "F" => lrsSplittingField E
local notation "A" => companionOp E (F)
local notation "B" => companionInv E (F) hN hc
local notation "T" => companionConjugation E hN hc (F)
local notation "Mat" => Module.End (F) (Fin E.order → (F))

/-- The companion primary blocks reconstruct any endomorphism. -/
theorem sum_companion_blocks (X : Mat) :
    (∑ a : lrsRoots E, ∑ b : lrsRoots E,
      companionPrimary E a.property * X * companionPrimary E b.property) = X :=
  sum_primary_blocks (A) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) X

/-- An endomorphism is in the generalized t-eigenspace precisely if all
its blocks with a/b different from t vanish. -/
theorem mem_companionConjugation_maxGenEigenspace_iff (X : Mat) (t : F) :
    X ∈ (T).maxGenEigenspace t ↔
      ∀ a b : lrsRoots E, a.val / b.val ≠ t →
        companionPrimary E a.property * X * companionPrimary E b.property = 0 := by
  exact mem_conjugation_maxGenEigenspace_iff (A) (B) (companionOp_mul_inv E _ hN hc)
    (companionInv_mul_op E _ hN hc) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
    (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) (lrsRoots_ne_zero E hN hc) X t

/-- Every eigenvalue of conjugation is a root quotient and every quotient occurs. -/
theorem companionConjugation_hasEigenvalue_iff (t : F) :
    (T).HasEigenvalue t ↔ ∃ a b : lrsRoots E, a.val / b.val = t := by
  constructor
  · exact quotient_of_conjugation_hasEigenvalue (A) (B) (companionOp_mul_inv E _ hN hc)
      (companionInv_mul_op E _ hN hc) (lrsPolynomial E) (charPoly_map_ne_zero _ E)
      (charPoly_map_splits E) (aeval_tupleSucc_charPoly E _) (lrsRoots_ne_zero E hN hc) t
  · rintro ⟨a, b, rfl⟩
    obtain ⟨Y, hY, hne⟩ := (Submodule.ne_bot_iff _).mp
      (companionBlock_ne_bot E hN a.property b.property)
    obtain ⟨X, rfl⟩ := (mem_companionBlock E a.property b.property Y).mp hY
    apply Module.End.hasEigenvalue_of_hasGenEigenvalue
      (k := (lrsPolynomial E).roots.count a.val + (lrsPolynomial E).roots.count b.val - 1)
    rw [Module.End.hasGenEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨_, Module.End.mem_genEigenspace_nat.mpr
      (LinearMap.mem_ker.mpr (companion_block_pow_sub E hN hc a.property b.property X)), hne⟩

/-- The rational characteristic polynomial has precisely these roots in F. -/
theorem isRoot_companionConjugation_charpoly_iff (t : F) :
    ((companionConjugation E hN hc ℚ).charpoly.map (algebraMap ℚ (F))).IsRoot t ↔
      ∃ a b : lrsRoots E, a.val / b.val = t := by
  rw [← companionConjugation_charpoly, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact companionConjugation_hasEigenvalue_iff E hN hc t

/-- No additional roots appear on passing to a larger field. In particular
the original recurrence's splitting field also splits rational conjugation. -/
theorem companionConjugation_charpoly_splits :
    ((companionConjugation E hN hc ℚ).charpoly.map (algebraMap ℚ (F))).Splits := by
  let f := (companionConjugation E hN hc ℚ).charpoly.map (algebraMap ℚ (F))
  let K := f.SplittingField
  let i := algebraMap (F) K
  have hq : f.map i = (companionConjugation E hN hc K).charpoly := by
    rw [companionConjugation_charpoly]
    unfold f
    rw [Polynomial.map_map]
    congr 1
  have hp : (lrsPolynomial E).map i = E.charPoly.map (Int.castRingHom K) := by
    unfold lrsPolynomial
    rw [Polynomial.map_map]
    congr 1
  have hs : (E.charPoly.map (Int.castRingHom K)).Splits := by
    rw [← hp]
    exact (charPoly_map_splits E).map i
  have hr (a : K) (ha : a ∈ (E.charPoly.map (Int.castRingHom K)).roots.toFinset) :
      (E.charPoly.map (Int.castRingHom K)).IsRoot a :=
    (mem_roots (charPoly_map_ne_zero K E)).mp (Multiset.mem_toFinset.mp ha)
  have hn (a : K) (ha : a ∈ (E.charPoly.map (Int.castRingHom K)).roots.toFinset) :
      a ≠ 0 := by
    rintro rfl
    exact charPoly_map_not_isRoot_zero K E hN hc (hr 0 ha)
  have him (a : K) (ha : a ∈ (E.charPoly.map (Int.castRingHom K)).roots.toFinset) :
      a ∈ i.range :=
    (charPoly_map_splits E).mem_range_of_isRoot (charPoly_map_ne_zero _ E)
      (by change ((lrsPolynomial E).map i).IsRoot a; rw [hp]; exact hr a ha)
  apply Polynomial.Splits.of_splits_map i (Polynomial.SplittingField.splits f)
  intro t ht
  change t ∈ (f.map i).roots at ht
  rw [hq, mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at ht
  obtain ⟨a, b, hab⟩ := quotient_of_conjugation_hasEigenvalue (companionOp E K)
    (companionInv E K hN hc) (companionOp_mul_inv E K hN hc) (companionInv_mul_op E K hN hc)
    _ (charPoly_map_ne_zero K E) hs (aeval_tupleSucc_charPoly E K) hn t ht
  obtain ⟨x, hx⟩ := him _ a.property
  obtain ⟨y, hy⟩ := him _ b.property
  exact ⟨x / y, by rw [map_div₀, hx, hy, hab]⟩

end Skolem

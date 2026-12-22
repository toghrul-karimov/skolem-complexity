import Mathlib

/-!
Primary decomposition for a split annihilator, applied to linear systems and
to the shift on the space of sequences. Root multiplicities are unrestricted.
-/

namespace Skolem
open Polynomial
open scoped Classical

section Primary
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

/-- Split the kernel of a product into primary components, retaining every
exponent. No finite-dimensionality assumption is needed. -/
private theorem splitPrimary (A : Module.End L V) (m : L → ℕ) (s : Finset L) (v : V)
    (hv : v ∈ LinearMap.ker (aeval A (∏ a ∈ s, (X - C a) ^ m a))) :
    ∃ f : L → V, (∀ a ∈ s, f a ∈ A.genEigenspace a (m a)) ∧ (∑ a ∈ s, f a) = v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have hv0 : v = 0 := by simpa using hv
    exact ⟨0, by simp, by simp [hv0]⟩
  | @insert a s ha ih =>
    have hcop : IsCoprime ((X - C a) ^ m a) (∏ b ∈ s, (X - C b) ^ m b) := by
      apply IsCoprime.prod_right
      intro b hb
      have hab : a ≠ b := fun he => ha (he.symm ▸ hb)
      exact IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit)
    rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hcop] at hv
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hv
    obtain ⟨f, hf, he⟩ := ih w hw
    refine ⟨fun b => if b = a then u else f b, ?_, ?_⟩
    · intro b hb
      dsimp only
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [ite_eq_left rfl, Module.End.mem_genEigenspace_nat]
        rw [LinearMap.mem_ker, map_pow, map_sub, aeval_X, aeval_C,
          Algebra.algebraMap_eq_smul_one] at hu
        exact hu
      · rw [ite_eq_right (show b ≠ a from fun h => ha (h ▸ hb))]
        exact hf b hb
    · rw [Finset.sum_insert ha, ite_eq_left rfl, ← huw, ← he]
      exact congrArg (u + ·) (Finset.sum_congr rfl fun b hb =>
        ite_eq_right (show b ≠ a from fun h => ha (h ▸ hb)))

/-- If a split nonzero polynomial annihilates v, decompose v along its
distinct roots, with the original root multiplicities as exponents. -/
theorem exists_primary_components (A : Module.End L V) (v : V) (p : L[X])
    (hp : p ≠ 0) (hsp : p.Splits) (hv : aeval A p v = 0) :
    ∃ f : L → V, (∀ a ∈ p.roots.toFinset, f a ∈ A.genEigenspace a (p.roots.count a)) ∧
      (∑ a ∈ p.roots.toFinset, f a) = v := by
  apply splitPrimary
  rw [hsp.eq_prod_roots, Finset.prod_multiset_map_count, map_mul, aeval_C, Module.End.mul_apply,
    Module.algebraMap_end_apply] at hv
  exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hv).resolve_left (leadingCoeff_ne_zero.mpr hp))

/-- Distinct generalized eigenspaces are independent, even when the ambient
space is the space of all sequences. Only the values on S are determined. -/
theorem components_unique {A : Module.End L V} {S : Finset L} {f g : L → V}
    (hf : ∀ a ∈ S, f a ∈ A.maxGenEigenspace a)
    (hg : ∀ a ∈ S, g a ∈ A.maxGenEigenspace a)
    (hsum : ∑ a ∈ S, f a = ∑ a ∈ S, g a) : ∀ a ∈ S, f a = g a := by
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp A.independent_maxGenEigenspace S
    (fun a => f a - g a) (fun a ha => (A.maxGenEigenspace a).sub_mem (hf a ha) (hg a ha))
    (by rw [Finset.sum_sub_distrib, hsum, sub_self])
  exact fun a ha => sub_eq_zero.mp (h a ha)

section Parts
variable (A : Module.End L V) (p : L[X]) (hp : p ≠ 0) (hs : p.Splits)

/-- The primary parts of a vector killed by p(A), indexed by the roots of p. -/
noncomputable def primaryParts (v : V) (hv : aeval A p v = 0) : L → V :=
  (exists_primary_components A v p hp hs hv).choose

theorem primaryParts_mem (v : V) (hv : aeval A p v = 0) (a : L) (ha : a ∈ p.roots.toFinset) :
    primaryParts A p hp hs v hv a ∈ A.genEigenspace a (p.roots.count a) :=
  (exists_primary_components A v p hp hs hv).choose_spec.1 a ha

theorem primaryParts_max (v : V) (hv : aeval A p v = 0) (a : L) (ha : a ∈ p.roots.toFinset) :
    primaryParts A p hp hs v hv a ∈ A.maxGenEigenspace a :=
  A.genEigenspace_le_maximal a _ (primaryParts_mem A p hp hs v hv a ha)

theorem primaryParts_sum (v : V) (hv : aeval A p v = 0) :
    (∑ a ∈ p.roots.toFinset, primaryParts A p hp hs v hv a) = v :=
  (exists_primary_components A v p hp hs hv).choose_spec.2

variable (hA : aeval A p = 0)

private theorem ann_apply (h : aeval A p = 0) (v : V) : aeval A p v = 0 := by rw [h]; rfl

/-- Linear projection onto the primary summand for a, with arbitrary multiplicity. -/
noncomputable def primaryProjector (a : L) (ha : a ∈ p.roots.toFinset) : Module.End L V where
  toFun v := primaryParts A p hp hs v (ann_apply A p hA v) a
  map_add' v w := by
    refine components_unique (primaryParts_max A p hp hs _ (ann_apply A p hA (v + w)))
      (g := fun b => primaryParts A p hp hs v (ann_apply A p hA v) b +
        primaryParts A p hp hs w (ann_apply A p hA w) b)
      (fun b hb => (A.maxGenEigenspace b).add_mem
        (primaryParts_max A p hp hs _ _ b hb) (primaryParts_max A p hp hs _ _ b hb)) ?_ a ha
    rw [Finset.sum_add_distrib, primaryParts_sum, primaryParts_sum, primaryParts_sum]
  map_smul' c v := by
    refine components_unique (primaryParts_max A p hp hs _ (ann_apply A p hA (c • v)))
      (g := fun b => c • primaryParts A p hp hs v (ann_apply A p hA v) b)
      (fun b hb => (A.maxGenEigenspace b).smul_mem _ (primaryParts_max A p hp hs _ _ b hb)) ?_ a ha
    rw [← Finset.smul_sum, primaryParts_sum, primaryParts_sum]

/-- Sum of the primary projectors for all distinct roots in a class. -/
noncomputable def classProjector (C : Finset L) (hC : C ⊆ p.roots.toFinset) : Module.End L V :=
  ∑ a ∈ C.attach, primaryProjector A p hp hs hA a (hC a.property)

theorem classProjector_apply (C : Finset L) (hC : C ⊆ p.roots.toFinset) (v : V) :
    classProjector A p hp hs hA C hC v =
      ∑ a ∈ C, primaryParts A p hp hs v (ann_apply A p hA v) a := by
  rw [classProjector, LinearMap.sum_apply]
  exact Finset.sum_attach C (primaryParts A p hp hs v (ann_apply A p hA v))

/-- The class projector acts as the identity on the selected generalized
eigenspaces and vanishes on the others. -/
theorem classProjector_on_primary (C : Finset L) (hC : C ⊆ p.roots.toFinset)
    {a : L} (ha : a ∈ p.roots.toFinset) {v : V} (hv : v ∈ A.maxGenEigenspace a) :
    classProjector A p hp hs hA C hC v = if a ∈ C then v else 0 := by
  let g (b : L) := if b = a then v else 0
  have hg : ∀ b ∈ p.roots.toFinset, g b ∈ A.maxGenEigenspace b := by
    intro b _
    by_cases h : b = a
    · simpa [g, h] using hv
    · simp [g, h]
  have hsum : ∑ b ∈ p.roots.toFinset, g b = v := by simp [g, ha]
  rw [classProjector_apply]
  refine (Finset.sum_congr rfl fun b hb => components_unique
    (primaryParts_max A p hp hs v (ann_apply A p hA v)) hg
    ((primaryParts_sum A p hp hs v _).trans hsum.symm) b (hC hb)).trans ?_
  simp [g]

end Parts
end Primary

/-- Left shift on one-sided sequences. -/
noncomputable def seqShift (L : Type) [Field L] : Module.End L (ℕ → L) where
  toFun u n := u (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem seqShift_pow_apply (L : Type) [Field L] (u : ℕ → L) (m n : ℕ) :
    (seqShift L ^ m) u n = u (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (seqShift L ^ m) u (n + 1) = _
    rw [ih, Nat.add_assoc, Nat.add_comm 1]

theorem charPoly_map_monic (L : Type) [Field L] (E : LinearRecurrence ℤ) :
    (E.charPoly.map (Int.castRingHom L)).Monic :=
  E.charPoly_monic.map _

theorem charPoly_map_ne_zero (L : Type) [Field L] (E : LinearRecurrence ℤ) :
    E.charPoly.map (Int.castRingHom L) ≠ 0 :=
  (charPoly_map_monic L E).ne_zero

/-- The characteristic polynomial annihilates the solution under the shift. -/
theorem aeval_seqShift_charPoly (L : Type) [Field L] (E : LinearRecurrence ℤ)
    (u : ℕ → ℤ) (hu : E.IsSolution u) :
    aeval (seqShift L) (E.charPoly.map (Int.castRingHom L)) (fun n => (u n : L)) = 0 := by
  ext n
  simp only [LinearRecurrence.charPoly, Polynomial.map_sub, Polynomial.map_sum,
    Polynomial.map_monomial, Int.coe_castRingHom, map_sub, map_sum, aeval_monomial,
    LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, seqShift_pow_apply,
    Pi.zero_apply, Int.cast_one, one_mul]
  rw [hu n, Int.cast_sum]
  simp

/-- A canonical finite Galois field containing every characteristic root. -/
abbrev lrsSplittingField (E : LinearRecurrence ℤ) :=
  (E.charPoly.map (Int.castRingHom ℚ)).SplittingField

instance lrsSplittingField_numberField (E : LinearRecurrence ℤ) :
    NumberField (lrsSplittingField E) :=
  NumberField.of_module_finite ℚ _

instance lrsSplittingField_isGalois (E : LinearRecurrence ℤ) :
    IsGalois ℚ (lrsSplittingField E) where

theorem charPoly_map_splits (E : LinearRecurrence ℤ) :
    (E.charPoly.map (Int.castRingHom (lrsSplittingField E))).Splits := by
  have h := SplittingField.splits (E.charPoly.map (Int.castRingHom ℚ))
  rw [Polynomial.map_map] at h
  convert h using 2
  exact Subsingleton.elim _ _

theorem charPoly_map_not_isRoot_zero (L : Type) [Field L] [CharZero L] (E : LinearRecurrence ℤ)
    (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0) :
    ¬ (E.charPoly.map (Int.castRingHom L)).IsRoot 0 := by
  rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map, Int.coe_castRingHom, Int.cast_eq_zero]
  rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial, finsetSum_coeff,
    Finset.sum_eq_single (⟨0, hN⟩ : Fin E.order)]
  · simpa [Nat.ne_of_gt hN, coeff_monomial] using hc
  · intro j _ hj
    have h : (j : ℕ) ≠ 0 := fun he => hj (Fin.ext he)
    simp [coeff_monomial, h]
  · simp

variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

/-- The observation sequence of an initial state. -/
noncomputable def observe (A : Module.End L V) (ℓ : V →ₗ[L] L) : V →ₗ[L] (ℕ → L) where
  toFun v n := ℓ ((A ^ n) v)
  map_add' v w := by ext n; simp
  map_smul' c v := by ext n; simp

@[simp] theorem observe_apply (A : Module.End L V) (ℓ : V →ₗ[L] L) (v : V) (n : ℕ) :
    observe A ℓ v n = ℓ ((A ^ n) v) := rfl

theorem seqShift_comp_observe (A : Module.End L V) (ℓ : V →ₗ[L] L) :
    (seqShift L).comp (observe A ℓ) = (observe A ℓ).comp A := by
  ext v n
  change ℓ ((A ^ (n + 1)) v) = ℓ ((A ^ n) (A v))
  rw [pow_succ, Module.End.mul_apply]

theorem observe_mem_maxGenEigenspace (A : Module.End L V) (ℓ : V →ₗ[L] L)
    {v : V} {a : L} (hv : v ∈ A.maxGenEigenspace a) :
    observe A ℓ v ∈ (seqShift L).maxGenEigenspace a :=
  Module.End.mapsTo_genEigenspace_of_comp (observe A ℓ) (seqShift_comp_observe A ℓ) a ⊤ hv

/-- Iterating the shifted operator takes forward differences of the polynomial factor. -/
theorem seqShift_sub_pow_poly_mul_pow (p : L[X]) (a : L) (k n : ℕ) :
    ((seqShift L - a • 1) ^ k) (fun m : ℕ => p.eval (m : L) * a ^ m) n =
      ((fwdDiff (1 : L))^[k] p.eval) (n : L) * a ^ (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change ((seqShift L - a • 1) ^ k) _ (n + 1) - _ = _
    rw [ih, ih, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one,
      show n + 1 + k = n + k + 1 by omega, Nat.add_succ, pow_succ]
    unfold fwdDiff
    ring

theorem poly_mul_pow_mem_maxGenEigenspace (p : L[X]) (a : L) :
    (fun n : ℕ => p.eval (n : L) * a ^ n) ∈ (seqShift L).maxGenEigenspace a := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨p.natDegree + 1, ?_⟩
  ext n
  rw [seqShift_sub_pow_poly_mul_pow, p.fwdDiff_iter_degree_add_one_eq_zero]
  simp

end Skolem

import Skolem.ClassField
import Skolem.PrimaryComponents

/-!
Galois descent for the contributions of torsion-ratio classes in an integer LRS.
The proof uses uniqueness of primary decomposition on the space of sequences.
-/

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

section Descent
variable {L : Type} [Field L] [NumberField L] {S : Finset L}

theorem charRoots_stable (L : Type) [Field L] [NumberField L] (E : LinearRecurrence ℤ) :
    GaloisStable (E.charPoly.map (Int.castRingHom L)).roots.toFinset := by
  intro σ a ha
  rw [Multiset.mem_toFinset, mem_roots (charPoly_map_ne_zero L E)] at ha ⊢
  let τ : L →+* L := σ.toRingEquiv.toRingHom
  have h := ha.map (f := τ)
  rw [Polynomial.map_map, show τ.comp (Int.castRingHom L) = Int.castRingHom L from
    Subsingleton.elim _ _] at h
  exact h

/-- Entrywise conjugation intertwines the powers of the shifted differences. -/
theorem conjugate_shift_mem (σ : L ≃ₐ[ℚ] L) {a : L} {w : ℕ → L}
    (hw : w ∈ (seqShift L).maxGenEigenspace a) :
    (fun n => σ (w n)) ∈ (seqShift L).maxGenEigenspace (σ a) := by
  rw [Module.End.mem_maxGenEigenspace] at hw ⊢
  obtain ⟨k, hk⟩ := hw
  refine ⟨k, ?_⟩
  have hpow : ∀ m n : ℕ, ((seqShift L - σ a • 1) ^ m) (fun i => σ (w i)) n =
      σ (((seqShift L - a • 1) ^ m) w n) := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change ((seqShift L - σ a • 1) ^ m) (fun i => σ (w i)) (n + 1) -
        σ a * ((seqShift L - σ a • 1) ^ m) (fun i => σ (w i)) n =
        σ (((seqShift L - a • 1) ^ m) w (n + 1) - a * ((seqShift L - a • 1) ^ m) w n)
      rw [ih, ih, map_sub, map_mul]
  ext n
  rw [hpow, hk]
  simp

/-- If the sum is rational, the individual primary sequences are equivariant. -/
theorem components_equivariant (hS : GaloisStable S) {w : ℕ → L}
    (hw : ∀ σ : L ≃ₐ[ℚ] L, ∀ n : ℕ, σ (w n) = w n) {f : L → ℕ → L}
    (hf : ∀ a ∈ S, f a ∈ (seqShift L).maxGenEigenspace a)
    (hsum : ∑ a ∈ S, f a = w) (σ : L ≃ₐ[ℚ] L) :
    ∀ a ∈ S, ∀ n, σ (f a n) = f (σ a) n := by
  let g (b : L) (n : ℕ) := σ (f (σ.symm b) n)
  have hg : ∀ b ∈ S, g b ∈ (seqShift L).maxGenEigenspace b := by
    intro b hb
    simpa [g] using conjugate_shift_mem σ (hf _ (hS σ.symm b hb))
  have hgSum : ∑ b ∈ S, g b = w := by
    calc
      ∑ b ∈ S, g b = ∑ b ∈ S.image σ, g b := by rw [hS.image_eq σ]
      _ = w := by
        rw [Finset.sum_image σ.injective.injOn]
        ext n
        simp only [Finset.sum_apply, g, σ.symm_apply_apply]
        rw [← map_sum, ← Finset.sum_apply, hsum, hw]
  intro a ha n
  have he := components_unique hg hf (hgSum.trans hsum.symm) _ (hS σ a ha)
  simpa [g] using congrFun he n

/-- Each class sum is fixed by the pointwise stabiliser of the class field. -/
theorem classSum_mem [IsGalois ℚ L] (hS : GaloisStable S) {w : ℕ → L}
    (hw : ∀ σ : L ≃ₐ[ℚ] L, ∀ n : ℕ, σ (w n) = w n) {f : L → ℕ → L}
    (hf : ∀ a ∈ S, f a ∈ (seqShift L).maxGenEigenspace a)
    (hsum : ∑ a ∈ S, f a = w) {C : Finset L} (hC : C ∈ rootClasses S) (n : ℕ) :
    (∑ a ∈ C, f a n) ∈ classField S := by
  apply (mem_classField_iff hS).mpr
  intro σ hfix
  rw [map_sum]
  calc
    _ = ∑ a ∈ C, f (σ a) n := Finset.sum_congr rfl fun a ha =>
      components_equivariant hS hw hf hsum σ a (class_subset hC ha) n
    _ = ∑ a ∈ C.image σ, f a n := by rw [Finset.sum_image σ.injective.injOn]
    _ = _ := by rw [hfix C hC]

end Descent

section Recurrence
variable (E : LinearRecurrence ℤ)

def lrsPolynomial : (lrsSplittingField E)[X] :=
  E.charPoly.map (Int.castRingHom (lrsSplittingField E))

def lrsRoots := (lrsPolynomial E).roots.toFinset

def lrsClasses := rootClasses (lrsRoots E)

def lrsClassField := classField (lrsRoots E)

theorem lrsRoots_stable : GaloisStable (lrsRoots E) := charRoots_stable _ E

theorem lrsRoots_ne_zero (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0) :
    ∀ a ∈ lrsRoots E, a ≠ 0 := by
  rintro a ha rfl
  exact charPoly_map_not_isRoot_zero _ E hN hc
    ((mem_roots (charPoly_map_ne_zero _ E)).mp (Multiset.mem_toFinset.mp ha))

/-- For the input convention of the paper these are precisely the
root-of-unity quotient classes. -/
theorem mem_lrsRootClass (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
    {a b : lrsSplittingField E} (ha : a ∈ lrsRoots E) :
    b ∈ rootClass (lrsRoots E) a ↔ b ∈ lrsRoots E ∧ IsOfFinOrder (b / a) := by
  rw [mem_rootClass, samePower_iff_isOfFinOrder_div (lrsRoots_ne_zero E hN hc a ha)]

theorem lrsClassField_finrank_le :
    Module.finrank ℚ (lrsClassField E) ≤ (lrsClasses E).card.factorial :=
  classField_finrank_le (lrsRoots_stable E)

variable (u : ℕ → ℤ) (hu : E.IsSolution u)

/-- The contribution of a single distinct characteristic root. -/
def lrsComponent : lrsSplittingField E → ℕ → lrsSplittingField E :=
  primaryParts (seqShift _) (lrsPolynomial E) (charPoly_map_ne_zero _ E) (charPoly_map_splits E)
    (fun n => (u n : lrsSplittingField E)) (aeval_seqShift_charPoly _ E u hu)

theorem lrsComponent_mem (a : lrsSplittingField E) (ha : a ∈ lrsRoots E) :
    lrsComponent E u hu a ∈
      (seqShift _).genEigenspace a ((lrsPolynomial E).roots.count a) :=
  primaryParts_mem _ _ _ _ _ _ _ ha

theorem lrsComponent_max (a : lrsSplittingField E) (ha : a ∈ lrsRoots E) :
    lrsComponent E u hu a ∈ (seqShift _).maxGenEigenspace a :=
  primaryParts_max _ _ _ _ _ _ _ ha

theorem lrsComponent_sum :
    ∑ a ∈ lrsRoots E, lrsComponent E u hu a = fun n => (u n : lrsSplittingField E) :=
  primaryParts_sum _ _ _ _ _ _

/-- Class contribution, defined on the sequence itself. -/
def z (C : Finset (lrsSplittingField E)) (n : ℕ) : lrsSplittingField E :=
  ∑ a ∈ C, lrsComponent E u hu a n

theorem sum_z (n : ℕ) :
    ∑ C ∈ lrsClasses E, z E u hu C n = (u n : lrsSplittingField E) := by
  unfold z lrsClasses
  rw [sum_rootClasses, ← Finset.sum_apply, lrsComponent_sum]

theorem z_mem {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E) (n : ℕ) :
    z E u hu C n ∈ lrsClassField E :=
  classSum_mem (lrsRoots_stable E) (fun σ i => by simp) (lrsComponent_max E u hu)
    (lrsComponent_sum E u hu) hC n

/-- Both conclusions for an integer recurrence. No restriction on the
order, initial values, minimality or characteristic root multiplicities. -/
theorem classField_descent :
    Module.finrank ℚ (lrsClassField E) ≤ (lrsClasses E).card.factorial ∧
    ∀ C ∈ lrsClasses E, ∀ n : ℕ, z E u hu C n ∈ lrsClassField E :=
  ⟨lrsClassField_finrank_le E, fun _ hC => z_mem E u hu hC⟩

/-- Identification with any decomposition into generalized eigenvectors of
the shift. In particular the choice made in primaryParts is immaterial. -/
theorem z_eq_of_decomposition {f : lrsSplittingField E → ℕ → lrsSplittingField E}
    (hf : ∀ a ∈ lrsRoots E, f a ∈ (seqShift _).maxGenEigenspace a)
    (hsum : ∑ a ∈ lrsRoots E, f a = fun n => (u n : lrsSplittingField E))
    {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E) (n : ℕ) :
    z E u hu C n = ∑ a ∈ C, f a n := by
  have he := components_unique (lrsComponent_max E u hu) hf
    ((lrsComponent_sum E u hu).trans hsum.symm)
  exact Finset.sum_congr rfl fun a ha => congrFun (he a (class_subset hC ha)) n

/-- Agreement with the polynomial-exponential formulation, including arbitrary
polynomial factors from repeated roots. -/
theorem z_eq_expansion (P : lrsSplittingField E → (lrsSplittingField E)[X])
    (hexp : ∀ m : ℕ, ∑ a ∈ lrsRoots E, (P a).eval (m : lrsSplittingField E) * a ^ m =
      (u m : lrsSplittingField E))
    {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E) (n : ℕ) :
    z E u hu C n = ∑ a ∈ C, (P a).eval (n : lrsSplittingField E) * a ^ n := by
  refine z_eq_of_decomposition E u hu
    (f := fun a m => (P a).eval (m : lrsSplittingField E) * a ^ m)
    (fun a _ => poly_mul_pow_mem_maxGenEigenspace _ _) ?_ hC n
  ext m
  rw [Finset.sum_apply]
  exact hexp m

/-- The class sum in a linear realisation is exactly ℓ Aⁿ E_C v.
Any annihilating realisation over the splitting field suffices. -/
theorem z_eq_projector {V : Type} [AddCommGroup V] [Module (lrsSplittingField E) V]
    (A : Module.End (lrsSplittingField E) V) (ℓ : V →ₗ[lrsSplittingField E] lrsSplittingField E)
    (v : V) (hA : aeval A (lrsPolynomial E) = 0)
    (hreal : ∀ m : ℕ, ℓ ((A ^ m) v) = (u m : lrsSplittingField E))
    {C : Finset (lrsSplittingField E)} (hC : C ∈ lrsClasses E) (n : ℕ) :
    z E u hu C n = ℓ ((A ^ n) (classProjector A (lrsPolynomial E)
      (charPoly_map_ne_zero _ E) (charPoly_map_splits E) hA C (class_subset hC) v)) := by
  have hv : aeval A (lrsPolynomial E) v = 0 := by rw [hA]; rfl
  let f := primaryParts A (lrsPolynomial E) (charPoly_map_ne_zero _ E) (charPoly_map_splits E) v hv
  have hf : ∀ a ∈ lrsRoots E, observe A ℓ (f a) ∈ (seqShift _).maxGenEigenspace a :=
    fun a ha => observe_mem_maxGenEigenspace A ℓ (primaryParts_max A _ _ _ v hv a ha)
  have he : ∑ a ∈ lrsRoots E, observe A ℓ (f a) = fun m => (u m : lrsSplittingField E) := by
    rw [← map_sum, show ∑ a ∈ lrsRoots E, f a = v from primaryParts_sum _ _ _ _ _ _]
    exact funext hreal
  rw [z_eq_of_decomposition E u hu hf he hC n,
    classProjector_apply A (lrsPolynomial E) (charPoly_map_ne_zero _ E) (charPoly_map_splits E)
      hA C (class_subset hC) v, map_sum, map_sum]
  rfl

end Recurrence

end
end Skolem

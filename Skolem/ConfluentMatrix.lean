import Skolem.ClassDescent

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {N : ℕ}

/-- One column per distinct root and exponent below its multiplicity. -/
abbrev RootColumns (p : Polynomial F) :=
  Σ a : ↥p.roots.toFinset, Fin (p.roots.count a.val)

/-- Initial-value matrix in the power basis, with the convention 0^0 = 1. -/
def confluentMatrix (p : Polynomial F) (e : Fin N ≃ RootColumns p) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun j i => (j.val : F) ^ (e i).2.val * (e i).1.val ^ j.val

/-- Reordering the columns does not affect the square of the determinant. -/
theorem confluent_sq_independent (p : Polynomial F) (e f : Fin N ≃ RootColumns p) :
    (confluentMatrix p e).det ^ 2 = (confluentMatrix p f).det ^ 2 := by
  let π := e.trans f.symm
  have hm : confluentMatrix p e = (confluentMatrix p f).submatrix id π := by
    ext j i
    have h : f (π i) = e i := f.apply_symm_apply _
    exact congrArg (fun x : RootColumns p => (j.val : F) ^ x.2.val * x.1.val ^ j.val) h.symm
  rw [hm, Matrix.det_permute', mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val,
    Int.units_sq, Units.val_one, Int.cast_one, one_mul]

theorem confluent_integral (p : Polynomial F) (e : Fin N ≃ RootColumns p)
    (hi : ∀ a ∈ p.roots.toFinset, IsIntegral ℤ a) (j i : Fin N) :
    IsIntegral ℤ (confluentMatrix p e j i) := by
  change IsIntegral ℤ ((j.val : F) ^ (e i).2.val * (e i).1.val ^ j.val)
  exact ((isIntegral_natCast _).pow _).mul ((hi _ (e i).1.property).pow _)

variable [NumberField F]

/-- Galois conjugation preserves the root multiset, including all multiplicities. -/
theorem root_count_conjugate (p : Polynomial F) (σ : F ≃ₐ[ℚ] F)
    (hfix : p.map σ.toRingEquiv.toRingHom = p) (a : F) :
    p.roots.count (σ a) = p.roots.count a := by
  let f := σ.toRingEquiv.toRingHom
  have hf : Function.Injective f := σ.injective
  have h := p.map_roots_le_of_injective hf
  rw [show p.map f = p from hfix] at h
  have he : p.roots.map f = p.roots := Multiset.eq_of_le_of_card_le h (by simp)
  have hc := Multiset.count_map_eq_count' f p.roots hf a
  rw [he] at hc
  exact hc

private def rootPerm (p : Polynomial F) (σ : F ≃ₐ[ℚ] F)
    (hfix : p.map σ.toRingEquiv.toRingHom = p) : Equiv.Perm ↥p.roots.toFinset := by
  let f : ↥p.roots.toFinset → ↥p.roots.toFinset := fun x => ⟨σ x, by
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, root_count_conjugate p σ hfix]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp x.property)⟩
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun x y h =>
    Subtype.ext (σ.injective (congrArg Subtype.val h)))

private def columnPerm (p : Polynomial F) (σ : F ≃ₐ[ℚ] F)
    (hfix : p.map σ.toRingEquiv.toRingHom = p) : Equiv.Perm (RootColumns p) :=
  Equiv.sigmaCongr (rootPerm p σ hfix) fun a =>
    finCongr (root_count_conjugate p σ hfix a.val).symm

/-- Under conjugation the initial matrix changes by a permutation of columns.
The square of its determinant therefore stays fixed. -/
theorem confluent_sq_fixed (p : Polynomial F) (e : Fin N ≃ RootColumns p)
    (σ : F ≃ₐ[ℚ] F) (hfix : p.map σ.toRingEquiv.toRingHom = p) :
    σ ((confluentMatrix p e).det ^ 2) = (confluentMatrix p e).det ^ 2 := by
  let f := σ.toRingEquiv.toRingHom
  let e' := e.trans (columnPerm p σ hfix)
  have hm : f.mapMatrix (confluentMatrix p e) = confluentMatrix p e' := by
    ext j i
    change f ((j.val : F) ^ (e i).2.val * (e i).1.val ^ j.val) = _
    rw [map_mul, map_pow, map_pow, map_natCast]
    rfl
  change f ((confluentMatrix p e).det ^ 2) = _
  rw [map_pow, RingHom.map_det, hm, confluent_sq_independent p e' e]

theorem confluent_sq_integer [IsGalois ℚ F] (p : Polynomial F) (e : Fin N ≃ RootColumns p)
    (hfix : ∀ σ : F ≃ₐ[ℚ] F, p.map σ.toRingEquiv.toRingHom = p)
    (hi : ∀ a ∈ p.roots.toFinset, IsIntegral ℤ a) :
    ∃ z : ℤ, (z : F) = (confluentMatrix p e).det ^ 2 := by
  have hint := (IsIntegral.det (confluent_integral p e hi)).pow 2
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) _).mpr
    (fun σ => confluent_sq_fixed p e σ (hfix σ))
  rw [← hr] at hint
  let f := IsScalarTower.toAlgHom ℤ ℚ F
  have hir : IsIntegral ℤ r := (isIntegral_algHom_iff f f.injective).mp hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hir
  refine ⟨z, ?_⟩
  rw [← hr, ← hz, ← IsScalarTower.algebraMap_apply ℤ ℚ F, eq_intCast]

end
end Skolem

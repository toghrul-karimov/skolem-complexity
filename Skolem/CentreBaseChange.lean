import Skolem.CompanionExtension

/-! The rational commutation equations retain their nullity after extension of scalars. -/
namespace Skolem
open Module TensorProduct
noncomputable section

section Kernel
variable {L V W V' W' : Type} [Field L] [CharZero L]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup V'] [Module ℚ V'] [Module L V'] [IsScalarTower ℚ L V']
  [AddCommGroup W'] [Module ℚ W'] [Module L W'] [IsScalarTower ℚ L W']

theorem equivariant_kernel_finrank {i : V →ₗ[ℚ] V'} {j : W →ₗ[ℚ] W'}
    (hi : IsBaseChange L i) (hj : IsBaseChange L j) (f : V →ₗ[ℚ] W)
    (g : V' →ₗ[L] W') (he : ∀ x, g (i x) = j (f x)) :
    finrank ℚ (LinearMap.ker f) = finrank L (LinearMap.ker g) := by
  let F := AlgebraTensorModule.lTensor L L f
  have hc : g.comp hi.equiv.toLinearMap = hj.equiv.toLinearMap.comp F := by
    ext a
    simp [F, IsBaseChange.equiv_tmul, he]
  have hk : (LinearMap.ker F).map hi.equiv.toLinearMap = LinearMap.ker g := by
    ext y
    obtain ⟨x, rfl⟩ := hi.equiv.surjective y
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker]
    have ha := LinearMap.congr_fun hc x
    change g (hi.equiv x) = hj.equiv (F x) at ha
    rw [ha, map_eq_zero_iff _ hj.equiv.injective]
  rw [← finrank_baseChange (R := L), (LinearMap.tensorKerEquiv L L f).finrank_eq]
  exact (hi.equiv.ofSubmodules _ _ hk).finrank_eq

end Kernel

section Equations
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

/-- On input Z the output sends X to the commutator of Z with the projected X. -/
def centreEquations (p : Module.End K A) : A →ₗ[K] Module.End K A where
  toFun Z :=
    { toFun := fun X => Z * p X - p X * Z
      map_add' := by intros; simp only [map_add, mul_add, add_mul]; abel
      map_smul' := by intros; simp [smul_sub] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro X
    change (x + y) * p X - p X * (x + y) = (x * p X - p X * x) + (y * p X - p X * y)
    rw [mul_add, add_mul]
    abel
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro X
    change (c • x) * p X - p X * (c • x) = c • (x * p X - p X * x)
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]

theorem mem_centreEquations {p : Module.End K A} {Z : A} :
    Z ∈ LinearMap.ker (centreEquations p) ↔ ∀ X, Z * p X = p X * Z := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  exact forall_congr' fun _ => sub_eq_zero

end Equations

variable {L A B : Type} [Field L] [CharZero L] [Ring A] [Algebra ℚ A]
  [Ring B] [Algebra ℚ B] [Algebra L B] [IsScalarTower ℚ L B] [FiniteDimensional ℚ A]

theorem centreEquations_finrank
    (i : A →ₐ[ℚ] B) (e : IsBaseChange L i.toLinearMap)
    (p : Module.End ℚ A) (q : Module.End L B)
    (h : ∀ X, i (p X) = q (i X)) :
    finrank ℚ (LinearMap.ker (centreEquations p)) =
    finrank L (LinearMap.ker (centreEquations q)) := by
  refine equivariant_kernel_finrank e e.end (centreEquations p) (centreEquations q) ?_
  intro Z
  apply LinearMap.ext
  intro Y
  induction Y using e.inductionOn with
  | add X Y hX hY => rw [map_add, map_add, hX, hY]
  | smul a X hX => rw [map_smul, map_smul, hX]
  | tmul X =>
    rw [e.endHom_comp_apply]
    change i Z * q (i X) - q (i X) * i Z = i (Z * p X - p X * Z)
    rw [map_sub, map_mul, map_mul, h]

end
end Skolem

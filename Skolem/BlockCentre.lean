import Skolem.CentreBaseChange

/-! The commutant of the image of the block projection is its centre. -/
namespace Skolem
open Module
noncomputable section

abbrev TupleEnd (F : Type) [Field F] (n : ℕ) := Module.End F (Fin n → F)

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {n : ℕ}

def projectBlocks (e : I → (TupleEnd F n)) : Module.End F (TupleEnd F n) where
  toFun X := ∑ i, e i * X * e i
  map_add' := by intros; simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

def blockScalars (e : I → (TupleEnd F n)) : (I → F) →ₗ[F] (TupleEnd F n) where
  toFun a := ∑ i, a i • e i
  map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]

variable (e : I → (TupleEnd F n)) (ho : ∀ i j, e i * e j = if i = j then e i else 0)
  (hn : ∀ i, e i ≠ 0) (hs : ∑ i, e i = 1)
include ho

theorem block_left (X : (TupleEnd F n)) (i : I) : e i * projectBlocks e X = e i * X * e i := by
  change e i * (∑ j, e j * X * e j) = _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, ho, ite_eq_left rfl]
  · intro j _ h
    rw [← mul_assoc, ← mul_assoc, ho, ite_eq_right (Ne.symm h), zero_mul, zero_mul]
  · simp

theorem block_right (X : (TupleEnd F n)) (i : I) : projectBlocks e X * e i = e i * X * e i := by
  change (∑ j, e j * X * e j) * e i = _
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, ho, ite_eq_left rfl]
  · intro j _ h
    rw [mul_assoc, ho, ite_eq_right h, mul_zero]
  · simp

theorem block_fixed (i : I) (X : (TupleEnd F n)) : projectBlocks e (e i * X * e i) = e i * X * e i := by
  change (∑ j, e j * (e i * X * e i) * e j) = _
  rw [Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, ho, ite_eq_left rfl, mul_assoc (e i * X), ho, ite_eq_left rfl]
  · intro j _ h
    rw [← mul_assoc, ← mul_assoc, ho, ite_eq_right h, zero_mul, zero_mul, zero_mul]
  · simp

theorem blockScalars_mul (a : I → F) (i : I) : blockScalars e a * e i = a i • e i := by
  change (∑ j, a j • e j) * e i = _
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, ho, ite_eq_left rfl]
  · intro j _ h
    rw [smul_mul_assoc, ho, ite_eq_right h, smul_zero]
  · simp

include hn in
theorem blockScalars_injective : Function.Injective (blockScalars e) := by
  intro a b h
  funext i
  apply smul_left_injective F (hn i)
  change a i • e i = b i • e i
  rw [← blockScalars_mul e ho, ← blockScalars_mul e ho, h]

theorem blockScalars_commute (a : I → F) (X : (TupleEnd F n)) :
    blockScalars e a * projectBlocks e X = projectBlocks e X * blockScalars e a := by
  change (∑ j, a j • e j) * _ = _ * (∑ j, a j • e j)
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_mul_assoc, mul_smul_comm, block_left e ho, block_right e ho]

include hn in
/-- Test the commutator on rank-one maps into a single summand. -/
theorem scalar_on_block {Z : (TupleEnd F n)} (hZ : ∀ X, Z * projectBlocks e X = projectBlocks e X * Z)
    (i : I) : ∃ c : F, Z * e i = c • e i := by
  obtain ⟨x, j, hx⟩ : ∃ x j, e i x j ≠ 0 := by
    by_contra! h
    exact hn i (LinearMap.ext fun x => funext (h x))
  let φ : (Fin n → F) →ₗ[F] F := (e i x j)⁻¹ • LinearMap.proj j
  have he : φ (e i x) = 1 := inv_mul_cancel₀ hx
  refine ⟨φ (e i (Z x)), ?_⟩
  apply LinearMap.ext
  intro y
  have h := hZ (e i * φ.smulRight y * e i)
  rw [block_fixed e ho] at h
  have heq := LinearMap.congr_fun h x
  simp only [Module.End.mul_apply, LinearMap.smulRight_apply, he, one_smul, map_smul] at heq
  exact heq

include hn hs in
theorem ker_projectBlocks_eq_range :
    LinearMap.ker (centreEquations (K := F) (A := (TupleEnd F n)) (projectBlocks e)) = LinearMap.range (blockScalars e) := by
  ext Z
  rw [mem_centreEquations, LinearMap.mem_range]
  constructor
  · intro h
    choose a ha using scalar_on_block e ho hn h
    refine ⟨a, ?_⟩
    change (∑ i, a i • e i) = _
    simp_rw [← ha]
    rw [← Finset.mul_sum, hs, mul_one]
  · rintro ⟨a, rfl⟩
    exact blockScalars_commute e ho a

include hn hs in
theorem blockCentre_finrank :
    finrank F (LinearMap.ker (centreEquations (K := F) (A := (TupleEnd F n)) (projectBlocks e))) = Fintype.card I := by
  rw [ker_projectBlocks_eq_range e ho hn hs,
    LinearMap.finrank_range_of_inj (blockScalars_injective e ho hn), finrank_pi]

include hn hs in
theorem projectBlocks_fixes_centre {Z : (TupleEnd F n)}
    (hZ : Z ∈ LinearMap.ker (centreEquations (K := F) (A := (TupleEnd F n)) (projectBlocks e))) : projectBlocks e Z = Z := by
  rw [ker_projectBlocks_eq_range e ho hn hs] at hZ
  obtain ⟨a, rfl⟩ := hZ
  change projectBlocks e (∑ i, a i • e i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := block_fixed e ho i 1
  rw [mul_one, ho, ite_eq_left rfl] at h
  rw [map_smul, h]

end
end Skolem

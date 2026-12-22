import Skolem.PrimaryComponents

/-!
The primary projectors for a split annihilator commute with every operator
commuting with A. Their nilpotence exponents use the full root multiplicities.
-/

namespace Skolem
open Polynomial
open scoped Classical

variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]
  (A : Module.End L V) (p : L[X]) (hp : p ≠ 0) (hs : p.Splits) (hA : aeval A p = 0)

/-- The primary projectors sum to the identity, with one summand per distinct root. -/
theorem primaryProjector_sum :
    (∑ a : p.roots.toFinset, primaryProjector A p hp hs hA a a.property) = 1 := by
  apply LinearMap.ext
  intro v
  have hv : aeval A p v = 0 := by rw [hA]; rfl
  rw [LinearMap.sum_apply]
  exact (Finset.sum_coe_sort _ (primaryParts A p hp hs v hv)).trans
    (primaryParts_sum A p hp hs v hv)

variable (a : L) (ha : a ∈ p.roots.toFinset)

/-- The range lies in the generalized eigenspace at the exponent from p. -/
theorem primaryProjector_mem (v : V) :
    primaryProjector A p hp hs hA a ha v ∈ A.genEigenspace a (p.roots.count a) :=
  primaryParts_mem A p hp hs v (by rw [hA]; rfl) a ha

/-- An intertwiner of A with itself preserves every primary component. -/
theorem primaryProjector_commute_of_commute {B : Module.End L V} (h : Commute A B) :
    Commute B (primaryProjector A p hp hs hA a ha) := by
  apply LinearMap.ext
  intro v
  have hz (w : V) : aeval A p w = 0 := by rw [hA]; rfl
  refine components_unique (f := fun b => B (primaryParts A p hp hs v (hz v) b))
    (fun b hb => Module.End.mapsTo_maxGenEigenspace_of_comm h b
      (primaryParts_max A p hp hs v (hz v) b hb))
    (primaryParts_max A p hp hs (B v) (hz (B v))) ?_ a ha
  rw [← map_sum, primaryParts_sum, primaryParts_sum]

theorem primaryProjector_commute : Commute A (primaryProjector A p hp hs hA a ha) :=
  primaryProjector_commute_of_commute A p hp hs hA a ha (Commute.refl A)

/-- Left annihilation on the primary summand. -/
theorem primaryProjector_pow_sub :
    (A - a • 1) ^ p.roots.count a * primaryProjector A p hp hs hA a ha = 0 := by
  apply LinearMap.ext
  intro v
  exact LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp
    (primaryProjector_mem A p hp hs hA a ha v))

/-- Right annihilation, for use on the source side of a matrix block. -/
theorem primaryProjector_mul_pow_sub :
    primaryProjector A p hp hs hA a ha * (A - a • 1) ^ p.roots.count a = 0 := by
  have h := (primaryProjector_commute A p hp hs hA a ha).symm
  have h' := h.sub_right (Algebra.commute_algebraMap_right a _)
  rw [Algebra.algebraMap_eq_smul_one] at h'
  rw [(h'.pow_right _).eq, primaryProjector_pow_sub]

/-- Action on each full generalized eigenspace. -/
theorem primaryProjector_on_primary {b : L} (hb : b ∈ p.roots.toFinset)
    {v : V} (hv : v ∈ A.maxGenEigenspace b) :
    primaryProjector A p hp hs hA a ha v = if b = a then v else 0 := by
  have h := classProjector_on_primary A p hp hs hA {a} (Finset.singleton_subset_iff.mpr ha) hb hv
  simp only [classProjector_apply, Finset.sum_singleton, Finset.mem_singleton] at h
  exact h

theorem primaryProjector_idempotent :
    primaryProjector A p hp hs hA a ha * primaryProjector A p hp hs hA a ha =
      primaryProjector A p hp hs hA a ha := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply, primaryProjector_on_primary A p hp hs hA a ha ha
    (A.genEigenspace_le_maximal a _ (primaryProjector_mem A p hp hs hA a ha v)), ite_eq_left rfl]

theorem primaryProjector_orthogonal (b : L) (hb : b ∈ p.roots.toFinset) (hne : a ≠ b) :
    primaryProjector A p hp hs hA a ha * primaryProjector A p hp hs hA b hb = 0 := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply, primaryProjector_on_primary A p hp hs hA a ha hb
    (A.genEigenspace_le_maximal b _ (primaryProjector_mem A p hp hs hA b hb v)),
    ite_eq_right hne.symm, LinearMap.zero_apply]

end Skolem

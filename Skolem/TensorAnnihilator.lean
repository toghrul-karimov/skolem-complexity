import Mathlib

/-!
For a rational operator and a vector killed by a power of its period difference,
the tensor square has the same period with at most doubled exponent. The
least-degree relation on its initial state gives a small annihilator even
when other vectors have non-torsion spectra.
-/

namespace Skolem
open Polynomial
open scoped TensorProduct
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Difference rule on simple tensors, with independent nilpotence indices. -/
theorem tensor_difference_nilpotent (T : Module.End ℚ V) (x y : V) (e f : ℕ)
    (hx : ((T - 1) ^ e) x = 0) (hy : ((T - 1) ^ f) y = 0) :
    ((TensorProduct.map T T - 1) ^ (e + f)) (x ⊗ₜ[ℚ] y) = 0 := by
  induction e generalizing x y f with
  | zero =>
    simp only [pow_zero, Module.End.one_apply] at hx
    simp [hx]
  | succ e ihe =>
    induction f generalizing y with
    | zero =>
      simp only [pow_zero, Module.End.one_apply] at hy
      simp [hy]
    | succ f ihf =>
      have hxy : (TensorProduct.map T T - 1) (x ⊗ₜ[ℚ] y) =
          ((T - 1) x ⊗ₜ[ℚ] T y) + (x ⊗ₜ[ℚ] (T - 1) y) := by
        simp only [LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      have hTy : ((T - 1) ^ (f+1)) (T y) = 0 := by
        have hcom : Commute (T - 1) T := (Commute.refl T).sub_left (Commute.one_left _)
        rw [← Module.End.mul_apply, (hcom.pow_left (f+1)).eq, Module.End.mul_apply, hy, map_zero]
      rw [pow_succ, Module.End.mul_apply] at hx hy
      rw [← Nat.add_assoc, pow_succ, Module.End.mul_apply, hxy, map_add, ihf _ hy, add_zero,
        show e + 1 + f = e + (f+1) by omega]
      exact ihe _ _ _ hx hTy

/-- Rational quadratic output as a linear functional of the tensor state. -/
def tensorRead {ι : Type} [Fintype ι] (f : ι → V →ₗ[ℚ] ℚ) :
    V ⊗[ℚ] V →ₗ[ℚ] ℚ :=
  ∑ i, (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map (f i) (f i))

theorem tensorRead_pow {ι : Type} [Fintype ι] (f : ι → V →ₗ[ℚ] ℚ) (T : Module.End ℚ V)
    (x : V) (n : ℕ) :
    tensorRead f ((TensorProduct.map T T ^ n) (x ⊗ₜ[ℚ] x)) = ∑ i, (f i ((T ^ n) x)) ^ 2 := by
  simp [tensorRead, TensorProduct.map_pow, LinearMap.sum_apply, sq]

variable [FiniteDimensional ℚ V]

/-- The first polynomial relation on the orbit, normalized to be monic,
divides every other relation. Its construction is independent of the period. -/
theorem least_vector_annihilator (T : Module.End ℚ V) (x : V) :
    ∃ r : ℚ[X], r.Monic ∧ aeval T r x = 0 ∧ r.natDegree ≤ Module.finrank ℚ V ∧
      ∀ p : ℚ[X], aeval T p x = 0 → r ∣ p := by
  classical
  have hex : ∃ n : ℕ, ∃ q : ℚ[X], q ≠ 0 ∧ aeval T q x = 0 ∧ q.natDegree = n :=
    ⟨_, T.charpoly, T.charpoly_monic.ne_zero,
      by rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply], rfl⟩
  obtain ⟨q, hq, hx, hdeg⟩ := Nat.find_spec hex
  let r := q * C q.leadingCoeff⁻¹
  have hr : r.Monic := monic_mul_leadingCoeff_inv hq
  have hxr : aeval T r x = 0 := by
    unfold r
    rw [mul_comm, map_mul, Module.End.mul_apply, hx, map_zero]
  have hmin : r.natDegree ≤ Nat.find hex :=
    (natDegree_mul_C_le _ _).trans_eq hdeg
  refine ⟨r, hr, hxr, hmin.trans ?_, ?_⟩
  · exact Nat.find_min' hex ⟨T.charpoly, T.charpoly_monic.ne_zero,
      by rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply], T.charpoly_natDegree⟩
  · intro p hp
    rw [← modByMonic_eq_zero_iff_dvd hr]
    by_contra hn
    have hlt := natDegree_lt_natDegree hn (degree_modByMonic_lt p hr)
    refine hlt.not_ge (hmin.trans (Nat.find_min' hex ⟨p %ₘ r, hn, ?_, rfl⟩))
    rw [modByMonic_eq_sub_mul_div, mul_comm, map_sub, map_mul, LinearMap.sub_apply,
      Module.End.mul_apply, hxr, hp, map_zero, sub_zero]

/-- A positive-degree annihilator bounded by the ambient dimension. If the
least annihilator is constant the vector is zero, so we take X - 1. -/
theorem bounded_vector_annihilator (T : Module.End ℚ V) (x : V) (p : ℚ[X])
    (hV : 0 < Module.finrank ℚ V) (hp : aeval T p x = 0) (h1 : p.IsRoot 1) :
    ∃ r : ℚ[X], r.Monic ∧ 0 < r.natDegree ∧ r.natDegree ≤ Module.finrank ℚ V ∧
      r ∣ p ∧ aeval T r x = 0 := by
  obtain ⟨r, hr, hrx, hrdeg, hrd⟩ := least_vector_annihilator T x
  by_cases h : r = 1
  · rw [h, map_one, Module.End.one_apply] at hrx
    exact ⟨X - C 1, monic_X_sub_C 1, by rw [natDegree_X_sub_C]; decide,
      by rw [natDegree_X_sub_C]; exact hV, dvd_iff_isRoot.mpr h1,
      by rw [hrx, map_zero]⟩
  · exact ⟨r, hr, hr.natDegree_pos.mpr h, hrdeg, hrd p hp, hrx⟩

/-- A low-degree annihilator of the tensor state with all roots of order dividing P. -/
theorem torsion_tensor_annihilator (T : Module.End ℚ V) (x : V) (P b : ℕ)
    (hV : 0 < Module.finrank ℚ V) (hb : 0 < b) (h : ((T ^ P - 1)^b) x = 0) :
    ∃ r : ℚ[X], r.Monic ∧ 0 < r.natDegree ∧ r.natDegree ≤ Module.finrank ℚ V ^ 2 ∧
      r ∣ (X ^ P - 1) ^ (2 * b) ∧ aeval (TensorProduct.map T T) r (x ⊗ₜ[ℚ] x) = 0 := by
  rw [sq, ← Module.finrank_tensorProduct]
  apply bounded_vector_annihilator
  · rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos hV hV
  · rw [map_pow, map_sub, map_pow, aeval_X, map_one, TensorProduct.map_pow, two_mul]
    exact tensor_difference_nilpotent _ x x b b h h
  · simp [IsRoot.def, hb.ne']

end
end Skolem

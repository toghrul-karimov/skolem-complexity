import Skolem.ConfluentMatrix

namespace Skolem
open Polynomial
variable {F : Type} [Field F]

/-- A sequence killed by the m-th power of the shifted difference is
determined by its first m values. -/
private theorem shift_sub_pow_unique {m : ℕ} {a : F} {w : ℕ → F}
    (hw : ((seqShift F - a • 1) ^ m) w = 0) (h0 : ∀ i < m, w i = 0) : w = 0 := by
  induction m generalizing w with
  | zero => simpa using hw
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply] at hw
    have h : (seqShift F - a • 1) w = 0 := by
      apply ih hw
      intro i hi
      change w (i + 1) - a * w i = 0
      rw [h0 _ (Nat.succ_lt_succ hi), h0 _ (Nat.lt_succ_of_lt hi), mul_zero, sub_zero]
    funext n
    change w n = 0
    induction n with
    | zero => exact h0 0 (Nat.succ_pos _)
    | succ n hn =>
      have he := congrFun h n
      change w (n + 1) - a * w n = 0 at he
      simpa [hn] using he

/-- Each generalized eigenvector for a nonzero root is an exponential
times a polynomial of degree less than the multiplicity. -/
theorem genEigenspace_expansion [CharZero F] {m : ℕ} {a : F} (ha : a ≠ 0)
    {w : ℕ → F} (hw : w ∈ (seqShift F).genEigenspace a m) :
    ∃ c : Fin m → F, ∀ n : ℕ, w n = ∑ q : Fin m, c q * ((n : F) ^ (q : ℕ) * a ^ n) := by
  have hinj : Function.Injective (fun i : Fin m => (i.val : F)) :=
    fun _ _ he => Fin.ext (Nat.cast_injective he)
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj).isUnit)
  obtain ⟨c, hc⟩ := hsurj (fun i => w i / a ^ (i : ℕ))
  let t (q : Fin m) (n : ℕ) := (n : F) ^ (q : ℕ) * a ^ n
  let v := ∑ q, c q • t q
  have hv (n : ℕ) : v n = ∑ q : Fin m, c q * ((n : F) ^ (q : ℕ) * a ^ n) := by
    simp [v, t, Finset.sum_apply]
  have hwt (q : Fin m) : ((seqShift F - a • 1) ^ m) (t q) = 0 := by
    have hq : (X ^ (q : ℕ) : F[X]).natDegree < m := by simp
    funext n
    have h := seqShift_sub_pow_poly_mul_pow (X ^ (q : ℕ) : F[X]) a m n
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hq] at h
    simpa [t] using h
  have he : w - v = 0 := by
    apply shift_sub_pow_unique (a := a) (m := m)
    · rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hw
      simp only [map_sub, hw, v, map_sum, map_smul, hwt, smul_zero,
        Finset.sum_const_zero, sub_zero]
    · intro i hi
      have h := congrFun hc ⟨i, hi⟩
      change ∑ q : Fin m, (i : F) ^ (q : ℕ) * c q = w i / a ^ i at h
      rw [Pi.sub_apply, sub_eq_zero, hv, ← (eq_div_iff (pow_ne_zero i ha)).mp h, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
  exact ⟨c, fun n => (congrFun (sub_eq_zero.mp he) n).trans (hv n)⟩

open scoped Classical
noncomputable section

/-- A single coefficient vector works simultaneously for the full initial
system and for the subsum on every subset of roots at every later index. -/
theorem confluent_expansion [CharZero F] {N : ℕ} (p : F[X]) (e : Fin N ≃ RootColumns p)
    (h0 : ∀ a ∈ p.roots.toFinset, a ≠ 0) (f : F → ℕ → F)
    (hf : ∀ a ∈ p.roots.toFinset, f a ∈ (seqShift F).genEigenspace a (p.roots.count a)) :
    ∃ c : Fin N → F, ∀ C ⊆ p.roots.toFinset, ∀ n : ℕ,
      ∑ a ∈ C, f a n =
        ∑ i : Fin N with (e i).1.val ∈ C, c i * ((n : F) ^ (e i).2.val * (e i).1.val ^ n) := by
  have hex (a : ↥p.roots.toFinset) :=
    genEigenspace_expansion (h0 a a.property) (hf a a.property)
  choose b hb using hex
  refine ⟨fun i => b (e i).1 (e i).2, ?_⟩
  intro C hC n
  let g (x : RootColumns p) : F :=
    if x.1.val ∈ C then b x.1 x.2 * ((n : F) ^ x.2.val * x.1.val ^ n) else 0
  have hs : ∑ a ∈ C, f a n = ∑ a : ↥p.roots.toFinset, if a.val ∈ C then f a n else 0 := by
    rw [Finset.sum_coe_sort _ (fun a => if a ∈ C then f a n else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hC]
  rw [hs, Finset.sum_filter]
  change _ = ∑ i, g (e i)
  rw [e.sum_comp g, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.val ∈ C
  · simpa [g, ha] using hb a n
  · simp [g, ha]

end
end Skolem

import Mathlib

/-!
Field discriminant estimates from integral rational bases. The determinant
estimate applies AM–GM to the eigenvalues of the Gram matrix.
-/

namespace Skolem
open Module NumberField

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An integral rational basis has discriminant equal to the field discriminant
times the square of a nonzero integer. -/
theorem discr_eq_int_sq_mul (v : Basis ι ℚ K) (hi : ∀ i, IsIntegral ℤ (v i)) :
    ∃ r : ℤ, r ≠ 0 ∧ Algebra.discr ℚ v = (r : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
  let e := (integralBasis K).indexEquiv v
  let b := (integralBasis K).reindex e
  have hint : IsIntegral ℤ (b.toMatrix v).det := by
    refine IsIntegral.det fun i j => ?_
    let x : 𝓞 K := ⟨v j, hi j⟩
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply]
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) (e.symm i))
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have h : Algebra.discr ℚ v = (r : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    rw [← b.toMatrix_map_vecMul v, Algebra.discr_of_matrix_vecMul, ← hr, coe_discr]
    simp [b]
  refine ⟨r, ?_, h⟩
  intro hr0
  exact Algebra.discr_not_zero_of_basis ℚ v (by simpa [hr0] using h)

/-- The absolute field discriminant is bounded by the absolute discriminant
of any integral rational basis. -/
theorem abs_discr_le_norm_discr (v : Basis ι ℚ K) (hi : ∀ i, IsIntegral ℤ (v i)) :
    |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ v : ℝ)| := by
  obtain ⟨r, hr, h⟩ := discr_eq_int_sq_mul v hi
  rw [h, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_intCast, abs_mul, abs_pow]
  have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr1)

open Matrix
open scoped ComplexOrder

/-- Hadamard's bound for a complex matrix with uniformly bounded entries,
in the squared form used to bound the discriminant. -/
theorem norm_det_sq_le_of_entry_bound {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ)
    {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ^ 2 ≤ ((d : ℝ) * B ^ 2) ^ d := by
  have hp := posSemidef_conjTranspose_mul_self A
  let t := hp.isHermitian.eigenvalues
  have ht (i : Fin d) : 0 ≤ t i := hp.eigenvalues_nonneg i
  have hdet : ‖A.det‖ ^ 2 = ∏ i, t i := by
    have H := hp.isHermitian.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul'] at H
    apply Complex.ofReal_injective
    push_cast
    exact H
  have htrace : ∑ i, t i = ∑ i, ∑ j, ‖A j i‖ ^ 2 := by
    have H := hp.isHermitian.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      Complex.conj_mul'] at H
    apply Complex.ofReal_injective
    push_cast
    exact H.symm
  have hsum : ∑ i, t i ≤ (d : ℝ) * ((d : ℝ) * B ^ 2) := by
    rw [htrace]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h j i) 2)
  have hg := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin d => (1 : ℝ)) t
    (by simp) (by simpa using hd) (fun i _ => ht i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hg
  have hgm := hg.trans ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ (d : ℝ)]))
  have hprod := Finset.prod_nonneg (s := Finset.univ) (fun i _ => ht i)
  rw [hdet, ← Real.rpow_inv_natCast_pow hprod hd.ne']
  exact pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hgm _

/-- An integral rational basis with all conjugates of modulus at most exp H
gives the bound d (log d + 2 H) for the log absolute field discriminant. -/
theorem log_discr_le_of_basis (v : Basis (Fin (finrank ℚ K)) ℚ K)
    (hi : ∀ i, IsIntegral ℤ (v i)) {H : ℝ} (hb : ∀ i (σ : K →ₐ[ℚ] ℂ), ‖σ (v i)‖ ≤ Real.exp H) :
    Real.log |(NumberField.discr K : ℝ)| ≤
      (finrank ℚ K : ℝ) * (Real.log (finrank ℚ K) + 2 * H) := by
  let d := finrank ℚ K
  have hd : 0 < d := finrank_pos
  let e : Fin d ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    ((Fintype.card_fin d).trans (AlgHom.card ℚ K ℂ).symm)
  let A := Algebra.embeddingsMatrixReindex ℚ ℂ v e
  have hdet : |(Algebra.discr ℚ v : ℝ)| = ‖A.det‖ ^ 2 := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ v e
    rw [← norm_pow, ← show algebraMap ℚ ℂ (Algebra.discr ℚ v) = A.det ^ 2 from h]
    simp
  have hdis : |(NumberField.discr K : ℝ)| ≤ ((d : ℝ) * Real.exp H ^ 2) ^ d := by
    refine (abs_discr_le_norm_discr v hi).trans (hdet.le.trans ?_)
    exact norm_det_sq_le_of_entry_bound hd A (fun i j => hb i (e j))
  have hpos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  refine (Real.log_le_log hpos hdis).trans_eq ?_
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  norm_num [d]

end Skolem

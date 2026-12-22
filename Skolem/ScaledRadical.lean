import Skolem.RadicalNorm
import Skolem.WeakManyTermAbc

/-!
Compare the exact project 11 radical with the field norm of a single
algebraic integer. No minimality or zero-sum hypothesis is needed here.
-/

namespace Skolem
open NumberField Arithmetic.Roth.Subspace

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

/-- An integral witness that is a nonunit wherever two valuations differ
bounds the unnormalised logarithmic radical. -/
theorem radical_le_log_norm (y : Fin (r + 1) → K) (g : K) (hi : IsIntegral ℤ g)
    (hg : g ≠ 0) (hs : ∀ v : FinitePlace K, (∃ i j, v (y i) ≠ v (y j)) → v g < 1) :
    (Module.finrank ℚ K : ℝ) * logRadical y ≤ Real.log |(Algebra.norm ℚ g : ℝ)| := by
  classical
  rw [logRadical, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  refine le_trans ?_ (finsum_log_absNorm_le g hi hg)
  refine finsum_le_finsum ?_ ?_ ?_
  · apply (finite_lt_one hg).subset
    intro v hv
    apply hs v
    exact of_not_not fun h => hv (ite_eq_right h)
  · apply (finite_lt_one hg).subset
    intro v hv
    exact of_not_not fun h => hv (ite_eq_right h)
  · intro v
    by_cases h : ∃ i j, v (y i) ≠ v (y j)
    · simp [h, hs v h]
    · have hN : 1 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      simp only [h, ↓reduceIte]
      split
      · exact Real.log_nonneg hN.le
      · exact le_rfl

/-- Each base divides c, so the product defining g contains no powers bᵢ^tᵢ. -/
theorem radical_bound_of_scaled (c : ℤ) (hc : c ≠ 0)
    (a b : Fin (r + 1) → K) (t : Fin (r + 1) → ℕ)
    (ha : ∀ i, IsIntegral ℤ (a i)) (hna : ∀ i, a i ≠ 0)
    (hb : ∀ i, IsIntegral ℤ (b i)) (hdiv : ∀ i, ∃ z : K, IsIntegral ℤ z ∧ (c : K) = b i * z) :
    let g := (c : K) * ∏ i, a i
    let y := fun i => a i * b i ^ t i
    IsIntegral ℤ g ∧ g ≠ 0 ∧
    (Module.finrank ℚ K : ℝ) * logRadical y ≤ Real.log |(Algebra.norm ℚ g : ℝ)| ∧
    Real.log |(Algebra.norm ℚ g : ℝ)| ≤ (Module.finrank ℚ K : ℝ) *
      (Real.log |(c : ℝ)| + ∑ i, Height.logHeight₁ (a i) / (Module.finrank ℚ K : ℝ)) := by
  intro g y
  have hi : IsIntegral ℤ g := (isIntegral_intCast c).mul (IsIntegral.prod a fun i _ => ha i)
  have hg : g ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr fun i _ => hna i)
  refine ⟨hi, hg, radical_le_log_norm y g hi hg ?_, log_norm_mul_prod_le c hc a hna⟩
  rintro v ⟨i, j, hij⟩
  apply lt_of_le_of_ne (finitePlace_le_one v hi)
  intro hvg
  have hv := scaled_local_unit v (c : K) a b t (isIntegral_intCast c) ha hb hdiv hvg
  exact hij ((hv i).trans (hv j).symm)

end Skolem

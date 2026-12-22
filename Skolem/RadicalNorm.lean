import Mathlib

/-!
Prime support of a product of scaled terms. Each base divides the same
integer, so the support estimate is independent of every exponent.
-/

namespace Skolem
open NumberField
variable {K : Type} [Field K] [NumberField K]

theorem finitePlace_le_one (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) :
    v x ≤ 1 := by
  rw [← v.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x, hx⟩ : 𝓞 K)

/-- An integral divisor of an element of absolute value one is a local unit. -/
theorem finitePlace_eq_one_of_mul (v : FinitePlace K) {x y : K}
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (h : v (x * y) = 1) :
    v x = 1 := by
  apply (finitePlace_le_one v hx).antisymm
  rw [map_mul] at h
  have hn : 0 ≤ v x := by rw [← v.norm_embedding_eq]; exact norm_nonneg _
  exact h.ge.trans (mul_le_of_le_one_right hn (finitePlace_le_one v hy))

/-- If the finite place does not divide c times the product of the
coefficients, every aᵢ bᵢ^tᵢ has absolute value one there. -/
theorem scaled_local_unit {ι : Type} [Fintype ι] (v : FinitePlace K) (c : K)
    (a b : ι → K) (t : ι → ℕ)
    (hc : IsIntegral ℤ c) (ha : ∀ i, IsIntegral ℤ (a i)) (hb : ∀ i, IsIntegral ℤ (b i))
    (hdiv : ∀ i, ∃ z : K, IsIntegral ℤ z ∧ c = b i * z)
    (hv : v (c * ∏ j, a j) = 1) (i : ι) :
    v (a i * b i ^ t i) = 1 := by
  classical
  have hvc := finitePlace_eq_one_of_mul v hc (IsIntegral.prod a fun j _ => ha j) hv
  obtain ⟨z, hz, he⟩ := hdiv i
  rw [he] at hvc
  have hvb := finitePlace_eq_one_of_mul v (hb i) hz hvc
  have hva : v (a i) = 1 := by
    refine finitePlace_eq_one_of_mul v (ha i)
      (hc.mul (IsIntegral.prod (s := Finset.univ.erase i) a fun j _ => ha j)) ?_
    rw [mul_left_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    exact hv
  rw [map_mul, map_pow, hva, hvb, one_pow, one_mul]

theorem finite_lt_one {g : K} (hg : g ≠ 0) : {v : FinitePlace K | v g < 1}.Finite :=
  (FinitePlace.hasFiniteMulSupport hg).subset (fun _ hv => ne_of_lt hv)

/-- Finite places take nonzero values in the integral powers of the prime norm. -/
private theorem finitePlace_zpow {g : K} (hg : g ≠ 0) (v : FinitePlace K) :
    ∃ n : ℤ, v g = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n := by
  have hn := (v.maximalIdeal.valuation K).ne_zero_iff.mpr hg
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hn]
  exact ⟨_, by push_cast; rfl⟩

private theorem finitePlace_log_le {g : K} (hi : IsIntegral ℤ g) (hg : g ≠ 0)
    (v : FinitePlace K) :
    (if v g < 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
      ≤ -Real.log (v g) := by
  have hle := finitePlace_le_one v hi
  split
  next h =>
    obtain ⟨n, hn⟩ := finitePlace_zpow hg v
    have hN : 1 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hneg : n < 0 := by
      by_contra! h'
      exact h.not_ge (le_trans (one_le_zpow₀ hN.le h') hn.ge)
    rw [hn, Real.log_zpow, ← neg_mul]
    exact le_mul_of_one_le_left (Real.log_nonneg hN.le)
      (by exact_mod_cast (show 1 ≤ -n by omega))
  next h => simp [le_antisymm hle (not_lt.mp h)]

/-- At each prime where the integer g is small, the prime norm occurs at least
once in the absolute norm of g. Summing uses the finite-place product formula. -/
theorem finsum_log_absNorm_le (g : K) (hi : IsIntegral ℤ g) (hg : g ≠ 0) :
    (∑ᶠ v : FinitePlace K, if v g < 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
      else 0) ≤ Real.log |(Algebra.norm ℚ g : ℝ)| := by
  calc
    _ ≤ ∑ᶠ v : FinitePlace K, -Real.log (v g) := by
      refine finsum_le_finsum ?_ ?_ (finitePlace_log_le hi hg)
      · apply (finite_lt_one hg).subset
        intro v hv
        by_contra h
        exact hv (ite_eq_right h)
      · apply (FinitePlace.hasFiniteMulSupport hg).subset
        intro v hv he
        exact hv (by simp [show v g = 1 from he])
    _ = _ := by
      rw [finsum_neg_distrib, ← Real.log_finprod (f := fun v : FinitePlace K => v g)
        (fun _ => FinitePlace.pos_iff.mpr hg), FinitePlace.prod_eq_inv_abs_norm hg]
      simp

/-- The infinite part of the product formula is bounded by the relative
logarithmic height, with no integrality assumption on the argument. -/
theorem log_norm_le_logHeight {x : K} (hx : x ≠ 0) :
    Real.log |(Algebra.norm ℚ x : ℝ)| ≤ Height.logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    Real.log_prod (fun w _ => pow_ne_zero _ ((map_ne_zero w).mpr hx)),
    NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum ?_) (finsum_nonneg fun _ => Real.posLog_nonneg)
  intro w _
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (le_sup_right : Real.log (w x) ≤ Real.posLog (w x))
    (Nat.cast_nonneg _)

/-- Upper bound for the unnormalised log norm of the radical witness. -/
theorem log_norm_mul_prod_le {ι : Type} [Fintype ι] (c : ℤ) (hc : c ≠ 0)
    (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    Real.log |(Algebra.norm ℚ ((c : K) * ∏ i, a i) : ℝ)| ≤
      (Module.finrank ℚ K : ℝ) *
        (Real.log |(c : ℝ)| + ∑ i, Height.logHeight₁ (a i) / (Module.finrank ℚ K : ℝ)) := by
  have hp : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  have hc' : (Algebra.norm ℚ (c : K) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (Int.cast_ne_zero.mpr hc))
  have hp' : (Algebra.norm ℚ (∏ i, a i) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hp)
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [map_mul, Rat.cast_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr hc') (abs_ne_zero.mpr hp'),
    ← map_intCast (algebraMap ℚ K) c, Algebra.norm_algebraMap, Rat.cast_pow, Rat.cast_intCast,
    abs_pow, Real.log_pow, mul_add, ← Finset.sum_div, mul_div_cancel₀ _ hd]
  exact add_le_add_right ((log_norm_le_logHeight hp).trans
    (Height.logHeight₁_prod_le Finset.univ a)) _

end Skolem

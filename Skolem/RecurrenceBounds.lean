import Skolem.ClassDescent

/-!
Input parameters for the exceptional-zero bound. All sizes and class counts
refer to the recurrence as supplied, even if its order is not minimal.
-/

namespace Skolem

/-- The ceiling of log₂(1 + n), including the value 0 at n = 0. -/
def nu (n : ℕ) : ℕ := Nat.clog 2 (n + 1)

theorem nu_eq_log_add_one {n : ℕ} (hn : 0 < n) : nu n = Nat.log 2 n + 1 := by
  apply Nat.le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (Nat.lt_succ_of_le (Nat.pow_log_le_self _ hn.ne'))

theorem add_one_le_exp_nu (n : ℕ) : (n : ℝ) + 1 ≤ Real.exp (nu n) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ (2 : ℝ) ^ nu n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
    _ ≤ Real.exp 1 ^ nu n := pow_le_pow_left₀ (by norm_num) h2 _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

theorem log_add_one_le_nu (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ nu n :=
  (Real.log_le_iff_le_exp (by positivity)).mpr (add_one_le_exp_nu n)

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ)

/-- The maximum M of 2 and the absolute values of all coefficients and initial data. -/
def lrsMagnitude : ℕ :=
  max 2 (Finset.univ.sup fun i : Fin E.order => max (E.coeffs i).natAbs (u i).natAbs)

theorem coeff_le_lrsMagnitude (i : Fin E.order) :
    (E.coeffs i).natAbs ≤ lrsMagnitude E u :=
  (le_max_left _ (u i).natAbs).trans ((Finset.le_sup (f := fun j : Fin E.order =>
    max (E.coeffs j).natAbs (u j).natAbs) (Finset.mem_univ i)).trans (le_max_right _ _))

theorem initial_le_lrsMagnitude (i : Fin E.order) :
    (u i).natAbs ≤ lrsMagnitude E u :=
  (le_max_right (E.coeffs i).natAbs _).trans ((Finset.le_sup (f := fun j : Fin E.order =>
    max (E.coeffs j).natAbs (u j).natAbs) (Finset.mem_univ i)).trans (le_max_right _ _))

/-- The size parameter L of the height estimates. -/
def lrsSize : ℕ := E.order + 2 + nu (lrsMagnitude E u)

theorem lrsRoots_card_le : (lrsRoots E).card ≤ E.order := by
  classical
  refine ((lrsPolynomial E).roots.toFinset_card_le.trans (lrsPolynomial E).card_roots').trans_eq ?_
  rw [lrsPolynomial, E.charPoly_monic.natDegree_map,
    Polynomial.natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]

end Skolem

namespace Skolem
open Polynomial
open scoped Classical NNReal

variable {F : Type} [Field F]

/-- Every characteristic root of the supplied integer recurrence is integral. -/
theorem charRoot_integral (E : LinearRecurrence ℤ) {a : F}
    (ha : a ∈ (E.charPoly.map (Int.castRingHom F)).roots.toFinset) :
    IsIntegral ℤ a := by
  rw [Multiset.mem_toFinset, mem_roots (E.charPoly_monic.map _).ne_zero,
    IsRoot.def, eval_map] at ha
  exact ⟨E.charPoly, E.charPoly_monic, ha⟩

private theorem charPoly_coeff_lt_order (E : LinearRecurrence ℤ) (i : ℕ) (hi : i < E.order) :
    E.charPoly.coeff i = -E.coeffs ⟨i, hi⟩ := by
  rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial, ite_eq_right hi.ne',
    finsetSum_coeff, Finset.sum_eq_single (⟨i, hi⟩ : Fin E.order)]
  · simp
  · intro j _ hj
    exact (coeff_monomial).trans (ite_eq_right (fun h => hj (Fin.ext h)))
  · simp

/-- Uniform Cauchy bound for the images of roots under all complex embeddings. -/
theorem charRoot_norm_le (E : LinearRecurrence ℤ) {a : F}
    (ha : a ∈ (E.charPoly.map (Int.castRingHom F)).roots.toFinset) (σ : F →+* ℂ)
    {M : ℕ} (hM : ∀ i, (E.coeffs i).natAbs ≤ M) :
    ‖σ a‖ ≤ (M : ℝ) + 1 := by
  rw [Multiset.mem_toFinset, mem_roots (E.charPoly_monic.map _).ne_zero] at ha
  have hr := ha.map (f := σ)
  rw [Polynomial.map_map, show σ.comp (Int.castRingHom F) = Int.castRingHom ℂ from
    Subsingleton.elim _ _] at hr
  have hm := E.charPoly_monic.map (Int.castRingHom ℂ)
  suffices ‖σ a‖₊ ≤ (M : ℝ≥0) + 1 by simpa using NNReal.coe_le_coe.mpr this
  refine (hr.norm_lt_cauchyBound hm.ne_zero).le.trans ?_
  rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, E.charPoly_monic.natDegree_map,
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]
  refine add_le_add_left (Finset.sup_le ?_) _
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [coeff_map, charPoly_coeff_lt_order E i h, map_neg, nnnorm_neg]
  change ‖(E.coeffs ⟨i, h⟩ : ℂ)‖₊ ≤ (M : ℝ≥0)
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, NNReal.coe_natCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast hM ⟨i, h⟩

end Skolem

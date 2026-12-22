import Skolem.LinearCoefficient
import Skolem.LinearCutoff

/-!
Repeat the radical and class-power arguments with the order-sensitive
coefficient height.  We use the original class field, the original radical
witness and the original separation factor, with no restriction on multiplicities.
-/

namespace Skolem
open NumberField Arithmetic.Roth.Subspace Module
open scoped Classical

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ)

private theorem linear_discriminant :
    let k := (lrsClasses E).card
    let D := k.factorial
    let L := lrsSize E u
    Real.log |(discr (lrsClassField E) : ℝ)| ≤
      ((D * (nu D + 2 * k ^ 2 * E.order * L) : ℕ) : ℝ) := by
  intro k D L
  let d := finrank ℚ (lrsClassField E)
  have hd : 0 < d := finrank_pos
  have hdD : d ≤ D := lrsClassField_finrank_le E
  have hk : k ≤ k ^ 2 := Nat.le_pow (by decide)
  have hlog : Real.log d ≤ (nu D : ℝ) := by
    refine (Real.log_le_log (by positivity : 0 < (d : ℝ)) ?_).trans (log_add_one_le_nu D)
    exact (Nat.cast_le.mpr hdD).trans (le_add_of_nonneg_right zero_le_one)
  refine (lrs_log_discr_le_order E u).trans ?_
  push_cast
  have hkr : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hk
  gcongr

private theorem linear_weight_of_radical {r : ℕ}
    (y : Fin (r + 1) → lrsClassField E) {X : ℝ}
    (hrad : (finrank ℚ (lrsClassField E) : ℝ) * logRadical y ≤
      ((lrsClasses E).card.factorial : ℝ) * (lrsSize E u + (lrsClasses E).card * X)) :
    let k := (lrsClasses E).card
    abcWeight y ≤ (linearBase k E.order (lrsSize E u) : ℝ) + k.factorial * k * X := by
  intro k
  refine (add_le_add (add_le_add_right (linear_discriminant E u) (1 : ℝ)) hrad).trans_eq ?_
  unfold linearBase
  push_cast
  ring

section selection
variable (hu : E.IsSolution u) {r : ℕ}
  (hN : 0 < E.order) (hc : E.coeffs ⟨0,hN⟩ ≠ 0)
include hN hc

theorem linear_selected_height_sum_le (n : ℕ) (I : ClassSelection E r) :
    (∑ i, Height.logHeight₁ (scaledCoeff E u hu (I i).property n) /
      (finrank ℚ (lrsClassField E) : ℝ)) ≤
    (lrsClasses E).card * linearX E.order (lrsSize E u) n := by
  calc
    _ ≤ ∑ _i : Fin (r + 1), linearX E.order (lrsSize E u) n :=
      Finset.sum_le_sum fun i _ => scaledCoeff_height_linear E u hN hc hu (I i).property n
    _ = ((r + 1 : ℕ) : ℝ) * linearX E.order (lrsSize E u) n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (selection_card_le E I))
      (linearX_nonneg _ _ _)

/-- The full radical estimate. It is enough for the selected terms to be
nonzero. They need not sum to zero or satisfy a minimality condition. -/
theorem linear_radical_bound (n : ℕ) (I : ClassSelection E r)
    (hy : ∀ i, scaledTerm E u hu n (I i) ≠ 0) :
    let d := finrank ℚ (lrsClassField E)
    let L := lrsSize E u
    let k := (lrsClasses E).card
    let X := linearX E.order L n
    let y := fun i => scaledTerm E u hu n (I i)
    let g := radicalWitness E u hu hN n I
    IsIntegral ℤ g ∧ g ≠ 0 ∧
    (d : ℝ) * logRadical y ≤ Real.log |(Algebra.norm ℚ g : ℝ)| ∧
    Real.log |(Algebra.norm ℚ g : ℝ)| ≤ (d : ℝ) * (L + k * X) := by
  intro d L k X y g
  let a := fun i => scaledCoeff E u hu (I i).property n
  let b := fun i => classBase E (I i).property
  let t := fun i => n / (I i).val.card
  have he : y = fun i => a i * b i ^ t i :=
    funext fun i => scaledTerm_factor E u hu hN hc n (I i)
  have ha (i) : a i ≠ 0 := left_ne_zero_of_mul (show a i * b i ^ t i ≠ 0 by
    rw [← show y i = _ from congrFun he i]; exact hy i)
  obtain ⟨hi, hg, hlo, hhi⟩ := radical_bound_of_scaled (E.coeffs ⟨0, hN⟩) hc a b t
    (fun i => scaledCoeff_integral E u hu (I i).property hN hc n) ha
    (fun i => classBase_integral E (I i).property)
    (fun i => classBase_dvd_coeff E hN hc (I i).property)
  refine ⟨hi, hg, ?_, hhi.trans ?_⟩
  · rw [he]
    exact hlo
  · exact mul_le_mul_of_nonneg_left (add_le_add (log_first_coeff_le_size E u hN hc)
      (linear_selected_height_sum_le E u hu hN hc n I)) (Nat.cast_nonneg _)

/-- The project 11 weight bound, now with no separate hypothesis on the radical. -/
theorem linear_abcWeight_le (n : ℕ) (I : ClassSelection E r)
    (hy : ∀ i, scaledTerm E u hu n (I i) ≠ 0) :
    let k := (lrsClasses E).card
    let L := lrsSize E u
    abcWeight (fun i => scaledTerm E u hu n (I i)) ≤
      (linearBase k E.order L : ℝ) + k.factorial * k * linearX E.order L n := by
  obtain ⟨_, _, hlo, hhi⟩ := linear_radical_bound E u hu hN hc n I hy
  apply linear_weight_of_radical E u
  exact (hlo.trans hhi).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (lrsClassField_finrank_le E))
    (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (linearX_nonneg _ _ _))))

/-- Apply quantitative weak abc directly to any minimal vanishing selection
of scaled terms, including a selection of two terms. -/
theorem linear_abc_pair_bound (n : ℕ) (I : ClassSelection E r)
    (hr : 1 ≤ r) (hy : ∀ i, scaledTerm E u hu n (I i) ≠ 0)
    (hs : ∑ i, scaledTerm E u hu n (I i) = 0)
    (hm : NoVanishingSubsum (fun i => scaledTerm E u hu n (I i))) (i j : Fin (r + 1)) :
    let k := (lrsClasses E).card
    let D := k.factorial
    let L := lrsSize E u
    let y := fun i => scaledTerm E u hu n (I i)
    ((2 * D * 64 ^ D : ℕ) : ℝ) *
      (Height.logHeight₁ (y i / y j) / (finrank ℚ (lrsClassField E) : ℝ)) ≤
      (abcConstant k D : ℝ) * ((linearBase k E.order L : ℝ) + D * k * linearX E.order L n) := by
  intro k D L y
  exact (weakManyTermAbcSkolem hr (selection_card_le E I) (lrsClassField_finrank_le E)
    y hs hm i j).trans (mul_le_mul_of_nonneg_left (linear_abcWeight_le E u hu hN hc n I hy)
      (Nat.cast_nonneg _))


end selection

/-- Pair estimate for x_C = b_C ^ ⌊n / |C|⌋ with the full separation factor P_D.
The selected classes are precisely those in a minimal vanishing subsum. -/
theorem linear_classPower_pair_bound (E : LinearRecurrence ℤ) (u : ℕ → ℤ)
    (hu : E.IsSolution u) (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
    {r : ℕ} (n : ℕ) (I : ClassSelection E r)
    (hr : 1 ≤ r) (hy : ∀ i, scaledTerm E u hu n (I i) ≠ 0)
    (hs : ∑ i, scaledTerm E u hu n (I i) = 0)
    (hm : NoVanishingSubsum (fun i => scaledTerm E u hu n (I i))) (i j : Fin (r + 1)) :
    let k := (lrsClasses E).card
    let D := k.factorial
    let P := ((2 * D * 64 ^ D : ℕ) : ℝ)
    let L := lrsSize E u
    let X := linearX E.order L n
    let x := fun C : lrsClasses E => classBase E C.property ^ (n / C.val.card)
    P * (Height.logHeight₁ (x (I i) / x (I j)) / (finrank ℚ (lrsClassField E) : ℝ)) ≤
      (abcConstant k D : ℝ) * ((linearBase k E.order L : ℝ) + D * k * X) + 2 * P * X := by
  intro k D P L X x
  have h := remove_coefficients_height (scaledTerm_factor E u hu hN hc n (I i))
    (scaledTerm_factor E u hu hN hc n (I j)) (hy i) (hy j)
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ P from Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add (linear_abc_pair_bound E u hu hN hc n I hr hy hs hm i j) ?_
  rw [mul_comm 2 P, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (scaledCoeff_height_linear E u hN hc hu (I j).property n)
      (scaledCoeff_height_linear E u hN hc hu (I i).property n))
    (Nat.cast_nonneg _)

end Skolem

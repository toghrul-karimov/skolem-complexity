import Skolem.ClassDivisibility
import Skolem.ScaledCoefficientHeight
import Skolem.ScaledRadical
import Skolem.DiscriminantAbc

/-!
The radical and abc weight estimates for any nonempty selection of
distinct, nonvanishing class contributions from an integer recurrence.
-/

namespace Skolem
open NumberField Arithmetic.Roth.Subspace Module
open scoped Classical
noncomputable section

/-- The uniform coefficient height bound X. -/
def coeffHeightBound (L n : ℕ) : ℝ :=
  8 * (L : ℝ) ^ 3 + (L : ℝ) * Real.log ((n : ℝ) + 1)

theorem coeffHeightBound_nonneg (L n : ℕ) : 0 ≤ coeffHeightBound L n := by
  have hn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
  unfold coeffHeightBound
  positivity

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)

/-- Scaled class contribution y_C = Δ² z_C(n) in K. -/
def scaledTerm (n : ℕ) (C : lrsClasses E) : lrsClassField E :=
  (deltaSq E : lrsClassField E) * classTerm E u hu C.property n

/-- A tuple can enumerate the selected classes in any order. -/
abbrev ClassSelection (E : LinearRecurrence ℤ) (r : ℕ) :=
  Fin (r + 1) ↪ ↥(lrsClasses E)

variable {r : ℕ}

theorem selection_card_le (I : ClassSelection E r) : r + 1 ≤ (lrsClasses E).card := by
  simpa using Fintype.card_le_of_injective I I.injective

variable (hN : 0 < E.order)

/-- The witness g = c₀ times the product of the selected coefficients. -/
def radicalWitness (n : ℕ) (I : ClassSelection E r) : lrsClassField E :=
  (E.coeffs ⟨0, hN⟩ : lrsClassField E) * ∏ i, scaledCoeff E u hu (I i).property n

theorem log_first_coeff_le_size (hc : E.coeffs ⟨0, hN⟩ ≠ 0) :
    Real.log |(E.coeffs ⟨0, hN⟩ : ℝ)| ≤ lrsSize E u := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr hc))).mpr
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact (Nat.cast_le.mpr (coeff_le_lrsMagnitude E u _)).trans (lrsMagnitude_le_exp_size E u)

variable (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
include hN hc

theorem scaledTerm_factor (n : ℕ) (C : lrsClasses E) :
    scaledTerm E u hu n C =
      scaledCoeff E u hu C.property n * classBase E C.property ^ (n / C.val.card) :=
  (scaledCoeff_mul_pow E u hu C.property hN hc n).symm

theorem selected_height_sum_le (n : ℕ) (I : ClassSelection E r) :
    (∑ i, Height.logHeight₁ (scaledCoeff E u hu (I i).property n) /
      (finrank ℚ (lrsClassField E) : ℝ)) ≤
    (lrsClasses E).card * coeffHeightBound (lrsSize E u) n := by
  calc
    _ ≤ ∑ _i : Fin (r + 1), coeffHeightBound (lrsSize E u) n :=
      Finset.sum_le_sum fun i _ => scaledCoeff_height E u hN hc hu (I i).property n
    _ = ((r + 1 : ℕ) : ℝ) * coeffHeightBound (lrsSize E u) n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (selection_card_le E I))
      (coeffHeightBound_nonneg _ _)

/-- The full radical estimate. It is enough for the selected terms to be
nonzero. They need not sum to zero or satisfy a minimality condition. -/
theorem lrs_radical_bound (n : ℕ) (I : ClassSelection E r)
    (hy : ∀ i, scaledTerm E u hu n (I i) ≠ 0) :
    let d := finrank ℚ (lrsClassField E)
    let L := lrsSize E u
    let k := (lrsClasses E).card
    let X := coeffHeightBound L n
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
      (selected_height_sum_le E u hu hN hc n I)) (Nat.cast_nonneg _)

/-- The project 11 weight bound, now with no separate hypothesis on the radical. -/
theorem lrs_abcWeight_le (n : ℕ) (I : ClassSelection E r)
    (hy : ∀ i, scaledTerm E u hu n (I i) ≠ 0) :
    let k := (lrsClasses E).card
    let L := lrsSize E u
    abcWeight (fun i => scaledTerm E u hu n (I i)) ≤
      (weightBase k L : ℝ) + k.factorial * k * coeffHeightBound L n := by
  obtain ⟨_, _, hlo, hhi⟩ := lrs_radical_bound E u hu hN hc n I hy
  apply abcWeight_le_of_radical E u
  exact (hlo.trans hhi).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (lrsClassField_finrank_le E))
    (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (coeffHeightBound_nonneg _ _))))

/-- Apply quantitative weak abc directly to any minimal vanishing selection
of scaled terms, including a selection of two terms. -/
theorem lrs_abc_pair_bound (n : ℕ) (I : ClassSelection E r)
    (hr : 1 ≤ r) (hy : ∀ i, scaledTerm E u hu n (I i) ≠ 0)
    (hs : ∑ i, scaledTerm E u hu n (I i) = 0)
    (hm : NoVanishingSubsum (fun i => scaledTerm E u hu n (I i))) (i j : Fin (r + 1)) :
    let k := (lrsClasses E).card
    let D := k.factorial
    let L := lrsSize E u
    let y := fun i => scaledTerm E u hu n (I i)
    ((2 * D * 64 ^ D : ℕ) : ℝ) *
      (Height.logHeight₁ (y i / y j) / (finrank ℚ (lrsClassField E) : ℝ)) ≤
      (abcConstant k D : ℝ) * ((weightBase k L : ℝ) + D * k * coeffHeightBound L n) := by
  intro k D L y
  exact (weakManyTermAbcSkolem hr (selection_card_le E I) (lrsClassField_finrank_le E)
    y hs hm i j).trans (mul_le_mul_of_nonneg_left (lrs_abcWeight_le E u hu hN hc n I hy)
      (Nat.cast_nonneg _))

end
end Skolem

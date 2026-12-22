import Skolem.ClassDiscriminant
import Skolem.RecurrenceBounds

/-!
Absolute discriminant of the class field of an integer linear recurrence.
All estimates use the supplied characteristic polynomial, counting distinct
roots in each class even in the presence of multiple roots.
-/

namespace Skolem
open Module

variable (E : LinearRecurrence ℤ)

/-- A bound depending only on the coefficients, the number of distinct
roots, the number of classes and the actual field degree. -/
theorem lrs_log_discr_le_of_coeff_bound {M : ℕ} (hM : ∀ i, (E.coeffs i).natAbs ≤ M) :
    let d := finrank ℚ (lrsClassField E)
    let k := (lrsClasses E).card
    let m := (lrsRoots E).card
    Real.log |(NumberField.discr (lrsClassField E) : ℝ)| ≤
      (d : ℝ) * (Real.log d + 2 * k * m * Real.log ((M : ℝ) + 1)) := by
  apply classField_log_discr_le (lrsRoots_stable E) (fun _ ha => charRoot_integral E ha)
    (Real.log_nonneg (by simp : (1 : ℝ) ≤ (M : ℝ) + 1))
  intro a ha σ
  rw [Real.exp_log (by positivity)]
  exact charRoot_norm_le E ha σ hM

variable (u : ℕ → ℤ)

/-- Version with the order N and the size parameter L of the paper. -/
theorem lrs_log_discr_le_order :
    let d := finrank ℚ (lrsClassField E)
    let k := (lrsClasses E).card
    let L := lrsSize E u
    Real.log |(NumberField.discr (lrsClassField E) : ℝ)| ≤
      (d : ℝ) * (Real.log d + 2 * k * E.order * L) := by
  refine (lrs_log_discr_le_of_coeff_bound E (coeff_le_lrsMagnitude E u)).trans ?_
  have hL : Real.log ((lrsMagnitude E u : ℝ) + 1) ≤ lrsSize E u :=
    (log_add_one_le_nu _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hm := lrsRoots_card_le E
  gcongr
  exact Real.log_nonneg (by simp)

/-- Uniform in the field degree. A factor k suffices in front of L². -/
theorem lrs_log_discr_le_linear :
    let k := (lrsClasses E).card
    let D := k.factorial
    let L := lrsSize E u
    Real.log |(NumberField.discr (lrsClassField E) : ℝ)| ≤
      ((D * (nu D + 2 * k * L ^ 2) : ℕ) : ℝ) := by
  intro k D L
  let d := finrank ℚ (lrsClassField E)
  have hd : 0 < d := finrank_pos
  have hdD : d ≤ D := lrsClassField_finrank_le E
  have hlog : Real.log d ≤ (nu D : ℝ) := by
    refine (Real.log_le_log (by positivity : 0 < (d : ℝ)) ?_).trans (log_add_one_le_nu D)
    exact (Nat.cast_le.mpr hdD).trans (le_add_of_nonneg_right zero_le_one)
  have hNL : E.order ≤ L := (Nat.le_add_right _ 2).trans (Nat.le_add_right _ _)
  refine (lrs_log_discr_le_order E u).trans ?_
  push_cast
  rw [sq, ← mul_assoc (2 * (k : ℝ))]
  gcongr

/-- The discriminant contribution used in W₀, with D = k! and the
original coefficient 2k². No spectral or initial-data hypotheses are needed. -/
theorem lrs_log_discr_le :
    let k := (lrsClasses E).card
    let D := k.factorial
    let L := lrsSize E u
    Real.log |(NumberField.discr (lrsClassField E) : ℝ)| ≤
      ((D * (nu D + 2 * k ^ 2 * L ^ 2) : ℕ) : ℝ) := by
  intro k D L
  have hk : k ≤ k ^ 2 := by nlinarith
  refine (lrs_log_discr_le_linear E u).trans ?_
  gcongr

end Skolem

import LrsDiscriminant
import WeakManyTermAbc

/-! The discriminant contribution to the weight in the project's abc inequality. -/

namespace Skolem
open Arithmetic.Roth.Subspace ExplicitBounds.SubspaceTheorem NumberField

/-- The constant W₀ in the exceptional-zero proof. -/
def weightBase (k L : ℕ) : ℕ :=
  let D := k.factorial
  1 + D * (nu D + 2 * k ^ 2 * L ^ 2 + L)

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) {r : ℕ}

/-- Only the radical term of the abc weight remains to be estimated. -/
theorem abcWeight_le_discr_bound (y : Fin (r + 1) → lrsClassField E) :
    let k := (lrsClasses E).card
    let D := k.factorial
    let L := lrsSize E u
    abcWeight y ≤ 1 + ((D * (nu D + 2 * k ^ 2 * L ^ 2) : ℕ) : ℝ) +
      (Module.finrank ℚ (lrsClassField E) : ℝ) * logRadical y :=
  add_le_add_left (add_le_add_right (lrs_log_discr_le E u) _) _

/-- Specialise the discriminant estimate to W₀ + D k X, assuming only
the stated estimate on the unnormalised radical contribution. -/
theorem abcWeight_le_of_radical (y : Fin (r + 1) → lrsClassField E) {X : ℝ}
    (hrad : (Module.finrank ℚ (lrsClassField E) : ℝ) * logRadical y ≤
      ((lrsClasses E).card.factorial : ℝ) * (lrsSize E u + (lrsClasses E).card * X)) :
    let k := (lrsClasses E).card
    let L := lrsSize E u
    abcWeight y ≤ (weightBase k L : ℝ) + k.factorial * k * X := by
  intro k L
  refine (abcWeight_le_discr_bound E u y).trans ?_
  refine (add_le_add_right hrad _).trans_eq ?_
  unfold weightBase
  push_cast
  ring

#check abcWeight_le_discr_bound
#check abcWeight_le_of_radical
#print axioms weightBase
#print axioms abcWeight_le_discr_bound
#print axioms abcWeight_le_of_radical
end Skolem

import HeightSeparation
import WeakManyTermAbc

open Arithmetic.Roth.Subspace

namespace Skolem

/-- A direct comparison between any ratio in the minimal zero sum and any
nontorsion field element. The factor 2 D 64^D cancels exactly. -/
theorem weakAbcRelative {K : Type} [Field K] [NumberField K] {k r : ℕ}
    (hr : 1 ≤ r) (hk : r + 1 ≤ k) (hd : Module.finrank ℚ K ≤ k.factorial)
    (y : Fin (r + 1) → K) (hs : ∑ i, y i = 0) (hm : NoVanishingSubsum y)
    (i j : Fin (r + 1)) (β : Kˣ) (hnt : ¬ IsOfFinOrder β) :
    Height.logHeight₁ (y i / y j) / (Module.finrank ℚ K : ℝ) ≤
      (abcConstant k k.factorial : ℝ) * abcWeight y *
        (Height.logHeight₁ (β : K) / (Module.finrank ℚ K : ℝ)) := by
  let P := ((2 * k.factorial * 64 ^ k.factorial : ℕ) : ℝ)
  have hp : 0 < P := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos k)) (by positivity))
  have hc : 0 ≤ (abcConstant k k.factorial : ℝ) * abcWeight y :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_abcWeight y))
  have h := weakManyTermAbcSkolem hr hk hd y hs hm i j
  rw [mul_comm] at h
  refine le_trans ((le_div_iff₀ hp).mpr h) ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (heightSeparation hd β hnt) hc

#print axioms weakAbcRelative
end Skolem

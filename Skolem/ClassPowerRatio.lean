import Skolem.LrsRadical

/-! Removing the scaled coefficients from the pair bound given by weak abc. -/

namespace Skolem
open Arithmetic.Roth.Subspace Module

/-- If y₁ = a x and y₂ = b w are nonzero, removing the coefficients
costs at most the sum of their two absolute heights. -/
theorem remove_coefficients_height {K : Type} [Field K] [NumberField K]
    {a b x w y₁ y₂ : K} (h₁ : y₁ = a * x) (h₂ : y₂ = b * w)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    let h := fun z : K => Height.logHeight₁ z / (finrank ℚ K : ℝ)
    h (x / w) ≤ h (y₁ / y₂) + (h b + h a) := by
  intro h
  have ha := left_ne_zero_of_mul (h₁ ▸ hy₁ : a * x ≠ 0)
  have hb := left_ne_zero_of_mul (h₂ ▸ hy₂ : b * w ≠ 0)
  have he : x / w = (y₁ / y₂) * (b / a) := by
    rw [h₁, h₂, div_mul_div_comm, show a * x * b = a * b * x by ac_rfl,
      show b * w * a = a * b * w by ac_rfl, mul_div_mul_left _ _ (mul_ne_zero ha hb)]
  have hba : Height.logHeight₁ (b / a) ≤ Height.logHeight₁ b + Height.logHeight₁ a := by
    rw [div_eq_mul_inv]
    exact (Height.logHeight₁_mul_le b a⁻¹).trans_eq (by rw [Height.logHeight₁_inv])
  rw [he]
  unfold h
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right
    ((Height.logHeight₁_mul_le _ _).trans (add_le_add_right hba _)) (Nat.cast_nonneg _)

/-- Pair estimate for x_C = b_C ^ ⌊n / |C|⌋ with the full separation factor P_D.
The selected classes are precisely those in a minimal vanishing subsum. -/
theorem lrs_classPower_pair_bound (E : LinearRecurrence ℤ) (u : ℕ → ℤ)
    (hu : E.IsSolution u) (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
    {r : ℕ} (n : ℕ) (I : ClassSelection E r)
    (hr : 1 ≤ r) (hy : ∀ i, scaledTerm E u hu n (I i) ≠ 0)
    (hs : ∑ i, scaledTerm E u hu n (I i) = 0)
    (hm : NoVanishingSubsum (fun i => scaledTerm E u hu n (I i))) (i j : Fin (r + 1)) :
    let k := (lrsClasses E).card
    let D := k.factorial
    let P := ((2 * D * 64 ^ D : ℕ) : ℝ)
    let L := lrsSize E u
    let X := coeffHeightBound L n
    let x := fun C : lrsClasses E => classBase E C.property ^ (n / C.val.card)
    P * (Height.logHeight₁ (x (I i) / x (I j)) / (finrank ℚ (lrsClassField E) : ℝ)) ≤
      (abcConstant k D : ℝ) * ((weightBase k L : ℝ) + D * k * X) + 2 * P * X := by
  intro k D P L X x
  have h := remove_coefficients_height (scaledTerm_factor E u hu hN hc n (I i))
    (scaledTerm_factor E u hu hN hc n (I j)) (hy i) (hy j)
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ P from Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add (lrs_abc_pair_bound E u hu hN hc n I hr hy hs hm i j) ?_
  rw [mul_comm 2 P, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (scaledCoeff_height E u hN hc hu (I j).property n)
      (scaledCoeff_height E u hN hc hu (I i).property n))
    (Nat.cast_nonneg _)

end Skolem

import Skolem.ClassPowerHeight

/-!
For fixed order, keeping the class sizes separate from the input size
gives a linear error term in the estimate for the exceptional index.
-/

namespace Skolem
open Module
open scoped Classical

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ)

/-- The private `remainder_height` argument from `ClassPowerHeight.lean`,
restated here so that class sizes can be bounded by the order. -/
private theorem linear_remainder_height {K : Type} [Field K] [NumberField K]
    (x a b : K) (s t r q : ℕ) {L : ℝ}
    (ha : Height.logHeight₁ a / (finrank ℚ K : ℝ) ≤ s * L)
    (hb : Height.logHeight₁ b / (finrank ℚ K : ℝ) ≤ t * L) :
    Height.logHeight₁ (x ^ (s * t) * (a ^ (t * r) / b ^ (s * q))) / (finrank ℚ K : ℝ) ≤
      (s : ℝ) * t * (Height.logHeight₁ x / (finrank ℚ K : ℝ) + (r + (q : ℝ)) * L) := by
  let d : ℝ := finrank ℚ K
  have he : Height.logHeight₁ (x ^ (s * t) * (a ^ (t * r) / b ^ (s * q))) ≤
      Height.logHeight₁ (x ^ (s * t)) +
        (Height.logHeight₁ (a ^ (t * r)) + Height.logHeight₁ (b ^ (s * q))) := by
    refine (Height.logHeight₁_mul_le _ _).trans (add_le_add le_rfl ?_)
    rw [div_eq_mul_inv]
    exact (Height.logHeight₁_mul_le _ _).trans_eq (by rw [Height.logHeight₁_inv])
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow, Height.logHeight₁_pow] at he
  refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
  calc
    _ = (s : ℝ) * t * (Height.logHeight₁ x / d) +
        ((t : ℝ) * r * (Height.logHeight₁ a / d) +
          (s : ℝ) * q * (Height.logHeight₁ b / d)) := by
      dsimp [d]
      push_cast
      ring
    _ ≤ (s : ℝ) * t * (Height.logHeight₁ x / d) +
        ((t : ℝ) * r * (s * L) + (s : ℝ) * q * (t * L)) :=
      add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
        (mul_le_mul_of_nonneg_left hb (by positivity)))
    _ = _ := by dsimp [d]; ring

/-- Distinct classes give a nontorsion quotient. Height separation in the class
field bounds the index. The two remainders cost at most twice the order times L. -/
theorem index_le_classPower_height_linear (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
    (n : ℕ) (A B : lrsClasses E) (hne : A ≠ B) :
    let D := (lrsClasses E).card.factorial
    let L := lrsSize E u
    let x := fun C : lrsClasses E => classBase E C.property ^ (n / C.val.card)
    (n : ℝ) ≤ ((2 * D * 64 ^ D : ℕ) : ℝ) * (E.order : ℝ) ^ 2 *
      (Height.logHeight₁ (x A / x B) / (finrank ℚ (lrsClassField E) : ℝ) + 2 * (E.order : ℝ) * L) := by
  intro D L x
  obtain ⟨h₀, ht⟩ := classRatio_nontorsion (lrsRoots_ne_zero E hN hc) A.property B.property
    (fun h => hne (Subtype.ext h))
  refine (index_le_scaled_height_pow (lrsClassField_finrank_le E) h₀ ht n).trans ?_
  rw [mul_assoc _ ((E.order : ℝ) ^ 2)]
  erw [classRatio_pow_eq E n A B]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (linear_remainder_height (x A / x B) _ _ A.val.card B.val.card (n % A.val.card)
    (n % B.val.card) (classBase_height E u A) (classBase_height E u B)).trans ?_
  have hcard (C : lrsClasses E) : C.val.card ≤ E.order :=
    (Finset.card_le_card (class_subset C.property)).trans
      (lrsRoots_card_le E)
  have hrem (C : lrsClasses E) : ((n % C.val.card : ℕ) : ℝ) ≤ E.order :=
    Nat.cast_le.mpr ((Nat.mod_lt n (lrsClass_card_pos E C.property)).le.trans (hcard C))
  have hsq : (A.val.card : ℝ) * B.val.card ≤ (E.order : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hcard A) (hcard B)
  have he : (((n % A.val.card : ℕ) : ℝ) + ((n % B.val.card : ℕ) : ℝ)) * L ≤
      2 * (E.order : ℝ) * L := by
    exact (mul_le_mul_of_nonneg_right (add_le_add (hrem A) (hrem B))
      (Nat.cast_nonneg L)).trans_eq (by ring)
  have hh := Height.zero_le_logHeight₁ (x A / x B)
  exact mul_le_mul hsq (add_le_add le_rfl he) (by positivity) (sq_nonneg _)

end Skolem

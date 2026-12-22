import Skolem.ClassHeight
import Skolem.LrsRadical

/-!
Recovering the index from the height of the quotient of two class powers.
The two remainders in division by the class sizes give a uniform error.
-/

namespace Skolem
open Module
open scoped Classical

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ)

/-- The absolute logarithmic height of a class product is at most s_C L. -/
theorem classBase_height (C : lrsClasses E) :
    Height.logHeight₁ (classBase E C.property) / (finrank ℚ (lrsClassField E) : ℝ) ≤
      (C.val.card : ℝ) * lrsSize E u := by
  refine absHeight_le_of_integral (classBase_integral E C.property) (by positivity) ?_
  refine classGenerator_norm_le (S := lrsRoots E) ?_ C
  intro a ha σ
  refine (charRoot_norm_le E ha σ (coeff_le_lrsMagnitude E u)).trans
    ((add_one_le_exp_nu _).trans ?_)
  exact Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_add_left _ _))

/-- The two Euclidean divisions, with the respective cross exponents.
No cancellation or nonvanishing assumption is needed. -/
theorem classRatio_pow_eq (n : ℕ) (A B : lrsClasses E) :
    let s := A.val.card
    let t := B.val.card
    let a := classBase E A.property
    let b := classBase E B.property
    classRatio A.property B.property ^ n =
      (a ^ (n / s) / b ^ (n / t)) ^ (s * t) * (a ^ (t * (n % s)) / b ^ (s * (n % t))) := by
  intro s t a b
  change (a ^ t / b ^ s) ^ n = _
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_add, ← pow_add]
  have h (s t : ℕ) : t * n = n / s * (s * t) + t * (n % s) := by
    calc
      _ = t * (s * (n / s) + n % s) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  rw [h s t, h t s, mul_comm t s]

/-- Height cost of the remainder factors before replacing the class sizes by L. -/
private theorem remainder_height {K : Type} [Field K] [NumberField K]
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
field bounds the index, with a quadratic charge for the two remainders. -/
theorem index_le_classPower_height (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
    (n : ℕ) (A B : lrsClasses E) (hne : A ≠ B) :
    let D := (lrsClasses E).card.factorial
    let L := lrsSize E u
    let x := fun C : lrsClasses E => classBase E C.property ^ (n / C.val.card)
    (n : ℝ) ≤ ((2 * D * 64 ^ D : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (Height.logHeight₁ (x A / x B) / (finrank ℚ (lrsClassField E) : ℝ) + 2 * (L : ℝ) ^ 2) := by
  intro D L x
  obtain ⟨h₀, ht⟩ := classRatio_nontorsion (lrsRoots_ne_zero E hN hc) A.property B.property
    (fun h => hne (Subtype.ext h))
  refine (index_le_scaled_height_pow (lrsClassField_finrank_le E) h₀ ht n).trans ?_
  rw [mul_assoc _ ((L : ℝ) ^ 2)]
  erw [classRatio_pow_eq E n A B]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (remainder_height (x A / x B) _ _ A.val.card B.val.card (n % A.val.card)
    (n % B.val.card) (classBase_height E u A) (classBase_height E u B)).trans ?_
  have hcard (C : lrsClasses E) : C.val.card ≤ L :=
    (Finset.card_le_card (class_subset C.property)).trans
      ((lrsRoots_card_le E).trans (order_le_lrsSize E u))
  have hrem (C : lrsClasses E) : ((n % C.val.card : ℕ) : ℝ) ≤ L :=
    Nat.cast_le.mpr ((Nat.mod_lt n (lrsClass_card_pos E C.property)).le.trans (hcard C))
  have hsq : (A.val.card : ℝ) * B.val.card ≤ (L : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hcard A) (hcard B)
  have he : (((n % A.val.card : ℕ) : ℝ) + ((n % B.val.card : ℕ) : ℝ)) * L ≤
      2 * (L : ℝ) ^ 2 := by
    exact (mul_le_mul_of_nonneg_right (add_le_add (hrem A) (hrem B))
      (Nat.cast_nonneg L)).trans_eq (by ring)
  have hh := Height.zero_le_logHeight₁ (x A / x B)
  exact mul_le_mul hsq (add_le_add le_rfl he) (by positivity) (sq_nonneg _)

end Skolem

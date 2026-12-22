import Mathlib

/-! A uniform quadratic bound for the inverse of Euler's totient. -/

namespace Skolem

/-- Track the stronger odd bound so that the first factor of 2 costs
exactly one factor of 2 in the estimate, regardless of the other primes. -/
private theorem totient_sq_aux (n : ℕ) :
    n ≤ 2 * (Nat.totient n) ^ 2 ∧ (¬2 ∣ n → n ≤ (Nat.totient n) ^ 2) := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    by_cases h : p = 2 ∧ ¬2 ∣ a
    · obtain ⟨rfl, ha⟩ := h
      rw [Nat.totient_mul_of_prime_of_not_dvd hp ha, show 2 - 1 = (1 : ℕ) by decide, one_mul]
      exact ⟨Nat.mul_le_mul_left 2 (ih.2 ha), fun h' => (h' (dvd_mul_right 2 a)).elim⟩
    have hmul : ∃ c : ℕ, Nat.totient (p * a) = c * Nat.totient a ∧ p ≤ c ^ 2 := by
      by_cases ha : p ∣ a
      · exact ⟨p, Nat.totient_mul_of_prime_of_dvd hp ha, Nat.le_pow (by decide)⟩
      · have hne : p ≠ 2 := by rintro rfl; exact h ⟨rfl, ha⟩
        have h3 : 3 ≤ p := by have := hp.two_le; omega
        refine ⟨p - 1, Nat.totient_mul_of_prime_of_not_dvd hp ha, ?_⟩
        rw [sq]
        exact (show p ≤ 2 * (p - 1) by omega).trans
          (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨c, hc, hp'⟩ := hmul
    rw [hc, mul_pow, mul_left_comm 2]
    exact ⟨Nat.mul_le_mul hp' ih.1, fun h' =>
      Nat.mul_le_mul hp' (ih.2 fun hd => h' (dvd_mul_of_dvd_right hd p))⟩

/-- An integer of totient d is at most 2d². This also holds at 0. -/
theorem le_twice_totient_sq (n : ℕ) : n ≤ 2 * (Nat.totient n) ^ 2 :=
  (totient_sq_aux n).1

end Skolem

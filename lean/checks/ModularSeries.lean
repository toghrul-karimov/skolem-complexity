import Mathlib

/-!
# A finite binomial sum modulo a prime power

In the digit search of the SODA 2026 paper, we need a polynomial
that agrees with a subsequence to a prescribed precision. At a natural
argument `n`, the binomial coefficient `n.choose j` is an integer. Thus we
can discard all terms starting at `j = J` when working modulo `p ^ J`.
For the remaining terms, we clear the prime-to-`p` parts of the factorials
with one common multiplier. The resulting polynomial has integer coefficients.
-/

namespace Skolem

open Polynomial

variable {d p : ℕ} [Fact p.Prime]

/-- At each index from `d` onwards the factor `p ^ j` pays for the powers
of `p` in the factorial, leaving at least `d` powers of `p`. -/
private lemma series_factorial_bound (hd : 0 < d) (hp : d + 1 < p)
    {j : ℕ} (hj : d ≤ j) :
    d + padicValNat p j.factorial ≤ j := by
  have hb := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p
    (Nat.ne_of_gt (hd.trans_le hj))
  by_cases hv : padicValNat p j.factorial = 0
  · simpa [hv]
  have h₁ := Nat.mul_le_mul_right (padicValNat p j.factorial)
    (show d + 1 ≤ p - 1 by omega)
  have h₂ := Nat.mul_le_mul_left d (show 1 ≤ padicValNat p j.factorial by omega)
  rw [add_mul, one_mul] at h₁
  omega

/-- Write a factorial as a power of `p` times a unit modulo `p`. -/
private lemma series_factorial_unit (p : ℕ) [Fact p.Prime] (j : ℕ) :
    ∃ u : ℤ, (j.factorial : ℤ) = (p : ℤ) ^ padicValNat p j.factorial * u ∧
      IsCoprime (p : ℤ) u := by
  obtain ⟨u, hu⟩ := pow_padicValNat_dvd (p := p) (n := j.factorial)
  refine ⟨u, by exact_mod_cast hu, ?_⟩
  have hp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by
    simpa using (Fact.out : p.Prime))
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have hu' : p ∣ u := by exact_mod_cast hdvd
  apply pow_succ_padicValNat_not_dvd (p := p) (Nat.factorial_ne_zero j)
  rw [pow_succ]
  exact (mul_dvd_mul_left _ hu').trans (dvd_of_eq hu.symm)

/-- After multiplying by a common unit `U`, the coefficients of the
falling factorials can be divided by `p ^ V` and remain integers.
Those with index at least `d` are still divisible by `p`. -/
private lemma series_coefficients (hd : 0 < d) (hp : d + 1 < p)
    (b : ℕ → ℤ) {h V : ℕ} (hh : ∀ j, (p : ℤ) ^ h ∣ b j)
    (hV : V ≤ h + d - 1) (hdiv : ∀ j < d, (p : ℤ)^V ∣ (p : ℤ)^j * b j)
    (J : ℕ) :
    ∃ U : ℤ, IsCoprime (p : ℤ) U ∧ ∃ c : ℕ → ℤ,
      (∀ j < J, (p : ℤ)^V * j.factorial * c j = U * ((p : ℤ)^j * b j)) ∧
      ∀ j < J, d ≤ j → (p : ℤ) ∣ c j := by
  choose u hu hunit using series_factorial_unit p
  let U := ∏ j ∈ Finset.range J, u j
  refine ⟨U, IsCoprime.prod_right (fun j _ => hunit j), ?_⟩
  have clear (j : ℕ) (hj : j < J) (v : ℕ)
      (hv : (p : ℤ)^(v + padicValNat p j.factorial) ∣ (p : ℤ)^j * b j) :
      (p : ℤ)^v * j.factorial ∣ U * ((p : ℤ)^j * b j) := by
    obtain ⟨a, ha⟩ : u j ∣ U := Finset.dvd_prod_of_mem u (Finset.mem_range.mpr hj)
    obtain ⟨e, he⟩ := hv
    refine ⟨a * e, ?_⟩
    rw [ha, he, hu j, pow_add]
    ring
  have high (j : ℕ) (hj : d ≤ j) :
      (p : ℤ)^(V + 1 + padicValNat p j.factorial) ∣ (p : ℤ)^j * b j := by
    have := series_factorial_bound hd hp hj
    refine dvd_trans (pow_dvd_pow (p : ℤ)
      (show V + 1 + padicValNat p j.factorial ≤ j + h by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (hh j)
  have integral (j : ℕ) (hj : j < J) :
      ∃ c : ℤ, (p : ℤ)^V * j.factorial * c = U * ((p : ℤ)^j * b j) := by
    have dv : (p : ℤ)^(V + padicValNat p j.factorial) ∣ (p : ℤ)^j * b j := by
      by_cases hjd : j < d
      · have hv : padicValNat p j.factorial = 0 := by
          by_cases hj0 : j = 0
          · simp [hj0]
          have hb := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj0
          by_contra hn
          have := Nat.mul_le_mul_left (p - 1)
            (show 1 ≤ padicValNat p j.factorial by omega)
          omega
        simpa [hv] using hdiv j hjd
      · exact dvd_trans (pow_dvd_pow _ (by omega)) (high j (by omega))
    obtain ⟨c, hc⟩ := clear j hj V dv
    exact ⟨c, hc.symm⟩
  choose! c hc using integral
  refine ⟨c, hc, ?_⟩
  intro j hj hjd
  have hp0 : 0 < p := by omega
  have hf := Nat.factorial_pos j
  apply (mul_dvd_mul_iff_left (show (p : ℤ)^V * j.factorial ≠ 0 by positivity)).mp
  rw [hc j hj, mul_right_comm, ← pow_succ]
  exact clear j hj _ (high j hjd)

/-- The binomial transform is triangular with diagonal entries 1.
Thus any common divisor of its outputs divides all the inputs. -/
private lemma series_recover (x : ℕ → ℤ) (m : ℤ)
    (hx : ∀ n : ℕ, m ∣ ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * x j)
    (n : ℕ) : m ∣ x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := hx n
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h
    exact (dvd_add_right (Finset.dvd_sum fun j hj =>
      dvd_mul_of_dvd_right (ih j (Finset.mem_range.mp hj)) _)).mp h

/-- The sums of lengths `n+1` and `J` agree modulo `p ^ J`. When `n < J`,
the extra binomial coefficients in the second sum are all zero. -/
private lemma series_truncate (p J : ℕ) (b : ℕ → ℤ) (n : ℕ) :
    (p : ℤ)^J ∣ (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * ((p : ℤ)^j * b j)) -
      ∑ j ∈ Finset.range J, (n.choose j : ℤ) * ((p : ℤ)^j * b j) := by
  rcases le_total (n+1) J with hn | hn
  · rw [Finset.sum_subset (Finset.range_mono hn) (fun j _ hj => by
      have hnj : n < j := by simp only [Finset.mem_range] at hj; omega
      simp [Nat.choose_eq_zero_of_lt hnj]), sub_self]
    exact dvd_zero _
  · rw [← Finset.sum_range_add_sum_Ico _ hn, add_sub_cancel_left]
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (Finset.mem_Ico.mp hj).1) _) _

/-- If one of the first `d` inputs has exact valuation `V`, a polynomial
representing the scaled sum cannot reduce to the zero polynomial. -/
private lemma series_nonzero {V J : ℕ} (hJ : V < J) (b : ℕ → ℤ)
    (hmin : ∃ j < d, ¬ (p : ℤ)^(V+1) ∣ (p : ℤ)^j * b j)
    (U : ℤ) (hu : IsCoprime (p : ℤ) U) (P : ℤ[X])
    (hcong : ∀ n : ℕ, (p : ℤ)^J ∣ U *
        (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * ((p : ℤ)^j * b j)) -
        (p : ℤ)^V * P.eval (n : ℤ)) :
    P.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hzero
  obtain ⟨j, _, hj⟩ := hmin
  apply hj
  apply series_recover (fun i => (p : ℤ)^i * b i) _ _ j
  intro n
  have heval : (p : ℤ) ∣ P.eval (n : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod p) (P.eval (n : ℤ)) = 0
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hzero, eval_zero]
  apply hu.pow_left.dvd_of_dvd_mul_left
  have hl := dvd_trans (pow_dvd_pow _ (show V+1 ≤ J from hJ)) (hcong n)
  have hr : (p : ℤ)^(V+1) ∣ (p : ℤ)^V * P.eval (n : ℤ) := by
    rw [pow_succ]
    exact mul_dvd_mul_left _ heval
  simpa only [sub_add_cancel] using dvd_add hl hr

/-- For any precision `J > V`, represent the binomial sum modulo `p ^ J`
by `p ^ V * P`, up to a common multiplier `U` coprime to `p`. The polynomial
`P` has degree below `J`. Modulo `p` it is nonzero and has degree below `d`. -/
theorem modular_series_congruence (hd : 0 < d) (hp : d + 1 < p)
    (b : ℕ → ℤ) {h V J : ℕ} (hh : ∀ j, (p : ℤ)^h ∣ b j)
    (hV : V ≤ h + d - 1) (hdiv : ∀ j < d, (p : ℤ)^V ∣ (p : ℤ)^j * b j)
    (hmin : ∃ j < d, ¬ (p : ℤ)^(V+1) ∣ (p : ℤ)^j * b j) (hJ : V < J) :
    ∃ (P : ℤ[X]) (U : ℤ), IsCoprime (p : ℤ) U ∧ P.natDegree < J ∧
      P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (P.map (Int.castRingHom (ZMod p))).natDegree ≤ d-1 ∧
      ∀ n : ℕ, (p : ℤ)^J ∣ U *
        (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * ((p : ℤ)^j * b j)) -
        (p : ℤ)^V * P.eval (n : ℤ) := by
  obtain ⟨U, hu, c, hc, hhigh⟩ := series_coefficients hd hp b hh hV hdiv J
  let f (j : ℕ) := C (c j) * descPochhammer ℤ j
  let P := ∑ j ∈ Finset.range J, f j
  have hdeg (j : ℕ) : (f j).natDegree ≤ j :=
    (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree ℤ j)
  have heval (n : ℕ) :
      (p : ℤ)^V * P.eval (n : ℤ) =
      U * (∑ j ∈ Finset.range J, (n.choose j : ℤ) * ((p : ℤ)^j * b j)) := by
    unfold P
    rw [eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    unfold f
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_left_comm U,
      ← hc j (Finset.mem_range.mp hj)]
    ring
  have hcong (n : ℕ) :
      (p : ℤ)^J ∣ U *
        (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * ((p : ℤ)^j * b j)) -
        (p : ℤ)^V * P.eval (n : ℤ) := by
    rw [heval, ← mul_sub]
    exact dvd_mul_of_dvd_right (series_truncate p J b n) _
  refine ⟨P, U, hu, ?_, series_nonzero hJ b hmin U hu P hcong, ?_, hcong⟩
  · have hj : P.natDegree ≤ J - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j hj
      exact (hdeg j).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    omega
  · unfold P
    rw [Polynomial.map_sum]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    by_cases hjd : j < d
    · exact natDegree_map_le.trans ((hdeg j).trans (Nat.le_sub_one_of_lt hjd))
    have hz : Int.castRingHom (ZMod p) (c j) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (hhigh j (Finset.mem_range.mp hj) (by omega))
    unfold f
    rw [Polynomial.map_mul, Polynomial.map_C, hz, map_zero, zero_mul, natDegree_zero]
    exact Nat.zero_le _

/-- Every exact zero of the sequence survives a modular test on a nonzero
polynomial of degree at most `d-1` modulo `p`. We reserve `d*R+1` digits
after dividing by `p ^ V` for the search through `R` digits of an index. -/
theorem modular_series (hd : 0 < d) (hp : d + 1 < p)
    (b : ℕ → ℤ) {h V R : ℕ} (hh : ∀ j, (p : ℤ)^h ∣ b j)
    (hV : V ≤ h + d - 1) (hdiv : ∀ j < d, (p : ℤ)^V ∣ (p : ℤ)^j * b j)
    (hmin : ∃ j < d, ¬ (p : ℤ)^(V+1) ∣ (p : ℤ)^j * b j) (hR : 0 < R) :
    ∃ P : ℤ[X], P.natDegree < 2*(V+d*R+1) ∧
      P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (P.map (Int.castRingHom (ZMod p))).natDegree ≤ d-1 ∧
      ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * ((p : ℤ)^j * b j)) = 0 →
        (p : ℤ)^(d*R+1) ∣ P.eval (n : ℤ) := by
  have hJ : V < V + d*R + 1 :=
    Nat.lt_succ_of_lt (Nat.lt_add_of_pos_right (Nat.mul_pos hd hR))
  obtain ⟨P, U, _, hdP, hnonzero, hdeg, hcong⟩ :=
    modular_series_congruence hd hp b hh hV hdiv hmin hJ
  refine ⟨P, by omega, hnonzero, hdeg, ?_⟩
  intro n hn
  have htest := hcong n
  rw [hn, mul_zero, zero_sub, dvd_neg, add_assoc, pow_add] at htest
  have hp0 : 0 < p := by omega
  exact (mul_dvd_mul_iff_left (show (p : ℤ)^V ≠ 0 by positivity)).mp htest

end Skolem

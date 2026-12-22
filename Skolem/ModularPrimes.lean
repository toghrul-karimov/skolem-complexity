import Mathlib

/-!
Two uses of the same elementary estimate. The middle binomial coefficient
has many prime factors because each prime contributes a power at most n.
We use this first to choose the prime for the digit search and then to
count how many moduli detect a nonzero product.
-/

namespace Skolem
open Finset

private theorem many_primes {n z : ℕ} (hn : 0 < n) (hz : n ≤ 2^z) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ n) ∧ n ≤ z + 1 + z*S.card := by
  let c := n.choose (n/2)
  have hc : c ≠ 0 := (Nat.choose_pos (Nat.div_le_self n 2)).ne'
  have ht (p : ℕ) : p ^ c.factorization p ≤ n := Nat.pow_factorization_choose_le hn
  refine ⟨c.primeFactors, fun p hp => ?_, ?_⟩
  · obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpr.factorization_pos_of_dvd hc hpd
    exact ⟨hpr, (le_self_pow₀ hpr.one_lt.le hpos.ne').trans (ht p)⟩
  have hc' : c ≤ (2^z)^c.primeFactors.card := by
    have he := Nat.prod_factorization_pow_eq_self hc
    rw [Finsupp.prod, Nat.support_factorization] at he
    exact (le_of_eq he.symm).trans (show (∏ p ∈ c.primeFactors, p ^ c.factorization p) ≤
      (2^z)^c.primeFactors.card from prod_le_pow_card _ _ _ fun p _ => (ht p).trans hz)
  have hn' : n + 1 ≤ 2^(z+1) := by
    rw [pow_succ]
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^n = ∑ i ∈ range (n+1), n.choose i := (Nat.sum_range_choose n).symm
    _ ≤ (n+1)*c := by
      simpa using sum_le_card_nsmul (range (n+1)) (n.choose) c
        (fun i _ => Nat.choose_le_middle i n)
    _ ≤ 2^(z+1)*(2^z)^c.primeFactors.card := Nat.mul_le_mul hn' hc'
    _ = _ := by rw [pow_add _ (z+1), pow_mul]

private theorem few_divisors {Y : ℤ} {s : ℕ} (hY : Y ≠ 0) (hs : Y.natAbs ≤ 2^s) :
    Y.natAbs.primeFactors.card ≤ s := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (pow_card_le_prod Y.natAbs.primeFactors id 2 fun _ hp =>
    (Nat.mem_primeFactors.mp hp).1.two_le).trans
      ((Nat.le_of_dvd (Int.natAbs_pos.mpr hY) (Nat.prod_primeFactors_dvd _)).trans hs)

/-- A polynomial bound for a prime avoiding a specified nonzero determinant. -/
theorem modular_prime (Y : ℤ) (s d : ℕ) (hY : Y ≠ 0) (hs : Y.natAbs ≤ 2^s) :
    ∃ p : ℕ, p.Prime ∧ d+1 < p ∧ p ≤ (4*(s+d+2))^2 ∧ ¬ (p : ℤ) ∣ Y := by
  let M := 4*(s+d+2)
  have hn : 0 < M^2 := by unfold M; positivity
  have hz : M^2 ≤ 2^(M*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  obtain ⟨S,hS,hcard⟩ := many_primes hn hz
  by_contra! h
  have hsub : S ⊆ Icc 1 (d+1) ∪ Y.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hpr,hpn⟩ := hS p hp
    rcases le_or_gt p (d+1) with hb | hb
    · exact mem_union_left _ (mem_Icc.mpr ⟨hpr.pos,hb⟩)
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hpr,Int.natCast_dvd.mp (h p hpr hb hpn),Int.natAbs_ne_zero.mpr hY⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at hu
  have hf := few_divisors hY hs
  have hu' : S.card ≤ s+d+1 := by omega
  have ht := Nat.mul_le_mul_left (M*2) hu'
  unfold M at *
  nlinarith

private theorem modulus_size (L z : ℕ) (hz : z = 4*(L+1)) :
    2*(z+1 + z*(L*2^L)) ≤ 2^z := by
  subst z
  have h : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have ht : 1 ≤ 2^L := by omega
  calc
    _ ≤ 16*(L+1)^2*2^L := by nlinarith [Nat.mul_le_mul_left (L+1) ht]
    _ ≤ 16*(2^L)^2*2^L := by gcongr
    _ = 2^(4 + L*2 + L) := by rw [pow_add, pow_add, pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- At least a fraction 1/(2z) of the integers 1,...,2^z detect a nonzero Y. -/
theorem modular_bad_count (Y : ℤ) (L : ℕ) (hY : Y ≠ 0)
    (hsize : Y.natAbs ≤ 2^(L*2^L)) (z : ℕ) (hz : z = 4*(L+1)) :
    2*z*((Icc 1 (2^z)).filter (fun m : ℕ => (m:ℤ) ∣ Y)).card + 2^z ≤ 2*z*2^z := by
  let I := Icc 1 (2^z : ℕ)
  let B := I.filter fun m : ℕ => (m:ℤ) ∣ Y
  obtain ⟨S,hS,hc⟩ := many_primes (show 0 < 2^z by positivity) le_rfl
  have hsub : S ⊆ (I \ B) ∪ Y.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hpr,hpn⟩ := hS p hp
    by_cases h : (p:ℤ) ∣ Y
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hpr, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hY⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hpn⟩,
        fun hb => h (mem_filter.mp hb).2⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hsum : (I \ B).card + B.card = 2^z := by
    rw [card_sdiff_add_card_eq_card (filter_subset _ _)]
    simp [I]
  have hbound := Nat.mul_le_mul_left z
    (hcard.trans (Nat.add_le_add_left (few_divisors hY hsize) _))
  have hs := modulus_size L z hz
  change 2*z*B.card + 2^z ≤ 2*z*2^z
  nlinarith [congrArg (fun x => z*x) hsum]

end Skolem

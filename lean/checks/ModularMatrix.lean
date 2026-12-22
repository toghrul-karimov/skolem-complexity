import Mathlib

/-!
# The matrix step in the finite modular argument

An integer matrix `A` gives a sequence `u(n) = ℓ(A^n)` for each integer linear
functional `ℓ`. We choose a stride `q` for which `A^q = 1 + p • D`. The binomial
theorem then describes the sequence on every progression `a + q*t`.

Cayley–Hamilton does two jobs here. Over the field of `p` elements it gives a
short stride. Over the integers it lets us check divisibility of infinitely
many coefficients by inspecting the first `d`.
-/

namespace Skolem

variable {d p q : ℕ}

open Polynomial in
/-- Reduce `X^k` modulo the characteristic polynomial before substituting `M`.
The remainder has at most `d` coefficients, counting the constant term. -/
private theorem matrix_power_sum {R : Type*} [CommRing R] [Nontrivial R]
    (M : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    ∃ c : Fin d → R, M ^ k = ∑ i : Fin d, c i • M ^ i.val := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, Subsingleton.elim _ _⟩
  have hm : M.charpoly ≠ 1 := by
    intro h
    exact hd (by simpa using congrArg natDegree h)
  let r := X ^ k %ₘ M.charpoly
  have hr : r.natDegree < d := by
    simpa [r] using natDegree_modByMonic_lt (X ^ k) M.charpoly_monic hm
  refine ⟨fun i => r.coeff i.val, ?_⟩
  rw [M.pow_eq_aeval_mod_charpoly k, aeval_eq_sum_range' hr]
  exact (Fin.sum_univ_eq_sum_range (fun i => r.coeff i • M ^ i) d).symm

/-- Among `1, B, ..., B^(p^d)` two powers have identical lists of `d` coefficients
over the field of `p` elements. Cancelling the smaller power gives a period. -/
private theorem matrix_period_mod_prime (p : ℕ) [Fact p.Prime]
    (B : Matrix (Fin d) (Fin d) (ZMod p)) (hB : IsUnit B) :
    ∃ q : ℕ, 0 < q ∧ q ≤ p ^ d ∧ B ^ q = 1 := by
  choose c hc using fun k => matrix_power_sum B k
  obtain ⟨i, j, hne, hcoeff⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (p ^ d + 1) => c i.val) (by simp [ZMod.card])
  have heq : B ^ i.val = B ^ j.val := by rw [hc i, hc j, hcoeff]
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ p ^ d ∧ B ^ a = B ^ b := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, Nat.le_of_lt_succ j.isLt, heq⟩
    · exact ⟨j, i, hji, Nat.le_of_lt_succ i.isLt, heq.symm⟩
  obtain ⟨a, b, hab, hb, he⟩ := hpair
  refine ⟨b - a, Nat.sub_pos_of_lt hab, (Nat.sub_le _ _).trans hb, ?_⟩
  apply (hB.pow a).mul_left_cancel
  rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one, he]

/-- If `p` does not divide `det A`, there is a positive stride at most `p^d`
on which the matrix returns to the identity modulo `p`. -/
theorem modular_matrix_period (A : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) [Fact p.Prime]
    (hp : ¬ (p : ℤ) ∣ A.det) :
    ∃ q : ℕ, 0 < q ∧ q ≤ p ^ d ∧
      ∃ D : Matrix (Fin d) (Fin d) ℤ, A ^ q = 1 + (p : ℤ) • D := by
  let f := Int.castRingHom (ZMod p)
  have hu : IsUnit (f.mapMatrix A) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← f.map_det]
    exact isUnit_iff_ne_zero.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mp hp)
  obtain ⟨q, hq, hqd, hmod⟩ := matrix_period_mod_prime p _ hu
  have hz : f.mapMatrix (A ^ q - 1) = 0 := by
    rw [map_sub, map_pow, map_one, hmod, sub_self]
  have hdvd : ∀ i j, (p : ℤ) ∣ (A ^ q - 1) i j := by
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrArg (fun M => M i j) hz
  choose D hD using hdvd
  refine ⟨q, hq, hqd, Matrix.of D, ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add]
  ext i j
  exact hD i j

/-- The factor `p^j` in the binomial expansion lets us discard every term
with `j ≥ e` when working modulo `p^e`. -/
theorem modular_matrix_expand (A D : Matrix (Fin d) (Fin d) ℤ)
    (ℓ : Matrix (Fin d) (Fin d) ℤ →ₗ[ℤ] ℤ) (hq : A ^ q = 1 + (p : ℤ) • D)
    (a t : ℕ) :
    ℓ (A ^ (q * t + a)) =
      ∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * ((p : ℤ) ^ j * ℓ (A ^ a * D ^ j)) := by
  rw [Nat.add_comm (q * t), pow_add, pow_mul, hq, add_comm 1,
    (Commute.one_right _).add_pow, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, mul_smul_comm,
    map_nsmul, nsmul_eq_mul, smul_pow, mul_smul_comm, map_smul, smul_eq_mul]

/-- Every common divisor of the first `d` coefficients divides all of them.
Taking `z = 0` includes the case where the first `d` coefficients all vanish. -/
theorem modular_matrix_dvd (A D : Matrix (Fin d) (Fin d) ℤ)
    (ℓ : Matrix (Fin d) (Fin d) ℤ →ₗ[ℤ] ℤ) (a : ℕ) (z : ℤ)
    (h : ∀ j < d, z ∣ ℓ (A ^ a * D ^ j)) (j : ℕ) :
    z ∣ ℓ (A ^ a * D ^ j) := by
  obtain ⟨c, hc⟩ := matrix_power_sum D j
  rw [hc, Finset.mul_sum, map_sum]
  refine Finset.dvd_sum fun i _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  exact dvd_mul_of_dvd_right (h i i.isLt) _

end Skolem

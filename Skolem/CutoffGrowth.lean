import Skolem.CutoffDefs

/-! An explicit uniform bound for the exceptional-zero cutoff. -/

namespace Skolem

/-- A parameter-only multiplier for the fifth power of the input size. -/
def cutoffF (k : ℕ) : ℕ :=
  80 * (abcConstant k k.factorial * k.factorial * k) ^ 2

/-- Bound the binary length without paying a second cubic power of L. -/
private theorem nu_mul_cube_le (a L : ℕ) : nu (a * L ^ 3) ≤ a + 3 * L := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, mul_comm 3 L, pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (by positivity)

/-- For arbitrary positive constants C and D, control the two terms in H₅ separately. -/
private theorem cutoff_growth_aux {C D k L : ℕ}
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    2 * (2 * C * L ^ 2 * ((1 + D * (nu D + 2 * k ^ 2 * L ^ 2 + L)) +
      8 * D * k * L ^ 3)) +
    2 * (2 * C * D * k * L ^ 3) * nu (2 * (2 * C * D * k * L ^ 3)) ≤
    80 * (C * D * k) ^ 2 * L ^ 5 := by
  have hν : nu D ≤ D := by
    rw [nu_eq_log_add_one hD]
    exact Nat.log_lt_self 2 (Nat.ne_of_gt hD)
  have hk2 : k ≤ k ^ 2 := Nat.le_pow (by decide)
  have hL2 : L ≤ L ^ 2 := Nat.le_pow (by decide)
  have hL3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL (by decide)
  have hL3' := hL2.trans hL3
  have h1 : 1 ≤ D * k ^ 2 * L ^ 3 :=
    Nat.mul_pos (Nat.mul_pos hD (hk.trans hk2)) (hL.trans hL3')
  have hd : D ≤ D * k ^ 2 * L ^ 3 :=
    (Nat.le_mul_of_pos_right _ (hk.trans hk2)).trans
      (Nat.le_mul_of_pos_right _ (hL.trans hL3'))
  have hkk : k ^ 2 ≤ D * k ^ 2 := Nat.le_mul_of_pos_left _ hD
  have hW : 1 + D * (nu D + 2 * k ^ 2 * L ^ 2 + L) + 8 * D * k * L ^ 3 ≤
      13 * D ^ 2 * k ^ 2 * L ^ 3 := by
    calc
      _ ≤ D * (D * k ^ 2 * L ^ 3) +
          D * (D * k ^ 2 * L ^ 3 + 2 * (D * k ^ 2) * L ^ 3 + D * k ^ 2 * L ^ 3) +
          8 * D * (D * k ^ 2) * L ^ 3 := by
        have h1' : 1 ≤ D * (D * k ^ 2 * L ^ 3) := Nat.mul_pos hD h1
        have hL' : L ≤ D * k ^ 2 * L ^ 3 :=
          hL3'.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hD (hk.trans hk2)))
        have hν' := hν.trans hd
        have hk' := hk2.trans hkk
        gcongr
      _ = _ := by ring
  have h1' : 1 ≤ C * D * k := Nat.mul_pos (Nat.mul_pos hC hD) hk
  have hbits : nu (2 * (2 * C * D * k * L ^ 3)) ≤ 7 * (C * D * k) * L ^ 2 := by
    rw [show 2 * (2 * C * D * k * L ^ 3) = 4 * (C * D * k) * L ^ 3 by ring]
    refine (nu_mul_cube_le _ _).trans ?_
    have hl := hL2.trans (Nat.le_mul_of_pos_left _ h1')
    calc
      _ ≤ 4 * (C * D * k) * L ^ 2 + 3 * (C * D * k * L ^ 2) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ (hL.trans hL2)) (Nat.mul_le_mul_left 3 hl)
      _ = _ := by ring
  calc
    _ ≤ 2 * (2 * C ^ 2 * L ^ 2 * (13 * D ^ 2 * k ^ 2 * L ^ 3)) +
        2 * (2 * C * D * k * L ^ 3) * (7 * (C * D * k) * L ^ 2) := by
      have hC' : C ≤ C ^ 2 := Nat.le_pow (by decide)
      gcongr
    _ = _ := by ring

/-- The factor 80 comes from 52 for twice R₅ and 28 for the binary-length term. -/
theorem cutoffH5_le {k L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L) :
    cutoffH5 k L ≤ cutoffF k * L ^ 5 := by
  have hC : 1 ≤ abcConstant k k.factorial := by
    change 0 < abcConstant k k.factorial
    unfold abcConstant
    positivity
  exact cutoff_growth_aux hC (Nat.factorial_pos _) (by omega : 1 ≤ k) hL

/-- A double-exponential envelope, explicit also in its inner exponent. -/
theorem cutoffF_le {k : ℕ} (hk : 2 ≤ k) :
    cutoffF k ≤ 2 ^ (2 ^ (513 * k * nu k)) := by
  let n := k * nu k
  have hk' : 1 ≤ k := by omega
  have hν : 2 ≤ nu k :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2 ^ 1 < k + 1)
  have hn : 4 ≤ n := Nat.mul_le_mul hk hν
  have hkn : k ≤ n := Nat.le_mul_of_pos_right _ (by omega : 0 < nu k)
  have hx : k ≤ 2 ^ nu k := (Nat.le_succ k).trans (Nat.le_pow_clog (by decide) _)
  have hD : k.factorial ≤ 2 ^ n := by
    exact (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hx k).trans_eq
      (by rw [← pow_mul, mul_comm]))
  have hk2 : k ≤ 2 ^ n := hkn.trans Nat.lt_two_pow_self.le
  have hC : abcConstant k k.factorial ≤ 2 ^ (2 ^ (512 * n)) := by
    simpa only [n, nu_eq_log_add_one hk', mul_assoc] using abcConstant_le_double_exp hk'
  have hn2 : n ≤ 2 ^ (512 * n) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  unfold cutoffF
  calc
    _ ≤ 2 ^ 7 * (2 ^ (2 ^ (512 * n)) * 2 ^ n * 2 ^ n) ^ 2 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.mul_le_mul hC hD) hk2) _)
    _ = 2 ^ (7 + (2 ^ (512 * n) + n + n) * 2) := by
      rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ 2 ^ (512 * n) * 2 ^ 4 := by omega
        _ = 2 ^ (512 * n + 4) := (pow_add _ _ _).symm
        _ ≤ _ := by
          rw [mul_assoc 513]
          exact Nat.pow_le_pow_right (by decide) (by change 512 * n + 4 ≤ 513 * n; omega)

/-- The same growth rate with the binary length eliminated from the exponent.
Equivalently, the inner exponent in base two is 1026 k log₂(k+1). -/
theorem cutoffF_le_power {k : ℕ} (hk : 2 ≤ k) :
    cutoffF k ≤ 2 ^ ((k + 1) ^ (1026 * k)) := by
  have hν : 2 ^ nu k ≤ (k + 1) ^ 2 := by
    rw [nu_eq_log_add_one (by omega : 0 < k), pow_succ]
    have hlog := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    exact (Nat.mul_le_mul_right 2 hlog).trans (by nlinarith)
  refine (cutoffF_le hk).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_comm (513 * k), pow_mul]
  exact (Nat.pow_le_pow_left hν (513 * k)).trans_eq (by rw [← pow_mul]; congr 1; ring)

end Skolem

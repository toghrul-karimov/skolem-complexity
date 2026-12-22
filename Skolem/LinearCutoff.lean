import Skolem.ExceptionalBound

/-!
For a fixed order N the exceptional cutoff is linear in L.  Keep the
two variables separate until the very end.  Exactly the same multiplier
cutoffF k as in the fifth-power theorem suffices.
-/

namespace Skolem

/-- Order-sensitive bound on an integral scaled coefficient. -/
noncomputable def linearX (N L n : ℕ) : ℝ :=
  8 * (N : ℝ) ^ 2 * L + N * Real.log ((n : ℝ) + 1)

theorem linearX_nonneg (N L n : ℕ) : 0 ≤ linearX N L n := by
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ n + (1 : ℝ) by simp)
  unfold linearX
  positivity

/-- Constant part of the abc weight. Retaining k² allows direct comparison
with weightBase when N = L. -/
def linearBase (k N L : ℕ) : ℕ :=
  1 + k.factorial * (nu k.factorial + 2 * k ^ 2 * N * L + L)

/-- Constant term in the linear-plus-logarithmic bound for the index.
The log coefficient is cutoffC5 k N and is independent of L. -/
def linearR (k N L : ℕ) : ℕ :=
  2 * abcConstant k k.factorial * N ^ 2 *
    (linearBase k N L + 8 * k.factorial * k * N ^ 2 * L)

private theorem linear_absorb {k : ℕ} (hk : 2 ≤ k) (N L n : ℕ) :
    2 * linearX N L n + 2 * (N : ℝ) * L ≤
      (linearBase k N L : ℝ) + k.factorial * k * linearX N L n := by
  have hd : 0 < k.factorial := Nat.factorial_pos _
  have hdk : 2 ≤ k.factorial * k := hk.trans (Nat.le_mul_of_pos_left _ hd)
  have hw : 2 * N * L ≤ linearBase k N L := by
    unfold linearBase
    have hsq : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h : 2 * N * L ≤ 2 * k ^ 2 * N * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right N (Nat.le_mul_of_pos_right _ hsq))
    exact h.trans (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left _ _)))
  rw [add_comm]
  exact add_le_add (by exact_mod_cast hw)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hdk) (linearX_nonneg _ _ _))

/-- Multiplication by N lets us compare to the old scalar bound at size N
without dividing or rounding the ratio L / N. -/
theorem linearR_scale {N L : ℕ} (k : ℕ) (hNL : N ≤ L) :
    linearR k N L * N ≤ cutoffR5 k N * L := by
  let D := k.factorial
  let A := 2 * abcConstant k D * N ^ 2
  let U := 1 + D * nu D
  let V := D * (2 * k ^ 2 * N + 1) + 8 * D * k * N ^ 2
  calc
    _ = A * (U * N + V * (L * N)) := by
      unfold linearR linearBase
      dsimp [A, U, V, D]
      ring
    _ ≤ A * (U * L + V * (L * N)) := by gcongr
    _ = _ := by
      unfold cutoffR5 weightBase
      dsimp [A, U, V, D]
      ring

theorem linear_cutoff_of_log {k N L n : ℕ} (hk : 2 ≤ k) (hN : 0 < N) (hNL : N ≤ L)
    (h : (n : ℝ) ≤ (linearR k N L : ℝ) + cutoffC5 k N * Real.log ((n : ℝ) + 1)) :
    n ≤ cutoffF k * N ^ 4 * L := by
  have hn := index_le_log_cutoff h
  apply Nat.le_of_mul_le_mul_right _ hN
  let T := 2 * cutoffC5 k N * nu (2 * cutoffC5 k N)
  calc
    _ ≤ (2 * linearR k N L + T) * N := Nat.mul_le_mul_right _ hn
    _ = 2 * (linearR k N L * N) + T * N := by ring
    _ ≤ 2 * (cutoffR5 k N * L) + T * L :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 (linearR_scale k hNL)) (Nat.mul_le_mul_left _ hNL)
    _ = cutoffH5 k N * L := by unfold cutoffH5; dsimp [T]; ring
    _ ≤ cutoffF k * N ^ 5 * L := Nat.mul_le_mul_right _ (cutoffH5_le hk hN)
    _ = _ := by ring

private theorem linear_pair_to_weight {n N L x P C X W : ℝ}
    (hN : 0 ≤ N) (hL : 0 ≤ L) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (hPC : P ≤ C) (hW : 2 * X + 2 * N * L ≤ W)
    (hx : P * x ≤ C * W + 2 * P * X)
    (hn : n ≤ P * N ^ 2 * (x + 2 * N * L)) :
    n ≤ 2 * C * N ^ 2 * W := by
  have he : P * (2 * X + 2 * N * L) ≤ C * W :=
    mul_le_mul hPC hW (by positivity) (hP.trans hPC)
  calc
    n ≤ P * N ^ 2 * (x + 2 * N * L) := hn
    _ = N ^ 2 * (P * x + 2 * P * N * L) := by ring
    _ ≤ N ^ 2 * (2 * C * W) :=
      mul_le_mul_of_nonneg_left (by linarith only [hx, he]) (sq_nonneg _)
    _ = 2 * C * N ^ 2 * W := by ring

private theorem linear_weight_eq (k N L n : ℕ) :
    2 * (abcConstant k k.factorial : ℝ) * (N : ℝ) ^ 2 *
        ((linearBase k N L : ℝ) + k.factorial * k * linearX N L n) =
      (linearR k N L : ℝ) + cutoffC5 k N * Real.log ((n : ℝ) + 1) := by
  unfold linearR cutoffC5 linearX
  push_cast
  ring

/-- Combine the two estimates on the height of a ratio of class powers. -/
theorem linear_cutoff_of_pair {k N L n : ℕ} (hk : 2 ≤ k) (hN : 0 < N) (hNL : N ≤ L)
    (x : ℝ)
    (hx : ((2 * k.factorial * 64 ^ k.factorial : ℕ) : ℝ) * x ≤
      (abcConstant k k.factorial : ℝ) *
        ((linearBase k N L : ℝ) + k.factorial * k * linearX N L n) +
      2 * ((2 * k.factorial * 64 ^ k.factorial : ℕ) : ℝ) * linearX N L n)
    (hi : (n : ℝ) ≤ ((2 * k.factorial * 64 ^ k.factorial : ℕ) : ℝ) *
      (N : ℝ) ^ 2 * (x + 2 * (N : ℝ) * L)) :
    n ≤ cutoffF k * N ^ 4 * L := by
  apply linear_cutoff_of_log hk hN hNL
  rw [← linear_weight_eq]
  exact linear_pair_to_weight (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (linearX_nonneg N L n)
    (Nat.cast_le.mpr (separationFactor_le_abcConstant hk))
    (linear_absorb hk N L n) hx hi

end Skolem

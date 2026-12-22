import Mathlib

/-! Nilpotence of the shifted conjugation operator on a primary block. -/

namespace Skolem

variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

/-- Conjugation by A with the inverse B supplied explicitly. -/
def conjugation (A B : Module.End L V) : Module.End L (Module.End L V) where
  toFun X := A * X * B
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc]; rfl

theorem conjugation_apply (A B X : Module.End L V) :
    conjugation A B X = A * X * B := rfl

/-- Each application of the shifted conjugation consumes one power of a
primary factor, either on the left or on the right. -/
private theorem conjugation_sub_apply {A B : Module.End L V} (hAB : A * B = 1)
    (a : L) {b : L} (hb : b ≠ 0) (X : Module.End L V) :
    (conjugation A B - (a / b) • 1) X =
      (A - a • 1) * X * B - (a / b) • (X * (A - b • 1) * B) := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, conjugation_apply,
    sub_mul, smul_mul_assoc, one_mul, sub_mul, mul_sub, mul_smul_comm, mul_one, sub_mul,
    smul_sub, smul_mul_assoc, smul_mul_assoc, smul_smul, div_mul_cancel₀ _ hb,
    mul_assoc X A B, hAB, mul_one]
  abel

/-- If the left and right primary factors kill X in r and s steps, respectively,
then the shift by a/b kills X in at most r+s−1 steps. This argument works
over any field and requires no finite-dimensionality or diagonalisation. -/
theorem conjugation_pow_sub_apply_eq_zero {A B : Module.End L V}
    (hAB : A * B = 1) (hBA : B * A = 1) {a b : L} (hb : b ≠ 0)
    {r s : ℕ} (X : Module.End L V) (hl : (A - a • 1) ^ r * X = 0)
    (hr : X * (A - b • 1) ^ s = 0) :
    ((conjugation A B - (a / b) • 1) ^ (r + s - 1)) X = 0 := by
  have hc : Commute B (A - b • 1) :=
    (show Commute B A from hBA.trans hAB.symm).sub_right ((Commute.one_right B).smul_right b)
  suffices H : ∀ n : ℕ, ∀ {i j : ℕ} (Y : Module.End L V), i + j ≤ n + 1 →
      (A - a • 1) ^ i * Y = 0 → Y * (A - b • 1) ^ j = 0 →
      ((conjugation A B - (a / b) • 1) ^ n) Y = 0 from
    H _ X (by omega : r + s ≤ r + s - 1 + 1) hl hr
  intro n
  induction n with
  | zero =>
    intro i j Y hij hi hj
    rcases (by omega : i = 0 ∨ j = 0) with h | h
    · simpa [h] using hi
    · simpa [h] using hj
  | succ n ih =>
    intro i j Y hij hi hj
    cases i with
    | zero => simp only [pow_zero, one_mul] at hi; rw [hi, map_zero]
    | succ i =>
      cases j with
      | zero => simp only [pow_zero, mul_one] at hj; rw [hj, map_zero]
      | succ j =>
        rw [pow_succ, Module.End.mul_apply, conjugation_sub_apply hAB a hb,
          map_sub, map_smul]
        have h₁ := ih (i := i) (j := j + 1) ((A - a • 1) * Y * B) (by omega)
          (by rw [← mul_assoc, ← mul_assoc, ← pow_succ, hi, zero_mul])
          (by rw [mul_assoc, (hc.pow_right _).eq, ← mul_assoc, mul_assoc _ Y, hj,
            mul_zero, zero_mul])
        have h₂ := ih (i := i + 1) (j := j) (Y * (A - b • 1) * B) (by omega)
          (by rw [← mul_assoc, ← mul_assoc, hi, zero_mul, zero_mul])
          (by rw [mul_assoc, (hc.pow_right _).eq, ← mul_assoc, mul_assoc Y,
            ← pow_succ', hj, zero_mul])
        rw [h₁, h₂, smul_zero, sub_zero]

end Skolem

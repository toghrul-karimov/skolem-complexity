import Skolem.ModularPrimes
import Skolem.ModularError
import Skolem.ModularCircuit

/-! # The finite random experiment

A sample consists of 2z independent words of z bits each. Adding one to a
word gives a positive modulus. The actual tests use only arithmetic in
ZMod. For the proof we relate them to divisibility of the integer output.
-/

namespace Skolem.Circuit

/-- An upper bound for the bits needed by any input constant. -/
def inputBits : Circuit → ℕ
  | .const n => n.natAbs.log2 + 1
  | .add a b | .sub a b | .mul a b => max a.inputBits b.inputBits

private theorem bounded_of_inputBits (E : Circuit) {L : ℕ} (h : E.inputBits ≤ L) :
    E.bounded L := by
  induction E with
  | const n =>
    change n.natAbs.log2 + 1 ≤ L at h
    change n.natAbs ≤ 2^L
    by_cases hn : n.natAbs = 0
    · simp [hn]
    exact ((Nat.log2_lt hn).mp h).le
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    change max _ _ ≤ L at h
    exact ⟨ia (le_trans (le_max_left _ _) h), ib (le_trans (le_max_right _ _) h)⟩

/-- Any size measure dominating this quantity is sufficient. -/
def budget (E : Circuit) : ℕ := max 1 (max E.inputBits E.depth)

/-- The test accepts if every modular evaluation is zero. -/
def modularTest (E : Circuit) (z : ℕ) (u : Fin (2*z) → Fin (2^z)) : Prop :=
  ∀ j, E.eval (ZMod ((u j).val + 1)) = 0

instance (E : Circuit) (z : ℕ) : DecidablePred (modularTest E z) :=
  fun u => by unfold modularTest; infer_instance

theorem modularTest_eq (E : Circuit) (z : ℕ) :
    modularTest E z = modularAccept (E.eval ℤ) z := by
  funext u
  simp only [modularTest, modularAccept, eval_mod, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_add, Nat.cast_one]

/-- Every sample accepts on a yes instance. On a no instance the proportion
of accepting samples is at most exp(-1), strictly below one half. -/
def OneSided (E : Circuit) (yes : Prop) : Prop :=
  ∀ L ≥ E.budget, let z := 4*(L+1)
    (yes → ∀ u, E.modularTest z u) ∧
    (¬yes → (Fintype.card {u // E.modularTest z u} : ℝ) /
      Fintype.card (Fin (2*z) → Fin (2^z)) ≤ Real.exp (-1))

theorem modular_test_correct (E : Circuit) {yes : Prop} (he : yes ↔ E.eval ℤ = 0) :
    E.OneSided yes := by
  intro L hL z
  obtain ⟨hpos,hc,hd⟩ := (show 1 ≤ L ∧ E.inputBits ≤ L ∧ E.depth ≤ L by
    simpa [budget] using hL)
  have hy := eval_bound E hpos hd (bounded_of_inputBits E hc)
  constructor
  · intro h u
    rw [modularTest_eq, he.mp h]
    exact modularAccept_zero z u
  · intro h
    have hn : E.eval ℤ ≠ 0 := mt he.mpr h
    have hcard := modular_bad_count _ L hn hy z rfl
    have heq := congrArg (fun P : (Fin (2*z) → Fin (2^z)) → Prop =>
      {u // P u}) (modularTest_eq E z)
    have hsame : Fintype.card {u // E.modularTest z u} =
        Fintype.card {u // modularAccept (E.eval ℤ) z u} :=
      Fintype.card_congr (Equiv.cast heq)
    rw [hsame]
    exact modular_error _ _ (by unfold z; positivity) hcard

theorem modular_error_lt_half : Real.exp (-1) < 1 / 2 := by
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 2)]
  linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]

end Skolem.Circuit

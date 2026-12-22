import Mathlib

/-!
# Error probability for independent modular tests

A tuple of r independent uniform samples from a set of size M is uniform on
a set of size M^r. If b of the M choices miss a nonzero output, precisely
b^r tuples miss it in every trial. This file proves the count and the
resulting bound on its proportion.
-/

namespace Skolem

/-- Each sample is a z-bit word, used as a modulus after adding one. -/
def modularAccept (Y : ℤ) (z : ℕ) (u : Fin (2*z) → Fin (2^z)) : Prop :=
  ∀ j, ((u j).val + 1 : ℤ) ∣ Y

instance (Y : ℤ) (z : ℕ) : DecidablePred (modularAccept Y z) :=
  fun u => by unfold modularAccept; infer_instance

/-- An exact zero passes every tuple of tests. -/
theorem modularAccept_zero (z : ℕ) (u : Fin (2*z) → Fin (2^z)) :
    modularAccept 0 z u := fun _ => dvd_zero _

/-- Counting accepted tuples directly gives the same answer as multiplying
the numbers of choices for their individual coordinates. -/
theorem modularAccept_card (Y : ℤ) (z : ℕ) :
    Fintype.card {u : Fin (2*z) → Fin (2^z) // modularAccept Y z u} =
      ((Finset.Icc 1 (2^z)).filter (fun m : ℕ => (m : ℤ) ∣ Y)).card ^ (2*z) := by
  let A := {i : Fin (2^z) // (i.val + 1 : ℤ) ∣ Y}
  let e : {u : Fin (2*z) → Fin (2^z) // modularAccept Y z u} ≃ (Fin (2*z) → A) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin (2*z) => Fin (2^z))
      (p := fun _ i => (i.val + 1 : ℤ) ∣ Y)
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  unfold A
  rw [Fintype.card_subtype]
  apply Finset.card_bij (fun i _ => i.val + 1)
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩,
      by simpa only [Nat.cast_add, Nat.cast_one] using h⟩
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro m hm
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    refine ⟨⟨m-1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Nat.sub_add_cancel hlo⟩
    change ((↑(m-1) : ℤ) + 1) ∣ Y
    rw [Nat.cast_sub hlo, Nat.cast_one, sub_add_cancel]
    exact hd

/-- If at least one choice in r detects an error, r independent tests
miss the error with probability at most exp(-1). -/
theorem modular_error_bound (b M r : ℕ) (hM : 0 < M) (hc : r*b + M ≤ r*M) :
    ((b : ℝ) / M)^r ≤ Real.exp (-1) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have h : (r : ℝ)*b + M ≤ (r : ℝ)*M := by exact_mod_cast hc
  let x := (b : ℝ)/M
  have hx : x ≤ Real.exp (x-1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (x-1)
  have he : (r : ℝ)*(x-1) ≤ -1 := by
    rw [mul_sub, mul_one, sub_le_iff_le_add]
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ hm]
    linarith
  calc
    _ ≤ Real.exp (x-1)^r := pow_le_pow_left₀ (by positivity) hx _
    _ = Real.exp ((r : ℝ)*(x-1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr he

/-- Applied to the bad-modulus count for an integer Y, the bound is a
ratio of cardinalities on the space of uniform tuples of z-bit words. -/
theorem modular_error (Y : ℤ) (z : ℕ) (_hz : 0 < z)
    (hc : 2*z*((Finset.Icc 1 (2^z)).filter (fun m : ℕ => (m : ℤ) ∣ Y)).card +
      2^z ≤ 2*z*2^z) :
    (Fintype.card {u : Fin (2*z) → Fin (2^z) // modularAccept Y z u} : ℝ) /
      Fintype.card (Fin (2*z) → Fin (2^z)) ≤ Real.exp (-1) := by
  rw [modularAccept_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, ← div_pow]
  exact modular_error_bound _ _ _ (by positivity) hc

end Skolem


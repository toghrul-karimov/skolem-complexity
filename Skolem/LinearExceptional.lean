import Skolem.LinearWeight
import Skolem.LinearPower

/-!
For a fixed upper bound on the order, the exceptional-zero index is at
most a computable constant times the bit-size parameter L.  This holds
for arbitrary multiplicities, after removing any zero characteristic roots.
-/

namespace Skolem

/-- An explicit coefficient depending only on the supplied order bound. -/
def fixedOrderFactor (N : ℕ) : ℕ :=
  2 ^ (2 ^ (513 * N * nu N)) * N ^ 4

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)
  (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
include hu hN hc

/-- Exceptional cancellation with the original dependence on the number of
classes and linear dependence on L at every fixed order. -/
theorem exceptional_zero_linear (n : ℕ) (hz : u n = 0)
    (hn : ∃ C ∈ lrsClasses E, z E u hu C n ≠ 0) :
    let k := (lrsClasses E).card
    2 ≤ k ∧ n ≤ cutoffF k * E.order ^ 4 * lrsSize E u ∧
      cutoffF k ≤ 2 ^ (2 ^ (513 * k * nu k)) := by
  intro k
  obtain ⟨r, I, hr, hy, hs, hm⟩ := exceptional_minimal_selection E u hu hN hc n hz hn
  have hk : 2 ≤ k := (Nat.succ_le_succ hr).trans (selection_card_le E I)
  let i : Fin (r + 1) := ⟨0, Nat.succ_pos r⟩
  let j : Fin (r + 1) := ⟨1, Nat.succ_lt_succ hr⟩
  have hne : I i ≠ I j := I.injective.ne (by
    intro he
    exact Nat.zero_ne_one (congrArg Fin.val he))
  have hx := linear_classPower_pair_bound E u hu hN hc n I hr hy hs hm i j
  have hindex := index_le_classPower_height_linear E u hN hc n (I i) (I j) hne
  exact ⟨hk, linear_cutoff_of_pair hk hN (order_le_lrsSize E u) _ hx hindex, cutoffF_le hk⟩

/-- The same estimate for the companion-matrix definition of class terms. -/
theorem exceptional_zero_linear_companion (n : ℕ) (hz : u n = 0)
    (hn : ∃ C, ∃ hC : C ∈ lrsClasses E, companionZ E u hN hC n ≠ 0) :
    let k := (lrsClasses E).card
    2 ≤ k ∧ n ≤ cutoffF k * E.order ^ 4 * lrsSize E u ∧
      cutoffF k ≤ 2 ^ (2 ^ (513 * k * nu k)) := by
  obtain ⟨C, hC, h⟩ := hn
  apply exceptional_zero_linear E u hu hN hc n hz
  exact ⟨C, hC, by rw [z_eq_companion E u hN hu hC n]; exact h⟩

/-- For every order bound B the constant is independent of the recurrence,
its solution, the splitting field and the number of active roots. -/
theorem exceptional_zero_fixed_order {B : ℕ} (hB : E.order ≤ B)
    (n : ℕ) (hz : u n = 0) (hn : ∃ C ∈ lrsClasses E, z E u hu C n ≠ 0) :
    n ≤ fixedOrderFactor B * lrsSize E u := by
  obtain ⟨_, h, hF⟩ := exceptional_zero_linear E u hu hN hc n hz hn
  classical
  have hk : (lrsClasses E).card ≤ B :=
    Finset.card_image_le.trans ((lrsRoots_card_le E).trans hB)
  have hν : nu (lrsClasses E).card ≤ nu B := Nat.clog_mono_right 2 (Nat.add_le_add_right hk 1)
  have hpow : 2 ^ (2 ^ (513 * (lrsClasses E).card * nu (lrsClasses E).card)) ≤
      (2 : ℕ) ^ (2 ^ (513 * B * nu B)) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hν))
  exact h.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (hF.trans hpow) (Nat.pow_le_pow_left hB _)))

/-- Beyond the linear prefix, simultaneous vanishing characterises zeros exactly. -/
theorem zero_iff_all_classes_after_linear {B : ℕ} (hB : E.order ≤ B)
    (n : ℕ) (hn : fixedOrderFactor B * lrsSize E u < n) :
    u n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0 := by
  refine ⟨fun hz C hC => ?_, zero_of_all_classes E u hu n⟩
  by_contra h
  exact hn.not_ge (exceptional_zero_fixed_order E u hu hN hc hB n hz ⟨C, hC, h⟩)

end Skolem

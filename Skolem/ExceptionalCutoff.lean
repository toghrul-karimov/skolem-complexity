import Skolem.ClassPowerRatio
import Skolem.ClassPowerHeight
import Skolem.CutoffScalar
import Skolem.ExceptionalRadical

/-! Exceptional zeros of integer recurrences, with no restriction on root multiplicities. -/

namespace Skolem

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)

/-- Simultaneous vanishing always implies vanishing of the recurrence. -/
theorem zero_of_all_classes (n : ℕ) (h : ∀ C ∈ lrsClasses E, z E u hu C n = 0) : u n = 0 := by
  apply (Int.cast_eq_zero (α := lrsSplittingField E)).mp
  rw [← sum_z E u hu n]
  exact Finset.sum_eq_zero h

variable (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
include hN hc

/-- An exceptional zero forces two distinct classes. Its index is at most H₅. -/
theorem exceptional_zero_le_H5 (n : ℕ) (hz : u n = 0)
    (hn : ∃ C ∈ lrsClasses E, z E u hu C n ≠ 0) :
    let k := (lrsClasses E).card
    2 ≤ k ∧ n ≤ cutoffH5 k (lrsSize E u) := by
  intro k
  obtain ⟨r, I, hr, hy, hs, hm⟩ := exceptional_minimal_selection E u hu hN hc n hz hn
  have hk : 2 ≤ k := (Nat.succ_le_succ hr).trans (selection_card_le E I)
  let i : Fin (r + 1) := ⟨0, Nat.succ_pos r⟩
  let j : Fin (r + 1) := ⟨1, Nat.succ_lt_succ hr⟩
  have hne : I i ≠ I j := I.injective.ne (by
    intro he
    exact Nat.zero_ne_one (congrArg Fin.val he))
  have hx := lrs_classPower_pair_bound E u hu hN hc n I hr hy hs hm i j
  have hindex := index_le_classPower_height E u hN hc n (I i) (I j) hne
  exact ⟨hk, cutoffH5_of_pair hk _ hx hindex⟩

/-- With at most one class, every zero is simultaneous, even at index zero. -/
theorem zero_iff_all_classes_of_card_le_one (hk : (lrsClasses E).card ≤ 1) (n : ℕ) :
    u n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0 := by
  refine ⟨fun hz C hC => ?_, zero_of_all_classes E u hu n⟩
  by_contra h
  have hk' := (exceptional_zero_le_H5 E u hu hN hc n hz ⟨C, hC, h⟩).1
  exact (by decide : ¬ 2 ≤ 1) (hk'.trans hk)

/-- Beyond the numerical cutoff every zero is a simultaneous zero. -/
theorem zero_iff_all_classes_of_H5_lt (n : ℕ)
    (hn : cutoffH5 (lrsClasses E).card (lrsSize E u) < n) :
    u n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0 := by
  refine ⟨fun hz C hC => ?_, zero_of_all_classes E u hu n⟩
  by_contra h
  exact hn.not_ge (exceptional_zero_le_H5 E u hu hN hc n hz ⟨C, hC, h⟩).2

/-- The zero set splits into a bounded prefix and the simultaneous zeros.
No auxiliary recurrence for the latter is assumed. -/
theorem zero_set_eq_prefix_union_simultaneous :
    {n | u n = 0} =
      {n | n ≤ cutoffH5 (lrsClasses E).card (lrsSize E u) ∧ u n = 0} ∪
      {n | ∀ C ∈ lrsClasses E, z E u hu C n = 0} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro hz
    rcases le_or_gt n (cutoffH5 (lrsClasses E).card (lrsSize E u)) with hn | hn
    · exact Or.inl ⟨hn, hz⟩
    · exact Or.inr ((zero_iff_all_classes_of_H5_lt E u hu hN hc n hn).mp hz)
  · exact Or.rec And.right (zero_of_all_classes E u hu n)

end Skolem

import Skolem.LrsRadical

namespace Skolem
open Arithmetic.Roth.Subspace Module
open scoped Classical

/-- A vanishing tuple with at least one nonzero entry contains a minimal
zero sum of at least two distinct indices, all with nonzero entries. -/
theorem exists_minimal_subsum {K : Type} [Field K] {ι : Type} [Fintype ι]
    (y : ι → K) (hs : ∑ i, y i = 0) (hn : ∃ i, y i ≠ 0) :
    ∃ (r : ℕ) (I : Fin (r + 1) ↪ ι), 1 ≤ r ∧ (∀ i, y (I i) ≠ 0) ∧
      (∑ i, y (I i) = 0) ∧ NoVanishingSubsum (fun i => y (I i)) := by
  classical
  let s := Finset.univ.filter fun i => y i ≠ 0
  let F := s.powerset.filter fun t => t.Nonempty ∧ ∑ i ∈ t, y i = 0
  have hs' : s.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hF : F.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.Subset.refl _), hs', (Finset.sum_filter_ne_zero _).trans hs⟩⟩
  obtain ⟨t, ht, hmin⟩ := F.exists_min_image Finset.card hF
  obtain ⟨hts, hne, hsum⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.mem_powerset.mp hts
  have hnz (i : ι) (hi : i ∈ t) : y i ≠ 0 := (Finset.mem_filter.mp (hsub hi)).2
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
  let e : Fin (r + 1) ≃ ↥t := Fintype.equivOfCardEq (by simp [hr])
  let I := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))
  refine ⟨r, I, ?_, fun i => hnz _ (e i).property, ?_, ?_⟩
  · have h1 : t.card ≠ 1 := by
      intro h
      obtain ⟨i, h⟩ := Finset.card_eq_one.mp h
      exact hnz i (by simp [h]) (by simpa [h] using hsum)
    omega
  · exact (e.sum_comp fun i => y i.val).trans ((Finset.sum_coe_sort t y).trans hsum)
  · intro J hJ hproper hzero
    have hjs : J.map I ⊆ s := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact hsub (e j).property
    have hle := hmin (J.map I) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hjs, hJ.map, by rw [Finset.sum_map]; exact hzero⟩)
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hproper)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    rw [Finset.card_map, hr] at hle
    exact hlt.not_ge hle

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)

/-- Summation in K gives the scaled value of the original recurrence. -/
theorem sum_scaledTerm (n : ℕ) :
    ∑ C : lrsClasses E, scaledTerm E u hu n C =
      (deltaSq E : lrsClassField E) * (u n : lrsClassField E) := by
  have he : ∑ C : lrsClasses E, classTerm E u hu C.property n = (u n : lrsClassField E) := by
    apply (lrsClassField E).val.injective
    rw [map_sum, map_intCast]
    change ∑ C : lrsClasses E, z E u hu C.val n = (u n : lrsSplittingField E)
    rw [Finset.sum_coe_sort _ (fun C => z E u hu C n), sum_z]
  unfold scaledTerm
  rw [← Finset.mul_sum, he]

variable (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
include hN hc

/-- Select a minimal subsum from the original definition of an exceptional
zero, with no supplied list of classes or witnesses. -/
theorem exceptional_minimal_selection (n : ℕ) (hz : u n = 0)
    (hn : ∃ C ∈ lrsClasses E, z E u hu C n ≠ 0) :
    ∃ (r : ℕ) (I : ClassSelection E r), 1 ≤ r ∧
      (∀ i, scaledTerm E u hu n (I i) ≠ 0) ∧ (∑ i, scaledTerm E u hu n (I i) = 0) ∧
      NoVanishingSubsum (fun i => scaledTerm E u hu n (I i)) := by
  apply exists_minimal_subsum (scaledTerm E u hu n)
  · rw [sum_scaledTerm, hz, Int.cast_zero, mul_zero]
  · obtain ⟨C, hC, hne⟩ := hn
    refine ⟨⟨C, hC⟩, mul_ne_zero (Int.cast_ne_zero.mpr (deltaSq_ne_zero E hN hc)) ?_⟩
    exact fun h => hne (congrArg Subtype.val h)

/-- Every exceptional zero admits a minimal subsum of at least two terms
satisfying the stated two-sided radical estimate. -/
theorem exceptional_zero_radical (n : ℕ) (hz : u n = 0)
    (hn : ∃ C ∈ lrsClasses E, z E u hu C n ≠ 0) :
    let k := (lrsClasses E).card
    let d := finrank ℚ (lrsClassField E)
    let L := lrsSize E u
    let X := coeffHeightBound L n
    ∃ (r : ℕ) (I : ClassSelection E r),
      let y := fun i => scaledTerm E u hu n (I i)
      let g := radicalWitness E u hu hN n I
      1 ≤ r ∧ r + 1 ≤ k ∧ (∀ i, y i ≠ 0) ∧ (∑ i, y i = 0) ∧ NoVanishingSubsum y ∧
      IsIntegral ℤ g ∧ g ≠ 0 ∧
      (d : ℝ) * logRadical y ≤ Real.log |(Algebra.norm ℚ g : ℝ)| ∧
      Real.log |(Algebra.norm ℚ g : ℝ)| ≤ (d : ℝ) * (L + k * X) := by
  obtain ⟨r, I, hr, hy, hs, hm⟩ := exceptional_minimal_selection E u hu hN hc n hz hn
  exact ⟨r, I, hr, selection_card_le E I, hy, hs, hm, lrs_radical_bound E u hu hN hc n I hy⟩

end Skolem

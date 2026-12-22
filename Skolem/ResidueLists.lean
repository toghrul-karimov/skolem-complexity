import Skolem.ZeroList
import Skolem.IntegerRoots

/-! Assemble a scanned prefix and the zeros of residue polynomials.
Zero polynomials contribute whole progressions. A nonzero polynomial
contributes a finite set even when it is constant. -/
namespace Skolem
open Polynomial
noncomputable section

def fullResidues (P : ℕ) (q : ℕ → ℚ[X]) : Finset ℕ :=
  (Finset.range P).filter fun a => q a = 0

def residuePoints (s P a : ℕ) (q : ℕ → ℚ[X]) : Finset ℕ :=
  if q a = 0 then ∅ else (natRoots (q a)).image (fun t => s + (P*t+a))

def prefixZeros (u : ℕ → ℤ) (b : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun n => u n = 0)

/-- b is the first index outside the scan. The progressions may begin earlier. -/
def assemble (u : ℕ → ℤ) (b s P : ℕ) (hP : 0 < P) (q : ℕ → ℚ[X]) : ZeroList :=
  ZeroList.normalize s P hP
    (prefixZeros u b ∪ (Finset.range P).biUnion (fun a => residuePoints s P a q))
    (fullResidues P q) (fun _ ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)

theorem assemble_iff (u : ℕ → ℤ) (b s P : ℕ) (hP : 0 < P) (q : ℕ → ℚ[X]) (n : ℕ) :
    (assemble u b s P hP q).Contains n ↔
    (n < b ∧ u n = 0) ∨ ∃ a < P, ∃ t : ℕ, n = s + (P*t+a) ∧ (q a).eval (t : ℚ) = 0 := by
  rw [assemble, ZeroList.normalize_iff]
  simp only [prefixZeros, fullResidues, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
    Finset.mem_biUnion, or_assoc]
  apply or_congr Iff.rfl
  constructor
  · rintro (⟨a, ha, hn⟩ | ⟨a, ⟨ha, hz⟩, t, ht⟩)
    · unfold residuePoints at hn
      split_ifs at hn with h
      · simp at hn
      obtain ⟨t, hrt, hnt⟩ := Finset.mem_image.mp hn
      exact ⟨a, ha, t, hnt.symm, (mem_natRoots h t).mp hrt⟩
    · exact ⟨a, ha, t, ht, by rw [hz, eval_zero]⟩
  · rintro ⟨a, ha, t, ht, hz⟩
    by_cases h : q a = 0
    · exact Or.inr ⟨a, ⟨ha, h⟩, t, ht⟩
    · refine Or.inl ⟨a, ha, ?_⟩
      rw [residuePoints, ite_eq_right h]
      exact Finset.mem_image.mpr ⟨t, (mem_natRoots h t).mpr hz, ht.symm⟩

theorem assemble_size (u : ℕ → ℤ) (b s P : ℕ) (hP : 0 < P) (q : ℕ → ℚ[X]) {d : ℕ}
    (hd : ∀ a < P, (q a).degree < d) :
    (assemble u b s P hP q).points.card ≤ b + P*d ∧
    (assemble u b s P hP q).residues.card ≤ P := by
  have hr (a : ℕ) (ha : a ∈ Finset.range P) : (residuePoints s P a q).card ≤ d := by
    unfold residuePoints
    split_ifs with h
    · simp
    have hh := hd a (Finset.mem_range.mp ha)
    rw [degree_eq_natDegree h] at hh
    have he : (q a).natDegree < d := by exact_mod_cast hh
    exact Finset.card_image_le.trans ((card_natRoots_le h).trans he.le)
  constructor
  · refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ?_ ?_))
    · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range b)
    · refine Finset.card_biUnion_le.trans ?_
      simpa only [Finset.card_range, smul_eq_mul] using
        Finset.sum_le_card_nsmul (Finset.range P) (fun a => (residuePoints s P a q).card) d hr
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range P)

end
end Skolem

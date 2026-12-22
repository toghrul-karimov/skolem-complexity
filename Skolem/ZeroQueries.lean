import Skolem.ZeroList

/-! Querying a finite set and a disjoint family of progressions. Only the
proof of the counting formula expands progressions up to the query bound. -/

namespace Skolem.ZeroList

variable (Z : ZeroList)

/-- Term t in the progression specified by a residue a. -/
def term (a t : ℕ) := Z.offset + (Z.period * t + a)

theorem term_injective (a : ℕ) : Function.Injective (Z.term a) := by
  intro t s h
  exact Nat.eq_of_mul_eq_mul_left Z.pos (Nat.add_right_cancel (Nat.add_left_cancel h))

theorem term_mod {a : ℕ} (ha : a ∈ Z.residues) (t : ℕ) :
    (Z.term a t - Z.offset) % Z.period = a := by
  rw [term, Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt (Z.small a ha)]

/-- A point on a listed progression has a unique residue and parameter. -/
theorem term_eq_iff {a b : ℕ} (ha : a ∈ Z.residues) (hb : b ∈ Z.residues) (t s : ℕ) :
    Z.term a t = Z.term b s ↔ a = b ∧ t = s := by
  constructor
  · intro h
    have e : a = b := by rw [← Z.term_mod ha t, h, Z.term_mod hb s]
    subst b
    exact ⟨rfl, Z.term_injective a h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem term_not_mem_points {a : ℕ} (ha : a ∈ Z.residues) (t : ℕ) :
    Z.term a t ∉ Z.points := by
  intro h
  apply Z.clean _ h (Nat.le_add_right _ _)
  rw [Z.term_mod ha t]
  exact ha

def pointTest (n : ℕ) : Bool := decide (Z.Contains n)

/-- For existence and minimisation, one representative suffices per progression. -/
def candidates : Finset ℕ := Z.points ∪ Z.residues.image (Z.offset + ·)

def hasZero : Bool := decide Z.candidates.Nonempty

def leastZero : Option ℕ :=
  if h : Z.candidates.Nonempty then some (Z.candidates.min' h) else none

/-- Count a single progression in the closed interval [0,B]. -/
def progressionCount (B a : ℕ) : ℕ :=
  if Z.offset + a ≤ B then (B - (Z.offset + a)) / Z.period + 1 else 0

/-- One comparison per point and one quotient per progression. -/
def countZeros (B : ℕ) : ℕ :=
  (Z.points.filter (· ≤ B)).card + ∑ a ∈ Z.residues, Z.progressionCount B a

theorem candidate_mem {n : ℕ} (hn : n ∈ Z.candidates) : Z.Contains n := by
  rw [contains_iff]
  rcases Finset.mem_union.mp hn with h | h
  · exact Or.inl h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨a, ha, 0, by simp⟩

theorem exists_candidate_le {n : ℕ} (hn : Z.Contains n) :
    ∃ m ∈ Z.candidates, m ≤ n := by
  rcases (Z.contains_iff n).mp hn with h | ⟨a, ha, t, rfl⟩
  · exact ⟨n, Finset.mem_union_left _ h, le_rfl⟩
  · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem (Z.offset + ·) ha),
      Nat.add_le_add_left (Nat.le_add_left _ _) _⟩

theorem lt_progressionCount_iff (B a t : ℕ) : t < Z.progressionCount B a ↔ Z.term a t ≤ B := by
  unfold progressionCount term
  split_ifs with h
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le Z.pos, Nat.le_sub_iff_add_le h, Nat.mul_comm t]
    omega
  · omega

/-- Proof-only expansion of a single progression, used for the cardinality argument. -/
private def segment (B a : ℕ) : Finset ℕ :=
  (Finset.range (Z.progressionCount B a)).image (Z.term a)

private theorem mem_segment_iff (B a n : ℕ) :
    n ∈ Z.segment B a ↔ n ≤ B ∧ ∃ t, n = Z.term a t := by
  simp only [segment, Finset.mem_image, Finset.mem_range, lt_progressionCount_iff]
  constructor
  · rintro ⟨t, h, rfl⟩
    exact ⟨h, t, rfl⟩
  · rintro ⟨h, t, rfl⟩
    exact ⟨t, h, rfl⟩

private theorem segment_disjoint (B : ℕ) :
    (Z.residues : Set ℕ).PairwiseDisjoint (Z.segment B) := by
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨_, t, rfl⟩ := (Z.mem_segment_iff B a n).mp hn
  obtain ⟨_, s, h⟩ := (Z.mem_segment_iff B b _).mp hm
  exact hne ((Z.term_eq_iff ha hb t s).mp h).1

private theorem points_disjoint (B : ℕ) :
    Disjoint (Z.points.filter (· ≤ B)) (Z.residues.biUnion (Z.segment B)) := by
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨_, t, rfl⟩ := (Z.mem_segment_iff B a n).mp hmem
  exact Z.term_not_mem_points ha t (Finset.mem_filter.mp hn).1

variable (u : ℕ → ℤ) (h : ∀ n, Z.Contains n ↔ u n = 0)
include h

theorem pointTest_iff (n : ℕ) : Z.pointTest n = true ↔ u n = 0 :=
  decide_eq_true_iff.trans (h n)

theorem hasZero_iff : Z.hasZero = true ↔ ∃ n, u n = 0 := by
  rw [hasZero, decide_eq_true_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (h n).mp (Z.candidate_mem hn)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, _⟩ := Z.exists_candidate_le ((h n).mpr hn)
    exact ⟨m, hm⟩

theorem leastZero_none_iff : Z.leastZero = none ↔ ¬ ∃ n, u n = 0 := by
  rw [← Z.hasZero_iff u h, hasZero, decide_eq_true_iff]
  unfold leastZero
  split <;> simp_all only [not_true_eq_false, not_false_eq_true, reduceCtorEq]

theorem leastZero_some_iff (n : ℕ) : Z.leastZero = some n ↔ IsLeast {m | u m = 0} n := by
  unfold leastZero
  split_ifs with hn
  · have hm : IsLeast {m | u m = 0} (Z.candidates.min' hn) := by
      refine ⟨(h _).mp (Z.candidate_mem (Finset.min'_mem _ _)), ?_⟩
      intro m hmu
      obtain ⟨t, ht, htm⟩ := Z.exists_candidate_le ((h m).mpr hmu)
      exact (Finset.min'_le _ _ ht).trans htm
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ hm, fun hl => hm.unique hl⟩
  · refine ⟨by simp, fun hl => ?_⟩
    obtain ⟨m, hm, _⟩ := Z.exists_candidate_le ((h n).mpr hl.1)
    exact (hn ⟨m, hm⟩).elim

/-- The arithmetic formula counts each zero in [0,B] exactly once, including
a zero at either endpoint, even for an empty list or a shifted tail. -/
theorem countZeros_eq (B : ℕ) :
    Z.countZeros B = ((Finset.range (B + 1)).filter fun n => u n = 0).card := by
  have he : ((Finset.range (B + 1)).filter fun n => u n = 0) =
      (Z.points.filter (· ≤ B)) ∪ Z.residues.biUnion (Z.segment B) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, ← h, contains_iff,
      Finset.mem_union, Finset.mem_biUnion, mem_segment_iff, term]
    grind
  rw [he, Finset.card_union_of_disjoint (Z.points_disjoint B),
    Finset.card_biUnion (Z.segment_disjoint B), countZeros]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [segment, Finset.card_image_of_injective _ (Z.term_injective a), Finset.card_range]

end Skolem.ZeroList

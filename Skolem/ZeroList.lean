import Mathlib

/-! A finite set of isolated indices and distinct complete progressions after a shift. -/
namespace Skolem

structure ZeroList where
  offset : ℕ
  period : ℕ
  pos : 0 < period
  points : Finset ℕ
  residues : Finset ℕ
  small : ∀ a ∈ residues, a < period
  clean : ∀ n ∈ points, offset ≤ n → (n - offset) % period ∉ residues

namespace ZeroList

def Contains (Z : ZeroList) (n : ℕ) : Prop :=
  n ∈ Z.points ∨ Z.offset ≤ n ∧ (n - Z.offset) % Z.period ∈ Z.residues

instance (Z : ZeroList) (n : ℕ) : Decidable (Z.Contains n) := by
  unfold Contains
  infer_instance

theorem contains_iff (Z : ZeroList) (n : ℕ) :
    Z.Contains n ↔ n ∈ Z.points ∨ ∃ a ∈ Z.residues, ∃ t : ℕ, n = Z.offset + (Z.period * t + a) := by
  unfold Contains
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨hn, ha⟩
    exact ⟨_, ha, (n - Z.offset) / Z.period, by rw [Nat.div_add_mod, Nat.add_sub_of_le hn]⟩
  · rintro ⟨a, ha, t, rfl⟩
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rwa [Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt (Z.small a ha)]

/-- Remove all duplicates, including points already on a full progression. -/
def normalize (s P : ℕ) (hP : 0 < P) (S A : Finset ℕ) (hA : ∀ a ∈ A, a < P) : ZeroList where
  offset := s
  period := P
  pos := hP
  points := S.filter fun n => ¬ (s ≤ n ∧ (n - s) % P ∈ A)
  residues := A
  small := hA
  clean := fun _ h hn ha => (Finset.mem_filter.mp h).2 ⟨hn, ha⟩

theorem normalize_iff (s P : ℕ) (hP : 0 < P) (S A : Finset ℕ)
    (hA : ∀ a ∈ A, a < P) (n : ℕ) :
    (normalize s P hP S A hA).Contains n ↔
      n ∈ S ∨ ∃ a ∈ A, ∃ t : ℕ, n = s + (P*t+a) := by
  have he : s ≤ n ∧ (n - s) % P ∈ A ↔ ∃ a ∈ A, ∃ t : ℕ, n = s + (P*t+a) := by
    constructor
    · rintro ⟨hn, ha⟩
      exact ⟨_, ha, (n-s)/P, by rw [Nat.div_add_mod, Nat.add_sub_of_le hn]⟩
    · rintro ⟨a, ha, t, rfl⟩
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rwa [Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt (hA a ha)]
  rw [← he]
  simp only [Contains, normalize, Finset.mem_filter]
  tauto

end ZeroList
end Skolem

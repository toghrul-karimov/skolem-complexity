import Skolem.CompanionDescent

/-! Remove zero characteristic roots, including the case of a purely nilpotent input. -/
namespace Skolem
open Polynomial
noncomputable section

def dropFirstCoeff {d : ℕ} (a : Fin (d + 1) → ℤ) : LinearRecurrence ℤ :=
  ⟨d, fun i => a i.succ⟩

theorem dropFirstCoeff_charPoly {d : ℕ} (a : Fin (d + 1) → ℤ) (ha : a 0 = 0) :
    (LinearRecurrence.mk (d+1) a).charPoly = X * (dropFirstCoeff a).charPoly := by
  simp only [LinearRecurrence.charPoly, dropFirstCoeff, mul_sub, Finset.mul_sum,
    X_mul_monomial, Fin.sum_univ_succ, ha, map_zero, zero_add, Fin.val_succ]
  rfl

theorem dropFirstCoeff_solution {d : ℕ} (a : Fin (d + 1) → ℤ) (ha : a 0 = 0)
    (u : ℕ → ℤ) (hu : (LinearRecurrence.mk (d+1) a).IsSolution u) :
    (dropFirstCoeff a).IsSolution (fun n => u (1 + n)) := by
  intro n
  have he := hu n
  simp only [Fin.sum_univ_succ, ha, zero_mul, zero_add, Fin.val_succ] at he
  simp only [dropFirstCoeff, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at he ⊢
  exact he

/-- The order-zero convention makes the entire solution zero. -/
theorem zero_order_solution (R : LinearRecurrence ℤ) (v : ℕ → ℤ)
    (hv : R.IsSolution v) (hd : R.order = 0) : ∀ n, v n = 0 := by
  cases R with
  | mk d a =>
    change d = 0 at hd
    subst d
    intro n
    simpa using hv n

/-- The discarded terms are exactly the first s entries, and the remaining
initial data are a suffix of the supplied initial tuple. -/
theorem remove_zero_roots (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u) :
    ∃ (s : ℕ) (R : LinearRecurrence ℤ), s + R.order = E.order ∧
      E.charPoly = X ^ s * R.charPoly ∧ R.IsSolution (fun n => u (s + n)) ∧
      ((R.order = 0 ∧ ∀ n, u (s + n) = 0) ∨ ∃ h : 0 < R.order, R.coeffs ⟨0,h⟩ ≠ 0) := by
  cases E with
  | mk d a =>
    induction d generalizing u with
    | zero =>
      exact ⟨0, ⟨0,a⟩, rfl, by simp, by simpa, Or.inl ⟨rfl, by
        simpa using zero_order_solution _ u hu rfl⟩⟩
    | succ d ih =>
      by_cases h : a 0 = 0
      · obtain ⟨s, R, he, hp, hv, hr⟩ :=
          ih (fun n => u (1 + n)) (fun i => a i.succ) (dropFirstCoeff_solution a h u hu)
        refine ⟨1 + s, R, ?_, ?_, ?_, ?_⟩
        · change s + R.order = d at he
          change 1 + s + R.order = d + 1
          omega
        · rw [dropFirstCoeff_charPoly a h, pow_add, pow_one, mul_assoc]
          exact congrArg (X * ·) hp
        · simpa only [Nat.add_assoc] using hv
        · simpa only [Nat.add_assoc] using hr
      · exact ⟨0, ⟨d+1,a⟩, Nat.zero_add _, by simp, by simpa, Or.inr ⟨Nat.succ_pos d, h⟩⟩

end
end Skolem

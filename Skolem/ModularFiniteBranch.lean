import Skolem.ModularSearch

/-!
# Why a finite search recovers every isolated zero

Consider the subsequence at indices `q*t+a`. Its first `d` terms tell us
whether it vanishes identically. Otherwise, a digit search of any positive
depth returns at most `d-1` candidates. Thus even a single zero on this
subsequence beyond `U` is impossible if every such zero repeats with step
`P`. Taking every `q`th repetition would give `d` distinct zeros on this
subsequence, which we could capture in a sufficiently long digit search.
-/

namespace Skolem

open Finset

variable {d p q R U P : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin d) (Fin d) ℤ

/-- In the binomial expansion at `t`, the last coefficient is `p^t`.
Once the preceding moments vanish, a zero at `t` forces moment `t` to vanish. -/
theorem modular_progression_moments_iff (A D : Mat) (ℓ : Mat →ₗ[ℤ] ℤ)
    (hq : A^q = 1 + (p : ℤ) • D) (a : ℕ) :
    (∀ j < d, ℓ (A^a * D^j) = 0) ↔ (∀ t < d, ℓ (A^(q*t+a)) = 0) := by
  refine ⟨fun h t _ => modular_progression_zero A D ℓ hq a h t, ?_⟩
  intro h t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have he := h t ht
    rw [modular_matrix_expand A D ℓ hq, sum_range_succ] at he
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [sum_eq_zero (fun j hj => by
      rw [ih j (mem_range.mp hj) ((mem_range.mp hj).trans ht), mul_zero, mul_zero]),
      zero_add, Nat.choose_self, Nat.cast_one, one_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hp)

/-- The bound on a nonzero branch and coverage of its zeros hold for any
chosen search depth whose range contains the interval through `U`. -/
theorem modular_finite_branch (hd : 0 < d) (hp : d+1 < p)
    (A D : Mat) (ℓ : Mat →ₗ[ℤ] ℤ) (hq0 : 0 < q)
    (hq : A^q = 1 + (p : ℤ) • D) (a : ℕ)
    (hnz : ¬ ∀ j < d, ℓ (A^a * D^j) = 0) (hR : 0 < R) (hU : U < p^R)
    {T : Finset ℕ} (hT : ModularBranch p A D ℓ q a R T) (hP : 0 < P)
    (hlate : ∀ n : ℕ, U < n → ℓ (A^n) = 0 → ∀ j : ℕ, ℓ (A^(n + P*j)) = 0) :
    T.card ≤ d-1 ∧ ∀ t : ℕ, ℓ (A^(q*t+a)) = 0 → q*t+a ≤ U ∧ t ∈ T := by
  have hnonzero : ¬ ∀ t : ℕ, ℓ (A^(q*t+a)) = 0 := fun h =>
    hnz ((modular_progression_moments_iff A D ℓ hq a).mpr (fun t _ => h t))
  have branch {r : ℕ} (hr : 0 < r) {S : Finset ℕ} (hs : ModularBranch p A D ℓ q a r S) :=
    (modular_branch_spec A D ℓ hq a hr hs).resolve_left (fun h => hnonzero h.1)
  obtain ⟨hc, _, hm⟩ := branch hR hT
  refine ⟨hc, fun t ht => ?_⟩
  have hle : q*t+a ≤ U := by
    by_contra! hgt
    -- This longer search is only used to prove the bound.
    let r := Nat.log p (t+P*d) + 1
    have hr : t+P*d < p^r := Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _
    obtain ⟨S, hs⟩ := modular_branch_exists hd hp A D ℓ hq a r
    obtain ⟨hcard, _, hmem⟩ := branch (Nat.succ_pos _) hs
    let f := fun i : ℕ => t+P*i
    have hinj : Function.Injective f := fun _ _ he =>
      Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel he)
    have hsub : (range d).image f ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      apply hmem _ ((Nat.add_le_add_left (Nat.mul_le_mul_left P (mem_range.mp hi).le) t).trans_lt hr)
      rw [show q*f i+a = q*t+a + P*(q*i) by unfold f; ring]
      exact hlate _ hgt ht _
    have hcount := card_le_card hsub
    rw [card_image_of_injective _ hinj, card_range] at hcount
    omega
  have hsmall : t ≤ q*t+a := (Nat.le_mul_of_pos_left t hq0).trans (Nat.le_add_right _ _)
  exact ⟨hle, hm _ ((hsmall.trans hle).trans_lt hU) ht⟩

end Skolem

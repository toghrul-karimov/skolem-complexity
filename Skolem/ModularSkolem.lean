import Skolem.ModularLRS
import Skolem.ModularHorizon

/-!
# From unrestricted Skolem to the finite modular test

We first check the prefix discarded when removing zero roots. If that
already finds a zero, or if the remaining recurrence has order zero, the
answer is yes. We encode this immediate answer by the constant circuit 0.

In all other cases, the detector bounds how far we need to look. We use
the original order and size in the exceptional bound, as in the survey.
The circuit tests the original tail, not the detector.
-/

namespace Skolem
open Polynomial
open scoped Classical

/-- A concrete admissible bit bound for the detector of order r and period P. -/
def detectorBits (R : LinearRecurrence ℤ) (w : ℕ → ℤ) (P : ℕ) : ℕ :=
  max (lrsSize R w) (nu P)

theorem detectorBits_spec (R : LinearRecurrence ℤ) (w : ℕ → ℤ) (P : ℕ) :
    let b := detectorBits R w P
    R.order ≤ b ∧ (∀ i, (R.coeffs i).natAbs ≤ 2^b) ∧
    (∀ i : Fin R.order, (w i).natAbs ≤ 2^b) ∧ P ≤ 2^b := by
  intro b
  have hb : R.order + 2 + nu (lrsMagnitude R w) ≤ b := le_max_left _ _
  have hp : nu P ≤ b := le_max_right _ _
  have h (x : ℕ) (hx : nu x ≤ b) : x ≤ 2^b :=
    (Nat.le_succ x).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) hx))
  have hm := h (lrsMagnitude R w) (by omega)
  exact ⟨by omega, fun i => (coeff_le_lrsMagnitude R w i).trans hm,
    fun i => (initial_le_lrsMagnitude R w i).trans hm, h P hp⟩

/-- The immediate answer or the construction on a positive-order tail.
The predicate records the actual detector and the bound used in the search. -/
def ModularDecision (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (C : Circuit) : Prop :=
  let e := E.charPoly.rootMultiplicity 0
  let v := fun n => u (e+n)
  let H := linearPrefix (classCount E) E.order (lrsSize E u)
  ∃ (F : LinearRecurrence ℤ) (hv : F.IsSolution v),
    e + F.order = E.order ∧ E.charPoly = X^e * F.charPoly ∧
    ((((∃ n < e, u n = 0) ∨ F.order = 0) ∧ C = Circuit.const 0) ∨
      ∃ (hd : 0 < F.order) (R : LinearRecurrence ℤ) (w : ℕ → ℤ) (S : Finset ℕ),
      let P := torsionPeriod (distinctCount F)
      let b := detectorBits R w P
      F.coeffs ⟨0,hd⟩ ≠ 0 ∧ 0 < R.order ∧ R.order ≤ F.order^4 ∧ R.IsSolution w ∧
      R.charPoly ∣ (X^P-1)^(2*F.order^2) ∧
      (∀ n, w n = 0 ↔ ∀ B ∈ lrsClasses F, z F v hv B n = 0) ∧
      ModularSearch F v (max H (2^(5*b^2+4*b+1))) S C)

/-- Unrestricted order, arbitrary multiplicities, and possible zero roots.
The conclusion includes the integer identity and the error bound for
uniform finite samples. Running time is a separate assertion. -/
theorem modular_skolem (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u) :
    ∃ C, ModularDecision E u C ∧ ((∃ n, u n = 0) ↔ C.eval ℤ = 0) ∧
      C.OneSided (∃ n, u n = 0) := by
  obtain ⟨e,F,he,hf,hv,hcase⟩ := remove_zero_roots E u hu
  have hn := tail_no_zero F (hcase.imp_left And.left)
  have heq := tail_shift_eq_multiplicity E F e hf hn
  let v := fun n => u (e+n)
  let H := linearPrefix (classCount E) E.order (lrsSize E u)
  by_cases h : (∃ n < e, u n = 0) ∨ F.order = 0
  · have hy : ∃ n, u n = 0 := by
      rcases h with ⟨n,_,hzero⟩ | hzero
      · exact ⟨n,hzero⟩
      · exact ⟨e+0,zero_order_solution F v hv hzero 0⟩
    have hc : (∃ n, u n = 0) ↔ (Circuit.const 0).eval ℤ = 0 := by
      simp [hy, Circuit.eval]
    refine ⟨_, ?_, hc, Circuit.modular_test_correct _ hc⟩
    unfold ModularDecision
    rw [heq]
    exact ⟨F,hv,he,hf,Or.inl ⟨h,rfl⟩⟩
  obtain ⟨hd,hc⟩ := hcase.resolve_left fun hh => h (Or.inr hh.1)
  have hk : classCount F = classCount E :=
    (tail_parameters F F 0 (by simp) hn).2.symm.trans (tail_parameters E F e hf hn).2
  have hH : linearPrefix (classCount F) F.order (lrsSize F v) ≤ H := by
    have hL : lrsSize F v ≤ lrsSize E u := tail_size_le E F u e he hf
    dsimp [H,linearPrefix]
    rw [hk]
    split_ifs
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (show F.order ≤ E.order by omega) _)) hL
    · exact le_rfl
  obtain ⟨R,w,hr,hord,hw,hdiv,_,hz,ht⟩ := modular_horizon F v hv hd hc
  let P := torsionPeriod (distinctCount F)
  let b := detectorBits R w P
  obtain ⟨hb,hcoeff,hinit,hp⟩ := detectorBits_spec R w P
  let U := max H (2^(5*b^2+4*b+1))
  have hall : (∃ n, u n = 0) ↔ ∃ n ≤ U, v n = 0 := by
    constructor
    · rintro ⟨n,hzero⟩
      have hne : e ≤ n := le_of_not_gt fun hlt => h (Or.inl ⟨n,hlt,hzero⟩)
      have htail : v (n-e) = 0 := by simpa [v,Nat.add_sub_of_le hne] using hzero
      obtain ⟨m,hm,hm0⟩ := (ht b hb hcoeff hinit hp).mp ⟨_,htail⟩
      exact ⟨m,hm.trans (max_le_max hH le_rfl),hm0⟩
    · rintro ⟨n,_,hz⟩
      exact ⟨e+n,hz⟩
  obtain ⟨S,C,hs,heval,_⟩ := modular_bounded_skolem F v hv hd hc U
  have ha := hall.trans heval
  refine ⟨C,?_,ha,Circuit.modular_test_correct _ ha⟩
  unfold ModularDecision
  rw [heq]
  exact ⟨F,hv,he,hf,Or.inr ⟨hd,R,w,S,hc,hr,hord,hw,hdiv,hz,hs⟩⟩

end Skolem

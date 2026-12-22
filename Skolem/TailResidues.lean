import Skolem.StructuralTheorem
import Skolem.ResidueLists
import Skolem.ZeroRootTail

/-! A finite algebraic description of the tail, including an order-zero recurrence. -/
namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

theorem tail_residues (R : LinearRecurrence ℤ) (v : ℕ → ℤ) (hv : R.IsSolution v)
    (hr : R.order = 0 ∨ ∃ h : 0 < R.order, R.coeffs ⟨0,h⟩ ≠ 0) :
    let P := torsionPeriod (lrsRoots R).card
    let H := searchCutoff (lrsClasses R).card (lrsSize R v)
    ∃ q : ℕ → ℚ[X], (∀ a, (q a).degree < (R.order^4 : ℕ)) ∧
      ∀ n, v n = 0 ↔ (n ≤ H ∧ v n = 0) ∨ ∃ a < P, ∃ t : ℕ, n = P*t+a ∧ (q a).eval (t : ℚ) = 0 := by
  intro P H
  have hP : 0 < P := torsionPeriod_pos _
  rcases hr with h | ⟨hN,hc⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun n => ⟨fun _ => ?_, fun _ =>
      zero_order_solution R v hv h n⟩⟩
    exact Or.inr ⟨n % P, Nat.mod_lt n hP, n/P, (Nat.div_add_mod n P).symm, eval_zero⟩
  obtain ⟨A,w,_,hd,hw,hdiv,_,hz⟩ := exists_detection_recurrence R v hv hN hc
  choose q hq he using torsion_residue A w hw hP hdiv
  refine ⟨q, fun a => (hq a).trans_le (by exact_mod_cast hd), fun n => ?_⟩
  refine (detector_point_iff R v hv hN hc w hz n).trans (or_congr Iff.rfl ?_)
  constructor
  · intro hn
    refine ⟨n % P, Nat.mod_lt n hP, n/P, (Nat.div_add_mod n P).symm, ?_⟩
    rw [he, Nat.div_add_mod, hn, Int.cast_zero]
  · rintro ⟨a, _, t, rfl, ht⟩
    rwa [he, Int.cast_eq_zero] at ht

theorem assemble_correct (u : ℕ → ℤ) (s P H : ℕ) (hP : 0 < P) (q : ℕ → ℚ[X])
    (h : ∀ n, u (s+n) = 0 ↔ (n ≤ H ∧ u (s+n) = 0) ∨
      ∃ a < P, ∃ t : ℕ, n = P*t+a ∧ (q a).eval (t : ℚ) = 0) (n : ℕ) :
    (assemble u (s+H+1) s P hP q).Contains n ↔ u n = 0 := by
  rw [assemble_iff]
  constructor
  · rintro (⟨_, hn⟩ | ⟨a, ha, t, rfl, ht⟩)
    · exact hn
    · exact (h _).mpr (Or.inr ⟨a, ha, t, rfl, ht⟩)
  · intro hn
    by_cases hpre : n < s+H+1
    · exact Or.inl ⟨hpre, hn⟩
    have he := Nat.add_sub_of_le (show s ≤ n by omega)
    rcases (h (n-s)).mp (by rwa [he]) with ⟨hle, _⟩ | ⟨a,ha,t,heq,ht⟩
    · omega
    · exact Or.inr ⟨a,ha,t,by rw [← heq, he],ht⟩

end
end Skolem

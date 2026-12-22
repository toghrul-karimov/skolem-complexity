import Skolem.TorsionResidue

/-!
Growth of powers, without diagonalisation or eigenvector condition numbers.
Peel off one linear factor of an annihilator and telescope along an orbit.
-/

namespace Skolem
open Polynomial
noncomputable section

section Orbit

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem orbit_telescope (B : Module.End ℂ V) (x : V)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) (D : ℝ)
    (hD : ∀ i < n, ‖(B ^ i) (B x - z • x)‖ ≤ D) :
    ‖(B ^ n) x‖ ≤ ‖x‖ + n * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (B ^ (n + 1)) x = (B ^ n) (B x - z • x) + z • (B ^ n) x := by
      rw [pow_succ, Module.End.mul_apply, map_sub, map_smul, sub_add_cancel]
    rw [he, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    have h₁ := hD n n.lt_succ_self
    have h₂ := ih (fun i hi => hD i (hi.trans n.lt_succ_self))
    rw [norm_smul]
    have h₃ := mul_le_of_le_one_left (norm_nonneg ((B ^ n) x)) hz
    linarith

/-- A multiset retains every multiplicity. -/
theorem orbit_growth (B : Module.End ℂ V) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ v, ‖B v‖ ≤ M * ‖v‖) (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (x : V) (hx : (aeval B (s.map (fun z => X - C z)).prod) x = 0)
    (n : ℕ) :
    ‖(B ^ n) x‖ ≤ ‖x‖ * (((n : ℝ) + 1) * (M + 1)) ^ s.card := by
  induction s using Multiset.induction_on generalizing x n with
  | empty =>
    simp at hx
    simp [hx]
  | cons z s ih =>
    have hz := hs z (Multiset.mem_cons_self _ _)
    have hs' : ∀ y ∈ s, ‖y‖ ≤ 1 := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply,
      map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply] at hx
    let A : ℝ := ((n : ℝ) + 1) * (M + 1)
    have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (Nat.cast_nonneg _)) (le_add_of_nonneg_left hM)
    have hsub : ‖B x - z • x‖ ≤ ‖x‖ * (M + 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]
      have h := mul_le_of_le_one_left (norm_nonneg x) hz
      linarith [hB x]
    refine (orbit_telescope B x z hz n (‖x‖ * (M + 1) * A ^ s.card) ?_).trans ?_
    · intro i hi
      apply (ih hs' _ hx i).trans
      unfold A
      gcongr
    · rw [Multiset.card_cons, pow_succ]
      change _ ≤ ‖x‖ * (A ^ s.card * A)
      have hle : ‖x‖ ≤ ‖x‖ * (M + 1) * A ^ s.card :=
        (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left hM)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA))
      apply (add_le_add_left hle _).trans
      unfold A
      exact le_of_eq (by ring)

end Orbit

def torsionGrowth (d C n : ℕ) : ℕ := ((n + 1) * (d * C + 2)) ^ d

theorem torsionGrowth_mono (d C : ℕ) : Monotone (torsionGrowth d C) := by
  intro i j h
  unfold torsionGrowth
  gcongr

private theorem complex_norm_int (m : ℤ) : ‖(m : ℂ)‖ = (m.natAbs : ℝ) := by
  rw [Complex.norm_intCast]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem complex_companion_norm (E : LinearRecurrence ℤ) {C : ℕ}
    (hc : ∀ i, (E.coeffs i).natAbs ≤ C) (v : Fin E.order → ℂ) :
    ‖(castRecurrence E ℂ).tupleSucc v‖ ≤ ((E.order : ℝ) * C + 1) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖if h : (i : ℕ) + 1 < E.order then v ⟨i.val + 1, h⟩
      else ∑ k, (E.coeffs k : ℂ) * v k‖ ≤ _
  split_ifs with h
  · exact (norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_left (by positivity)))
  · calc
      _ ≤ ∑ _k : Fin E.order, (C : ℝ) * ‖v‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
        intro k _
        rw [norm_mul, complex_norm_int]
        exact mul_le_mul (by exact_mod_cast hc k) (norm_le_pi_norm v k)
          (norm_nonneg _) (Nat.cast_nonneg _)
      _ = E.order * (C : ℝ) * ‖v‖ := by simp [mul_assoc]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

theorem torsion_charPoly_roots (E : LinearRecurrence ℤ) {P e : ℕ} (hP : 0 < P)
    (hdiv : E.charPoly ∣ (X ^ P - 1) ^ e)
    (z : ℂ) (hz : (castRecurrence E ℂ).charPoly.IsRoot z) : IsOfFinOrder z := by
  rw [castRecurrence_charPoly] at hz
  have he := hz.dvd (Polynomial.map_dvd _ hdiv)
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    IsRoot.def, eval_pow, eval_sub, eval_X, eval_one] at he
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨P, hP, sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)⟩

theorem complex_companion_growth (E : LinearRecurrence ℤ) {C : ℕ}
    (hc : ∀ i, (E.coeffs i).natAbs ≤ C)
    (ht : ∀ z : ℂ, (castRecurrence E ℂ).charPoly.IsRoot z → IsOfFinOrder z)
    (v : Fin E.order → ℂ) (n : ℕ) :
    ‖((castRecurrence E ℂ).tupleSucc ^ n) v‖ ≤ ‖v‖ * torsionGrowth E.order C n := by
  let R := castRecurrence E ℂ
  have hs := IsAlgClosed.splits R.charPoly
  have hv : (aeval R.tupleSucc (R.charPoly.roots.map (fun z => X - Polynomial.C z)).prod) v = 0 := by
    rw [← hs.eq_prod_roots_of_monic R.charPoly_monic, tupleSucc_aeval_charPoly]
    rfl
  have h := orbit_growth R.tupleSucc (by positivity) (complex_companion_norm E hc)
    R.charPoly.roots (fun z hz => (ht z ((mem_roots R.charPoly_monic.ne_zero).mp hz)).norm_eq_one.le)
    v hv n
  rw [← hs.natDegree_eq_card_roots, natDegree_eq_of_degree_eq_some R.charPoly_degree_eq_order] at h
  unfold torsionGrowth
  push_cast
  rw [show (E.order : ℝ) * C + 1 + 1 = E.order * (C : ℝ) + 2 by ring] at h
  exact h

/-- Simultaneous bound on an entire shifted vector. -/
theorem torsion_values_growth (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) {C H : ℕ}
    (hc : ∀ i, (E.coeffs i).natAbs ≤ C) (hv : ∀ i : Fin E.order, (w i).natAbs ≤ H)
    (ht : ∀ z : ℂ, (castRecurrence E ℂ).charPoly.IsRoot z → IsOfFinOrder z)
    (n : ℕ) (i : Fin E.order) :
    (w (n + i)).natAbs ≤ H * torsionGrowth E.order C n := by
  let v : Fin E.order → ℂ := fun i => (w i : ℂ)
  have hv' : ‖v‖ ≤ H := by
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro j
    rw [show v j = (w j : ℂ) from rfl, complex_norm_int]
    exact_mod_cast hv j
  have h := (norm_le_pi_norm _ i).trans ((complex_companion_growth E hc ht v n).trans
    (mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg _)))
  have he : ((castRecurrence E ℂ).tupleSucc ^ n) v i = (w (n + i) : ℂ) :=
    tupleSucc_pow_solution _ _ (castRecurrence_isSolution E ℂ w hw) _ _
  rw [he, complex_norm_int] at h
  exact_mod_cast h

/-- Bound on every entry of every integer matrix power. -/
theorem torsion_entry_growth (E : LinearRecurrence ℤ) {C : ℕ}
    (hc : ∀ i, (E.coeffs i).natAbs ≤ C)
    (ht : ∀ z : ℂ, (castRecurrence E ℂ).charPoly.IsRoot z → IsOfFinOrder z)
    (n : ℕ) (i j : Fin E.order) :
    (LinearMap.toMatrix' (E.tupleSucc ^ n) i j).natAbs ≤ torsionGrowth E.order C n := by
  let v : Fin E.order → ℤ := Pi.single j 1
  let w := E.mkSol v
  have hv : (fun k : Fin E.order => w k) = v := funext (E.mkSol_eq_init v)
  have hb : ∀ k : Fin E.order, (w k).natAbs ≤ 1 := by
    intro k
    rw [show w k = v k from E.mkSol_eq_init v k]
    simp [v, Pi.single_apply]
    split <;> simp
  have h := torsion_values_growth E w (E.is_sol_mkSol v) hc hb ht n i
  rw [← integer_tupleSucc_pow_solution E w (E.is_sol_mkSol v), hv, one_mul] at h
  rw [LinearMap.toMatrix'_apply]
  exact h

theorem torsion_term_growth (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) {C H : ℕ}
    (hc : ∀ i, (E.coeffs i).natAbs ≤ C) (hv : ∀ i : Fin E.order, (w i).natAbs ≤ H)
    {P e : ℕ} (hP : 0 < P) (hdiv : E.charPoly ∣ (X ^ P - 1) ^ e) (n : ℕ) :
    (w n).natAbs ≤ H * torsionGrowth E.order C n := by
  by_cases h : 0 < E.order
  · exact torsion_values_growth E w hw hc hv (torsion_charPoly_roots E hP hdiv) n ⟨0,h⟩
  have hi : IsEmpty (Fin E.order) := ⟨fun i => h (Nat.zero_lt_of_lt i.isLt)⟩
  have hz := hw n
  rw [Finset.sum_of_isEmpty, Nat.eq_zero_of_not_pos h, Nat.add_zero] at hz
  simp [hz]

end
end Skolem

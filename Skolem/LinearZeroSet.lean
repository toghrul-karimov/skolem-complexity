import Skolem.LinearExceptional
import Skolem.FullZeroSet

/-!
The shortened scan and the residue-polynomial description, in the original
coordinates.  Only the prefix of this representation is bounded linearly.
A finite point supplied by a nonzero residue polynomial may be much later.
-/

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

/-- On the invertible tail no exceptional search is needed for at most one class. -/
def linearPrefix (k N L : ℕ) : ℕ :=
  if 2 ≤ k then cutoffF k * N ^ 4 * L else 0

/-- Number of input terms inspected, including the zero-root prefix and
both endpoints of the exceptional interval on the tail. -/
def linearScan (E : LinearRecurrence ℤ) (u : ℕ → ℤ) : ℕ :=
  E.charPoly.rootMultiplicity 0 + linearPrefix (classCount E) E.order (lrsSize E u) + 1

private theorem linear_tail_residues (R : LinearRecurrence ℤ) (v : ℕ → ℤ) (hv : R.IsSolution v) (H : ℕ)
    (hr : R.order = 0 ∨ ∃ h : 0 < R.order, R.coeffs ⟨0,h⟩ ≠ 0)
    (hH : linearPrefix (lrsClasses R).card R.order (lrsSize R v) ≤ H) :
    let P := torsionPeriod (lrsRoots R).card
    ∃ q : ℕ → ℚ[X], (∀ a, (q a).degree < (R.order^4 : ℕ)) ∧
      ∀ n, v n = 0 ↔ (n ≤ H ∧ v n = 0) ∨ ∃ a < P, ∃ t : ℕ, n = P*t+a ∧ (q a).eval (t : ℚ) = 0 := by
  intro P
  have hP : 0 < P := torsionPeriod_pos _
  rcases hr with h | ⟨hN,hc⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun n => ⟨fun _ => ?_, fun _ =>
      zero_order_solution R v hv h n⟩⟩
    exact Or.inr ⟨n % P, Nat.mod_lt n hP, n/P, (Nat.div_add_mod n P).symm, eval_zero⟩
  obtain ⟨A,w,_,hd,hw,hdiv,_,hz⟩ := exists_detection_recurrence R v hv hN hc
  choose q hq he using torsion_residue A w hw hP hdiv
  refine ⟨q, fun a => (hq a).trans_le (by exact_mod_cast hd), fun n => ?_⟩
  have hpt : v n = 0 ↔ (n ≤ H ∧ v n = 0) ∨ w n = 0 := by
    refine ⟨fun hn => ?_, Or.rec And.right (fun hw' => zero_of_all_classes R v hv n ((hz n).mp hw'))⟩
    by_cases h : ∀ C ∈ lrsClasses R, z R v hv C n = 0
    · exact Or.inr ((hz n).mpr h)
    · push Not at h
      obtain ⟨hk, hle, _⟩ := exceptional_zero_linear R v hv hN hc n hn h
      rw [linearPrefix, ite_eq_left hk] at hH
      exact Or.inl ⟨hle.trans hH, hn⟩
  refine hpt.trans (or_congr Iff.rfl ?_)
  constructor
  · intro hn
    refine ⟨n % P, Nat.mod_lt n hP, n/P, (Nat.div_add_mod n P).symm, ?_⟩
    rw [he, Nat.div_add_mod, hn, Int.cast_zero]
  · rintro ⟨a, _, t, rfl, ht⟩
    rwa [he, Int.cast_eq_zero] at ht

/-- For every integer recurrence, use the supplied order and the full input
size to choose the prefix, so its length can be specified before reindexing. -/
theorem full_zero_set_linear (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u) :
    let e := E.charPoly.rootMultiplicity 0
    let P := torsionPeriod (distinctCount E)
    ∃ q : ℕ → ℚ[X], (∀ a, (q a).degree < (E.order ^ 4 : ℕ)) ∧
      ∀ n, (assemble u (linearScan E u) e P (torsionPeriod_pos _) q).Contains n ↔ u n = 0 := by
  intro e P
  obtain ⟨r,R,hr,hp,hv,hcase⟩ := remove_zero_roots E u hu
  let v := fun n => u (r+n)
  have hc := hcase.imp_left And.left
  have hn := tail_no_zero R hc
  obtain ⟨hm,hk⟩ := tail_parameters E R r hp hn
  have he : e = r := tail_shift_eq_multiplicity E R r hp hn
  let H := linearPrefix (classCount E) E.order (lrsSize E u)
  have hN : R.order ≤ E.order := by omega
  have hL : lrsSize R v ≤ lrsSize E u := tail_size_le E R u r hr hp
  have hH : linearPrefix (lrsClasses R).card R.order (lrsSize R v) ≤ H := by
    change (lrsClasses R).card = classCount E at hk
    dsimp [H, linearPrefix]
    rw [hk]
    split_ifs
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)) hL
    · exact le_rfl
  obtain ⟨q,hq,h⟩ := linear_tail_residues R v hv H hc hH
  refine ⟨q, fun a => (hq a).trans_le ?_, ?_⟩
  · exact_mod_cast Nat.pow_le_pow_left hN 4
  · have ht : (lrsRoots R).card = distinctCount E := hm
    rw [ht] at h
    change ∀ n, (assemble u (e + H + 1) e P _ q).Contains n ↔ u n = 0
    rw [he]
    exact assemble_correct u r P H (torsionPeriod_pos _) q h

/-- Includes the discarded initial terms. This is uniform in all recurrences
of order at most B and does not require the nonzero-root hypothesis. -/
theorem linearScan_le_fixed_order (E : LinearRecurrence ℤ) (u : ℕ → ℤ)
    (hu : E.IsSolution u) {B : ℕ} (hB : E.order ≤ B) :
    linearScan E u ≤ (fixedOrderFactor B + 1) * lrsSize E u := by
  obtain ⟨r,R,hr,hp,_,hcase⟩ := remove_zero_roots E u hu
  have he := tail_shift_eq_multiplicity E R r hp (tail_no_zero R (hcase.imp_left And.left))
  have hrL : r + 1 ≤ lrsSize E u := by unfold lrsSize; omega
  have hk := (input_parameters_le E).1.trans ((input_parameters_le E).2.trans hB)
  have hν : nu (classCount E) ≤ nu B := Nat.clog_mono_right 2 (Nat.add_le_add_right hk 1)
  have ht : linearPrefix (classCount E) E.order (lrsSize E u) ≤
      fixedOrderFactor B * lrsSize E u := by
    unfold linearPrefix fixedOrderFactor
    split_ifs with h
    · have hpow := (cutoffF_le h).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hν)))
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow (Nat.pow_le_pow_left hB _))
    · exact Nat.zero_le _
  rw [linearScan, he, add_mul, one_mul]
  omega

end
end Skolem

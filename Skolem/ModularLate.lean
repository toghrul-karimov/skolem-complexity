import Skolem.ModularHorizon

/-!
# A zero beyond the search interval belongs to an infinite progression

To list all zeros we need more than a short witness. On a residue where
the detector polynomial is nonzero, the sample estimate used to find a
short witness bounds every root. Consequently any later zero must come
from a polynomial that vanishes identically.
-/

namespace Skolem

open Polynomial

/-- In a residue containing a sufficiently late zero, every term is zero. -/
theorem torsion_late_residue (R : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : R.IsSolution w) {C H : ℕ}
    (hc : ∀ i, (R.coeffs i).natAbs ≤ C) (hv : ∀ i : Fin R.order, (w i).natAbs ≤ H)
    {P e : ℕ} (hP : 0 < P) (hdiv : R.charPoly ∣ (X ^ P - 1) ^ e)
    {a t : ℕ} (ha : a < P) (ht : w (P*t+a) = 0)
    (hlate : torsionWitnessBound R.order C H P ≤ P*t+a) :
    ∀ r : ℕ, w (P*r+a) = 0 := by
  obtain ⟨f, hf, he⟩ := torsion_residue_integer R w hw hdiv a
  have hzero : f = 0 := by
    by_contra h
    obtain ⟨j,hj,hj'⟩ := exists_nonzero_sample hf h
    have hjb : P*j+a ≤ P*(R.order+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_left P hj.le) ha.le
    let M := H * torsionGrowth R.order C (P * (R.order+1))
    have hjf : (f.eval (j : ℤ)).natAbs ≤ R.order.factorial * M := by
      rw [he, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ ((torsion_term_growth R w hw hc hv hP hdiv _).trans
        (Nat.mul_le_mul_left _ (torsionGrowth_mono _ _ hjb)))
    have hft : f.eval (t : ℤ) = 0 := by rw [he, ht, mul_zero]
    have hsmall := (integer_sample_root_bound hj' hft).trans (Nat.add_le_add hj.le hjf)
    apply hlate.not_gt
    calc
      P*t+a < P*(t+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left P (by change t+1 ≤ R.order+1+R.order.factorial*M; omega)
  intro r
  have hr := he r
  rw [hzero, eval_zero, eq_comm, mul_eq_zero] at hr
  exact hr.resolve_left (by exact_mod_cast R.order.factorial_ne_zero)

/-- Every zero later than the endpoint used for decision is followed by
zeros at all positive multiples of the detector period. -/
theorem modular_late_progression (E : LinearRecurrence ℤ) (u : ℕ → ℤ)
    (hu : E.IsSolution u) (hd : 0 < E.order) (hc : E.coeffs ⟨0, hd⟩ ≠ 0)
    (R : LinearRecurrence ℤ) (w : ℕ → ℤ) (hw : R.IsSolution w)
    (hdiv : R.charPoly ∣ (X ^ torsionPeriod (distinctCount E) - 1) ^ (2 * E.order ^ 2))
    (hz : ∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0)
    (b : ℕ) (hb : R.order ≤ b) (hcoeff : ∀ i, (R.coeffs i).natAbs ≤ 2 ^ b)
    (hinit : ∀ i : Fin R.order, (w i).natAbs ≤ 2 ^ b)
    (hp : torsionPeriod (distinctCount E) ≤ 2 ^ b) :
    ∀ n : ℕ, max (linearPrefix (classCount E) E.order (lrsSize E u))
      (2 ^ (5 * b ^ 2 + 4 * b + 1)) < n → u n = 0 →
      ∀ j : ℕ, u (n + torsionPeriod (distinctCount E) * j) = 0 := by
  intro n hn hzero j
  obtain ⟨hprefix, hlarge⟩ := max_lt_iff.mp hn
  have hdet := ((detector_point_iff_linear E u hu hd hc w hz n).mp hzero).resolve_left
    (fun h => hprefix.not_ge h.1)
  let P := torsionPeriod (distinctCount E)
  have he : P*(n/P)+n%P = n := Nat.div_add_mod _ _
  have hP : 0 < P := torsionPeriod_pos _
  have hall := torsion_late_residue R w hw hcoeff hinit hP hdiv
    (Nat.mod_lt n hP) (t := n/P) (by rwa [he])
    (by rw [he]; exact (torsionWitnessBound_le hb le_rfl le_rfl hp).trans hlarge.le)
  apply zero_of_all_classes E u hu
  apply (hz _).mp
  have hj := hall (n/P+j)
  rw [Nat.mul_add, Nat.add_right_comm, he] at hj
  exact hj

end Skolem

import Skolem.ModularBatch
import Skolem.ModularListing
import Skolem.ModularLate
import Skolem.ModularSkolem

/-!
# Listing the entire zero set with one-sided error

We assume that the given recurrence has positive order and nonzero
constant coefficient, as in the paper. Neither the order nor the
multiplicities of the characteristic roots are fixed.

The two periods play different roles. The detector period shows that
each sufficiently late zero repeats. The stride of the digit search
gives the disjoint progressions that we actually output. We test the
remaining finite set of candidates using one shared sample of moduli.
The error event here concerns the infinite set represented by the list.
-/

namespace Skolem

open Polynomial Finset
open scoped Classical

namespace ModularListing

/-- The progressions do not depend on the random words. The only possible
errors are extra points among the finite candidates. -/
def output (B : ModularListing) (z : ℕ) (w : Fin (2*z) → Fin (2^z)) : ZeroList :=
  ZeroList.normalize 0 B.q B.pos (Circuit.screen B.points B.test z w) B.residues B.small

theorem output_iff (B : ModularListing) (z : ℕ) (w : Fin (2*z) → Fin (2^z)) (n : ℕ) :
    (B.output z w).Contains n ↔
      n % B.q ∈ B.residues ∨ n ∈ Circuit.screen B.points B.test z w := by
  simp only [output, ZeroList.normalize, ZeroList.Contains, mem_filter,
    Nat.zero_le, true_and, Nat.sub_zero]
  tauto

/-- For every adequate circuit budget, no sample loses a zero. The
fraction of samples giving an incorrect answer anywhere is at most 1/e. -/
def OneSided (B : ModularListing) (u : ℕ → ℤ) : Prop :=
  ∀ L ≥ Circuit.screenBudget B.points B.test, let z := 4*(L+1)
    (∀ w n, u n = 0 → (B.output z w).Contains n) ∧
    (Fintype.card {w // ¬ ∀ n, (B.output z w).Contains n ↔ u n = 0} : ℝ) /
      Fintype.card (Fin (2*z) → Fin (2^z)) ≤ Real.exp (-1)

theorem Covers.oneSided {B : ModularListing} {u : ℕ → ℤ}
    (h : B.Covers u) : B.OneSided u := by
  intro L hL z
  obtain ⟨hprog,hcover,htest⟩ := h
  obtain ⟨hkeep,herr⟩ := Circuit.screen_correct B.points B.test L hL
  let Z := B.points.filter fun n => (B.test n).eval ℤ = 0
  have keep (w) (n) (hn : u n = 0) : (B.output z w).Contains n := by
    rw [output_iff]
    exact (hcover n hn).imp_right fun hmem =>
      hkeep w (mem_filter.mpr ⟨hmem, (htest n).trans hn⟩)
  have bad (w) (hn : ¬ ∀ n, (B.output z w).Contains n ↔ u n = 0) :
      Circuit.screen B.points B.test z w ≠ Z := by
    intro he
    apply hn
    intro n
    refine ⟨fun hmem => ?_, keep w n⟩
    rw [output_iff, he] at hmem
    rcases hmem with ha | hp
    · exact hprog n ha
    · exact (htest n).symm.trans (mem_filter.mp hp).2
  refine ⟨keep, le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) herr⟩
  exact Nat.cast_le.mpr (Fintype.card_subtype_mono _ _ bad)

end ModularListing

/-- The full randomised listing theorem. The search uses the explicit
detector bound, a small prime, and the finite digit procedure in Prepared.
The numbers of progressions and individual candidate circuits are bounded
before sampling. The time analysis, including gate sharing, is in the paper. -/
theorem randomised_zero_set (E : LinearRecurrence ℤ) (u : ℕ → ℤ)
    (hu : E.IsSolution u) (hd : 0 < E.order) (hc : E.coeffs ⟨0,hd⟩ ≠ 0) :
    let P := torsionPeriod (distinctCount E)
    let H := linearPrefix (classCount E) E.order (lrsSize E u)
    ∃ (R : LinearRecurrence ℤ) (w : ℕ → ℤ),
      0 < R.order ∧ R.order ≤ E.order^4 ∧ R.IsSolution w ∧
      R.charPoly ∣ (X^P-1)^(2*E.order^2) ∧
      (∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) ∧
      let b := detectorBits R w P
      let U := max H (2^(5*b^2+4*b+1))
      ∃ B : ModularListing, B.Prepared E u U ∧
        B.q ≤ ((4*(nu (lrsMagnitude E u)+E.order+2))^2)^E.order ∧
        B.residues.card ≤ B.q ∧ B.points.card ≤ B.q * (E.order-1) ∧
        (∀ n ∈ B.points, n ≤ U ∧ n % B.q ∉ B.residues) ∧
        B.Covers u ∧ B.OneSided u := by
  intro P H
  obtain ⟨R,w,hr,hord,hw,hdiv,_,hz,_⟩ := modular_horizon E u hu hd hc
  refine ⟨R,w,hr,hord,hw,hdiv,hz,?_⟩
  intro b U
  obtain ⟨hb,hcoeff,hinit,hp⟩ := detectorBits_spec R w P
  have hlate := modular_late_progression E u hu hd hc R w hw hdiv hz b hb hcoeff hinit hp
  obtain ⟨B,hB⟩ := ModularListing.prepare E u hu hd hc U
  obtain ⟨hq,hres,hcard,hclean,hcov⟩ := hB.correct hd (torsionPeriod_pos _) hlate
  exact ⟨B,hB,hq,hres,hcard,hclean,hcov,hcov.oneSided⟩

end Skolem

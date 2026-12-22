import Skolem.CRTImplementation
import Skolem.DetectorSearch
import Skolem.HeightSeparationAbc
import Skolem.ImageAlgebra
import Skolem.RandomisedZeroSet

/-!
# On the Complexity of the Skolem Problem

Suppose u satisfies the integer recurrence
    u(n + N) = c(0) u(n) + ⋯ + c(N − 1) u(n + N − 1).
Which indices n satisfy u(n) = 0?

Here E records the coefficients and the order N. The hypothesis hu says
that u satisfies E. Repeated roots are allowed and E need not be minimal.
The size parameter L is N + 2 + ⌈log₂(M + 1)⌉, where M is the largest
of 2 and the absolute values of the coefficients and initial terms.

We start with the complete zero set (Theorem 3). Each proof below points
to the more detailed result in the Skolem directory.
-/

namespace Skolem.Paper

open Polynomial
open scoped Classical

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)
include hu

/-- **Theorem 3. The complete zero set.** Every zero is either a listed
point or a member of a listed arithmetic progression, and conversely.
A `ZeroList` keeps the points and progressions disjoint. The offset is
the multiplicity of the root 0, so this also covers recurrences with c₀ = 0. -/
theorem zero_set :
    ∃ Z : ZeroList,
      (∀ n, u n = 0 ↔
        n ∈ Z.points ∨
        ∃ a ∈ Z.residues, ∃ t : ℕ, n = Z.offset + (Z.period * t + a)) ∧
      Z.offset = E.charPoly.rootMultiplicity 0 ∧
      Z.period = torsionPeriod (distinctCount E) ∧
      Z.points.card ≤ linearScan E u + Z.period * E.order ^ 4 := by
  obtain ⟨q, degree, correct⟩ := full_zero_set_linear E u hu
  let s := E.charPoly.rootMultiplicity 0
  let P := torsionPeriod (distinctCount E)
  let Z := assemble u (linearScan E u) s P (torsionPeriod_pos _) q
  have size := assemble_size u (linearScan E u) s P (torsionPeriod_pos _) q
    (d := E.order ^ 4) (fun a _ => degree a)
  exact ⟨Z, fun n => (correct n).symm.trans (Z.contains_iff n), rfl, rfl, size.1⟩

/-- At fixed order the initial scan has linear length in the size parameter L.
An isolated zero can occur much later. For example, u(n) = n − T satisfies
a recurrence of order two and has its only zero at T for any natural T. -/
theorem scan_length {d : ℕ} (order_le : E.order ≤ d) :
    linearScan E u ≤ (fixedOrderFactor d + 1) * lrsSize E u :=
  linearScan_le_fixed_order E u hu order_le

/-!
For the remaining results assume N > 0 and c₀ ≠ 0. Group characteristic
roots whose ratio is a root of unity. Write z_C(n) for the contribution
of class C to u(n). A zero is simultaneous if every z_C(n) vanishes.
At an exceptional zero, nonzero contributions from different classes cancel.
-/

variable (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)
include hN hc

/-- **Theorem 1. Exceptional zeros.** If cancellation between classes
produces a zero, its index is at most F(k) N⁴ L, where k counts the classes.
Here ν(k) = ⌈log₂(k + 1)⌉. -/
theorem exceptional_zero (n : ℕ) (zero : u n = 0)
    (exceptional : ∃ C ∈ lrsClasses E, z E u hu C n ≠ 0) :
    let k := (lrsClasses E).card
    2 ≤ k ∧
    n ≤ cutoffF k * E.order ^ 4 * lrsSize E u ∧
    cutoffF k ≤ 2 ^ (2 ^ (513 * k * nu k)) :=
  exceptional_zero_linear E u hu hN hc n zero exceptional

/-- **Theorem 2. Simultaneous zeros.** A nonnegative integer sequence w
of order at most N⁴ vanishes exactly at the simultaneous zeros of u.
For m distinct roots the period parameter P is lcm(1, …, 2m⁴).
On each residue modulo P, w is polynomial in the progression index. -/
theorem detector :
    let P := torsionPeriod (lrsRoots E).card
    ∃ (R : LinearRecurrence ℤ) (w : ℕ → ℤ),
      0 < R.order ∧ R.order ≤ E.order ^ 4 ∧ R.IsSolution w ∧
      R.charPoly ∣ (X ^ P - 1) ^ (2 * E.order ^ 2) ∧
      (∀ n, 0 ≤ w n) ∧
      (∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) :=
  exists_detection_recurrence E u hu hN hc

/-- **Theorem 4. Testing one index.** Use u up to and including the
exceptional cutoff H. Beyond H, any detector from Theorem 2 suffices. -/
theorem point_test (w : ℕ → ℤ)
    (detects : ∀ n, w n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0) (n : ℕ) :
    let H := linearPrefix (classCount E) E.order (lrsSize E u)
    u n = 0 ↔ (if n ≤ H then u n else w n) = 0 :=
  (point_test_by_detector_linear E u hu hN hc w detects n).symm

/-- **Theorem 5. Randomised listing.** The search lists whole progressions
of zeros and at most q(N − 1) individual candidates. Every sample keeps
every true zero. For uniformly sampled words the probability of any error
in the entire listing is at most 1/e, even when there are infinitely many zeros.

The sample consists of 2z words of z bits each. The ratio below counts
the samples that give a wrong answer at one or more indices. -/
theorem randomised_listing :
    ∃ B : ModularListing,
      B.q ≤ ((4 * lrsSize E u) ^ 2) ^ E.order ∧
      B.points.card ≤ B.q * (E.order - 1) ∧
      (∀ n, n % B.q ∈ B.residues → u n = 0) ∧
      ∀ budget ≥ Circuit.screenBudget B.points B.test,
        let z := 4 * (budget + 1)
        (∀ w n, u n = 0 → (B.output z w).Contains n) ∧
        (Fintype.card {w // ¬ ∀ n, (B.output z w).Contains n ↔ u n = 0} : ℝ) /
          Fintype.card (Fin (2 * z) → Fin (2 ^ z)) ≤ Real.exp (-1) := by
  obtain ⟨_, _, _, _, _, _, _, listing⟩ := randomised_zero_set E u hu hN hc
  obtain ⟨B, _, stride, _, count, _, covers, probability⟩ := listing
  refine ⟨B, ?_, count, covers.1, probability⟩
  rw [show lrsSize E u = nu (lrsMagnitude E u) + E.order + 2 by unfold lrsSize; omega]
  exact stride

end Skolem.Paper

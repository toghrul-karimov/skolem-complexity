import Skolem.IntegerAnnihilator
import Skolem.TensorAnnihilator

/-!
A rational orbit with a common period difference gives an integer recurrence
for a positive multiple of the sum of squares of finitely many observations.
-/

namespace Skolem
open Polynomial
open scoped TensorProduct
noncomputable section

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Fintype ι]

theorem integer_squares_recurrence (T : Module.End ℚ V) (x : V)
    (f : ι → V →ₗ[ℚ] ℚ) (P b : ℕ) (hV : 0 < Module.finrank ℚ V) (hP : 0 < P)
    (hb : 0 < b) (h : ((T ^ P - 1)^b) x = 0) :
    ∃ (R : LinearRecurrence ℤ) (w : ℕ → ℤ) (D : ℕ),
      0 < R.order ∧ R.order ≤ Module.finrank ℚ V ^ 2 ∧ R.IsSolution w ∧
      R.charPoly ∣ (X ^ P - 1) ^ (2 * b) ∧ 0 < D ∧
      (∀ n, (w n : ℚ) = (D : ℚ) * ∑ i, (f i ((T ^ n) x)) ^ 2) ∧
      (∀ n, 0 ≤ w n) ∧ (∀ n, w n = 0 ↔ ∀ i, f i ((T ^ n) x) = 0) := by
  obtain ⟨q, hq, hq0, hqdeg, hqd, hqx⟩ :=
    torsion_tensor_annihilator T x P b hV hb h
  let p : ℤ[X] := (X ^ P - 1) ^ (2 * b)
  have hp : p.Monic := (monic_X_pow_sub_one hP.ne').pow _
  have hd : q ∣ p.map (algebraMap ℤ ℚ) := by
    simpa [p, Polynomial.map_pow, Polynomial.map_sub] using hqd
  obtain ⟨r, hr, hrd, he⟩ := integral_monic_divisor p q hp hq hd
  let R := ofMonicPolynomial r
  have hc : R.charPoly = r := ofMonicPolynomial_charPoly r hr
  have ho : R.order = q.natDegree := by
    rw [← he, natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
    rfl
  let s (n : ℕ) := ∑ i, (f i ((T ^ n) x)) ^ 2
  have hs : (castRecurrence R ℚ).IsSolution s := by
    have H := observed_solution (TensorProduct.map T T) (x ⊗ₜ[ℚ] x) (tensorRead f) R
      (by rw [hc, he]; exact hqx)
    simpa only [tensorRead_pow] using H
  obtain ⟨D, w, _, hD, hw, hwD⟩ := clear_initial_denominators R s hs
  refine ⟨R, w, D, ho.symm ▸ hq0, ho.symm ▸ hqdeg, hw, hc.symm ▸ hrd, hD, hwD, ?_, ?_⟩
  · intro n
    have hw' : 0 ≤ (w n : ℚ) := by
      rw [hwD]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact_mod_cast hw'
  · intro n
    have hD' : (D : ℚ) ≠ 0 := by positivity
    rw [← Int.cast_eq_zero (α := ℚ), hwD, mul_eq_zero, or_iff_right hD']
    unfold s
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp

end
end Skolem

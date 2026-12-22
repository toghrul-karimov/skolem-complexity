import Skolem.ClassDescent

/-!
The standard companion realisation, including the annihilation identity.
This identifies z with the first coordinate of Aⁿ E_C v for the given LRS.
-/

namespace Skolem
open Polynomial

noncomputable def castRecurrence (E : LinearRecurrence ℤ) (L : Type) [Field L] :
    LinearRecurrence L where
  order := E.order
  coeffs i := (E.coeffs i : L)

theorem castRecurrence_isSolution (E : LinearRecurrence ℤ) (L : Type) [Field L]
    (u : ℕ → ℤ) (hu : E.IsSolution u) :
    (castRecurrence E L).IsSolution (fun n => (u n : L)) := by
  intro n
  change (u (n + E.order) : L) = ∑ i : Fin E.order, (E.coeffs i : L) * (u (n + i) : L)
  rw [hu n, Int.cast_sum]
  simp

theorem castRecurrence_charPoly (E : LinearRecurrence ℤ) (L : Type) [Field L] :
    (castRecurrence E L).charPoly = E.charPoly.map (Int.castRingHom L) := by
  simp [LinearRecurrence.charPoly, castRecurrence, Polynomial.map_sub, Polynomial.map_sum,
    Polynomial.map_monomial]
  rfl

theorem tupleSucc_pow_solution {L : Type} [Field L] (R : LinearRecurrence L)
    (w : ℕ → L) (hw : R.IsSolution w) (n : ℕ) (i : Fin R.order) :
    (R.tupleSucc ^ n) (fun j => w j) i = w (n + i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if h : (i : ℕ) + 1 < R.order then (R.tupleSucc ^ n) (fun j => w j) ⟨i.val + 1, h⟩
      else ∑ k, R.coeffs k * (R.tupleSucc ^ n) (fun j => w j) k) = _
    split_ifs with h
    · rw [ih]
      congr 1
      simp only
      omega
    · simp_rw [ih]
      rw [← hw n]
      congr 1
      omega

theorem tupleSucc_aeval_charPoly {L : Type} [Field L] (R : LinearRecurrence L) :
    aeval R.tupleSucc R.charPoly = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  let w := R.mkSol v
  have hw : R.IsSolution w := R.is_sol_mkSol v
  have hv : (fun j : Fin R.order => w j) = v := funext (R.mkSol_eq_init v)
  have he (m : ℕ) : (R.tupleSucc ^ m) v i = w (m + i) := by
    simpa only [hv] using tupleSucc_pow_solution R w hw m i
  simp only [LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial,
    LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he,
    LinearMap.zero_apply, Pi.zero_apply, one_mul]
  rw [Nat.add_comm R.order, hw]
  simp [Nat.add_comm]

theorem aeval_tupleSucc_charPoly (E : LinearRecurrence ℤ) (L : Type) [Field L] :
    aeval (castRecurrence E L).tupleSucc (E.charPoly.map (Int.castRingHom L)) = 0 := by
  rw [← castRecurrence_charPoly]
  exact tupleSucc_aeval_charPoly _

theorem tupleSucc_pow_initial (E : LinearRecurrence ℤ) (L : Type) [Field L]
    (u : ℕ → ℤ) (hu : E.IsSolution u) (hN : 0 < E.order) (n : ℕ) :
    ((castRecurrence E L).tupleSucc ^ n) (fun i => (u (i : ℕ) : L)) ⟨0, hN⟩ = (u n : L) :=
  tupleSucc_pow_solution (castRecurrence E L) (fun n => (u n : L))
    (castRecurrence_isSolution E L u hu) n ⟨0, hN⟩

section Companion

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hN : 0 < E.order)

/-- Apply the class projector to the initial vector, advance by n steps
and read the first coordinate. -/
noncomputable def companionZ {C : Finset (lrsSplittingField E)}
    (hC : C ∈ lrsClasses E) (n : ℕ) : lrsSplittingField E :=
  let A := (castRecurrence E (lrsSplittingField E)).tupleSucc
  let v : Fin E.order → lrsSplittingField E := fun i => (u i : lrsSplittingField E)
  let P := classProjector A (lrsPolynomial E) (charPoly_map_ne_zero _ E) (charPoly_map_splits E)
    (aeval_tupleSucc_charPoly E _) C (class_subset hC)
  (A ^ n) (P v) ⟨0, hN⟩

theorem z_eq_companion (hu : E.IsSolution u) {C : Finset (lrsSplittingField E)}
    (hC : C ∈ lrsClasses E) (n : ℕ) :
    z E u hu C n = companionZ E u hN hC n := by
  let A := (castRecurrence E (lrsSplittingField E)).tupleSucc
  let v : Fin E.order → lrsSplittingField E := fun i => (u i : lrsSplittingField E)
  let ℓ : (Fin E.order → lrsSplittingField E) →ₗ[lrsSplittingField E] lrsSplittingField E :=
    LinearMap.proj ⟨0, hN⟩
  exact z_eq_projector E u hu A ℓ v (aeval_tupleSucc_charPoly E _)
    (tupleSucc_pow_initial E _ u hu hN) hC n

/-- Class-field descent in the companion formulation, with no assumptions
on the spectrum or on a chosen realisation. -/
theorem companion_descent (hu : E.IsSolution u) :
    Module.finrank ℚ (lrsClassField E) ≤ (lrsClasses E).card.factorial ∧
    ∀ C, ∀ hC : C ∈ lrsClasses E, ∀ n : ℕ, companionZ E u hN hC n ∈ lrsClassField E := by
  refine ⟨lrsClassField_finrank_le E, ?_⟩
  intro C hC n
  rw [← z_eq_companion E u hN hu hC n]
  exact z_mem E u hu hC n

end Companion
end Skolem

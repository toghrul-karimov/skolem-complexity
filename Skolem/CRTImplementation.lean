import Skolem.PrimaryCRT

/-!
Degree-bounded linear equations for constructing a CRT filter. The coefficients
of the products in the displayed equations are rational linear combinations
of the coefficients of the unknowns h,r,t,a. This permits rational linear
algebra in place of a bit analysis of a particular extended-gcd algorithm.
-/

namespace Skolem
open Polynomial
noncomputable section

/-- Linear constraints determining the action of the projector. -/
def CRTEquations (p R h r t a : ℚ[X]) : Prop :=
  1 - h = r * p + t * R ∧ R * h = a * p

private theorem factor_degree_le {p r R : ℚ[X]} (hp : p ≠ 0)
    (h : (r * p).natDegree ≤ R.natDegree + p.natDegree) : r.natDegree ≤ R.natDegree := by
  by_cases hr : r = 0
  · simp [hr]
  rw [natDegree_mul hr hp] at h
  exact Nat.le_of_add_le_add_right h

/-- Reduce the two free polynomials modulo p and bound the induced quotients. -/
theorem exists_bounded_CRT (p q : ℚ[X]) (b : ℕ) (hp : p.Monic) (hpos : 0 < p.natDegree)
    (hb : p.natDegree ≤ b) :
    ∃ h r t a : ℚ[X], CRTEquations p (q ^ b) h r t a ∧ h.natDegree < p.natDegree ∧
      t.natDegree < p.natDegree ∧ r.natDegree ≤ (q ^ b).natDegree ∧
      a.natDegree ≤ (q ^ b).natDegree := by
  let g := primaryCRT p q b
  let R := q ^ b
  obtain ⟨⟨u, hu⟩, v, s, hv⟩ := primaryCRT_certificates p q b hp.ne_zero hb
  change R * g = p * u at hu
  change 1 - g = v * p + s * R at hv
  let h := g %ₘ p
  let t := s %ₘ p
  let r := v + g /ₘ p + s /ₘ p * R
  let a := u - R * (g /ₘ p)
  have hh : h.natDegree < p.natDegree :=
    natDegree_modByMonic_lt g hp (hp.natDegree_pos.mp hpos)
  have ht : t.natDegree < p.natDegree :=
    natDegree_modByMonic_lt s hp (hp.natDegree_pos.mp hpos)
  have hr : 1 - h = r * p + t * R := by
    unfold h t r
    rw [modByMonic_eq_sub_mul_div, modByMonic_eq_sub_mul_div]
    linear_combination hv
  have ha : R * h = a * p := by
    unfold h a
    rw [modByMonic_eq_sub_mul_div]
    linear_combination hu
  refine ⟨h, r, t, a, ⟨hr, ha⟩, hh, ht, ?_, ?_⟩
  · apply factor_degree_le hp.ne_zero
    rw [← sub_eq_iff_eq_add.mpr hr]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans ?_)
      (natDegree_mul_le.trans ?_))
    · rw [natDegree_one]
      exact max_le (Nat.zero_le _) (hh.le.trans (Nat.le_add_left _ _))
    · rw [add_comm]
      exact Nat.add_le_add_left ht.le _
  · apply factor_degree_le hp.ne_zero
    rw [← ha]
    exact natDegree_mul_le.trans (Nat.add_le_add_left hh.le _)

/-- Any two certificates differ by a multiple of the modulus. -/
theorem CRTEquations.congruent {p R h r t a g v s u : ℚ[X]}
    (hh : CRTEquations p R h r t a) (hg : CRTEquations p R g v s u) : p ∣ h - g := by
  obtain ⟨hh, ha⟩ := hh
  obtain ⟨hg, hu⟩ := hg
  refine ⟨h * v + s * a - g * r - t * u, ?_⟩
  linear_combination h * hg + s * ha - g * hh - t * hu

/-- Evaluating a solution gives exactly the operator of the CRT construction. -/
theorem CRTEquations.aeval_eq_primaryCRT {p q h r t a : ℚ[X]} {b : ℕ}
    (hh : CRTEquations p (q ^ b) h r t a) (hp : p ≠ 0) (hb : p.natDegree ≤ b)
    {A : Type} [Ring A] [Algebra ℚ A] (T : A) (hT : aeval T p = 0) :
    aeval T h = aeval T (primaryCRT p q b) := by
  obtain ⟨⟨u, hu⟩, v, s, hv⟩ := primaryCRT_certificates p q b hp hb
  obtain ⟨f, hf⟩ := hh.congruent (g := primaryCRT p q b) (v := v) (s := s) (u := u)
    ⟨hv, hu.trans (mul_comm _ _)⟩
  rw [← sub_eq_zero, ← map_sub, hf, map_mul, hT, zero_mul]

end
end Skolem

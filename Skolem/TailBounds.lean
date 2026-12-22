import Skolem.TailParameters

/-! The exact shift and input size after removing the nilpotent factor. -/
namespace Skolem
open Polynomial
open scoped Classical

private theorem tail_coeff_aux (E : LinearRecurrence ℤ) (i : ℕ) (hi : i < E.order) :
    E.charPoly.coeff i = -E.coeffs ⟨i, hi⟩ := by
  rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial, ite_eq_right hi.ne',
    finsetSum_coeff, Finset.sum_eq_single (⟨i, hi⟩ : Fin E.order)]
  · simp
  · intro j _ hj
    exact (coeff_monomial).trans (ite_eq_right (fun h => hj (Fin.ext h)))
  · simp

theorem tail_size_le (E R : LinearRecurrence ℤ) (u : ℕ → ℤ) (s : ℕ)
    (hs : s + R.order = E.order) (hp : E.charPoly = X^s * R.charPoly) :
    lrsSize R (fun n => u (s+n)) ≤ lrsSize E u := by
  have hm : lrsMagnitude R (fun n => u (s+n)) ≤ lrsMagnitude E u := by
    refine max_le (le_max_left _ _) (Finset.sup_le ?_)
    intro i _
    have hi : s + i.val < E.order := by omega
    have hc : E.coeffs ⟨s + i.val, hi⟩ = R.coeffs i := by
      apply neg_injective
      rw [← tail_coeff_aux E _ hi, hp, Nat.add_comm s i.val, coeff_X_pow_mul,
        tail_coeff_aux R _ i.isLt]
    refine max_le ?_ (initial_le_lrsMagnitude E u ⟨s + i.val, hi⟩)
    rw [← hc]
    exact coeff_le_lrsMagnitude E u _
  exact Nat.add_le_add (by omega) (Nat.clog_mono_right _ (Nat.add_le_add_right hm 1))

theorem tail_shift_eq_multiplicity (E R : LinearRecurrence ℤ) (s : ℕ)
    (hp : E.charPoly = X^s * R.charPoly) (hr : ∀ a ∈ lrsRoots R, a ≠ 0) :
    E.charPoly.rootMultiplicity 0 = s := by
  have h : ¬ R.charPoly.IsRoot 0 := by
    intro h0
    apply hr 0 _ rfl
    rw [lrsRoots, lrsPolynomial, Multiset.mem_toFinset, mem_roots (charPoly_map_ne_zero _ R)]
    simpa using h0.map (f := Int.castRingHom (lrsSplittingField R))
  rw [hp, mul_comm, show (X : ℤ[X]) ^ s = (X - C 0)^s by simp,
    rootMultiplicity_mul_X_sub_C_pow (LinearRecurrence.charPoly_monic R).ne_zero,
    rootMultiplicity_eq_zero h]
  simp

end Skolem

import Mathlib

/-!
The two minima in the finite modular search. We express lower bounds for the
valuation by divisibility. This treats a zero entry as having infinite valuation.
-/

namespace Skolem

private theorem finite_valuation_minimum {d p : ℕ} [Fact p.Prime] (f : ℕ → ℤ)
    (hf : ∃ j < d, f j ≠ 0) :
    ∃ h : ℕ, (∀ j < d, (p : ℤ)^h ∣ f j) ∧ ∃ j < d, ¬ (p : ℤ)^(h+1) ∣ f j := by
  let S := (Finset.range d).filter fun j => f j ≠ 0
  have hn : S.Nonempty := by
    obtain ⟨j,hj,h⟩ := hf
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,h⟩⟩
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => padicValInt p (f j)) hn
  obtain ⟨hir,hi0⟩ := Finset.mem_filter.mp hi
  refine ⟨padicValInt p (f i), fun j hj => ?_, i, Finset.mem_range.mp hir, ?_⟩
  · rw [padicValInt_dvd_iff]
    exact or_iff_not_imp_left.mpr fun h => hmin j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj,h⟩)
  · simp [padicValInt_dvd_iff, hi0]

theorem modular_valuation {d p : ℕ} [Fact p.Prime] (b : ℕ → ℤ)
    (hb : ∃ j < d, b j ≠ 0) :
    ∃ h V : ℕ, (∀ j < d, (p : ℤ)^h ∣ b j) ∧ V ≤ h + d - 1 ∧
      (∀ j < d, (p : ℤ)^V ∣ (p : ℤ)^j*b j) ∧
      ∃ j < d, ¬ (p : ℤ)^(V+1) ∣ (p : ℤ)^j*b j := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨h,hh,i,hi,hi'⟩ := finite_valuation_minimum (p := p) b hb
  obtain ⟨V,hV,hmin⟩ := finite_valuation_minimum (p := p) (d := d)
    (fun j => (p : ℤ)^j*b j) (by
      obtain ⟨j,hj,hj'⟩ := hb
      exact ⟨j,hj,mul_ne_zero (pow_ne_zero j hp) hj'⟩)
  refine ⟨h,V,hh,?_,hV,hmin⟩
  by_contra! hgt
  have hdiv := (pow_dvd_pow (p : ℤ) (show i + (h+1) ≤ V by omega)).trans (hV i hi)
  rw [pow_add] at hdiv
  obtain ⟨t,ht⟩ := hdiv
  exact hi' ⟨t,mul_left_cancel₀ (pow_ne_zero i hp) (by rw [ht, mul_assoc])⟩

end Skolem

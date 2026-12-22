import Skolem.ClassDescent

/-! Recover the number of distinct roots using only rational arithmetic. -/
namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

def squarefreePart {F : Type} [Field F] [DecidableEq F] (p : F[X]) :=
  p / EuclideanDomain.gcd p (derivative p)

theorem squarefreePart_degree {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {p : F[X]} (hp : p ≠ 0) (hs : p.Splits) :
    (squarefreePart p).natDegree = p.roots.toFinset.card := by
  let g := EuclideanDomain.gcd p (derivative p)
  have hg : g ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have hgn : g ≠ 0 := ne_zero_of_dvd_ne_zero hp hg
  have he : squarefreePart p * g = p := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' hgn hg
  have hd : squarefreePart p ∣ p := ⟨g, he.symm⟩
  have hdn := ne_zero_of_dvd_ne_zero hp hd
  have hm (a : F) (ha : p.IsRoot a) : rootMultiplicity a (squarefreePart p) = 1 := by
    have hpos := (rootMultiplicity_pos hp).mpr ha
    have hder : derivative p ≠ 0 := by
      intro h
      have hh := eq_C_of_derivative_eq_zero h
      rw [hh, IsRoot.def, eval_C] at ha
      rw [ha, map_zero] at hh
      exact hp hh
    have ht := derivative_rootMultiplicity_of_root ha
    have hle : rootMultiplicity a g ≤ rootMultiplicity a (derivative p) :=
      (le_rootMultiplicity_iff hder).2 <|
        (pow_rootMultiplicity_dvd g a).trans (EuclideanDomain.gcd_dvd_right _ _)
    have hge : rootMultiplicity a (derivative p) ≤ rootMultiplicity a g :=
      (le_rootMultiplicity_iff hgn).2 <|
        EuclideanDomain.dvd_gcd ((le_rootMultiplicity_iff hp).1 (by omega))
          (pow_rootMultiplicity_dvd _ _)
    have hmul := rootMultiplicity_mul (x := a) (mul_ne_zero hdn hgn)
    rw [he] at hmul
    omega
  have heq : (squarefreePart p).roots.toFinset = p.roots.toFinset := by
    ext a
    simp only [Multiset.mem_toFinset, mem_roots hdn, mem_roots hp]
    exact ⟨fun h => dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr h).trans hd),
      fun h => (rootMultiplicity_pos hdn).mp (by rw [hm a h]; decide)⟩
  rw [(hs.of_dvd hp hd).natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq, heq]
  trans ∑ _ ∈ p.roots.toFinset, (1 : ℕ)
  · apply Finset.sum_congr rfl
    intro a ha
    rw [count_roots]
    exact hm a ((mem_roots hp).mp (Multiset.mem_toFinset.mp ha))
  · simp

theorem distinct_root_count (E : LinearRecurrence ℤ) :
    (squarefreePart (E.charPoly.map (Int.castRingHom ℚ))).natDegree = (lrsRoots E).card := by
  let f := algebraMap ℚ (lrsSplittingField E)
  rw [← natDegree_map (f := f)]
  unfold squarefreePart
  rw [Polynomial.map_div, ← gcd_map, ← derivative_map, Polynomial.map_map,
    show f.comp (Int.castRingHom ℚ) = Int.castRingHom (lrsSplittingField E) by
      exact Subsingleton.elim _ _]
  exact squarefreePart_degree (charPoly_map_ne_zero _ E) (charPoly_map_splits E)

end
end Skolem

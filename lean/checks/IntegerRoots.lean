import Mathlib

/-!
A finite specification of nonnegative integer roots.  A nonzero integer
sample bounds every root by divisibility of differences of evaluations.
-/

namespace Skolem
open Polynomial
noncomputable section

/-- At most one polynomial of degree < d interpolates d consecutive samples. -/
theorem samples_unique {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {f g : R[X]} {d : ℕ} (hf : f.degree < d) (hg : g.degree < d)
    (h : ∀ i : ℕ, i < d → f.eval (i : R) = g.eval (i : R)) : f = g := by
  classical
  let s := (Finset.range d).image (fun i : ℕ => (i : R))
  have hs : s.card = d := by
    unfold s
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  apply eq_of_degrees_lt_of_eval_finset_eq s (by rwa [hs]) (by rwa [hs])
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact h i (Finset.mem_range.mp hi)

theorem exists_nonzero_sample {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {f : R[X]} {d : ℕ} (hf : f.degree < d) (h : f ≠ 0) :
    ∃ i : ℕ, i < d ∧ f.eval (i : R) ≠ 0 := by
  by_contra! h0
  exact h (samples_unique hf (by simp) (fun i hi => by rw [h0 i hi, eval_zero]))

/-- An integer root t is within |f(j)| of every nonroot sample j. -/
theorem integer_sample_root_bound {f : ℤ[X]} {j t : ℕ} (hj : f.eval (j : ℤ) ≠ 0)
    (ht : f.eval (t : ℤ) = 0) : t ≤ j + (f.eval (j : ℤ)).natAbs := by
  have hd := sub_dvd_eval_sub (j : ℤ) (t : ℤ) f
  rw [ht, sub_zero] at hd
  have h := Int.natAbs_le_of_dvd_ne_zero hd hj
  omega

/-- Size of the largest sample taken at 0 through the degree, plus the degree. -/
def integerSampleBound (f : ℤ[X]) : ℕ :=
  f.natDegree + (Finset.range (f.natDegree + 1)).sup (fun j => (f.eval (j : ℤ)).natAbs)

theorem integer_root_le_sampleBound {f : ℤ[X]} (hf : f ≠ 0) {t : ℕ}
    (ht : f.eval (t : ℤ) = 0) : t ≤ integerSampleBound f := by
  obtain ⟨j, hj, hj'⟩ := exists_nonzero_sample
    (d := f.natDegree + 1) (by rw [degree_eq_natDegree hf]; exact_mod_cast Nat.lt_succ_self _) hf
  exact (integer_sample_root_bound hj' ht).trans (Nat.add_le_add (Nat.le_of_lt_succ hj)
    (Finset.le_sup (f := fun i : ℕ => (f.eval (i : ℤ)).natAbs) (Finset.mem_range.mpr hj)))

def rationalSampleBound (q : ℚ[X]) : ℕ :=
  integerSampleBound (IsLocalization.integerNormalization (nonZeroDivisors ℤ) q)

theorem rational_root_le_sampleBound {q : ℚ[X]} (h : q ≠ 0) {t : ℕ}
    (ht : q.eval (t : ℚ) = 0) : t ≤ rationalSampleBound q := by
  apply integer_root_le_sampleBound (mt IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  let φ := algebraMap ℤ ℚ
  have ht' : aeval (φ (t : ℤ)) q = 0 := by simpa [φ, aeval_def] using ht
  have hz := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) q ht'
  rw [aeval_def, eval₂_at_apply] at hz
  exact (map_eq_zero_iff φ (FaithfulSMul.algebraMap_injective ℤ ℚ)).mp hz

/-- Specification by finite search. Faster root finding may implement the same set. -/
def natRoots (q : ℚ[X]) : Finset ℕ :=
  (Finset.range (rationalSampleBound q + 1)).filter (fun t => q.eval (t : ℚ) = 0)

theorem mem_natRoots {q : ℚ[X]} (h : q ≠ 0) (t : ℕ) :
    t ∈ natRoots q ↔ q.eval (t : ℚ) = 0 := by
  simp only [natRoots, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun ht => ⟨rational_root_le_sampleBound h ht, ht⟩⟩

theorem card_natRoots_le {q : ℚ[X]} (h : q ≠ 0) : (natRoots q).card ≤ q.natDegree := by
  have hs : (natRoots q).image (fun t : ℕ => (t : ℚ)) ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots h).mpr ((mem_natRoots h t).mp ht))
  rw [← Finset.card_image_of_injective (natRoots q) (Nat.cast_injective (R := ℚ))]
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans q.card_roots')

end
end Skolem

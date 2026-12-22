import Skolem.ConfluentExpansion
import Skolem.RecurrenceBounds

/-!
The initial-value matrix for an integer linear recurrence. Its columns are
indexed by distinct roots together with the powers below their multiplicities.
The ordering of the columns may be chosen arbitrarily.
-/

namespace Skolem
open Polynomial Matrix
open scoped Classical
noncomputable section

variable (E : LinearRecurrence ℤ)

theorem lrsRoots_card_with_multiplicities : (lrsPolynomial E).roots.card = E.order := by
  rw [lrsPolynomial, ← (charPoly_map_splits E).natDegree_eq_card_roots,
    E.charPoly_monic.natDegree_map, natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]

/-- Choose an ordering of all the columns, counting every multiplicity. -/
def lrsColumns : Fin E.order ≃ RootColumns (lrsPolynomial E) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort _ (fun x => (lrsPolynomial E).roots.count x),
      Multiset.toFinset_sum_count_eq, lrsRoots_card_with_multiplicities])

def columnRoot (i : Fin E.order) : lrsSplittingField E := (lrsColumns E i).1.val

def columnPower (i : Fin E.order) : ℕ := (lrsColumns E i).2.val

theorem columnRoot_mem (i : Fin E.order) : columnRoot E i ∈ lrsRoots E :=
  (lrsColumns E i).1.property

theorem columnPower_lt (i : Fin E.order) : columnPower E i < E.order :=
  (lrsColumns E i).2.isLt.trans_le ((Multiset.count_le_card _ _).trans_eq
    (lrsRoots_card_with_multiplicities E))

def initialMatrix := confluentMatrix (lrsPolynomial E) (lrsColumns E)

theorem initialMatrix_apply (j i : Fin E.order) :
    initialMatrix E j i = (j.val : lrsSplittingField E) ^ columnPower E i *
      columnRoot E i ^ j.val := rfl

def delta : lrsSplittingField E := (initialMatrix E).det

def initialData (u : ℕ → ℤ) (i : Fin E.order) : lrsSplittingField E := (u i : lrsSplittingField E)

def replacedDelta (u : ℕ → ℤ) (i : Fin E.order) :=
  ((initialMatrix E).updateCol i (initialData E u)).det

theorem initialMatrix_integral (j i : Fin E.order) : IsIntegral ℤ (initialMatrix E j i) :=
  confluent_integral (lrsPolynomial E) (lrsColumns E) (fun _ ha => charRoot_integral E ha) j i

theorem delta_integral : IsIntegral ℤ (delta E) :=
  IsIntegral.det (initialMatrix_integral E)

theorem replacedDelta_integral (u : ℕ → ℤ) (i : Fin E.order) :
    IsIntegral ℤ (replacedDelta E u i) := by
  apply IsIntegral.det
  intro j k
  rw [Matrix.updateCol_apply]
  split
  · exact isIntegral_intCast _
  · exact initialMatrix_integral E j k

theorem delta_sq_integer : ∃ z : ℤ, (z : lrsSplittingField E) = delta E ^ 2 := by
  refine confluent_sq_integer (lrsPolynomial E) (lrsColumns E) ?_
    (fun _ ha => charRoot_integral E ha)
  intro σ
  rw [lrsPolynomial, Polynomial.map_map]
  exact congrArg (fun f => E.charPoly.map f) (Subsingleton.elim _ _)

variable (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)

include hN hc in
/-- Use primary decomposition of the actual solution. The same coefficients
recover the initial data and every class contribution. -/
theorem lrs_confluent_expansion (u : ℕ → ℤ) (hu : E.IsSolution u) :
    ∃ c : Fin E.order → lrsSplittingField E,
      (initialMatrix E).mulVec c = initialData E u ∧
      ∀ C ∈ lrsClasses E, ∀ n : ℕ, z E u hu C n =
        ∑ i : Fin E.order with columnRoot E i ∈ C,
          c i * ((n : lrsSplittingField E) ^ columnPower E i * columnRoot E i ^ n) := by
  obtain ⟨c, h⟩ := confluent_expansion (lrsPolynomial E) (lrsColumns E)
    (lrsRoots_ne_zero E hN hc) (lrsComponent E u hu) (lrsComponent_mem E u hu)
  refine ⟨c, ?_, fun _ hC n => h _ (class_subset hC) n⟩
  ext j
  have he := h (lrsRoots E) (Finset.Subset.refl _) j.val
  have hf : (Finset.univ.filter fun i : Fin E.order =>
      (lrsColumns E i).1.val ∈ lrsRoots E) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => columnRoot_mem E i)
  rw [hf, ← Finset.sum_apply, lrsComponent_sum] at he
  refine Eq.trans ?_ he.symm
  change ∑ i, initialMatrix E j i * c i = ∑ i, c i * initialMatrix E j i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

include hN hc in
/-- Solve for each standard basis vector using an integer solution of E.
Stacking the solutions gives a right inverse, with no determinant formula. -/
theorem delta_ne_zero : delta E ≠ 0 := by
  let v (k j : Fin E.order) : ℤ := if j = k then 1 else 0
  have hs (k : Fin E.order) : ∃ c, (initialMatrix E).mulVec c =
      initialData E (E.mkSol (v k)) := by
    obtain ⟨c, h, _⟩ := lrs_confluent_expansion E hN hc _ (E.is_sol_mkSol (v k))
    exact ⟨c, h⟩
  choose c h using hs
  let B : Matrix (Fin E.order) (Fin E.order) (lrsSplittingField E) := Matrix.of fun i j => c j i
  have hB : initialMatrix E * B = 1 := by
    ext j k
    change (initialMatrix E).mulVec (c k) j = _
    rw [h, initialData, E.mkSol_eq_init, Matrix.one_apply]
    simp [v]
  have hdet := congrArg Matrix.det hB
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

include hN hc in
theorem delta_sq_nonzero_integer :
    ∃ d : ℤ, d ≠ 0 ∧ (d : lrsSplittingField E) = delta E ^ 2 := by
  obtain ⟨d, hd⟩ := delta_sq_integer E
  refine ⟨d, ?_, hd⟩
  intro h
  exact pow_ne_zero 2 (delta_ne_zero E hN hc) (by rw [← hd, h, Int.cast_zero])

/-- Cramer's rule, in a form that introduces no divisions. -/
theorem replacedDelta_eq (u : ℕ → ℤ) {c : Fin E.order → lrsSplittingField E}
    (h : (initialMatrix E).mulVec c = initialData E u) (i : Fin E.order) :
    replacedDelta E u i = delta E * c i := by
  rw [replacedDelta, ← Matrix.cramer_apply, ← h, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

end
end Skolem

import Skolem.CompanionDescent

/-!
Repeated torsion roots.  The unipotent step on a residue class has
nilpotency index at most the order by Cayley–Hamilton over ℤ.
Expanding it gives the residue polynomial after multiplying by order!.
-/

namespace Skolem
open Polynomial
noncomputable section

theorem integer_tupleSucc_pow_solution (R : LinearRecurrence ℤ)
    (w : ℕ → ℤ) (hw : R.IsSolution w) (n : ℕ) (i : Fin R.order) :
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

theorem integer_tupleSucc_aeval_charPoly (R : LinearRecurrence ℤ) :
    aeval R.tupleSucc R.charPoly = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  let w := R.mkSol v
  have hw : R.IsSolution w := R.is_sol_mkSol v
  have hv : (fun j : Fin R.order => w j) = v := funext (R.mkSol_eq_init v)
  have he (m : ℕ) : (R.tupleSucc ^ m) v i = w (m + i) := by
    simpa only [hv] using integer_tupleSucc_pow_solution R w hw m i
  simp only [LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial,
    LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he,
    LinearMap.zero_apply, Pi.zero_apply, one_mul]
  rw [Nat.add_comm R.order, hw]
  simp [Nat.add_comm]


/-- The bound on the nilpotency exponent is independent of e and P. -/
theorem torsion_companion_nilpotent (E : LinearRecurrence ℤ) {P e : ℕ}
    (hdiv : E.charPoly ∣ (X ^ P - 1) ^ e) :
    (E.tupleSucc ^ P - 1) ^ E.order = 0 := by
  let D := E.tupleSucc ^ P - 1
  have hn : IsNilpotent D := by
    refine ⟨e, ?_⟩
    have h := map_dvd (aeval E.tupleSucc) hdiv
    rw [integer_tupleSucc_aeval_charPoly, zero_dvd_iff, map_pow, map_sub, map_pow,
      aeval_X, map_one] at h
    exact h
  have hc := LinearMap.aeval_self_charpoly D
  rw [hn.charpoly_eq_X_pow_finrank, aeval_X_pow] at hc
  simpa using hc

private theorem truncated_binomial {V : Type} [AddCommGroup V] [Module ℤ V]
    (D : Module.End ℤ V) {d : ℕ} (hD : D ^ d = 0) (t : ℕ) :
    (D + 1) ^ t = ∑ j ∈ Finset.range d, D ^ j * (t.choose j : Module.End ℤ V) := by
  rw [(Commute.one_right D).add_pow]
  simp only [one_pow, mul_one]
  rcases le_total (t + 1) d with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    have hi' : t < i := Nat.not_lt.mp (mt Finset.mem_range.mpr hi)
    rw [Nat.choose_eq_zero_of_lt hi', Nat.cast_zero, mul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    have hi' : d ≤ i := Nat.not_lt.mp (mt Finset.mem_range.mpr hi)
    rw [pow_eq_zero_of_le hi' hD, zero_mul]

/-- For each residue, d! clears all denominators, including for repeated roots. -/
theorem torsion_residue_integer (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) {P e : ℕ} (hdiv : E.charPoly ∣ (X ^ P - 1) ^ e) (a : ℕ) :
    ∃ f : ℤ[X], f.degree < E.order ∧
      ∀ t : ℕ, f.eval (t : ℤ) = E.order.factorial * w (P*t+a) := by
  by_cases h : 0 < E.order
  · let D := E.tupleSucc ^ P - 1
    let v := (E.tupleSucc ^ a) (fun i => w i)
    let i : Fin E.order := ⟨0,h⟩
    let g (j : ℕ) : ℤ[X] :=
      C (((E.order.factorial / j.factorial : ℕ) : ℤ) * (D ^ j) v i) * descPochhammer ℤ j
    refine ⟨∑ j ∈ Finset.range E.order, g j, ?_, ?_⟩
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr ?_)
      intro j hj
      apply lt_of_le_of_lt (degree_le_of_natDegree_le (n := j) ?_)
      · exact_mod_cast Finset.mem_range.mp hj
      · exact (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℤ j).le
    · intro t
      have hw' : w (P*t+a) = ((D + 1) ^ t) v i := by
        dsimp only [D, v]
        rw [sub_add_cancel, ← pow_mul, ← Module.End.mul_apply, ← pow_add,
          integer_tupleSucc_pow_solution E w hw]
        simp [i]
      rw [hw', truncated_binomial D (torsion_companion_nilpotent E hdiv),
        LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum, eval_finsetSum]
      apply Finset.sum_congr rfl
      intro j hj
      have hc : ((E.order.factorial / j.factorial : ℕ) : ℤ) * (j.factorial : ℤ) =
          E.order.factorial := by
        exact_mod_cast Nat.div_mul_cancel
          (Nat.factorial_dvd_factorial (Finset.mem_range.mp hj).le)
      simp only [g, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
      linear_combination ((D ^ j) v i * (t.choose j : ℤ)) * hc
  · refine ⟨0, by simp, fun t => ?_⟩
    have hi : IsEmpty (Fin E.order) := ⟨fun i => h (Nat.zero_lt_of_lt i.isLt)⟩
    have hz := hw (P*t+a)
    rw [Finset.sum_of_isEmpty, Nat.eq_zero_of_not_pos h, Nat.add_zero] at hz
    rw [hz, mul_zero, eval_zero]

/-- The rational residue polynomial with its original, unscaled values. -/
theorem torsion_residue (E : LinearRecurrence ℤ) (w : ℕ → ℤ) (hw : E.IsSolution w)
    {P e : ℕ} (_hP : 0 < P) (hdiv : E.charPoly ∣ (X ^ P - 1) ^ e) (a : ℕ) :
    ∃ q : ℚ[X], q.degree < E.order ∧ ∀ t : ℕ, q.eval (t : ℚ) = (w (P*t+a) : ℚ) := by
  obtain ⟨f, hf, he⟩ := torsion_residue_integer E w hw hdiv a
  let φ := Int.castRingHom ℚ
  refine ⟨(E.order.factorial : ℚ)⁻¹ • f.map φ,
    (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hf), ?_⟩
  intro t
  have hφ : φ (t : ℤ) = (t : ℚ) := by simp [φ]
  rw [eval_smul, eval_map, ← hφ, eval₂_at_apply, he, map_mul, smul_eq_mul]
  have hn : (E.order.factorial : ℚ) ≠ 0 := by exact_mod_cast E.order.factorial_ne_zero
  simp [φ, hn]

end
end Skolem

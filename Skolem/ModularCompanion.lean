import Skolem.TorsionResidue

/-!
# From a recurrence to a matrix

A state consists of `d` consecutive terms of the sequence. Its first entry is
the current term, and the companion matrix advances the state by one step.
Expanding the determinant in the first column identifies the primes at which
the matrix is invertible.
-/

namespace Skolem

/-- Only the last row contributes in the first column. Deleting that row
and the first column leaves the identity matrix. -/
private theorem modular_companion_det_abs (E : LinearRecurrence ℤ) (hd : 0 < E.order) :
    (LinearMap.toMatrixAlgEquiv' E.tupleSucc).det.natAbs = (E.coeffs ⟨0, hd⟩).natAbs := by
  rcases E with ⟨_ | n, c⟩
  · exact (Nat.lt_irrefl 0 hd).elim
  let R : LinearRecurrence ℤ := ⟨n + 1, c⟩
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := LinearMap.toMatrixAlgEquiv' R.tupleSucc
  change A.det.natAbs = (c 0).natAbs
  have hrow (i : Fin n) (j : Fin (n + 1)) : A i.castSucc j = if i.succ = j then 1 else 0 := by
    simp [A, R, LinearRecurrence.tupleSucc, i.isLt, Pi.single_apply]
    rfl
  have hminor : A.submatrix (Fin.last n).succAbove Fin.succ = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_last_apply, hrow, Matrix.one_apply]
    simp
  have hlast : A (Fin.last n) 0 = c 0 := by
    simp [A, R, LinearRecurrence.tupleSucc, Pi.single_apply]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_castSucc, hlast, hminor]
  simp [hrow, Int.natAbs_mul, Int.natAbs_pow]

/-- Every solution of a recurrence of positive order is obtained by applying
an integer linear functional to powers of the companion matrix. -/
theorem modular_companion_det (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) (hd : 0 < E.order) :
    ∃ (A : Matrix (Fin E.order) (Fin E.order) ℤ)
      (ℓ : Matrix (Fin E.order) (Fin E.order) ℤ →ₗ[ℤ] ℤ),
      A.det.natAbs = (E.coeffs ⟨0,hd⟩).natAbs ∧ ∀ n : ℕ, w n = ℓ (A ^ n) := by
  let v : Fin E.order → ℤ := fun i => w i
  let i : Fin E.order := ⟨0, hd⟩
  let ℓ : Matrix (Fin E.order) (Fin E.order) ℤ →ₗ[ℤ] ℤ :=
    { toFun := fun M => (Matrix.toLinAlgEquiv' M) v i
      map_add' := by intro M N; rw [map_add]; rfl
      map_smul' := by intro c M; rw [map_smul]; rfl }
  refine ⟨LinearMap.toMatrixAlgEquiv' E.tupleSucc, ℓ, modular_companion_det_abs E hd, ?_⟩
  intro n
  change w n = (Matrix.toLinAlgEquiv' ((LinearMap.toMatrixAlgEquiv' E.tupleSucc) ^ n)) v i
  rw [map_pow, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  exact (integer_tupleSucc_pow_solution E w hw n i).symm

/-- A nonzero first coefficient ensures a nonsingular integer matrix. -/
theorem modular_companion (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) (hd : 0 < E.order) (hc : E.coeffs ⟨0,hd⟩ ≠ 0) :
    ∃ (A : Matrix (Fin E.order) (Fin E.order) ℤ)
      (ℓ : Matrix (Fin E.order) (Fin E.order) ℤ →ₗ[ℤ] ℤ),
      A.det ≠ 0 ∧ ∀ n : ℕ, w n = ℓ (A ^ n) := by
  obtain ⟨A, ℓ, hA, hℓ⟩ := modular_companion_det E w hw hd
  refine ⟨A, ℓ, ?_, hℓ⟩
  intro hz
  apply hc
  exact Int.natAbs_eq_zero.mp (by rw [← hA, hz]; rfl)

end Skolem

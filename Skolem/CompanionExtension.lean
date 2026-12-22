import Skolem.CompanionDescent

/-!
Scalar extension of the companion and its conjugation action. All polynomial
coefficients of the input are mapped from the integers, and the constant
coefficient is assumed nonzero only for the inverse.
-/

namespace Skolem
open Polynomial
noncomputable section

/-- An annihilator with nonzero constant term supplies a two-sided inverse. -/
private theorem isUnit_of_annihilator {L W : Type} [Field L] [Ring W] [Algebra L W]
    (x : W) (p : L[X]) (hp : aeval x p = 0) (h0 : p.coeff 0 ≠ 0) : IsUnit x := by
  let y := (-p.coeff 0)⁻¹ • aeval x (divX p)
  have hc : (-p.coeff 0)⁻¹ • (-(algebraMap L W (p.coeff 0))) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, ← neg_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h0),
      one_smul]
  have hl : x * y = 1 := by
    have h := (congrArg (aeval x) (X_mul_divX_add p)).trans hp
    rw [map_add, map_mul, aeval_X, aeval_C] at h
    unfold y
    rw [mul_smul_comm, eq_neg_of_add_eq_zero_left h, hc]
  have hr : y * x = 1 := by
    have h := (congrArg (aeval x) (divX_mul_X_add p)).trans hp
    rw [map_add, map_mul, aeval_X, aeval_C] at h
    unfold y
    rw [smul_mul_assoc, eq_neg_of_add_eq_zero_left h, hc]
  exact ⟨⟨x, y, hl, hr⟩, rfl⟩

variable (E : LinearRecurrence ℤ) (L : Type) [Field L]

/-- The companion operator on the space of N-tuples over a field. -/
def companionOp : Module.End L (Fin E.order → L) :=
  (castRecurrence E L).tupleSucc

variable [CharZero L] (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)

include hN hc in
theorem companionOp_isUnit : IsUnit (companionOp E L) := by
  refine isUnit_of_annihilator _ _ (aeval_tupleSucc_charPoly E L) ?_
  rw [coeff_zero_eq_eval_zero]
  exact charPoly_map_not_isRoot_zero L E hN hc

/-- The inverse exists over the rational field as well as over any extension. -/
def companionInv : Module.End L (Fin E.order → L) :=
  ↑(companionOp_isUnit E L hN hc).unit⁻¹

theorem companionOp_mul_inv : companionOp E L * companionInv E L hN hc = 1 :=
  (companionOp_isUnit E L hN hc).mul_val_inv

theorem companionInv_mul_op : companionInv E L hN hc * companionOp E L = 1 :=
  (companionOp_isUnit E L hN hc).val_inv_mul

/-- Extend an endomorphism of rational N-tuples by mapping matrix entries. -/
def extendEnd (n : ℕ) :
    Module.End ℚ (Fin n → ℚ) →ₐ[ℚ] Module.End L (Fin n → L) :=
  ((Matrix.toLinAlgEquiv' (R := L) (n := Fin n)).restrictScalars ℚ).toAlgHom.comp
    ((Algebra.ofId ℚ L).mapMatrix.comp LinearMap.toMatrixAlgEquiv'.toAlgHom)

theorem toMatrix_extendEnd {n : ℕ} (X : Module.End ℚ (Fin n → ℚ)) :
    LinearMap.toMatrixAlgEquiv' (extendEnd L n X) =
      (LinearMap.toMatrixAlgEquiv' X).map (algebraMap ℚ L) :=
  LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

theorem extendEnd_injective (n : ℕ) : Function.Injective (extendEnd L n) := by
  intro X Y h
  have he := congrArg LinearMap.toMatrixAlgEquiv' h
  rw [toMatrix_extendEnd, toMatrix_extendEnd] at he
  exact LinearMap.toMatrixAlgEquiv'.injective (Matrix.map_injective (algebraMap ℚ L).injective he)

/-- The extension is a scalar extension in the tensor-product sense, so
it can be used to transport linear maps on the endomorphism space. -/
theorem isBaseChange_extendEnd (n : ℕ) : IsBaseChange L (extendEnd L n).toLinearMap := by
  let ε := (Algebra.linearMap ℚ L).compLeft (Fin n)
  have he : IsBaseChange L ε := IsBaseChange.finitePow _ (IsBaseChange.linearMap ℚ L)
  suffices (extendEnd L n).toLinearMap = he.endHom by rw [this]; exact he.end
  apply LinearMap.ext
  intro X
  apply LinearMap.toMatrixAlgEquiv'.injective
  rw [AlgHom.toLinearMap_apply, toMatrix_extendEnd]
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrixAlgEquiv'_apply, LinearMap.toMatrixAlgEquiv'_apply]
  have h : (Pi.single j (1 : L) : Fin n → L) = ε (Pi.single j 1) := by
    funext k
    change _ = algebraMap ℚ L ((Pi.single j 1 : Fin n → ℚ) k)
    simp [Pi.single_apply, apply_ite]
  rw [h, he.endHom_comp_apply]
  rfl

/-- Rational endomorphisms span the entire endomorphism space over L. -/
theorem span_extendEnd (n : ℕ) :
    Submodule.span L (Set.range (extendEnd L n)) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro X
  induction X using (isBaseChange_extendEnd L n).inductionOn with
  | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul a _ h => exact Submodule.smul_mem _ a h
  | tmul x => exact Submodule.subset_span ⟨x, rfl⟩

theorem extendEnd_companionOp : extendEnd L E.order (companionOp E ℚ) = companionOp E L := by
  apply LinearMap.toMatrixAlgEquiv'.injective
  rw [toMatrix_extendEnd]
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrixAlgEquiv'_apply, LinearMap.toMatrixAlgEquiv'_apply]
  let q : Fin E.order → ℚ := Pi.single j 1
  let v : Fin E.order → L := Pi.single j 1
  change algebraMap ℚ L (if h : i.val + 1 < E.order then q ⟨i.val + 1, h⟩
      else ∑ k, (E.coeffs k : ℚ) * q k) =
    (if h : i.val + 1 < E.order then v ⟨i.val + 1, h⟩ else ∑ k, (E.coeffs k : L) * v k)
  split_ifs <;> simp [q, v, Pi.single_apply, apply_ite]

theorem extendEnd_companionInv :
    extendEnd L E.order (companionInv E ℚ hN hc) = companionInv E L hN hc := by
  apply left_inv_eq_right_inv _ (companionOp_mul_inv E L hN hc)
  rw [← extendEnd_companionOp E L, ← map_mul, companionInv_mul_op, map_one]

/-- Extension intertwines conjugation by the two companion operators. -/
theorem extendEnd_companion_conj (X : Module.End ℚ (Fin E.order → ℚ)) :
    extendEnd L E.order (companionOp E ℚ * X * companionInv E ℚ hN hc) =
      companionOp E L * extendEnd L E.order X * companionInv E L hN hc := by
  rw [map_mul, map_mul, extendEnd_companionOp, extendEnd_companionInv]

end
end Skolem

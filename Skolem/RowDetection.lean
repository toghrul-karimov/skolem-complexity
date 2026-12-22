import Skolem.RationalProjector

/-! A rational row detecting simultaneous vanishing of the class contributions.
Testing the row on a projected state gives a square, so the argument also
covers classes with zero initial projection or zero output functional. -/

namespace Skolem
open scoped Classical
noncomputable section

variable (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)
  (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)

local notation "F" => lrsSplittingField E
local notation "Mat" => Module.End (F) (Fin E.order → (F))
local notation "RatMat" => Module.End ℚ (Fin E.order → ℚ)
local notation "A" => companionOp E (F)
local notation "R" => companionConjugation E hN hc ℚ
local notation "T" => companionConjugation E hN hc (F)
local notation "i₀" => (Fin.mk 0 hN : Fin E.order)

/-- The rank-at-most-one matrix vℓ, where ℓ takes the first coordinate. -/
def initialOuter (L : Type) [Field L] : Module.End L (Fin E.order → L) :=
  LinearMap.smulRight (LinearMap.proj i₀) (fun i => (u (i : ℕ) : L))

theorem initialOuter_apply (L : Type) [Field L] (x : Fin E.order → L) :
    initialOuter E u hN L x = x i₀ • (fun i : Fin E.order => (u i : L)) := rfl

theorem extendEnd_initialOuter :
    extendEnd (F) E.order (initialOuter E u hN ℚ) = initialOuter E u hN (F) := by
  apply LinearMap.toMatrixAlgEquiv'.injective
  rw [toMatrix_extendEnd]
  ext i j
  by_cases h : i₀ = j <;>
    simp [h, Matrix.map_apply, LinearMap.toMatrixAlgEquiv'_apply, initialOuter_apply]

/-- Initial state for the rational test. -/
def detectionInput : RatMat :=
  torsionProjector E hN hc (initialOuter E u hN ℚ)

theorem detectionInput_period :
    (((R) ^ torsionPeriod (lrsRoots E).card - 1) ^ (E.order ^ 2))
      (detectionInput E u hN hc) = 0 :=
  torsionProjector_period E hN hc _

/-- Coordinate i in the first row. -/
def rowRead (i : Fin E.order) : (RatMat) →ₗ[ℚ] ℚ where
  toFun Y := Y (Pi.single i 1) i₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rational row rₙ = ℓ𝒯ⁿ(Π(vℓ)). -/
def detectionRow (n : ℕ) : Fin E.order → ℚ :=
  fun i => rowRead E hN i (((R) ^ n) (detectionInput E u hN hc))

theorem rowRead_dotProduct (Y : RatMat) (y : Fin E.order → F) :
    (fun i => algebraMap ℚ (F) (rowRead E hN i Y)) ⬝ᵥ y = extendEnd (F) E.order Y y i₀ := by
  rw [← LinearMap.toMatrix'_mulVec]
  change _ = (LinearMap.toMatrixAlgEquiv' (extendEnd (F) E.order Y)).mulVec y i₀
  rw [toMatrix_extendEnd]
  rfl

theorem conjugation_pow_mul_op (Y : Mat) (n : ℕ) :
    ((T) ^ n) Y * (A) ^ n = (A) ^ n * Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    unfold companionConjugation at ih
    rw [pow_succ', pow_succ', Module.End.mul_apply, companionConjugation,
      conjugation_apply, ← mul_assoc, mul_assoc _ (companionInv E (F) hN hc),
      companionInv_mul_op, mul_one, mul_assoc, ih, mul_assoc]

/-- The row identity rₙ Aⁿ = ∑ z_C(n) ℓ E_C, evaluated at an arbitrary
column over the splitting field. -/
theorem detectionRow_identity (n : ℕ) (y : Fin E.order → F) :
    (fun i => algebraMap ℚ (F) (detectionRow E u hN hc n i)) ⬝ᵥ (((A) ^ n) y) =
      ∑ C : lrsClasses E, z E u hu C n * companionClass E C.property y i₀ := by
  unfold detectionRow
  rw [rowRead_dotProduct, extendEnd_conjugation_pow, ← Module.End.mul_apply,
    conjugation_pow_mul_op, detectionInput, extendEnd_torsionProjector, extendEnd_initialOuter,
    Finset.mul_sum, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro C _
  rw [z_eq_companion E u hN hu C.property n, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, initialOuter_apply, map_smul, map_smul, Pi.smul_apply, smul_eq_mul,
    mul_comm]
  rfl

/-- Taking y = E_C Aⁿv yields z_C(n)². No division by a class contribution
or by a coordinate of the projected row occurs. -/
theorem detectionRow_class_square (n : ℕ) (C : lrsClasses E) :
    let v := fun i : Fin E.order => (u i : F)
    (fun i => algebraMap ℚ (F) (detectionRow E u hN hc n i)) ⬝ᵥ
      (((A) ^ n) (companionClass E C.property (((A) ^ n) v))) = z E u hu C n ^ 2 := by
  dsimp only
  rw [detectionRow_identity E u hu hN hc, Finset.sum_eq_single C]
  · rw [← Module.End.mul_apply (companionClass E C.property), companionClass_mul,
      ite_eq_left rfl, ← Module.End.mul_apply, ← ((companionClass_commute E C.property).pow_left n).eq,
      sq]
    congr 1
    exact (z_eq_companion E u hN hu C.property n).symm
  · intro D _ hne
    rw [← Module.End.mul_apply (companionClass E D.property), companionClass_mul,
      ite_eq_right (show D.val ≠ C.val from fun he => hne (Subtype.ext he)), LinearMap.zero_apply,
      Pi.zero_apply, mul_zero]
  · simp

/-- The rational row vanishes exactly at the simultaneous zeros of the
class contributions, for any supplied invertible recurrence. -/
theorem detectionRow_zero_iff (n : ℕ) :
    detectionRow E u hN hc n = 0 ↔ ∀ C ∈ lrsClasses E, z E u hu C n = 0 := by
  constructor
  · intro hr C hC
    have hs := detectionRow_class_square E u hu hN hc n ⟨C, hC⟩
    simp only [hr, Pi.zero_apply, map_zero, dotProduct, zero_mul, Finset.sum_const_zero] at hs
    exact eq_zero_of_pow_eq_zero hs.symm
  · intro hz
    funext j
    have hs := ((Module.End.isUnit_iff _).mp ((companionOp_isUnit E (F) hN hc).pow n)).2
    obtain ⟨y, hy⟩ := hs (Pi.single j 1)
    have he := detectionRow_identity E u hu hN hc n y
    rw [hy, dotProduct_single_one, Finset.sum_eq_zero
      (fun C _ => by rw [hz C C.property, zero_mul])] at he
    exact (algebraMap ℚ (F)).injective (he.trans (map_zero _).symm)

end
end Skolem

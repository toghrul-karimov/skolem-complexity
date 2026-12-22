import Skolem.CompanionDiagonal
import Skolem.PrimaryCRT

/-! The rational torsion projector, including its action after scalar extension
and the annihilating period polynomial on its full image. -/

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

variable (E : LinearRecurrence ℤ) (hN : 0 < E.order) (hc : E.coeffs ⟨0, hN⟩ ≠ 0)

local notation "F" => lrsSplittingField E
local notation "Mat" => Module.End (F) (Fin E.order → (F))
local notation "RatMat" => Module.End ℚ (Fin E.order → ℚ)
local notation "T" => companionConjugation E hN hc (F)
local notation "R" => companionConjugation E hN hc ℚ

theorem end_finrank (L : Type) [Field L] (N : ℕ) :
    Module.finrank L (Module.End L (Fin N → L)) = N ^ 2 := by
  change Module.finrank L ((Fin N → L) →ₗ[L] (Fin N → L)) = N ^ 2
  rw [Module.finrank_linearMap L L, Module.finrank_pi, Fintype.card_fin, sq]

theorem extendEnd_conjugation_pow (L : Type) [Field L] [CharZero L] (Y : RatMat) (n : ℕ) :
    extendEnd L E.order (((R) ^ n) Y) =
      (companionConjugation E hN hc L ^ n) (extendEnd L E.order Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      extendEnd_companionConjugation, ih]

theorem extendEnd_conjugation_aeval (L : Type) [Field L] [CharZero L] (Y : RatMat) (r : ℚ[X]) :
    extendEnd L E.order (aeval (R) r Y) =
      aeval (companionConjugation E hN hc L) (r.map (algebraMap ℚ L)) (extendEnd L E.order Y) := by
  rw [aeval_map_algebraMap]
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul,
      extendEnd_conjugation_pow]

/-- The rational polynomial, computed solely from the supplied coefficients and order. -/
def torsionFilter : ℚ[X] :=
  primaryCRT (R).charpoly (torsionTest E.order) (E.order ^ 2)

/-- The rational matrix-space operator selecting all torsion primary factors. -/
def torsionProjector : Module.End ℚ (RatMat) :=
  aeval (R) (torsionFilter E hN hc)

local notation "S" => aeval (T) (Polynomial.map (algebraMap ℚ (F)) (torsionFilter E hN hc))

variable {a b : lrsSplittingField E} (ha : a ∈ lrsRoots E) (hb : b ∈ lrsRoots E)

theorem companion_block_aeval (Y : Mat) :
    aeval (T) ((X - C (a / b)) ^ (E.order ^ 2))
      (companionPrimary E ha * Y * companionPrimary E hb) = 0 := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    ← end_finrank (F) E.order]
  exact LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp
    ((T).genEigenspace_le_genEigenspace_finrank _ _
      (Module.End.mem_genEigenspace_nat.mpr
        (LinearMap.mem_ker.mpr (companion_block_pow_sub E hN hc ha hb Y)))))

/-- The CRT filter on one arbitrary block, with full generalised eigenvectors. -/
theorem torsionFilter_on_block (Y : Mat) :
    let Z := companionPrimary E ha * Y * companionPrimary E hb
    (S) Z = if IsOfFinOrder (a / b) then Z else 0 := by
  have hr := (isRoot_companionConjugation_charpoly_iff E hN hc (a / b)).mpr
    ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have hd : (R).charpoly.natDegree ≤ E.order ^ 2 := by
    rw [LinearMap.charpoly_natDegree, end_finrank]
  dsimp only
  rw [conjugation_root_torsion_iff E hN hc hr]
  exact primaryCRT_aeval_apply (R).charpoly (torsionTest E.order) (E.order ^ 2) (T)
    _ (LinearMap.charpoly_monic _).ne_zero hd (by
      rw [← companionConjugation_charpoly, LinearMap.aeval_self_charpoly])
    _ (companion_block_aeval E hN hc ha hb Y)

/-- After extending scalars the same polynomial gives the diagonal class sum
on the entire matrix space. -/
theorem torsionFilter_diagonal (Y : Mat) :
    (S) Y = ∑ C : lrsClasses E, companionClass E C.property * Y * companionClass E C.property := by
  let D : Module.End (F) (Mat) := ∑ C : lrsClasses E,
    conjugation (companionClass E C.property) (companionClass E C.property)
  have he (Z : Mat) : D Z = ∑ C : lrsClasses E,
      companionClass E C.property * Z * companionClass E C.property := by
    unfold D
    rw [LinearMap.sum_apply]
    rfl
  rw [← he, ← sum_companion_blocks E Y, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [he]
  exact (torsionFilter_on_block E hN hc a.property b.property Y).trans
    (sum_companionClass_block E hN hc a.property b.property Y).symm

/-- Rational input version of the projector identity. -/
theorem extendEnd_torsionProjector (Y : RatMat) :
    extendEnd (F) E.order (torsionProjector E hN hc Y) = ∑ C : lrsClasses E,
      companionClass E C.property * extendEnd (F) E.order Y * companionClass E C.property := by
  rw [torsionProjector, extendEnd_conjugation_aeval, torsionFilter_diagonal]

local notation "P" => torsionPeriod (Finset.card (lrsRoots E))

theorem torsionFilter_period (Y : Mat) :
    (((T) ^ (P) - 1) ^ (E.order ^ 2)) ((S) Y) = 0 := by
  rw [← sum_companion_blocks E Y, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro b _
  have he := torsionFilter_on_block E hN hc a.property b.property Y
  dsimp only at he
  rw [he]
  split_ifs with h
  · have hp := (torsion_iff_period_pow_eq_one
      (rootQuotient_degree_le E a.property b.property)).mp h
    have hd : (X - C (a.val / b.val)) ∣ X ^ (P) - 1 := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, hp, eval_one, sub_self]
    have hz := aeval_apply_zero_of_dvd (T) _ (pow_dvd_pow_of_dvd hd (E.order ^ 2))
      (companion_block_aeval E hN hc a.property b.property Y)
    rw [map_pow, map_sub, aeval_X_pow, map_one] at hz
    exact hz
  · rw [map_zero]

/-- Every projected rational input satisfies the same period polynomial,
with no restriction on the multiplicities of the original recurrence. -/
theorem torsionProjector_period (Y : RatMat) :
    (((R) ^ (P) - 1) ^ (E.order ^ 2)) (torsionProjector E hN hc Y) = 0 := by
  have he : (((R) ^ (P) - 1) ^ (E.order ^ 2)) =
      aeval (R) ((X ^ (P) - 1 : ℚ[X]) ^ (E.order ^ 2)) := by
    rw [map_pow, map_sub, aeval_X_pow, map_one]
  apply extendEnd_injective (F) E.order
  rw [he, extendEnd_conjugation_aeval, torsionProjector, extendEnd_conjugation_aeval,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
    map_pow, map_sub, aeval_X_pow, map_one, map_zero]
  exact torsionFilter_period E hN hc _

theorem torsionProjector_idempotent :
    torsionProjector E hN hc * torsionProjector E hN hc = torsionProjector E hN hc := by
  apply LinearMap.ext
  intro Y
  apply extendEnd_injective (F) E.order
  rw [Module.End.mul_apply, torsionProjector, extendEnd_conjugation_aeval,
    extendEnd_conjugation_aeval, ← sum_companion_blocks E (extendEnd (F) E.order Y)]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he := torsionFilter_on_block E hN hc a.property b.property (extendEnd (F) E.order Y)
  dsimp only at he
  split_ifs at he <;> rw [he] <;> first | exact he | rw [map_zero]

end
end Skolem

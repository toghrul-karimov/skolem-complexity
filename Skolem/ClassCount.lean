import Skolem.BlockCentre
import Skolem.RationalProjector
import Skolem.DistinctRoots

/-! Recover the class count over ℚ, independently of the initial values. -/
namespace Skolem
open Module
open scoped Classical
noncomputable section

variable (E : LinearRecurrence ℤ) (hN : 0 < E.order) (hc : E.coeffs ⟨0,hN⟩ ≠ 0)

/-- The rational solution space for the centre of the image algebra. -/
def classCentre : Submodule ℚ (TupleEnd ℚ E.order) :=
  LinearMap.ker (centreEquations (torsionProjector E hN hc))

private def family (i : lrsClasses E) := companionClass E i.property

private theorem family_mul (i j : lrsClasses E) :
    family E i * family E j = if i = j then family E i else 0 := by
  unfold family
  simp only [companionClass_mul, Subtype.val_inj]

theorem classCentre_finrank : finrank ℚ (classCentre E hN hc) = (lrsClasses E).card := by
  let L := lrsSplittingField E
  have he := centreEquations_finrank (extendEnd L E.order) (isBaseChange_extendEnd L E.order)
    (torsionProjector E hN hc) (projectBlocks (family E)) (extendEnd_torsionProjector E hN hc)
  refine he.trans ?_
  rw [blockCentre_finrank (family E) (family_mul E)
    (fun i => companionClass_ne_zero E hN i.property) (sum_companionClass E), Fintype.card_coe]

/-- Every solution of the commutation equations already belongs to the image. -/
theorem mem_classCentre_iff (Z : TupleEnd ℚ E.order) :
    Z ∈ classCentre E hN hc ↔ Z ∈ LinearMap.range (torsionProjector E hN hc) ∧
      ∀ Y ∈ LinearMap.range (torsionProjector E hN hc), Z * Y = Y * Z := by
  rw [classCentre, mem_centreEquations]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h X => h.2 _ ⟨X,rfl⟩⟩
  · let L := lrsSplittingField E
    let i := extendEnd L E.order
    let q := projectBlocks (family E)
    have he (X) : i (torsionProjector E hN hc X) = q (i X) :=
      extendEnd_torsionProjector E hN hc X
    have hm : i Z ∈ LinearMap.ker (centreEquations q) := by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext_on (span_extendEnd L E.order)
      rintro _ ⟨X,rfl⟩
      change i Z * q (i X) - q (i X) * i Z = 0
      rw [← he, ← map_mul, ← map_mul, h, sub_self]
    refine ⟨Z, extendEnd_injective L E.order ?_⟩
    exact (he Z).trans (projectBlocks_fixes_centre (family E) (family_mul E)
      (fun j => companionClass_ne_zero E hN j.property) (sum_companionClass E) hm)
  · rintro _ ⟨X,rfl⟩
    exact h X

end
end Skolem

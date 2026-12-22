import Skolem.ClassCount

/-! The image is a unital rational algebra. Its centre has one dimension per class. -/
namespace Skolem
open Module
open scoped Classical
noncomputable section

private theorem fixed_blocks_iff {F I : Type} [Field F] [Fintype I] [DecidableEq I] {n : ℕ}
    (e : I → TupleEnd F n) (ho : ∀ i j, e i * e j = if i = j then e i else 0)
    (hs : ∑ i, e i = 1) (Y : TupleEnd F n) :
    projectBlocks e Y = Y ↔ ∀ i, Commute (e i) Y := by
  constructor
  · intro h i
    exact h ▸ (show Commute (e i) (projectBlocks e Y) from
      (block_left e ho Y i).trans (block_right e ho Y i).symm)
  · intro h
    change (∑ i, e i * Y * e i) = Y
    calc
      _ = ∑ i, Y * e i := Finset.sum_congr rfl fun i _ => by
        rw [(h i).eq, mul_assoc, ho, ite_eq_left rfl]
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]

variable (E : LinearRecurrence ℤ) (hN : 0 < E.order) (hc : E.coeffs ⟨0,hN⟩ ≠ 0)

theorem mem_torsion_image_iff (Y : TupleEnd ℚ E.order) :
    Y ∈ LinearMap.range (torsionProjector E hN hc) ↔
      ∀ i : lrsClasses E, Commute (companionClass E i.property)
        (extendEnd (lrsSplittingField E) E.order Y) := by
  let e := fun i : lrsClasses E => companionClass E i.property
  have ho : ∀ i j, e i * e j = if i = j then e i else 0 := by
    intro i j
    simp only [e, companionClass_mul, Subtype.val_inj]
  have he : Y ∈ LinearMap.range (torsionProjector E hN hc) ↔ torsionProjector E hN hc Y = Y := by
    refine ⟨?_, fun h => ⟨Y,h⟩⟩
    rintro ⟨X,rfl⟩
    exact LinearMap.congr_fun (torsionProjector_idempotent E hN hc) X
  rw [he, ← (extendEnd_injective (lrsSplittingField E) E.order).eq_iff,
    extendEnd_torsionProjector]
  exact fixed_blocks_iff e ho (sum_companionClass E) _

def torsionImage : Subalgebra ℚ (TupleEnd ℚ E.order) :=
  (LinearMap.range (torsionProjector E hN hc)).toSubalgebra
    (by rw [mem_torsion_image_iff, map_one]; exact fun _ => Commute.one_right _)
    (by
      intro X Y hx hy
      rw [mem_torsion_image_iff] at hx hy ⊢
      rw [map_mul]
      exact fun i => (hx i).mul_right (hy i))

/-- The actual centre, as a subalgebra of the rational image algebra. -/
theorem torsionImage_center_finrank :
    finrank ℚ (Subalgebra.center ℚ (torsionImage E hN hc)) = (lrsClasses E).card := by
  let S := torsionImage E hN hc
  let C := Subalgebra.center ℚ S
  let f := S.val.toLinearMap.comp C.val.toLinearMap
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Subtype.ext h)
  have he : LinearMap.range f = classCentre E hN hc := by
    ext Z
    rw [mem_classCentre_iff]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x.val.property, fun Y hy => ?_⟩
      have h := (Subalgebra.mem_center_iff.mp x.property) (⟨Y,hy⟩ : S)
      exact congrArg Subtype.val h.symm
    · rintro ⟨hz,h⟩
      have hc' : (⟨Z,hz⟩ : S) ∈ C := by
        rw [Subalgebra.mem_center_iff]
        exact fun Y => Subtype.ext (h Y Y.property).symm
      exact ⟨⟨_,hc'⟩,rfl⟩
  exact (LinearMap.finrank_range_of_inj hi).symm.trans (by
    rw [he, classCentre_finrank])

end
end Skolem

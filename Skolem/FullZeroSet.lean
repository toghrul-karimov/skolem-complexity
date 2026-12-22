import Skolem.TailBounds
import Skolem.TailResidues
import Skolem.ZeroQueries

/-! The finite list and progression theorem for every supplied integer LRS. -/
namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

def distinctCount (E : LinearRecurrence ℤ) := ((lrsRoots E).erase 0).card
def classCount (E : LinearRecurrence ℤ) := (rootClasses ((lrsRoots E).erase 0)).card

theorem input_parameters_le (E : LinearRecurrence ℤ) :
    classCount E ≤ distinctCount E ∧ distinctCount E ≤ E.order :=
  ⟨Finset.card_image_le, Finset.card_erase_le.trans (lrsRoots_card_le E)⟩

/-- An upper bound for the length of the initial scan in the original coordinates. -/
def scanBound (E : LinearRecurrence ℤ) (u : ℕ → ℤ) :=
  E.charPoly.rootMultiplicity 0 + 2 ^ (2 ^ (513 * classCount E * nu (classCount E))) *
    lrsSize E u ^ 5 + 1

/-- A scan of b terms, including the zero-root prefix, followed by residue root
enumeration gives the exact answer. The polynomials may all be zero. -/
theorem full_zero_set (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u) :
    let s := E.charPoly.rootMultiplicity 0
    let P := torsionPeriod (distinctCount E)
    ∃ (b : ℕ) (q : ℕ → ℚ[X]), s ≤ b ∧ b ≤ scanBound E u ∧
      (∀ a, (q a).degree < (E.order^4 : ℕ)) ∧
      ∀ n, (assemble u b s P (torsionPeriod_pos _) q).Contains n ↔ u n = 0 := by
  intro s P
  obtain ⟨r,R,hr,hp,hv,hcase⟩ := remove_zero_roots E u hu
  let v := fun n => u (r+n)
  have hc := hcase.imp_left And.left
  have hn := tail_no_zero R hc
  obtain ⟨hm,hk⟩ := tail_parameters E R r hp hn
  have he : s = r := tail_shift_eq_multiplicity E R r hp hn
  let H := searchCutoff (lrsClasses R).card (lrsSize R v)
  have hb : H ≤ 2 ^ (2 ^ (513 * classCount E * nu (classCount E))) * lrsSize E u ^ 5 := by
    refine (searchCutoff_le _ _ (by unfold lrsSize; omega)).trans ?_
    have hs : lrsSize R v ≤ lrsSize E u := tail_size_le E R u r hr hp
    rw [hk]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  obtain ⟨q,hq,hz⟩ := tail_residues R v hv hc
  refine ⟨r+H+1, q, by omega, ?_, ?_, ?_⟩
  · unfold scanBound
    change E.charPoly.rootMultiplicity 0 = r at he
    omega
  · intro a
    have hd := Nat.pow_le_pow_left (show R.order ≤ E.order by omega) 4
    exact (hq a).trans_le (by exact_mod_cast hd)
  · subst r
    have ht : (lrsRoots R).card = distinctCount E := hm
    simp only [ht] at hz
    exact assemble_correct u s P H (torsionPeriod_pos _) q hz

/-- Bounds on the numbers of listed points and disjoint progressions. -/
theorem zero_list_exists (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u) :
    let P := torsionPeriod (distinctCount E)
    ∃ Z : ZeroList,
      Z.offset = E.charPoly.rootMultiplicity 0 ∧ Z.period = P ∧
      Z.points.card ≤ scanBound E u + P * E.order ^ 4 ∧ Z.residues.card ≤ P ∧
      (∀ n, Z.Contains n ↔ u n = 0) := by
  intro P
  obtain ⟨b,q,_,hb,hd,h⟩ := full_zero_set E u hu
  let s := E.charPoly.rootMultiplicity 0
  obtain ⟨hp,hr⟩ := assemble_size u b s P (torsionPeriod_pos _) q (fun a _ => hd a)
  exact ⟨assemble u b s P (torsionPeriod_pos _) q, rfl, rfl,
    hp.trans (Nat.add_le_add_right hb _), hr, h⟩

/-- End-to-end query interfaces, with inclusive counting even when B is zero. -/
theorem zero_list_queries (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u) :
    ∃ Z : ZeroList,
      (∀ n, u n = 0 ↔ n ∈ Z.points ∨
        ∃ a ∈ Z.residues, ∃ t : ℕ, n = Z.offset + (Z.period * t + a)) ∧
      (∀ n, Z.pointTest n = true ↔ u n = 0) ∧
      (Z.hasZero = true ↔ ∃ n, u n = 0) ∧
      (Z.leastZero = none ↔ ¬ ∃ n, u n = 0) ∧
      (∀ n, Z.leastZero = some n ↔ IsLeast {m | u m = 0} n) ∧
      ∀ B, Z.countZeros B = ((Finset.range (B+1)).filter fun n => u n = 0).card := by
  obtain ⟨Z,_,_,_,_,h⟩ := zero_list_exists E u hu
  exact ⟨Z, fun n => (h n).symm.trans (Z.contains_iff n), Z.pointTest_iff u h,
    Z.hasZero_iff u h, Z.leastZero_none_iff u h, Z.leastZero_some_iff u h, Z.countZeros_eq u h⟩

end
end Skolem

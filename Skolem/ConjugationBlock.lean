import Skolem.ConjugationPower
import Skolem.PrimaryProjector

/-!
Conjugation on the primary blocks of a split annihilator.
The restriction to a nonzero block has exactly one eigenvalue,
even if several different blocks have the same eigenvalue.
-/

namespace Skolem
open Polynomial
open scoped Classical
noncomputable section

variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

/-- A nonzero space killed by a power of T - λI has spectrum {λ}. -/
private theorem hasEigenvalue_iff_of_genEigenspace_top [Nontrivial V]
    {T : Module.End L V} {c : L} {m : ℕ} (ht : T.genEigenspace c m = ⊤) (t : L) :
    T.HasEigenvalue t ↔ t = c := by
  constructor
  · intro ht'
    obtain ⟨v, hv, hne⟩ := ht'.exists_hasEigenvector
    by_contra h
    exact hne (Submodule.disjoint_def.mp (T.disjoint_genEigenspace h 1 m)
      v hv (by rw [ht]; exact Submodule.mem_top))
  · rintro rfl
    apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := m)
    rw [Module.End.hasGenEigenvalue_iff, ht]
    exact top_ne_bot

variable (A : Module.End L V) (p : L[X]) (hp : p ≠ 0) (hs : p.Splits)
  (hA : aeval A p = 0)

/-- Every endomorphism is the sum of its primary blocks. -/
theorem sum_primary_blocks (X : Module.End L V) :
    (∑ a : p.roots.toFinset, ∑ b : p.roots.toFinset,
      primaryProjector A p hp hs hA a a.property * X *
        primaryProjector A p hp hs hA b b.property) = X := by
  simp only [← Finset.mul_sum, primaryProjector_sum, mul_one]
  rw [← Finset.sum_mul, primaryProjector_sum, one_mul]

variable (a : L) (ha : a ∈ p.roots.toFinset) (b : L) (hb : b ∈ p.roots.toFinset)

local notation "Ea" => primaryProjector A p hp hs hA a ha
local notation "Eb" => primaryProjector A p hp hs hA b hb

/-- All endomorphisms of the form Eₐ X Eᵦ. -/
def primaryBlock : Submodule L (Module.End L V) :=
  LinearMap.range (conjugation Ea Eb)

theorem mem_primaryBlock (Y : Module.End L V) :
    Y ∈ primaryBlock A p hp hs hA a ha b hb ↔ ∃ X, Ea * X * Eb = Y := Iff.rfl

/-- A split annihilator may have extraneous roots. For two genuine eigenvalues
a rank-one map between the corresponding eigenvectors gives a nonzero block. -/
theorem primaryBlock_ne_bot (hea : A.HasEigenvalue a) (heb : A.HasEigenvalue b) :
    primaryBlock A p hp hs hA a ha b hb ≠ ⊥ := by
  obtain ⟨v, hv, hv₀⟩ := hea.exists_hasEigenvector
  obtain ⟨w, hw, hw₀⟩ := heb.exists_hasEigenvector
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one L hw₀
  let X := f.smulRight v
  have ha' : Ea v = v := by
    rw [primaryProjector_on_primary A p hp hs hA a ha ha
      (Module.End.eigenspace_le_maxGenEigenspace hv), ite_eq_left rfl]
  have hb' : Eb w = w := by
    rw [primaryProjector_on_primary A p hp hs hA b hb hb
      (Module.End.eigenspace_le_maxGenEigenspace hw), ite_eq_left rfl]
  refine (Submodule.ne_bot_iff _).mpr ⟨Ea * X * Eb, ⟨X, rfl⟩, ?_⟩
  intro h
  have he := LinearMap.congr_fun h w
  rw [Module.End.mul_apply, hb', Module.End.mul_apply, show X w = v by
    rw [show X = f.smulRight v from rfl, LinearMap.smulRight_apply, hf, one_smul],
    ha', LinearMap.zero_apply] at he
  exact hv₀ he

variable (B : Module.End L V) (hAB : A * B = 1) (hBA : B * A = 1)
include hAB hBA

/-- Projecting to a block commutes with conjugation by A. -/
theorem conjugation_primary_block (X : Module.End L V) :
    conjugation A B (Ea * X * Eb) = Ea * conjugation A B X * Eb := by
  have he := primaryProjector_commute A p hp hs hA a ha
  have hf := primaryProjector_commute_of_commute A p hp hs hA b hb
    (B := B) (hAB.trans hBA.symm)
  rw [conjugation_apply, conjugation_apply, ← mul_assoc A, ← mul_assoc A, he.eq,
    mul_assoc _ Eb B, hf.symm.eq]
  simp only [mul_assoc]

theorem primaryBlock_invariant :
    ∀ Y ∈ primaryBlock A p hp hs hA a ha b hb, conjugation A B Y ∈
      primaryBlock A p hp hs hA a ha b hb := by
  intro Y hY
  obtain ⟨X, rfl⟩ := (mem_primaryBlock A p hp hs hA a ha b hb Y).mp hY
  exact ⟨conjugation A B X, (conjugation_primary_block A p hp hs hA a ha b hb B hAB hBA X).symm⟩

/-- The block is contained in the indicated generalized eigenspace of T.
Here r and s are the full multiplicities in the given polynomial. -/
theorem primaryBlock_le_genEigenspace (hb₀ : b ≠ 0) :
    primaryBlock A p hp hs hA a ha b hb ≤ (conjugation A B).genEigenspace (a / b)
      ((p.roots.count a + p.roots.count b - 1 : ℕ) : ℕ∞) := by
  intro Y hY
  obtain ⟨X, rfl⟩ := (mem_primaryBlock A p hp hs hA a ha b hb Y).mp hY
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
  exact conjugation_pow_sub_apply_eq_zero hAB hBA hb₀ _
    (by rw [← mul_assoc, ← mul_assoc, primaryProjector_pow_sub, zero_mul, zero_mul])
    (by rw [mul_assoc, primaryProjector_mul_pow_sub, mul_zero])

/-- Conjugation restricted to the invariant block. -/
def primaryBlockAction (hAB : A * B = 1) (hBA : B * A = 1) :
    Module.End L (primaryBlock A p hp hs hA a ha b hb) :=
  (conjugation A B).restrict (primaryBlock_invariant A p hp hs hA a ha b hb B hAB hBA)

local notation "Tblock" => primaryBlockAction A p hp hs hA a ha b hb B hAB hBA

theorem primaryBlockAction_genEigenspace_eq_top (hb₀ : b ≠ 0) :
    (Tblock).genEigenspace (a / b) ((p.roots.count a + p.roots.count b - 1 : ℕ) : ℕ∞) = ⊤ := by
  rw [primaryBlockAction, Module.End.genEigenspace_restrict, Submodule.comap_subtype_eq_top]
  exact primaryBlock_le_genEigenspace A p hp hs hA a ha b hb B hAB hBA hb₀

/-- On the block the shifted operator is nilpotent with exponent at most r+s−1. -/
theorem primaryBlockAction_pow_sub (hb₀ : b ≠ 0) :
    (Tblock - (a / b) • 1) ^ (p.roots.count a + p.roots.count b - 1) = 0 := by
  rw [← LinearMap.ker_eq_top, ← Module.End.genEigenspace_nat]
  exact primaryBlockAction_genEigenspace_eq_top A p hp hs hA a ha b hb B hAB hBA hb₀

/-- The set of eigenvalues on a block between genuine eigenvalues is exactly {a/b}. -/
theorem primaryBlockAction_hasEigenvalue_iff (hb₀ : b ≠ 0)
    (hea : A.HasEigenvalue a) (heb : A.HasEigenvalue b) (t : L) :
    (Tblock).HasEigenvalue t ↔ t = a / b := by
  have : Nontrivial (primaryBlock A p hp hs hA a ha b hb) :=
    Submodule.nontrivial_iff_ne_bot.mpr (primaryBlock_ne_bot A p hp hs hA a ha b hb hea heb)
  exact hasEigenvalue_iff_of_genEigenspace_top
    (primaryBlockAction_genEigenspace_eq_top A p hp hs hA a ha b hb B hAB hBA hb₀) t

end
end Skolem

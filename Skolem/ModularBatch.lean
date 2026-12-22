import Skolem.ModularTest

/-!
# Testing all candidate terms with the same random moduli

An exact zero always survives. To bound the probability of retaining even
one extra index, consider the product of the nonzero candidate terms.
If any one of these terms passes every test, so does the product.
This product occurs only in the proof. The algorithm tests each term
separately, without first having to determine which ones vanish.
-/

namespace Skolem.Circuit

open Finset

/-- Every candidate is evaluated using the same sample of words. -/
def screen (S : Finset ℕ) (f : ℕ → Circuit) (z : ℕ)
    (w : Fin (2*z) → Fin (2^z)) : Finset ℕ :=
  S.filter fun n => (f n).modularTest z w

/-- The largest individual budget, with room for an empty product and
one multiplication per candidate. This bound is independent of the answers. -/
def screenBudget (S : Finset ℕ) (f : ℕ → Circuit) : ℕ :=
  1 + S.sup (fun n => (f n).budget) + S.card

private theorem product_budget (T : Finset ℕ) (f : ℕ → Circuit)
    (b : ℕ) (hb : 1 ≤ b) (hf : ∀ i ∈ T, (f i).budget ≤ b) :
    ∃ c : Circuit, c.eval ℤ = ∏ n ∈ T, (f n).eval ℤ ∧ c.budget ≤ b + T.card := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨.const 1, by simp [eval], ?_⟩
    rw [card_empty, add_zero]
    exact le_trans (by decide : (const 1).budget ≤ 1) hb
  | @insert i T hi ih =>
    obtain ⟨c, he, hc⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    have h := hf i (mem_insert_self _ _)
    refine ⟨.mul (f i) c, ?_, ?_⟩
    · rw [eval, he, prod_insert hi]
    · rw [card_insert_of_notMem hi]
      simp only [budget, inputBits, depth] at h hc ⊢
      omega

/-- Every genuine zero is kept for every sample. Among all tuples of
independent uniform words, at most a fraction exp(-1) give an incorrect
set of surviving indices, however many candidates there are. -/
theorem screen_correct (S : Finset ℕ) (f : ℕ → Circuit) (L : ℕ)
    (hL : screenBudget S f ≤ L) :
    let z := 4*(L+1)
    (∀ w, (S.filter fun n => (f n).eval ℤ = 0) ⊆ screen S f z w) ∧
    (Fintype.card {w // screen S f z w ≠ (S.filter fun n => (f n).eval ℤ = 0)} : ℝ) /
      Fintype.card (Fin (2*z) → Fin (2^z)) ≤ Real.exp (-1) := by
  intro z
  let Z := S.filter fun n => (f n).eval ℤ = 0
  have hkeep (w) : Z ⊆ screen S f z w := by
    intro n hn
    obtain ⟨hs, he⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hs, ?_⟩
    rw [modularTest_eq, he]
    exact modularAccept_zero z w
  refine ⟨hkeep, ?_⟩
  let T := S.filter fun n => (f n).eval ℤ ≠ 0
  let b := 1 + S.sup (fun n => (f n).budget)
  have hf (i) (hi : i ∈ T) : (f i).budget ≤ b :=
    (Finset.le_sup (f := fun n => (f n).budget) (mem_filter.mp hi).1).trans
      (Nat.le_add_left _ _)
  obtain ⟨c, he, hc⟩ := product_budget T f b (Nat.le_add_right _ _) hf
  have hcL : c.budget ≤ L := hc.trans
    ((Nat.add_le_add_left (card_filter_le _ _) b).trans hL)
  have hn : c.eval ℤ ≠ 0 := by
    rw [he]
    exact prod_ne_zero_iff.mpr fun _ h => (mem_filter.mp h).2
  have hbad (w) (h : screen S f z w ≠ Z) : c.modularTest z w := by
    obtain ⟨i, hi, hi'⟩ := exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hkeep w, Ne.symm h⟩)
    obtain ⟨his, hm⟩ := mem_filter.mp hi
    have hit : i ∈ T := mem_filter.mpr ⟨his, fun h0 => hi' (mem_filter.mpr ⟨his,h0⟩)⟩
    rw [modularTest_eq] at hm
    rw [modularTest_eq, he]
    exact fun j => (hm j).trans (dvd_prod_of_mem _ hit)
  have herr := (modular_test_correct c (yes := c.eval ℤ = 0) Iff.rfl L hcL).2 hn
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) herr
  exact Nat.cast_le.mpr (Fintype.card_subtype_mono _ _ hbad)

end Skolem.Circuit

import Skolem.ModularDigits
import Skolem.ModularSeries
import Skolem.ModularValuation
import Skolem.ModularMatrix

/-!
# Bounded search by residue classes

For a fixed residue a, the first d moments tell us whether every term is
zero. In this case one representative suffices for the decision problem.
Otherwise the polynomial congruence and the digit search give a short list
which contains every zero in range. The product at the end tests the list
exactly, including the case of an empty list.
-/

namespace Skolem
open Polynomial Finset

variable {d p q R U : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin d) (Fin d) ℤ

omit [Fact p.Prime] in
/-- The progression is identically zero if its first d moments vanish. -/
theorem modular_progression_zero (A D : Mat) (ℓ : Mat →ₗ[ℤ] ℤ)
    (hq : A ^ q = 1 + (p : ℤ) • D) (a : ℕ)
    (hz : ∀ j < d, ℓ (A^a * D^j) = 0) (t : ℕ) : ℓ (A^(q*t+a)) = 0 := by
  have he (j : ℕ) : ℓ (A^a * D^j) = 0 := by
    exact zero_dvd_iff.mp (modular_matrix_dvd A D ℓ a 0
      (fun i hi => zero_dvd_iff.mpr (hz i hi)) j)
  rw [modular_matrix_expand A D ℓ hq]
  simp [he]

/-- A description of the list obtained on one progression. In the second
case, V is the minimum valuation of the first d weighted moments. The
multiplier w clears the prime-to-p parts of the factorial denominators. -/
def ModularBranch (p : ℕ) [Fact p.Prime] (A D : Mat) (ℓ : Mat →ₗ[ℤ] ℤ)
    (q a R : ℕ) (T : Finset ℕ) : Prop :=
  ((∀ j < d, ℓ (A^a * D^j) = 0) ∧ T = {0}) ∨
  ∃ (V : ℕ) (P : ℤ[X]) (w : ℤ),
    (∀ j < d, (p:ℤ)^V ∣ (p:ℤ)^j * ℓ (A^a * D^j)) ∧
    (∃ j < d, ¬ (p:ℤ)^(V+1) ∣ (p:ℤ)^j * ℓ (A^a * D^j)) ∧
    IsCoprime (p:ℤ) w ∧ P.natDegree < V+d*R+1 ∧
    P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
    (P.map (Int.castRingHom (ZMod p))).natDegree ≤ d-1 ∧
    (∀ t : ℕ, (p:ℤ)^(V+d*R+1) ∣ w * ℓ (A^(q*t+a)) - (p:ℤ)^V * P.eval (t:ℤ)) ∧
    T = digitCandidates p P R

theorem modular_branch_exists (hd : 0 < d) (hp : d+1 < p)
    (A D : Mat) (ℓ : Mat →ₗ[ℤ] ℤ) (hq : A^q = 1 + (p : ℤ) • D) (a R : ℕ) :
    ∃ T, ModularBranch p A D ℓ q a R T := by
  by_cases hz : ∀ j < d, ℓ (A^a * D^j) = 0
  · exact ⟨{0}, Or.inl ⟨hz,rfl⟩⟩
  push Not at hz
  let b := fun j : ℕ => ℓ (A^a * D^j)
  obtain ⟨h,V,hh,hV,hdiv,hmin⟩ := modular_valuation (p := p) (d := d) b hz
  obtain ⟨P,w,hw,hdeg,hne,hred,he⟩ := modular_series_congruence hd hp b
    (modular_matrix_dvd A D ℓ a _ hh) hV hdiv hmin (show V < V+d*R+1 by omega)
  refine ⟨_, Or.inr ⟨V,P,w,hdiv,hmin,hw,hdeg,hne,hred,?_,rfl⟩⟩
  intro t
  rw [modular_matrix_expand A D ℓ hq]
  exact he t

/-- On a nonzero progression we retain every possible index t below p^R.
On the identically zero progression we retain the least one. -/
theorem modular_branch_spec (A D : Mat) (ℓ : Mat →ₗ[ℤ] ℤ)
    (hq : A^q = 1 + (p : ℤ) • D) (a : ℕ) (hR : 0 < R)
    {T : Finset ℕ} (hT : ModularBranch p A D ℓ q a R T) :
    ((∀ t, ℓ (A^(q*t+a)) = 0) ∧ T = {0}) ∨
    (T.card ≤ d-1 ∧ (∀ t ∈ T, t < p^R) ∧
     ∀ t < p^R, ℓ (A^(q*t+a)) = 0 → t ∈ T) := by
  rcases hT with ⟨hz,rfl⟩ | ⟨V,P,w,_,_,_,_,hne,hdeg,he,rfl⟩
  · exact .inl ⟨modular_progression_zero A D ℓ hq a hz,rfl⟩
  obtain ⟨hcard,hbound,hmem⟩ := digitCandidates_spec p P (d-1) R hne hdeg hR
  refine Or.inr ⟨hcard,hbound,fun t ht hz => ?_⟩
  have ht' := he t
  rw [hz, mul_zero, zero_sub, dvd_neg, add_assoc, pow_add] at ht'
  have hp0 := (Fact.out : p.Prime).pos
  have hdiv := (mul_dvd_mul_iff_left (show (p:ℤ)^V ≠ 0 by positivity)).mp ht'
  have hle : (d-1)*R+1 ≤ d*R+1 := Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.sub_le d 1)) _
  simpa only [Nat.mod_eq_of_lt ht] using hmem t ((pow_dvd_pow _ hle).trans hdiv)

/-- Convert a list of possible quotients for each remainder into indices. -/
def modularIndices (q U : ℕ) (T : ℕ → Finset ℕ) : Finset ℕ :=
  ((range q).biUnion fun a => (T a).image (fun t => q*t+a)).filter (· ≤ U)

/-- Correctness holds for every choice of stride, polynomial and lists
satisfying the local conditions. No interpolation at unknown zeros is needed. -/
theorem modular_search_spec (A D : Mat) (ℓ : Mat →ₗ[ℤ] ℤ)
    (hq0 : 0 < q) (hq : A^q = 1 + (p : ℤ) • D)
    (hR : 0 < R) (hU : U < p^R) (T : ℕ → Finset ℕ)
    (hT : ∀ a < q, ModularBranch p A D ℓ q a R (T a)) :
    (modularIndices q U T).card ≤ q * max 1 (d-1) ∧
    (∀ n ∈ modularIndices q U T, n ≤ U) ∧
    ((∃ n ≤ U, ℓ (A^n) = 0) ↔ (∏ n ∈ modularIndices q U T, ℓ (A^n)) = 0) := by
  have hbranch (a : ℕ) (ha : a < q) := modular_branch_spec A D ℓ hq a hR (hT a ha)
  have hc (a : ℕ) (ha : a ∈ range q) :
      ((T a).image fun t => q*t+a).card ≤ max 1 (d-1) := by
    apply card_image_le.trans
    rcases hbranch a (mem_range.mp ha) with ⟨_,h⟩ | ⟨h,_,_⟩
    · simp [h]
    · exact h.trans (le_max_right _ _)
  have hbound : ∀ n ∈ modularIndices q U T, n ≤ U := fun _ h => (mem_filter.mp h).2
  refine ⟨?_, hbound, ?_⟩
  · unfold modularIndices
    apply (card_filter_le _ _).trans
    apply card_biUnion_le.trans
    simpa using sum_le_card_nsmul (range q) _ (max 1 (d-1)) hc
  rw [prod_eq_zero_iff]
  constructor
  · rintro ⟨n,hn,hz⟩
    have ha := Nat.mod_lt n hq0
    have he : q*(n/q) + n%q = n := Nat.div_add_mod n q
    rcases hbranch _ ha with ⟨hall,hone⟩ | ⟨_,_,hmem⟩
    · refine ⟨n%q,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_range.mpr ha,
        mem_image.mpr ⟨0, by simp [hone], by simp⟩⟩,(Nat.mod_le _ _).trans hn⟩,?_⟩
      simpa using hall 0
    · refine ⟨n,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_range.mpr ha,
        mem_image.mpr ⟨n/q,hmem _ ?_ ?_,he⟩⟩,hn⟩,hz⟩
      · exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans hn) hU
      · rwa [he]
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hbound n hn,h⟩

end Skolem

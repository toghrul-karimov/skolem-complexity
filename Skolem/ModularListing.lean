import Skolem.ModularFiniteBranch
import Skolem.ModularLRS
import Skolem.ZeroList

/-!
# Keeping the progressions as well as the individual candidates

At each of the q residues we first inspect d terms of the subsequence.
If all vanish, we record the whole progression, even when its first term
is outside the interval. Otherwise we keep the results of the digit
search in the interval. Each candidate gets its own circuit.
-/

namespace Skolem

open Finset

/-- All data required before drawing the random words. -/
structure ModularListing where
  q : ℕ
  pos : 0 < q
  residues : Finset ℕ
  small : ∀ a ∈ residues, a < q
  points : Finset ℕ
  test : ℕ → Circuit

namespace ModularListing

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℤ

/-- Full progressions can be found using just the first d terms in each. -/
def full (u : ℕ → ℤ) (d q : ℕ) : Finset ℕ :=
  (range q).filter fun a => ∀ t ∈ range d, u (q*t+a) = 0

/-- Restrict the finite search to the remaining residues. -/
def make (u : ℕ → ℤ) (U q : ℕ) (hq : 0 < q) (A : Mat) (ℓ : Mat →ₗ[ℤ] ℤ)
    (T : ℕ → Finset ℕ) : ModularListing where
  q := q
  pos := hq
  residues := full u d q
  small := fun _ h => mem_range.mp (mem_filter.mp h).1
  points := (((range q \ full u d q).biUnion fun a =>
    (T a).image (fun t => q*t+a))).filter (· ≤ U)
  test := fun n => Circuit.candidates A ℓ {n}

/-- A certificate of the construction using the prime, stride, and digit
search of Bounded Skolem. The conditions do not ask for any of the zeros. -/
def Prepared (B : ModularListing) (E : LinearRecurrence ℤ) (u : ℕ → ℤ)
    (U : ℕ) : Prop :=
  ∃ (A D : Matrix (Fin E.order) (Fin E.order) ℤ)
    (ℓ : Matrix (Fin E.order) (Fin E.order) ℤ →ₗ[ℤ] ℤ)
    (p : ℕ) (_hp : Fact p.Prime) (q R : ℕ) (T : ℕ → Finset ℕ) (hq : 0 < q),
    (∀ n : ℕ, u n = ℓ (A^n)) ∧ E.order+1 < p ∧
    p ≤ (4*(nu (lrsMagnitude E u)+E.order+2))^2 ∧ ¬ (p:ℤ) ∣ A.det ∧
    q ≤ p^E.order ∧ A^q = 1 + (p:ℤ) • D ∧
    0 < R ∧ R ≤ nu U + 1 ∧ U < p^R ∧
    (∀ a < q, ModularBranch p A D ℓ q a R (T a)) ∧
    B = make u U q hq A ℓ T

theorem prepare (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u)
    (hd : 0 < E.order) (hc : E.coeffs ⟨0,hd⟩ ≠ 0) (U : ℕ) :
    ∃ B : ModularListing, B.Prepared E u U := by
  obtain ⟨_,_,A,D,ℓ,p,hp,q,R,T,he,hpd,hps,hpa,hq,hqp,hD,hr,hrb,hU,hT,_,_⟩ :=
    modular_search_exists E u hu hd hc U
  exact ⟨_,A,D,ℓ,p,hp,q,R,T,hq,he,hpd,hps,hpa,hqp,hD,hr,hrb,hU,hT,rfl⟩

/-- All progressions are correct. Every other zero is among the candidates,
and each circuit evaluates to the term at its indicated index. -/
def Covers (B : ModularListing) (u : ℕ → ℤ) : Prop :=
  (∀ n, n % B.q ∈ B.residues → u n = 0) ∧
  (∀ n, u n = 0 → n % B.q ∈ B.residues ∨ n ∈ B.points) ∧
  ∀ n, (B.test n).eval ℤ = u n

/-- Correctness holds for every admissible choice of search parameters and
polynomials. The two periods P and q need not divide one another. -/
theorem Prepared.correct {E : LinearRecurrence ℤ} {u : ℕ → ℤ} {U P : ℕ}
    {B : ModularListing} (h : B.Prepared E u U) (hd : 0 < E.order) (hP : 0 < P)
    (hlate : ∀ n : ℕ, U < n → u n = 0 → ∀ j : ℕ, u (n + P*j) = 0) :
    B.q ≤ ((4*(nu (lrsMagnitude E u)+E.order+2))^2)^E.order ∧
    B.residues.card ≤ B.q ∧ B.points.card ≤ B.q * (E.order-1) ∧
    (∀ n ∈ B.points, n ≤ U ∧ n % B.q ∉ B.residues) ∧ B.Covers u := by
  obtain ⟨A,D,ℓ,p,hp,q,R,T,hq,he,hpd,hps,_,hqp,hD,hr,_,hU,hT,rfl⟩ := h
  let F := full u E.order q
  let I := range q \ F
  have hall (a : ℕ) (ha : a < q) :
      a ∈ F ↔ ∀ j < E.order, ℓ (A^a * D^j) = 0 := by
    rw [modular_progression_moments_iff A D ℓ hD a]
    simp only [F, full, mem_filter, mem_range, ha, true_and, he]
  have hl : ∀ n : ℕ, U < n → ℓ (A^n) = 0 → ∀ j : ℕ, ℓ (A^(n+P*j)) = 0 := by
    simpa only [he] using hlate
  have branch (a : ℕ) (ha : a ∈ I) := by
    obtain ⟨ha',hn⟩ := mem_sdiff.mp ha
    have hlt := mem_range.mp ha'
    exact modular_finite_branch hd hpd A D ℓ hq hD a
      (mt (hall a hlt).mpr hn) hr hU (hT a hlt) hP hl
  refine ⟨hqp.trans (Nat.pow_le_pow_left hps _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (card_filter_le _ _).trans (card_range _).le
  · apply (card_filter_le _ _).trans
    apply card_biUnion_le.trans
    have hcard : I.card ≤ q := (card_le_card sdiff_subset).trans (card_range _).le
    apply le_trans _ (Nat.mul_le_mul_right (E.order-1) hcard)
    exact sum_le_card_nsmul I _ (E.order-1) fun a ha =>
      card_image_le.trans (branch a ha).1
  · intro n hn
    obtain ⟨hm,hb⟩ := mem_filter.mp hn
    obtain ⟨a,ha,ht⟩ := mem_biUnion.mp hm
    obtain ⟨t,_,rfl⟩ := mem_image.mp ht
    have hlt := mem_range.mp (mem_sdiff.mp ha).1
    change q*t+a ≤ U ∧ (q*t+a) % q ∉ F
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact ⟨hb,(mem_sdiff.mp ha).2⟩
  · intro n hn
    have hz := modular_progression_zero A D ℓ hD _
      ((hall _ (Nat.mod_lt n hq)).mp hn) (n/q)
    rwa [he, ← Nat.div_add_mod n q]
  · intro n hn
    by_cases hfull : n % q ∈ F
    · exact Or.inl hfull
    have hi : n % q ∈ I := mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt n hq), hfull⟩
    have heq := Nat.div_add_mod n q
    obtain ⟨hle,ht⟩ := (branch _ hi).2 (n/q) (by rwa [heq, ← he])
    exact Or.inr (mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,hi,
      mem_image.mpr ⟨_,ht,heq⟩⟩, heq ▸ hle⟩)
  · intro n
    simp only [make, Circuit.eval_candidates, prod_singleton, he]

end ModularListing
end Skolem

import Skolem.ModularCompanion
import Skolem.ModularSearch
import Skolem.ModularTest
import Skolem.RecurrenceBounds

/-!
# The finite modular argument for a linear recurrence

The input here is the positive-order tail after removing any zero roots.
The search limit U is arbitrary. No Diophantine estimate or assumption
on the multiplicities of characteristic roots is needed for this part.
-/

namespace Skolem

/-- All the parameters used to construct the search, including the stride
and the lists for each residue. The predicate specifies the construction
independently of the answer to the bounded Skolem problem. -/
def ModularSearch (E : LinearRecurrence ℤ) (w : ℕ → ℤ) (U : ℕ)
    (S : Finset ℕ) (C : Circuit) : Prop :=
  ∃ (A D : Matrix (Fin E.order) (Fin E.order) ℤ)
    (ℓ : Matrix (Fin E.order) (Fin E.order) ℤ →ₗ[ℤ] ℤ)
    (p : ℕ) (_hp : Fact p.Prime) (q R : ℕ) (T : ℕ → Finset ℕ),
    (∀ n : ℕ, w n = ℓ (A^n)) ∧ E.order+1 < p ∧
    p ≤ (4*(nu (lrsMagnitude E w)+E.order+2))^2 ∧ ¬ (p:ℤ) ∣ A.det ∧
    0 < q ∧ q ≤ p^E.order ∧ A^q = 1 + (p:ℤ) • D ∧
    0 < R ∧ R ≤ nu U + 1 ∧ U < p^R ∧
    (∀ a < q, ModularBranch p A D ℓ q a R (T a)) ∧
    S = modularIndices q U T ∧ C = Circuit.candidates A ℓ S

theorem modular_search_exists (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) (hd : 0 < E.order) (hc : E.coeffs ⟨0,hd⟩ ≠ 0) (U : ℕ) :
    ∃ S C, ModularSearch E w U S C := by
  obtain ⟨A,ℓ,hdet,he⟩ := modular_companion_det E w hw hd
  have hn : A.det ≠ 0 := by
    intro hz
    exact hc (Int.natAbs_eq_zero.mp (by rw [← hdet, hz]; rfl))
  have hs : A.det.natAbs ≤ 2^nu (lrsMagnitude E w) := by
    rw [hdet]
    exact (coeff_le_lrsMagnitude E w _).trans ((Nat.le_succ _).trans
      (Nat.le_pow_clog (by decide : 1 < 2) _))
  obtain ⟨p,hp,hpd,hps,hpa⟩ := modular_prime _ _ E.order hn hs
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq,hqp,D,hD⟩ := modular_matrix_period A p hpa
  let R := Nat.log p U + 1
  have hU : U < p^R := Nat.lt_pow_succ_log_self hp.one_lt U
  have hr : R ≤ nu U + 1 := by
    have hu : U < p^nu U := lt_of_lt_of_le (Nat.le_pow_clog (by decide : 1 < 2) (U+1))
      (Nat.pow_le_pow_left hp.two_le _)
    by_cases hz : U = 0
    · simp [R,hz]
    have hlt : Nat.log p U < nu U := by
      by_contra! h
      exact hu.not_ge ((Nat.pow_le_pow_right hp.pos h).trans (Nat.pow_log_le_self _ hz))
    unfold R
    omega
  choose T hT using fun a => modular_branch_exists hd hpd A D ℓ hD a R
  exact ⟨_,_,A,D,ℓ,p,⟨hp⟩,q,R,T,he,hpd,hps,hpa,hq,hqp,hD,Nat.succ_pos _,hr,hU,
    fun a _ => hT a,rfl,rfl⟩

/-- Any such construction gives a small candidate set, an exact product
test and a one-sided modular test of that product. -/
theorem ModularSearch.correct {E : LinearRecurrence ℤ} {w : ℕ → ℤ} {U : ℕ}
    {S : Finset ℕ} {C : Circuit} (h : ModularSearch E w U S C) :
    S.card ≤ ((4*(nu (lrsMagnitude E w)+E.order+2))^2)^E.order * max 1 (E.order-1) ∧
    (∀ n ∈ S, n ≤ U) ∧ C.eval ℤ = ∏ n ∈ S, w n ∧
    ((∃ n ≤ U, w n = 0) ↔ C.eval ℤ = 0) ∧
    C.OneSided (∃ n ≤ U, w n = 0) := by
  obtain ⟨A,D,ℓ,p,hp,q,R,T,he,_,hps,_,hq,hqp,hD,hr,_,hU,hT,rfl,rfl⟩ := h
  obtain ⟨hcard,hbound,hzero⟩ := modular_search_spec A D ℓ hq hD hr hU T hT
  have hprod := Circuit.eval_candidates A ℓ (modularIndices q U T)
  have heq : (∃ n ≤ U, w n = 0) ↔
      (Circuit.candidates A ℓ (modularIndices q U T)).eval ℤ = 0 := by
    simpa only [he,hprod] using hzero
  refine ⟨hcard.trans (Nat.mul_le_mul_right _ (hqp.trans (Nat.pow_le_pow_left hps _))),
    hbound, ?_, heq, Circuit.modular_test_correct _ heq⟩
  simpa only [he] using hprod

/-- Bounded Skolem on the invertible tail, including U = 0. The output
circuit is obtained from the finite lists in ModularSearch. -/
theorem modular_bounded_skolem (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) (hd : 0 < E.order) (hc : E.coeffs ⟨0,hd⟩ ≠ 0) (U : ℕ) :
    ∃ S C, ModularSearch E w U S C ∧
      ((∃ n ≤ U, w n = 0) ↔ C.eval ℤ = 0) ∧ C.OneSided (∃ n ≤ U, w n = 0) := by
  obtain ⟨S,C,h⟩ := modular_search_exists E w hw hd hc U
  exact ⟨S,C,h,h.correct.2.2.2⟩

end Skolem

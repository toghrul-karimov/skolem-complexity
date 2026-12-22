import Mathlib

/-!
# Testing the candidate terms with a division-free circuit

We write down the expression computed at a gate. Reusing the same expression
at two gates does not affect its value or its depth. Counting gates in the
implementation with shared computations is left to the running-time proof.

The inputs are integers. Reduction modulo any positive integer commutes with
each operation, so we can evaluate the expression using only remainders.
-/

namespace Skolem

/-- An arithmetic expression with integer constants and no divisions. -/
inductive Circuit
  | const (z : ℤ)
  | add (a b : Circuit)
  | sub (a b : Circuit)
  | mul (a b : Circuit)

namespace Circuit

/-- Interpret the same expression in any ring. -/
def eval (e : Circuit) (S : Type) [Ring S] : S :=
  match e with
  | .const z => z
  | .add a b => eval a S + eval b S
  | .sub a b => eval a S - eval b S
  | .mul a b => eval a S * eval b S

/-- The longest chain of operations leading to the output. -/
def depth : Circuit → ℕ
  | .const _ => 0
  | .add a b | .sub a b | .mul a b => max a.depth b.depth + 1

/-- Each input has absolute value at most `2 ^ L`. -/
def bounded : Circuit → ℕ → Prop
  | .const z, L => z.natAbs ≤ 2 ^ L
  | .add a b, L | .sub a b, L | .mul a b, L => a.bounded L ∧ b.bounded L

/-- Computing with remainders gives the remainder of the integer output. -/
theorem eval_mod (E : Circuit) (m : ℕ) :
    E.eval (ZMod m) = (E.eval ℤ : ZMod m) := by
  induction E <;> simp [eval, *]

/-- At each operation the current bound is at worst squared.
For addition and subtraction we use `2 * M ≤ M * M` when `M ≥ 2`. -/
private lemma bound_step {x y L k : ℕ} (hL : 0 < L)
    (hx : x ≤ 2^(L*2^k)) (hy : y ≤ 2^(L*2^k)) :
    x + y ≤ 2^(L*2^(k+1)) ∧ x * y ≤ 2^(L*2^(k+1)) := by
  have hm : 2 ≤ 2^(L*2^k) := by
    exact Nat.le_self_pow (by positivity) _
  rw [pow_succ 2 k, ← mul_assoc, mul_two, pow_add]
  refine ⟨(Nat.add_le_add hx hy).trans ?_, Nat.mul_le_mul hx hy⟩
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ hm

private lemma bound_at_depth (E : Circuit) {L k : ℕ} (hL : 0 < L)
    (hd : E.depth ≤ k) (hc : E.bounded L) :
    (E.eval ℤ).natAbs ≤ 2^(L*2^k) := by
  induction E generalizing k with
  | const z =>
    simp only [eval, Int.cast_id]
    exact (show z.natAbs ≤ 2^L from hc).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by positivity)))
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    cases k with
    | zero => simp [depth] at hd
    | succ k =>
      simp only [depth, Nat.succ_le_succ_iff, max_le_iff] at hd
      simp only [bounded] at hc
      obtain ⟨hadd, hmul⟩ := bound_step hL (ia hd.1 hc.1) (ib hd.2 hc.2)
      simp only [eval]
      first
      | exact (Int.natAbs_add_le _ _).trans hadd
      | exact (Int.natAbs_sub_le _ _).trans hadd
      | exact (Int.natAbs_mul _ _).trans_le hmul

/-- A circuit with at most `L` operations has depth at most `L`.
The absolute value of its output is at most `2 ^ (L * 2 ^ L)`. -/
theorem eval_bound (E : Circuit) {L : ℕ} (hL : 0 < L)
    (hd : E.depth ≤ L) (hc : E.bounded L) :
    (E.eval ℤ).natAbs ≤ 2^(L*2^L) :=
  bound_at_depth E hL hd hc

/- To build sums and products we visit the indices in increasing order.
The empty product has value 1, so it cannot produce a spurious zero. -/

private def sumList {ι : Type} (l : List ι) (f : ι → Circuit) : Circuit :=
  l.foldr (fun i a => add (f i) a) (.const 0)

private def prodList {ι : Type} (l : List ι) (f : ι → Circuit) : Circuit :=
  l.foldr (fun i a => mul (f i) a) (.const 1)

private lemma eval_sumList {ι : Type} (l : List ι) (f : ι → Circuit) :
    (sumList l f).eval ℤ = (l.map (fun i => (f i).eval ℤ)).sum := by
  unfold sumList
  induction l <;> simp [eval, *]

private lemma eval_prodList {ι : Type} (l : List ι) (f : ι → Circuit) :
    (prodList l f).eval ℤ = (l.map (fun i => (f i).eval ℤ)).prod := by
  unfold prodList
  induction l <;> simp [eval, *]

private def sum {ι : Type} [LinearOrder ι] (s : Finset ι) (f : ι → Circuit) : Circuit :=
  sumList (s.sort (· ≤ ·)) f

private lemma eval_sum {ι : Type} [LinearOrder ι] (s : Finset ι) (f : ι → Circuit) :
    (sum s f).eval ℤ = ∑ i ∈ s, (f i).eval ℤ := by
  rw [sum, eval_sumList, ← List.sum_toFinset _ (s.sort_nodup _), Finset.sort_toFinset]

variable {d : ℕ}

private def matrixMul (B C : Matrix (Fin d) (Fin d) Circuit) :
    Matrix (Fin d) (Fin d) Circuit :=
  Matrix.of fun i j => sum Finset.univ fun k => mul (B i k) (C k j)

private def entries (B : Matrix (Fin d) (Fin d) Circuit) : Matrix (Fin d) (Fin d) ℤ :=
  B.map (fun e => e.eval ℤ)

private lemma entries_matrixMul (B C : Matrix (Fin d) (Fin d) Circuit) :
    entries (matrixMul B C) = entries B * entries C := by
  ext i j
  simp [entries, matrixMul, Matrix.mul_apply, eval_sum, eval]

private lemma entries_const (A : Matrix (Fin d) (Fin d) ℤ) :
    entries (A.map const) = A := by
  ext i j
  simp [entries, eval]

/-- Repeated squaring. The same matrix of subexpressions supplies both
inputs to the squaring step. -/
private def power (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) :
    Matrix (Fin d) (Fin d) Circuit :=
  if hn : n = 0 then (1 : Matrix (Fin d) (Fin d) ℤ).map const
  else
    let B := power A (n / 2)
    let C := matrixMul B B
    if n % 2 = 0 then C else matrixMul C (A.map const)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private lemma entries_power (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) :
    entries (power A n) = A ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [power]
    by_cases hn : n = 0
    · simp [hn, entries_const]
    have hb := ih (n / 2) (Nat.div_lt_self (by omega) (by decide))
    simp only [dite_eq_right hn]
    split
    · rw [entries_matrixMul, hb, ← pow_add, show n/2 + n/2 = n by omega]
    · rw [entries_matrixMul, entries_matrixMul, hb, entries_const, ← pow_add, ← pow_succ,
        show n/2 + n/2 + 1 = n by omega]

/-- The coefficient of entry `(i,j)` is the value of the linear functional
on the matrix with a single 1 at that position. -/
private def applyLinear (ℓ : Matrix (Fin d) (Fin d) ℤ →ₗ[ℤ] ℤ)
    (M : Matrix (Fin d) (Fin d) Circuit) : Circuit :=
  sum Finset.univ fun i => sum Finset.univ fun j =>
    mul (M i j) (.const (ℓ (Matrix.single i j 1)))

private lemma eval_applyLinear (ℓ : Matrix (Fin d) (Fin d) ℤ →ₗ[ℤ] ℤ)
    (M : Matrix (Fin d) (Fin d) Circuit) :
    (applyLinear ℓ M).eval ℤ = ℓ (entries M) := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single (entries M)]
  simp only [applyLinear, eval_sum, eval, Int.cast_id, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := ℓ.map_smul ((M i j).eval ℤ) (Matrix.single i j 1)
  simpa [entries, Matrix.smul_single] using h.symm

/-- Form the product of the values at all candidate indices. -/
def candidates (A : Matrix (Fin d) (Fin d) ℤ)
    (ℓ : Matrix (Fin d) (Fin d) ℤ →ₗ[ℤ] ℤ) (s : Finset ℕ) : Circuit :=
  prodList (s.sort (· ≤ ·)) fun n => applyLinear ℓ (power A n)

/-- Correctness of the product circuit, including the empty product. -/
theorem eval_candidates (A : Matrix (Fin d) (Fin d) ℤ)
    (ℓ : Matrix (Fin d) (Fin d) ℤ →ₗ[ℤ] ℤ) (s : Finset ℕ) :
    (candidates A ℓ s).eval ℤ = ∏ n ∈ s, ℓ (A^n) := by
  rw [candidates, eval_prodList, ← List.prod_toFinset _ (s.sort_nodup _),
    Finset.sort_toFinset]
  simp only [eval_applyLinear, entries_power]

/-- The zero test on the product is the existential test on the candidates. -/
theorem eval_candidates_eq_zero_iff (A : Matrix (Fin d) (Fin d) ℤ)
    (ℓ : Matrix (Fin d) (Fin d) ℤ →ₗ[ℤ] ℤ) (s : Finset ℕ) :
    (candidates A ℓ s).eval ℤ = 0 ↔ ∃ n ∈ s, ℓ (A^n) = 0 := by
  rw [eval_candidates, Finset.prod_eq_zero_iff]

end Circuit
end Skolem

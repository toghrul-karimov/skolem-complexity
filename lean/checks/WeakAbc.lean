import P.AbcPolynomialMethod.SubspaceTheoremHeights.SuccEmbMemUniv
import P.AbcPolynomialMethod.SubspaceTheoremHeights.FinitePlaceMult
import P.AbcPolynomialMethod.SubspaceTheoremHeights.SingleBound
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.SingletonNonemptyCard
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.HaveISucc
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ListHeightUnfold

/-!
Copyright 2026 Levent Alpöge and Andrew V. Sutherland for the adapted portions.
Licensed under Apache 2.0. See the accompanying NOTICE.

For the sum and coordinate forms, omitting a largest *tail* entry at each
place gives exact proximity (n + 1) times the height of the tail.

Adapted from Alpöge, Anonymous and Claude, project 11, revision
91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14, under src/P/AbcPolynomialMethod/
SubspaceTheoremEstimates/SingletonNonemptyCard.lean.
The arguments for linear independence and evaluation follow that source. The support
and product-formula calculations use the norm of the tail throughout.
-/

namespace Skolem
open Arithmetic.Roth.Subspace ExplicitBounds.SubspaceTheorem NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem tailLogIdentity {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) =
      ∑ i : Fin n, Real.log (f k / f (k.succAbove i)) := by
  rw [Fin.sum_univ_succAbove (fun i => Real.log (f i)) k,
    Finset.sum_congr rfl fun i _ => Real.log_div (hf k).ne' (hf (k.succAbove i)).ne',
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [NumberField K] in
private theorem tailFrameIndependent (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => succInProof (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, hEBound_2, hMvPolynomialEqZero⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • succInProof (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hEBound_2, zero_smul, zero_add]
    simpa only [hMvPolynomialEqZero] using hg
  have hcoord : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, succInProof, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hEBound_2
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hcoord s
      rw [hEBound_2, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hcoord j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← hMvPolynomialEqZero i]
  exact hG _

omit [NumberField K] in
private theorem tailFormValue {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    succInProof n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, succInProof]
    linear_combination hx
  · simp [dotProduct, succInProof, Fin.succ_ne_zero, Fin.succ_inj]

theorem exactTailFrame (n : ℕ) (hn : 2 ≤ n) (x : Fin (n + 1) → K)
    (hsum : ∑ i, x i = 0) (hm : NoVanishingSubsum x) :
    ∃ (T : Finset (FinitePlace K)) (f : InfinitePlace K → Fin n → Fin (n + 1))
      (g : FinitePlace K → Fin n → Fin (n + 1)), Frames (succInProof n) T f g ∧
      Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) = logRadical x ∧
      ((n : ℝ) + 1) * affineHeight (fun j : Fin n => x j.succ) =
        infinitePlaceMult_4 (succInProof n) T f g (fun j : Fin n => x j.succ) := by
  classical
  let : NeZero n := ⟨by omega⟩
  let tail := fun j : Fin n => x j.succ
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := hm {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have hElim := tailFormValue x hsum
  have infEval : ∀ (w : InfinitePlace K) r,
      w (succInProof n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [hElim r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have finEval : ∀ (v : FinitePlace K) r,
      v (succInProof n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [hElim r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  -- Omit a tail entry attaining the local norm, even when the sum is larger.
  have hi : ∀ w : InfinitePlace K, ∃ k, w (x k) = infiniteNorm w tail := by
    intro w
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (tail j))
    exact ⟨j.succ, hj⟩
  have hf : ∀ v : FinitePlace K, ∃ k, v (x k) = finiteNorm v tail := by
    intro v
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => v (tail j))
    exact ⟨j.succ, hj⟩
  choose iW hW using hi
  choose iV hV using hf
  have infPos : ∀ w : InfinitePlace K, 0 < infiniteNorm w tail := fun w => by
    rw [← hW w]
    exact InfinitePlace.pos_iff.mpr (hx0 _)
  have finPos : ∀ v : FinitePlace K, 0 < finiteNorm v tail := fun v => by
    rw [← hV v]
    exact FinitePlace.pos_iff.mpr (hx0 _)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have hsubr : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace
      K)) :=
    fun r v hvImpl => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, hvImpl⟩))
  have unitOffU : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v hvImpl r
    by_contra h
    exact hvImpl (Finset.mem_coe.mp (hsubr r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with hPdef
  have hnPImpl : ∀ v, ¬ P v → ∀ r, finiteNorm v tail = v (x r) := by
    intro v hvImpl r
    simp only [hPdef, not_exists, not_not] at hvImpl
    unfold finiteNorm
    rw [show (fun i => v (tail i)) = fun _ => v (x r) from funext fun i => hvImpl i.succ r]
    exact ciSup_const
  have hPU : ∀ v, P v → v ∈ U := by
    intro v hvImpl
    by_contra h
    obtain ⟨i, j, hij⟩ := hvImpl
    exact hij (by rw [unitOffU v h i, unitOffU v h j])
  set T := U.filter P with hTdef
  refine ⟨T, fun w => (iW w).succAbove, fun v => (iV v).succAbove,
    And.intro (fun w => tailFrameIndependent n _)
      (fun v _ => tailFrameIndependent n _), ?_, ?_⟩
  ·
    unfold idealAbsNorm logRadical
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), hTdef, Finset.sum_filter]
    intro v hvImpl
    rw [Function.mem_support] at hvImpl
    refine Finset.mem_coe.mpr (hPU v ?_)
    by_contra h
    exact hvImpl (ite_eq_right h)
  · have hMulSupportEqBy : Function.mulSupport (fun v : FinitePlace K => finiteNorm v tail) ⊆ (U : Set (FinitePlace
        K)) := by
      intro v hvImpl
      by_contra h
      apply Function.mem_mulSupport.mp hvImpl
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (hPU v hp))
      rw [hnPImpl v hP 0, unitOffU v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have hHeight : Real.log (relativeLogHeight tail) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w tail) +
        ∑ v ∈ U, Real.log (finiteNorm v tail) := by
      unfold relativeLogHeight
      rw [finprod_eq_prod_of_mulSupport_subset _ hMulSupportEqBy]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (infPos w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (finPos v).ne'),
        Real.log_prod fun w _ => (pow_pos (infPos w) _).ne', Real.log_prod fun v _ => (finPos
            v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (hsubr r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finiteNorm v tail) with he
    have hSplit : ∑ v ∈ U, Real.log (finiteNorm v tail) = ∑ v ∈ T, Real.log (finiteNorm v tail) + e := by
      rw [he, hTdef, Finset.sum_filter_add_sum_filter_not]
    have hEntry : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← hTdef]
      congr 1
      exact Finset.sum_congr rfl fun v hvImpl => by rw [hnPImpl v (Finset.mem_filter.mp hvImpl).2 r]
    have hA (w : InfinitePlace K) : ((n : ℝ) + 1) * Real.log (infiniteNorm w tail) -
        ∑ r, Real.log (w (x r)) =
        ∑ i : Fin n, Real.log (infiniteNorm w tail /
          w (succInProof n ((iW w).succAbove i) ⬝ᵥ tail)) := by
      change _ = ∑ i : Fin n, Real.log (infiniteNorm w tail /
          w (succInProof n ((iW w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ)))
      simp only [infEval]
      rw [← hW w]
      exact tailLogIdentity _ (fun r => InfinitePlace.pos_iff.mpr (hx0 r)) _
    have hB (v : FinitePlace K) : ((n : ℝ) + 1) * Real.log (finiteNorm v tail) -
        ∑ r, Real.log (v (x r)) =
        ∑ i : Fin n, Real.log (finiteNorm v tail /
          v (succInProof n ((iV v).succAbove i) ⬝ᵥ tail)) := by
      change _ = ∑ i : Fin n, Real.log (finiteNorm v tail /
          v (succInProof n ((iV v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ)))
      simp only [finEval]
      rw [← hV v]
      exact tailLogIdentity _ (fun r => FinitePlace.pos_iff.mpr (hx0 r)) _
    have hArch : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w tail) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) =
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infiniteNorm w tail / w (succInProof n ((iW w).succAbove i) ⬝ᵥ tail)) := by
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← hA w]
      ring
    have hFin : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finiteNorm v tail) -
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) =
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v tail /
          v (succInProof n ((iV v).succAbove i) ⬝ᵥ tail)) := by
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => hB v
    have hProduct : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, hEntry r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold infinitePlaceMult_4 affineHeight
    rw [← mul_div_assoc]
    congr 1
    change ((n : ℝ) + 1) * Real.log (relativeLogHeight tail) = _
    rw [hHeight, hSplit]
    linarith only [hArch, hFin, hProduct]

end Skolem

/-!
A consequence of the structured alternative in Alpöge–Anonymous–Claude, project 11,
revision 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14. The deep input is explicit.
The evaluation of the forms and height positivity below adapt their private lemmas
`succIdentity_10` and `relativeLogHeightPos_2`. See notes/many-term-abc.md.
-/

namespace Skolem
open Arithmetic.Roth.Subspace ExplicitBounds.SubspaceTheorem NumberField

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

private theorem heightProductPos {x : Fin r → K} (hx : x ≠ 0) :
    0 < relativeLogHeight x := by
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (infiniteNormPos w hx) _) ?_
  by_cases hf : Function.HasFiniteMulSupport (fun v => finiteNorm v x)
  · rw [finprod_eq_prod _ hf]
    exact Finset.prod_pos fun v _ => finiteNormPos v hx
  · rw [finprod_of_infinite_mulSupport hf]
    exact one_pos

private theorem proximityLog {R : ℕ} (L : Fin R → Fin r → K)
    (T : Finset (FinitePlace K)) (f : InfinitePlace K → Fin r → Fin R)
    (g : FinitePlace K → Fin r → Fin R) {x : Fin r → K}
    (hx : x ≠ 0) (hn : ∀ i, L i ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T f g x) =
      -((Module.finrank ℚ K : ℝ) * infinitePlaceMult_4 L T f g x) := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [logEqInfinitePlace L T f g hx (fun _ _ => hn _) (fun _ _ _ => hn _),
      infinitePlaceMult_4, mul_div_cancel₀ _ hd, neg_add]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (infiniteNormPos w hx).ne' (InfinitePlace.pos_iff.mpr (hn _)).ne']
    ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (finiteNormPos v hx).ne' (FinitePlace.pos_iff.mpr (hn _)).ne']
    ring

/-- A minimal zero sum has controlled tail height. Any two selected terms can be
placed in the tail. The exact frame identity permits precision zero. -/
theorem weakAbcTail (alt : NumberFieldFinrankCondition_261 singleBound)
    (hr : 2 ≤ r) (y : Fin (r + 1) → K) (hs : ∑ i, y i = 0)
    (hm : NoVanishingSubsum y) :
    affineHeight (fun j : Fin r => y j.succ) ≤
      (singleBound r (r + 1) (Module.finrank ℚ K) 0 : ℝ) *
        (1 + Real.log |(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) * logRadical y) := by
  classical
  let x := fun j : Fin r => y j.succ
  let L := succInProof (K := K) r
  have hy : ∀ i, y i ≠ 0 := by
    intro i
    have h := hm {i} (Finset.singleton_nonempty i) (by
      intro he
      have := congrArg Finset.card he
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have hn : ∀ i, L i ⬝ᵥ x ≠ 0 := by
    have hs' := hs
    rw [Fin.sum_univ_succ] at hs'
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : L 0 ⬝ᵥ x = -y 0 := by
        simp [L, x, dotProduct, succInProof]
        linear_combination hs'
      rw [h]
      exact neg_ne_zero.mpr (hy _)
    · simpa [L, x, dotProduct, succInProof, Fin.succ_ne_zero, Fin.succ_inj] using hy j.succ
  have hx : x ≠ 0 := by
    intro h
    exact hn 0 (by rw [h, dotProduct_zero])
  obtain ⟨T, f, g, hf, hc, hp⟩ := exactTailFrame r hr y hs hm
  have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hw : prodMemF L T =
      1 + Real.log |(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) * logRadical y := by
    rw [← hc, mul_div_cancel₀ _ hd.ne']
    exact congrArg (· + Real.log (idealAbsNorm T)) (listHeightUnfold K r)
  rw [← hw]
  by_contra! hlarge
  have hprox : ((r : ℝ) + 1 / ((0 : ℕ) + (1 : ℝ))) * affineHeight x ≤
      infinitePlaceMult_4 L T f g x := by
    norm_num
    exact hp.le
  have hsmall : lhs L T f g x ≤ relativeLogHeight x ^ (-((r : ℝ) + 1 / ((0 : ℕ) + (1 : ℝ)))) := by
    rw [Real.rpow_def_of_pos (heightProductPos hx), ← Real.log_le_iff_le_exp
      (lhsPosInProof L T f g hx (fun _ _ => hn _) (fun _ _ _ => hn _)), proximityLog L T f g hx hn]
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hprox hd.le)) (le_of_eq ?_)
    rw [affineHeight]
    field_simp
  rcases alt r (r+1) _ 0 hr K rfl L T f g hf x hx hsmall hlarge with
    ⟨i, _, hi⟩ | ⟨U, hU, hmem⟩
  · exact hn i hi
  · exact succEmbMemUniv r K U hU y hs hmem hm

private theorem rearrange (a b c d : ℕ) : a * b * (c * d) = b * c * (a * d) := by
  ring

private theorem scale_add (a b : ℕ) :
    8 * (a * b) + a * (8192 * b) = (8 + 8192) * (a * b) := by ring

/-- The extra factor from height separation in the class field fits within
the original constant. Use D = k! in the exceptional-zero application. -/
theorem singleBound_with_separation {k d D : ℕ} (hr : r + 1 ≤ k) (hd : d ≤ D) :
    2 * D * 64 ^ D * singleBound r (r + 1) d 1 ≤
      2 ^ ((32 * (k + 1)) ^ (3 * k + 70) * ((D + 1) ^ 7 * (Nat.log 2 (D + 1) + 1) ^ 7)) := by
  let b := 32 * (k + 1)
  let m := 3 * k + 67
  let F := (D + 1) ^ 7 * (Nat.log 2 (D + 1) + 1) ^ 7
  have hb : 32 ≤ b := by unfold b; omega
  have hscale : 2 * D * 64 ^ D ≤ 2 ^ (8 * D) := by
    calc
      _ ≤ 2 ^ (2 * D) * (2 ^ 6) ^ D := Nat.mul_le_mul_right _ (show 2 * D < 2 ^ (2 * D) from Nat.lt_two_pow_self).le
      _ = _ := by rw [← pow_mul, ← pow_add, show 2 * D + 6 * D = 8 * D by omega]
  have hlog : Nat.log 2 ((d + 1) * (1 + 1)) + 1 ≤ 2 * (Nat.log 2 (D + 1) + 1) := by
    rw [show 1 + 1 = 2 by rfl, Nat.log_mul_base (by decide) (by omega)]
    have := Nat.log_mono_right (b := 2) (show d + 1 ≤ D + 1 from Nat.succ_le_succ hd)
    omega
  have hfield : (d + 1) ^ 7 * (1 + 1) ^ 6 * (Nat.log 2 ((d + 1) * (1 + 1)) + 1) ^ 7
      ≤ 8192 * F := by
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show d + 1 ≤ D + 1 from Nat.succ_le_succ hd) 7))
      (Nat.pow_le_pow_left hlog 7)) ?_
    unfold F
    rw [mul_pow 2, show 8192 = (1 + 1) ^ 6 * 2 ^ 7 by decide]
    exact (rearrange _ _ _ _).le
  have hrank : (16 * (r + (r + 1) + 1)) ^ (3 * r + 70) ≤ b ^ m := by
    exact (Nat.pow_le_pow_left (show 16 * (r + (r + 1) + 1) ≤ b by unfold b; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by unfold m; omega))
  have hDF : D ≤ b ^ m * F := by
    have h : D ≤ (D + 1) ^ 7 := (Nat.le_succ D).trans (Nat.le_self_pow (by decide) _)
    have h' : D ≤ F := h.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
    exact h'.trans (Nat.le_mul_of_pos_left _ (pow_pos (show 0 < b by omega) m))
  have hc : 8 + 8192 ≤ b ^ 3 := le_trans (by decide : 8 + 8192 ≤ 32 ^ 3) (Nat.pow_le_pow_left hb 3)
  unfold singleBound
  refine le_trans (Nat.mul_le_mul_right _ hscale) ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left 8 hDF) (Nat.mul_le_mul hrank hfield)) ?_
  calc
    _ = (8 + 8192) * (b ^ m * F) := scale_add _ _
    _ ≤ b ^ 3 * (b ^ m * F) := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← mul_assoc, ← pow_add, show 3 + m = 3 * k + 70 by unfold m; omega]

theorem singleBound_zero_with_separation {k d D : ℕ} (hr : r + 1 ≤ k) (hd : d ≤ D) :
    2 * D * 64 ^ D * singleBound r (r + 1) d 0 ≤
      2 ^ ((32 * (k + 1)) ^ (3 * k + 70) * ((D + 1) ^ 7 * (Nat.log 2 (D + 1) + 1) ^ 7)) := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (singleBound_with_separation hr hd)
  unfold singleBound
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  · exact Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.log_mono_right (Nat.mul_le_mul_left _ (by decide))) _) _

#print axioms exactTailFrame
#print axioms weakAbcTail
#print axioms singleBound_zero_with_separation
#print axioms singleBound_with_separation
end Skolem

namespace Skolem
open Arithmetic.Roth.Subspace ExplicitBounds.SubspaceTheorem NumberField
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

/-- The factor containing the (absolute) discriminant and unnormalized logarithmic radical. -/
noncomputable def abcWeight (y : Fin (r + 1) → K) : ℝ :=
  1 + Real.log |(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) * logRadical y

theorem one_le_abcWeight (y : Fin (r + 1) → K) : 1 ≤ abcWeight y := by
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hr : 0 ≤ logRadical y := by
    refine div_nonneg (finsum_nonneg ?_) (Nat.cast_nonneg _)
    intro v
    split
    · exact Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) (idealAbsNormLe v))
    · exact le_rfl
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Real.log_nonneg hd))
    (mul_nonneg (Nat.cast_nonneg _) hr)

theorem abcWeight_comp (y : Fin (r + 1) → K) (e : Equiv.Perm (Fin (r + 1))) :
    abcWeight (y ∘ e) = abcWeight y := by
  classical
  have h (v : FinitePlace K) :
      (∃ i j, v ((y ∘ e) i) ≠ v ((y ∘ e) j)) ↔ ∃ i j, v (y i) ≠ v (y j) := by
    constructor
    · rintro ⟨i, j, h⟩
      exact ⟨e i, e j, h⟩
    · rintro ⟨i, j, h⟩
      exact ⟨e.symm i, e.symm j, by simpa using h⟩
  simp only [abcWeight, logRadical, h]

omit [NumberField K] in
private theorem noSubsum_comp {y : Fin (r + 1) → K} (hm : NoVanishingSubsum y)
    (e : Equiv.Perm (Fin (r + 1))) : NoVanishingSubsum (y ∘ e) := by
  intro I hI hp
  have hnp : I.map e.toEmbedding ≠ Finset.univ := by
    intro he
    apply hp
    apply (Finset.card_eq_iff_eq_univ I).mp
    rw [← Finset.card_map (f := e.toEmbedding), he, Finset.card_univ]
  have h := hm (I.map e.toEmbedding) hI.map hnp
  rw [Finset.sum_map] at h
  exact h

theorem ratioHeight_le_affineHeight {x : Fin r → K} (hx : x ≠ 0) (i j : Fin r) :
    Height.logHeight₁ (x i / x j) / (Module.finrank ℚ K : ℝ) ≤ affineHeight x := by
  have h : x ∘ ![i, j] = ![x i, x j] := by ext a; fin_cases a <;> rfl
  rw [Height.logHeight₁_div_eq_logHeight, ← h]
  refine div_le_div_of_nonneg_right ((Height.logHeight_comp_le _ x).trans_eq ?_)
    (Nat.cast_nonneg _)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

/-- Each ordered pair of entries in a minimal zero sum has a bounded absolute
logarithmic ratio height. This uses the precision-zero single-bound constant. -/
theorem weakAbcPair (alt : NumberFieldFinrankCondition_261 singleBound)
    (hr : 2 ≤ r) (y : Fin (r + 1) → K) (hs : ∑ i, y i = 0)
    (hm : NoVanishingSubsum y) (i j : Fin (r + 1)) :
    Height.logHeight₁ (y i / y j) / (Module.finrank ℚ K : ℝ) ≤
      (singleBound r (r + 1) (Module.finrank ℚ K) 0 : ℝ) * abcWeight y := by
  classical
  have hcard : ({i, j} : Finset _).card < (Finset.univ : Finset (Fin (r + 1))).card := by
    apply lt_of_le_of_lt (Finset.card_insert_le i {j})
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  let e := Equiv.swap (0 : Fin (r + 1)) a
  have he : e 0 = a := Equiv.swap_apply_left _ _
  have tail (k : Fin (r + 1)) (hk : a ≠ k) : ∃ t : Fin r, e t.succ = k := by
    have hn : e.symm k ≠ 0 := by
      intro h
      exact hk (by rw [← he, ← h, Equiv.apply_symm_apply])
    obtain ⟨t, ht⟩ := Fin.exists_succ_eq_of_ne_zero hn
    exact ⟨t, by rw [ht, Equiv.apply_symm_apply]⟩
  obtain ⟨u, hu⟩ := tail i ha.1
  obtain ⟨v, hv⟩ := tail j ha.2
  let x := fun t : Fin r => y (e t.succ)
  have hx : x ≠ 0 := by
    intro h
    have hi := hm {i} (Finset.singleton_nonempty i) (by
      intro heq
      have := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    apply hi
    rw [Finset.sum_singleton, ← hu]
    exact congrFun h u
  have hxy := ratioHeight_le_affineHeight hx u v
  simp only [x, hu, hv] at hxy
  have h := weakAbcTail alt hr (y ∘ e) ((Equiv.sum_comp e y).trans hs) (noSubsum_comp hm e)
  refine le_trans hxy (le_trans h ?_)
  exact le_of_eq (congrArg (fun z => (singleBound r (r+1) (Module.finrank ℚ K) 0 : ℝ) * z)
    (abcWeight_comp y e))

/-- The original constant from the Skolem outline with degree budget D. -/
def abcConstant (k D : ℕ) : ℕ :=
  2 ^ ((32 * (k + 1)) ^ (3 * k + 70) * ((D + 1) ^ 7 * (Nat.log 2 (D + 1) + 1) ^ 7))

/-- The all-pairs estimate including the full cost of the class-field separation factor.
Specialize D to k! for the exceptional-zero theorem. -/
theorem weakAbcScaled (alt : NumberFieldFinrankCondition_261 singleBound) {k D : ℕ}
    (hr : 2 ≤ r) (hk : r + 1 ≤ k) (hd : Module.finrank ℚ K ≤ D)
    (y : Fin (r + 1) → K) (hs : ∑ i, y i = 0) (hm : NoVanishingSubsum y)
    (i j : Fin (r + 1)) :
    ((2 * D * 64 ^ D : ℕ) : ℝ) * (Height.logHeight₁ (y i / y j) / (Module.finrank ℚ K : ℝ)) ≤
      (abcConstant k D : ℝ) * abcWeight y := by
  refine le_trans (mul_le_mul_of_nonneg_left (weakAbcPair alt hr y hs hm i j)
    (Nat.cast_nonneg _)) ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (singleBound_zero_with_separation hk hd))
    (zero_le_one.trans (one_le_abcWeight y))

#print axioms weakAbcPair
#print axioms weakAbcScaled
end Skolem

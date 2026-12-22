import Mathlib

/-!
Elementary separation for the absolute logarithmic Weil height in a number field.

Mathlib's `Height.logHeight₁` is relative to the field. We first bound the number
of elements of relative logarithmic height below log 2, using all complex embeddings.
Pigeonholing the powers gives the separation estimate, with the same normalisation
as the weak many-term abc inequality.
-/

namespace Skolem
open NumberField
variable {K : Type} [Field K] [NumberField K]

/-- At height below log 2 a positive integer clearing denominators must be 1. -/
private theorem isIntegral_of_logHeight_lt_log_two (x : K)
    (hx : Height.logHeight₁ x < Real.log 2) : IsIntegral ℤ x := by
  obtain ⟨n, hn, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hm : Height.mulHeight₁ x < 2 :=
    (Real.log_lt_log_iff (Height.mulHeight₁_pos x) (by norm_num : (0 : ℝ) < 2)).mp hx
  have hn2 : n < 2 := by exact_mod_cast hle.trans_lt hm
  have hn1 : n = 1 := by omega
  simpa [hn1] using hint

/-- Each complex conjugate has absolute value below two when the relative
logarithmic height is below log 2. -/
private theorem norm_lt_two_of_logHeight_lt {x : K} (h : Height.logHeight₁ x < Real.log 2)
    (σ : K →+* ℂ) : ‖σ x‖ < 2 := by
  let w := InfinitePlace.mk σ
  by_contra! hσ
  have hw : (2 : ℝ) ≤ w x := hσ
  rw [NumberField.logHeight₁_eq] at h
  apply h.not_ge
  calc
    Real.log 2 ≤ Real.log (w x) := Real.log_le_log (by norm_num) hw
    _ ≤ Real.posLog (w x) := by simp [Real.posLog]
    _ ≤ (w.mult : ℝ) * Real.posLog (w x) :=
      le_mul_of_one_le_left Real.posLog_nonneg (by exact_mod_cast w.mult_pos)
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
      Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
    _ ≤ _ := le_add_of_nonneg_right (finsum_nonneg fun _ => Real.posLog_nonneg)

/-- A nonzero algebraic integer has a conjugate of modulus at least one,
by the norm formula. -/
private theorem eq_zero_of_all_norm_lt_one {x : K} (hx : IsIntegral ℤ x)
    (hs : ∀ σ : K →+* ℂ, ‖σ x‖ < 1) : x = 0 := by
  by_contra h
  have hn : (⟨x, hx⟩ : 𝓞 K) ≠ 0 := by
    intro he
    exact h (congrArg (fun z : 𝓞 K => (z : K)) he)
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm hn
  exact (hs σ).not_ge hσ

/-- The eight half-open intervals of length 1/2 in [-2, 2). -/
private noncomputable def bin (x : ℝ) (hx : |x| < 2) : Fin 8 :=
  ⟨⌊2 * x + 4⌋₊, by
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    apply (Nat.floor_lt (by linarith : 0 ≤ 2 * x + 4)).mpr
    norm_num
    linarith⟩

private theorem close_of_bin_eq {x y : ℝ} {hx : |x| < 2} {hy : |y| < 2}
    (h : bin x hx = bin y hy) : |x - y| < 1 / 2 := by
  have he : ⌊2 * x + 4⌋₊ = ⌊2 * y + 4⌋₊ := congrArg Fin.val h
  have hxl := Nat.floor_le (show 0 ≤ 2 * x + 4 by linarith [(abs_lt.mp hx).1])
  have hyl := Nat.floor_le (show 0 ≤ 2 * y + 4 by linarith [(abs_lt.mp hy).1])
  have hxu := Nat.lt_floor_add_one (2 * x + 4)
  have hyu := Nat.lt_floor_add_one (2 * y + 4)
  rw [he] at hxl hxu
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private noncomputable def box (z : ℂ) (hz : ‖z‖ < 2) : Fin 8 × Fin 8 :=
  (bin z.re ((Complex.abs_re_le_norm z).trans_lt hz),
   bin z.im ((Complex.abs_im_le_norm z).trans_lt hz))

private theorem close_of_box_eq {z w : ℂ} {hz : ‖z‖ < 2} {hw : ‖w‖ < 2}
    (h : box z hz = box w hw) : ‖z - w‖ < 1 := by
  unfold box at h
  obtain ⟨hr, hi⟩ := Prod.mk.inj h
  have hre := close_of_bin_eq hr
  have him := close_of_bin_eq hi
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re, Complex.sub_im]
  linarith

/-- Distinct elements of relative logarithmic height below log 2 must occupy
different boxes across the complex embeddings. Each embedding gives 8 × 8 choices. -/
theorem card_small_height_le {ι : Type} [Fintype ι] (f : ι → K) (hf : Function.Injective f)
    (hs : ∀ i, Height.logHeight₁ (f i) < Real.log 2) :
    Fintype.card ι ≤ 64 ^ Module.finrank ℚ K := by
  classical
  let code : ι → (K →+* ℂ) → Fin 8 × Fin 8 :=
    fun i σ => box (σ (f i)) (norm_lt_two_of_logHeight_lt (hs i) σ)
  have hcode : Function.Injective code := by
    intro i j h
    apply hf
    apply sub_eq_zero.mp
    refine eq_zero_of_all_norm_lt_one
      ((isIntegral_of_logHeight_lt_log_two _ (hs i)).sub
        (isIntegral_of_logHeight_lt_log_two _ (hs j))) ?_
    intro σ
    rw [map_sub]
    exact close_of_box_eq (congrFun h σ)
  have hc := Fintype.card_le_of_injective code hcode
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, NumberField.Embeddings.card K ℂ] at hc
  exact hc

/-- The first 64^d + 1 powers of a nontorsion field element cannot all have relative
logarithmic height below log 2. -/
theorem log_two_le_mul_logHeight (β : Kˣ) (hnt : ¬ IsOfFinOrder β) :
    Real.log 2 ≤ ((64 ^ Module.finrank ℚ K : ℕ) : ℝ) * Height.logHeight₁ (β : K) := by
  let J := 64 ^ Module.finrank ℚ K
  by_contra! h
  let f : Fin (J + 1) → K := fun i => (β : K) ^ i.val
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply (injective_pow_iff_not_isOfFinOrder.mpr hnt)
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val] using hij
  have hsmall : ∀ i, Height.logHeight₁ (f i) < Real.log 2 := by
    intro i
    dsimp [f]
    rw [Height.logHeight₁_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (Height.zero_le_logHeight₁ _)) h
  have hc := card_small_height_le f hf hsmall
  rw [Fintype.card_fin] at hc
  exact Nat.not_succ_le_self J hc

/-- The box argument gives the stronger numerator log 2, for any degree bound D. -/
theorem heightSeparationLogTwo {D : ℕ} (hD : Module.finrank ℚ K ≤ D)
    (β : Kˣ) (hnt : ¬ IsOfFinOrder β) :
    Real.log 2 / ((D * 64 ^ D : ℕ) : ℝ) ≤
      Height.logHeight₁ (β : K) / (Module.finrank ℚ K : ℝ) := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hDpos : 0 < D := hd.trans_le hD
  have hscale : d * 64 ^ d ≤ D * 64 ^ D :=
    Nat.mul_le_mul hD (Nat.pow_le_pow_right (by decide) hD)
  apply (div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hd)).mpr
  calc
    _ ≤ (((64 ^ d : ℕ) : ℝ) * Height.logHeight₁ (β : K)) * d :=
      mul_le_mul_of_nonneg_right (log_two_le_mul_logHeight β hnt) (Nat.cast_nonneg _)
    _ = Height.logHeight₁ (β : K) * ((d * 64 ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hscale) (Height.zero_le_logHeight₁ _)

/-- Absolute logarithmic Weil height of a nontorsion element of a number field
of degree at most D. This uses the exact separation factor in weakManyTermAbcSkolem. -/
theorem heightSeparation {D : ℕ} (hD : Module.finrank ℚ K ≤ D)
    (β : Kˣ) (hnt : ¬ IsOfFinOrder β) :
    1 / ((2 * D * 64 ^ D : ℕ) : ℝ) ≤
      Height.logHeight₁ (β : K) / (Module.finrank ℚ K : ℝ) := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 :=
    le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ)⁻¹)
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  refine le_trans ?_ (heightSeparationLogTwo hD β hnt)
  rw [Nat.mul_assoc, Nat.cast_mul, Nat.cast_ofNat, ← div_div]
  exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)

/-- Form convenient for field expressions, with nonzero and nontorsion
hypotheses separated. -/
theorem heightSeparationOfNeZero {D : ℕ} (hD : Module.finrank ℚ K ≤ D)
    {β : K} (hβ : β ≠ 0) (hnt : ¬ IsOfFinOrder β) :
    1 / ((2 * D * 64 ^ D : ℕ) : ℝ) ≤
      Height.logHeight₁ β / (Module.finrank ℚ K : ℝ) :=
  heightSeparation hD (Units.mk0 β hβ) (fun ht => hnt (Units.isOfFinOrder_val.mpr ht))

/-- The form used to bound the index of a power in the exceptional-zero proof. -/
theorem index_le_scaled_height_pow {D : ℕ} (hD : Module.finrank ℚ K ≤ D)
    {β : K} (hβ : β ≠ 0) (hnt : ¬ IsOfFinOrder β) (n : ℕ) :
    (n : ℝ) ≤ ((2 * D * 64 ^ D : ℕ) : ℝ) *
      (Height.logHeight₁ (β ^ n) / (Module.finrank ℚ K : ℝ)) := by
  have hDpos : 0 < D := Module.finrank_pos.trans_le hD
  have h := (div_le_iff₀ (by positivity : 0 < ((2 * D * 64 ^ D : ℕ) : ℝ))).mp
    (heightSeparationOfNeZero hD hβ hnt)
  rw [Height.logHeight₁_pow]
  calc
    _ ≤ (n : ℝ) * (Height.logHeight₁ β / (Module.finrank ℚ K : ℝ) *
          ((2 * D * 64 ^ D : ℕ) : ℝ)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h
    _ = _ := by ring

end Skolem

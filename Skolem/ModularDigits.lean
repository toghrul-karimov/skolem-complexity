import Mathlib

/-!
# A finite search for zeros by successive base-p digits

At each step we substitute a possible next digit and divide out the common
power of the prime. A root of multiplicity l costs at most l digits of
precision. The new polynomial has degree at most l modulo the prime, so
the total number of branches at any positive depth is bounded by the
initial degree modulo the prime.
-/

open Polynomial

namespace Skolem

namespace ModularDigit

variable (p : ℕ) [Fact p.Prime]

/-- The reduction of an integer polynomial modulo the prime. -/
noncomputable abbrev red (P : ℤ[X]) := P.map (Int.castRingHom (ZMod p))

/-- The polynomial obtained by substituting the next digit and the unknown tail. -/
noncomputable def substDigit (P : ℤ[X]) (a : ZMod p) : ℤ[X] :=
  (taylor (a.val : ℤ) P).comp (C (p : ℤ) * X)

omit [Fact p.Prime] in
theorem eval_substDigit (P : ℤ[X]) (a : ZMod p) (t : ℤ) :
    (substDigit p P a).eval t = P.eval ((p : ℤ) * t + a.val) := by
  rw [substDigit, eval_comp, eval_mul, eval_C, eval_X, taylor_eval]

omit [Fact p.Prime] in
theorem coeff_substDigit (P : ℤ[X]) (a : ZMod p) (j : ℕ) :
    (substDigit p P a).coeff j = (p : ℤ)^j * (taylor (a.val : ℤ) P).coeff j := by
  rw [substDigit, comp_C_mul_X_coeff, mul_comm]

private theorem taylor_nonzero (P : (ZMod p)[X]) (hne : P ≠ 0) (a : ZMod p) :
    (taylor a P).coeff (rootMultiplicity a P) ≠ 0 := by
  obtain ⟨Q, hQ, hd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hne a
  have he : Q.eval a ≠ 0 := fun h => hd (dvd_iff_isRoot.mpr h)
  let l := rootMultiplicity a P
  have ht : taylor a P = X^l * taylor a Q := by
    conv_lhs => rw [hQ]
    rw [taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  have hcoeff := coeff_X_pow_mul (taylor a Q) l 0
  rw [zero_add, taylor_coeff_zero] at hcoeff
  rw [ht, hcoeff]
  exact he

/-- The coefficient at the multiplicity has exactly the predicted valuation. -/
theorem multiplicity_coeff (P : ℤ[X]) (hne : red p P ≠ 0) (a : ZMod p) :
    let l := rootMultiplicity a (red p P)
    ¬(p : ℤ)^(l+1) ∣ (substDigit p P a).coeff l := by
  let l := rootMultiplicity a (red p P)
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  dsimp only
  rw [coeff_substDigit, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ¬Int.castRingHom (ZMod p) ((taylor (a.val : ℤ) P).coeff l) = 0
  rw [← coeff_map, map_taylor, map_natCast, ZMod.natCast_zmod_val]
  exact taylor_nonzero p _ hne a

omit [Fact p.Prime] in
private theorem maximal_power (G : ℤ[X]) (l : ℕ) (h : ¬C ((p : ℤ)^(l+1)) ∣ G) :
    ∃ i ≤ l, C ((p : ℤ)^i) ∣ G ∧ ¬C ((p : ℤ)^(i+1)) ∣ G := by
  classical
  have hex : ∃ i : ℕ, ¬C ((p : ℤ)^(i+1)) ∣ G := ⟨l,h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, ?_, Nat.find_spec hex⟩
  cases hi : Nat.find hex with
  | zero => simp
  | succ j =>
    exact not_not.mp (Nat.find_min hex (m := j) (by omega))

theorem red_eq_zero_iff (G : ℤ[X]) :
    red p G = 0 ↔ C (p : ℤ) ∣ G := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp only [red, coeff_map, coeff_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- After division the polynomial is nonzero modulo p, and only the
coefficients of indices at most the number of cancelled digits can survive. -/
theorem exists_child (P : ℤ[X]) (a : ZMod p) (ha : a ∈ (red p P).roots) :
    ∃ Q : ℤ[X], red p Q ≠ 0 ∧
      ∃ i ≤ rootMultiplicity a (red p P),
        (red p Q).natDegree ≤ i ∧ substDigit p P a = C ((p : ℤ)^i) * Q := by
  let l := rootMultiplicity a (red p P)
  let G := substDigit p P a
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hl : ¬C ((p : ℤ)^(l+1)) ∣ G := fun h =>
    multiplicity_coeff p P (mem_roots'.mp ha).1 a ((C_dvd_iff_dvd_coeff _ _).mp h l)
  obtain ⟨i, hi, ⟨Q, hQ⟩, hmax⟩ := maximal_power p G l hl
  refine ⟨Q, ?_, i, hi, ?_, hQ⟩
  · intro h
    obtain ⟨T, hT⟩ := (red_eq_zero_iff p Q).mp h
    apply hmax
    exact ⟨T, by rw [hQ, hT, pow_succ, map_mul, mul_assoc]⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have hd : (p : ℤ)^(i+1) ∣ G.coeff n := by
      rw [show G = substDigit p P a from rfl, coeff_substDigit]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _
    rw [hQ, coeff_C_mul, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at hd
    rw [red, coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

/-- The normalized polynomial for a retained digit. Values at rejected
digits are never used. -/
noncomputable def child (P : ℤ[X]) (a : ZMod p) : ℤ[X] := by
  classical
  exact if h : a ∈ (red p P).roots then (exists_child p P a h).choose else 0

theorem child_spec (P : ℤ[X]) (a : ZMod p) (ha : a ∈ (red p P).roots) :
    red p (child p P a) ≠ 0 ∧
      ∃ i ≤ rootMultiplicity a (red p P),
        (red p (child p P a)).natDegree ≤ i ∧
        substDigit p P a = C ((p : ℤ)^i) * child p P a := by
  rw [child, dite_eq_left ha]
  exact (exists_child p P a ha).choose_spec

theorem mult_bound (P : ℤ[X]) (a : ZMod p) :
    rootMultiplicity a (red p P) ≤ (red p P).natDegree := by
  rw [← count_roots]
  exact (Multiset.count_le_card _ _).trans (card_roots' _)

end ModularDigit

open ModularDigit

/-- At each step keep just the roots modulo p. Recursively search
for the remaining digits using the normalized child polynomial. -/
noncomputable def digitCandidates (p : ℕ) [Fact p.Prime] (P : ℤ[X]) (R : ℕ) : Finset ℕ :=
  match R with
  | 0 => {0}
  | n+1 => (red p P).roots.toFinset.biUnion fun a =>
      (digitCandidates p (child p P a) n).image (fun t => p*t + a.val)
termination_by structural R

namespace ModularDigit

variable (p : ℕ) [Fact p.Prime]

theorem card_le (P : ℤ[X]) (n : ℕ) :
    (digitCandidates p P (n+1)).card ≤ (red p P).natDegree := by
  induction n generalizing P with
  | zero =>
    rw [digitCandidates]
    refine Finset.card_biUnion_le.trans ?_
    apply le_trans _ (card_roots' _)
    rw [← Multiset.toFinset_sum_count_eq]
    refine Finset.sum_le_sum fun a ha => Finset.card_image_le.trans ?_
    rw [digitCandidates, Finset.card_singleton]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
  | succ n ih =>
    rw [digitCandidates]
    refine Finset.card_biUnion_le.trans ?_
    apply le_trans _ (card_roots' _)
    rw [← Multiset.toFinset_sum_count_eq]
    refine Finset.sum_le_sum fun a ha => Finset.card_image_le.trans ?_
    obtain ⟨_,i,hi,hdeg,_⟩ := child_spec p P a (Multiset.mem_toFinset.mp ha)
    rw [count_roots]
    exact (ih _).trans (hdeg.trans hi)

theorem lt_pow (P : ℤ[X]) (R : ℕ) :
    ∀ t ∈ digitCandidates p P R, t < p^R := by
  induction R generalizing P with
  | zero => simp [digitCandidates]
  | succ n ih =>
    intro t ht
    rw [digitCandidates, Finset.mem_biUnion] at ht
    obtain ⟨a, _, ht'⟩ := ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht'
    rw [pow_succ']
    calc
      _ < p * u + p := Nat.add_lt_add_left a.val_lt _
      _ = p * (u+1) := (Nat.mul_succ _ _).symm
      _ ≤ p * p^n := Nat.mul_le_mul_left p (ih _ _ hu)

/-- Divisibility to precision m+i before substitution gives divisibility
to precision m after dividing the coefficients by the common power. -/
theorem precision (P Q : ℤ[X]) (a : ZMod p) (i m : ℕ) (u : ℤ)
    (hQ : substDigit p P a = C ((p : ℤ)^i) * Q)
    (hd : (p : ℤ)^(i+m) ∣ P.eval ((p : ℤ)*u + a.val)) :
    (p : ℤ)^m ∣ Q.eval u := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rwa [← eval_substDigit, hQ, eval_mul, eval_C, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at hd

theorem mem_of_dvd (P : ℤ[X]) (D R : ℕ) (hne : red p P ≠ 0)
    (hdeg : (red p P).natDegree ≤ D) (t : ℕ)
    (hd : (p : ℤ)^(D*R+1) ∣ P.eval (t : ℤ)) :
    t % p^R ∈ digitCandidates p P R := by
  induction R generalizing P t with
  | zero => simp [digitCandidates, Nat.mod_one]
  | succ n ih =>
    let a : ZMod p := t
    have ha : a ∈ (red p P).roots := by
      apply (mem_roots hne).mpr
      rw [IsRoot.def, red, show a = (t : ZMod p) from rfl, eval_natCast_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) hd)
    obtain ⟨hne', i, hi, hdeg', hQ⟩ := child_spec p P a ha
    have hiD : i ≤ D := hi.trans ((mult_bound p P a).trans hdeg)
    rw [digitCandidates, Finset.mem_biUnion]
    refine ⟨a, Multiset.mem_toFinset.mpr ha, Finset.mem_image.mpr
      ⟨(t/p) % p^n, ih _ hne' (hdeg'.trans hiD) (t/p) ?_, ?_⟩⟩
    · apply precision p P _ a i _ _ hQ
      have ht : (p : ℤ) * ↑(t/p) + a.val = (t : ℤ) := by
        rw [show a.val = t%p from ZMod.val_natCast p t]
        exact_mod_cast Nat.div_add_mod t p
      rw [ht]
      exact dvd_trans (pow_dvd_pow _ (by rw [Nat.mul_succ]; omega)) hd
    · rw [show a.val = t%p from ZMod.val_natCast p t, pow_succ', Nat.mod_mul, Nat.add_comm]

end ModularDigit

/-- At positive depth, the set of possible residues has size at most D.
Every integer at which P vanishes to precision DR+1 supplies a member. -/
theorem digitCandidates_spec (p : ℕ) [Fact p.Prime] (P : ℤ[X]) (D R : ℕ)
    (hne : P.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdeg : (P.map (Int.castRingHom (ZMod p))).natDegree ≤ D) (hR : 0 < R) :
    (digitCandidates p P R).card ≤ D ∧
    (∀ t ∈ digitCandidates p P R, t < p^R) ∧
    ∀ t : ℕ, (p : ℤ)^(D*R+1) ∣ P.eval (t : ℤ) → t % p^R ∈ digitCandidates p P R := by
  refine ⟨?_, ModularDigit.lt_pow p P R, ModularDigit.mem_of_dvd p P D R hne hdeg⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  exact (ModularDigit.card_le p P n).trans hdeg

end Skolem


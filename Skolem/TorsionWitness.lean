import Skolem.IntegerRoots
import Skolem.TorsionGrowth
import Skolem.TorsionOrder

/-!
A short zero in every occupied residue.  No root-finding algorithm enters
the proof.  We also supply a period from the order alone for an arbitrary
integer recurrence all of whose characteristic roots are roots of unity.
-/

namespace Skolem
open Polynomial
noncomputable section

/-- Independent of any supplied period. -/
theorem torsion_factorial_period (E : LinearRecurrence ℤ)
    (ht : ∀ z : ℂ, (castRecurrence E ℂ).charPoly.IsRoot z → IsOfFinOrder z) :
    E.charPoly ∣ (X ^ (2 * E.order ^ 2).factorial - 1) ^ E.order := by
  let P := (2 * E.order ^ 2).factorial
  let p := (castRecurrence E ℂ).charPoly
  have hp : p.Monic := LinearRecurrence.charPoly_monic _
  have hs := IsAlgClosed.splits p
  have hc : p.roots.card = E.order := by
    rw [← hs.natDegree_eq_card_roots]
    exact natDegree_eq_of_degree_eq_some (LinearRecurrence.charPoly_degree_eq_order _)
  have hz : ∀ z ∈ p.roots, X - C z ∣ (X ^ P - 1 : ℂ[X]) := by
    intro z h
    have hr := (mem_roots hp.ne_zero).mp h
    have htor := ht z hr
    let q := E.charPoly.map (Int.castRingHom ℚ)
    have hq : aeval z q = 0 := by
      unfold p at hr
      rw [castRecurrence_charPoly, IsRoot.def, eval_map] at hr
      unfold q
      rw [aeval_def, eval₂_map]
      have hφ : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
      rwa [hφ]
    have hd : (minpoly ℚ z).natDegree ≤ E.order := by
      have hqm : q.Monic := E.charPoly_monic.map _
      refine (natDegree_le_of_dvd (minpoly.dvd ℚ z hq) hqm.ne_zero).trans ?_
      unfold q
      rw [E.charPoly_monic.natDegree_map, natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]
    have hdvd : orderOf z ∣ P := Nat.dvd_factorial htor.orderOf_pos (torsion_order_le htor hd)
    apply dvd_iff_isRoot.mpr
    simp [IsRoot.def, orderOf_dvd_iff_pow_eq_one.mp hdvd]
  have hdiv := Multiset.prod_dvd_prod_of_dvd (fun z => X - C z)
    (fun _ => (X ^ P - 1 : ℂ[X])) hz
  rw [← hs.eq_prod_roots_of_monic hp, Multiset.map_const', Multiset.prod_replicate, hc] at hdiv
  apply (map_dvd_map (Int.castRingHom ℂ) Int.cast_injective E.charPoly_monic).mp
  rw [← castRecurrence_charPoly, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  exact hdiv

def torsionWitnessBound (d C H P : ℕ) : ℕ :=
  P * (d + 1 + d.factorial * (H * torsionGrowth d C (P * (d + 1))))

theorem torsion_residue_witness (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) {C H : ℕ}
    (hc : ∀ i, (E.coeffs i).natAbs ≤ C) (hv : ∀ i : Fin E.order, (w i).natAbs ≤ H)
    {P e : ℕ} (hP : 0 < P) (hdiv : E.charPoly ∣ (X ^ P - 1) ^ e)
    {a t : ℕ} (ha : a < P) (ht : w (P*t+a) = 0) :
    ∃ r ≤ t, w (P*r+a) = 0 ∧ P*r+a < torsionWitnessBound E.order C H P := by
  obtain ⟨f, hf, he⟩ := torsion_residue_integer E w hw hdiv a
  let M := H * torsionGrowth E.order C (P * (E.order + 1))
  have small (r : ℕ) (hr : r ≤ E.order + E.order.factorial * M) :
      P*r+a < torsionWitnessBound E.order C H P := by
    calc
      _ < P*(r+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left P (by change r + 1 ≤ E.order + 1 + E.order.factorial * M; omega)
  by_cases h : f = 0
  · have h0 := he 0
    rw [h, eval_zero, eq_comm, mul_eq_zero] at h0
    refine ⟨0, Nat.zero_le _, h0.resolve_left ?_, small 0 (Nat.zero_le _)⟩
    exact_mod_cast E.order.factorial_ne_zero
  obtain ⟨j,hj,hj'⟩ := exists_nonzero_sample hf h
  have hjb : P*j+a ≤ P*(E.order + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left P hj.le) ha.le
  have hwj : (w (P*j+a)).natAbs ≤ M :=
    (torsion_term_growth E w hw hc hv hP hdiv _).trans
      (Nat.mul_le_mul_left _ (torsionGrowth_mono _ _ hjb))
  have hjf : (f.eval (j : ℤ)).natAbs ≤ E.order.factorial * M := by
    rw [he, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ hwj
  have hft : f.eval (t : ℤ) = 0 := by rw [he,ht,mul_zero]
  exact ⟨t, le_rfl, ht, small t ((integer_sample_root_bound hj' hft).trans
    (Nat.add_le_add hj.le hjf))⟩

theorem factorial_le_two_pow_sq (s : ℕ) : s.factorial ≤ 2 ^ (s ^ 2) := by
  rw [sq, pow_mul]
  exact (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le s)

theorem torsionGrowth_bit_bound {d C n s : ℕ} (hd : d ≤ s)
    (hc : C ≤ 2 ^ s) (hn : n ≤ 2 ^ (2*s)) :
    torsionGrowth d C n ≤ 2 ^ ((4*s+2)*s) := by
  have h2 : 1 ≤ 2 ^ (2*s) := Nat.one_le_two_pow
  have hd' : d < 2 ^ s := hd.trans_lt Nat.lt_two_pow_self
  have hdc : d*C + 2 ≤ 2 ^ (2*s+1) := by
    rw [pow_succ, two_mul, pow_add]
    have h := Nat.mul_le_mul hd'.le hc
    have hz : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    nlinarith
  have hn' : n + 1 ≤ 2 ^ (2*s+1) := by rw [pow_succ]; omega
  unfold torsionGrowth
  rw [pow_mul]
  refine (Nat.pow_le_pow_left ?_ d).trans (Nat.pow_le_pow_right (by positivity) hd)
  calc
    _ ≤ 2 ^ (2*s+1) * 2 ^ (2*s+1) := Nat.mul_le_mul hn' hdc
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem torsionWitnessBound_le {d C H P s : ℕ} (hd : d ≤ s)
    (hc : C ≤ 2 ^ s) (hv : H ≤ 2 ^ s) (hp : P ≤ 2 ^ s) :
    torsionWitnessBound d C H P ≤ 2 ^ (5*s^2 + 4*s + 1) := by
  have hd' : d + 1 ≤ 2 ^ s := hd.trans_lt Nat.lt_two_pow_self
  have hn : P*(d+1) ≤ 2 ^ (2*s) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hp hd'
  have hf : d.factorial ≤ 2 ^ (s^2) :=
    (Nat.factorial_le hd).trans (factorial_le_two_pow_sq s)
  have hg := torsionGrowth_bit_bound hd hc hn
  have hm : d.factorial * (H * torsionGrowth d C (P * (d + 1))) ≤ 2 ^ (5*s^2 + 3*s) := by
    refine (Nat.mul_le_mul hf (Nat.mul_le_mul hv hg)).trans ?_
    rw [← pow_add, ← pow_add]
    exact le_of_eq (by congr 1; ring)
  have hj : d + 1 ≤ 2 ^ (5*s^2 + 3*s) :=
    hd'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  unfold torsionWitnessBound
  refine (Nat.mul_le_mul hp (Nat.add_le_add hj hm)).trans ?_
  rw [← Nat.mul_two, ← pow_succ, ← pow_add]
  exact le_of_eq (by congr 1; ring)

theorem torsion_short_zero (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) {s : ℕ} (hd : E.order ≤ s)
    (hc : ∀ i, (E.coeffs i).natAbs ≤ 2 ^ s)
    (hv : ∀ i : Fin E.order, (w i).natAbs ≤ 2 ^ s)
    {P e : ℕ} (hP : 0 < P) (hp : P ≤ 2 ^ s) (hdiv : E.charPoly ∣ (X ^ P - 1) ^ e)
    {n : ℕ} (hn : w n = 0) : ∃ m ≤ n, w m = 0 ∧ m.size ≤ 5*s^2 + 4*s + 1 := by
  have he : P*(n/P)+n%P = n := Nat.div_add_mod _ _
  obtain ⟨r, hr, hrw, hr'⟩ := torsion_residue_witness E w hw hc hv hP hdiv
    (Nat.mod_lt n hP) (t := n/P) (by rwa [he])
  exact ⟨_, (Nat.add_le_add_right (Nat.mul_le_mul_left P hr) _).trans he.le, hrw,
    Nat.size_le.mpr (hr'.trans_le (torsionWitnessBound_le hd le_rfl le_rfl hp))⟩

theorem torsion_short_zero_of_roots (E : LinearRecurrence ℤ) (w : ℕ → ℤ)
    (hw : E.IsSolution w) {s : ℕ} (hd : E.order ≤ s)
    (hc : ∀ i, (E.coeffs i).natAbs ≤ 2 ^ s)
    (hv : ∀ i : Fin E.order, (w i).natAbs ≤ 2 ^ s)
    (ht : ∀ z : ℂ, (castRecurrence E ℂ).charPoly.IsRoot z → IsOfFinOrder z)
    {n : ℕ} (hn : w n = 0) :
    let b := s + (2*s^2)^2
    ∃ m ≤ n, w m = 0 ∧ m.size ≤ 5*b^2 + 4*b + 1 := by
  let b := s + (2*s^2)^2
  have hs : s ≤ b := Nat.le_add_right _ _
  have hh : 2 ^ s ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hs
  have hp : (2 * E.order ^ 2).factorial ≤ 2 ^ b := by
    apply (factorial_le_two_pow_sq _).trans
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (by gcongr : (2 * E.order ^ 2) ^ 2 ≤ (2*s^2)^2) (Nat.le_add_left _ _)
  exact torsion_short_zero E w hw (hd.trans hs) (fun i => (hc i).trans hh)
    (fun i => (hv i).trans hh) (Nat.factorial_pos _) hp (torsion_factorial_period E ht) hn

end
end Skolem

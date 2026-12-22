import Mathlib

/-! A rational CRT filter retaining full primary multiplicities. -/

namespace Skolem
open Polynomial
noncomputable section

variable (p q : ℚ[X]) (b : ℕ)

/-- Saturating the test by a power at least deg p suffices. -/
theorem coprime_test_complement (hp : p ≠ 0) (hb : p.natDegree ≤ b) :
    IsCoprime (EuclideanDomain.gcd p (q ^ b)) (p / EuclideanDomain.gcd p (q ^ b)) := by
  let d := EuclideanDomain.gcd p (q ^ b)
  let e := p / d
  have hd : d ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have hde : d * e = p := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero hp hd) hd
  suffices h : IsCoprime q e from
    h.pow_left.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _)
  apply IsRelPrime.isCoprime
  intro x hxq hxe
  have step (i : ℕ) (hi : x ^ i ∣ d) : x ^ (i + 1) ∣ p := by
    rw [← hde, pow_succ]
    exact mul_dvd_mul hi hxe
  have hpow (i : ℕ) (hi : i ≤ b) : x ^ i ∣ d := by
    induction i with
    | zero => simp
    | succ i ih =>
      exact EuclideanDomain.dvd_gcd (step i (ih (Nat.le_of_succ_le hi)))
        ((pow_dvd_pow_of_dvd hxq _).trans (pow_dvd_pow _ hi))
  have hl := (natDegree_le_of_dvd (step b (hpow b le_rfl)) hp).trans hb
  rw [natDegree_pow] at hl
  have hz : x ≠ 0 := ne_zero_of_dvd_ne_zero hp
    (by rw [← hde]; exact dvd_mul_of_dvd_right hxe _)
  rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hz]
  have hx : x.natDegree = 0 := by
    by_contra! h
    exact (Nat.not_succ_le_self b)
      ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans hl)
  simp [hx]

/-- Extended Euclid on the gcd and the complementary factor, with the
constant gcd of this last pair divided out for normalisation. -/
def primaryCRT : ℚ[X] :=
  let d := EuclideanDomain.gcd p (q ^ b)
  let e := p / d
  (1 / EuclideanDomain.gcd d e) * EuclideanDomain.gcdB d e * e

theorem primaryCRT_spec (hp : p ≠ 0) (hb : p.natDegree ≤ b) :
    let d := EuclideanDomain.gcd p (q ^ b)
    d ∣ 1 - primaryCRT p q b ∧ p / d ∣ primaryCRT p q b := by
  let d := EuclideanDomain.gcd p (q ^ b)
  let e := p / d
  let g := EuclideanDomain.gcd d e
  have hg : IsUnit g := (coprime_test_complement p q b hp hb).isUnit_of_dvd'
    (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have he : g * (1 / g) = 1 :=
    EuclideanDomain.mul_div_cancel' hg.ne_zero hg.dvd
  have hab : g = d * EuclideanDomain.gcdA d e + e * EuclideanDomain.gcdB d e :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  change d ∣ 1 - (1 / g) * EuclideanDomain.gcdB d e * e ∧ e ∣ _
  refine ⟨⟨(1 / g) * EuclideanDomain.gcdA d e, ?_⟩, dvd_mul_left _ _⟩
  rw [sub_eq_iff_eq_add]
  calc
    (1 : ℚ[X]) = g * (1 / g) := he.symm
    _ = _ := by nth_rw 1 [hab]; ring

/-- Two polynomial certificates for applying the filter. -/
theorem primaryCRT_certificates (hp : p ≠ 0) (hb : p.natDegree ≤ b) :
    p ∣ q ^ b * primaryCRT p q b ∧
    ∃ r s : ℚ[X], 1 - primaryCRT p q b = r * p + s * q ^ b := by
  let d := EuclideanDomain.gcd p (q ^ b)
  have hd : d ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have hde : d * (p / d) = p := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero hp hd) hd
  obtain ⟨⟨v, hv⟩, he⟩ := primaryCRT_spec p q b hp hb
  constructor
  · exact hde.symm.dvd.trans (show d * (p / d) ∣ q ^ b * primaryCRT p q b from
      mul_dvd_mul (EuclideanDomain.gcd_dvd_right _ _) he)
  · refine ⟨v * EuclideanDomain.gcdA p (q ^ b), v * EuclideanDomain.gcdB p (q ^ b), ?_⟩
    rw [hv, EuclideanDomain.gcd_eq_gcd_ab]
    ring

section Application
open scoped Classical
variable {L V : Type} [Field L] [CharZero L] [AddCommGroup V] [Module L V]
  (T : Module.End L V) (x : V)

omit [CharZero L] in
theorem aeval_apply_zero_of_dvd {f g : L[X]} (hd : f ∣ g) (hx : aeval T f x = 0) :
    aeval T g x = 0 := by
  obtain ⟨r, rfl⟩ := hd
  rw [mul_comm, map_mul, Module.End.mul_apply, hx, map_zero]

/-- On a primary vector, the CRT polynomial acts by one or zero according
as its eigenvalue is or is not a root of the test polynomial. -/
theorem primaryCRT_aeval_apply (hp : p ≠ 0) (hb : p.natDegree ≤ b)
    (hT : aeval T (p.map (algebraMap ℚ L)) = 0) (z : L)
    (hx : aeval T ((X - C z) ^ b) x = 0) :
    aeval T ((primaryCRT p q b).map (algebraMap ℚ L)) x =
      if (q.map (algebraMap ℚ L)).IsRoot z then x else 0 := by
  let i := algebraMap ℚ L
  let f := (primaryCRT p q b).map i
  obtain ⟨hd, r, s, he⟩ := primaryCRT_certificates p q b hp hb
  split_ifs with hz
  · have hq : aeval T ((q ^ b).map i) x = 0 := by
      rw [Polynomial.map_pow]
      exact aeval_apply_zero_of_dvd T x (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hz) b) hx
    have hc := congrArg (fun t : ℚ[X] => aeval T (t.map i) x) he
    change aeval T ((1 - primaryCRT p q b).map i) x = aeval T ((r * p + s * q ^ b).map i) x at hc
    change aeval T (p.map i) = 0 at hT
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, map_sub, map_one, map_add, map_mul, map_mul,
      LinearMap.sub_apply, Module.End.one_apply, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.mul_apply, hT, LinearMap.zero_apply, hq, map_zero, map_zero, add_zero] at hc
    exact (sub_eq_zero.mp hc).symm
  · have hc : IsCoprime ((X - C z) ^ b) ((q.map i) ^ b) :=
      (((irreducible_X_sub_C z).coprime_iff_not_dvd.mpr
        (mt dvd_iff_isRoot.mp hz)).pow_left).pow_right
    apply Submodule.disjoint_def.mp (disjoint_ker_aeval_of_isCoprime T hc)
    · apply LinearMap.mem_ker.mpr
      change aeval T ((X - C z) ^ b) (aeval T f x) = 0
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply,
        hx, map_zero]
    · apply LinearMap.mem_ker.mpr
      have hd' := Polynomial.map_dvd i hd
      rw [Polynomial.map_mul, Polynomial.map_pow] at hd'
      rw [← Module.End.mul_apply, ← map_mul]
      exact aeval_apply_zero_of_dvd T x hd' (by rw [show aeval T (p.map i) = 0 from hT]; rfl)

end Application
end
end Skolem

import Skolem.CompanionDescent

/-!
Turning a rational annihilator dividing a monic integral polynomial into an
integer recurrence. Only the initial rational outputs need denominators.
-/

namespace Skolem
open Polynomial
noncomputable section

/-- A monic rational divisor of a monic integral polynomial is integral.
The divisibility also descends to the integer polynomial ring. -/
theorem integral_monic_divisor (p : ℤ[X]) (q : ℚ[X]) (hp : p.Monic) (hq : q.Monic)
    (hd : q ∣ p.map (algebraMap ℤ ℚ)) :
    ∃ r : ℤ[X], r.Monic ∧ r ∣ p ∧ r.map (algebraMap ℤ ℚ) = q := by
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp hd
  rw [hq.leadingCoeff, C_1, mul_one] at hr
  have hm : r.Monic := (IsFractionRing.injective ℤ ℚ).monic_map_iff.mpr (hr.symm ▸ hq)
  exact ⟨r, hm, hp.dvd_of_fraction_map_dvd_fraction_map hm (K := ℚ) (hr.symm ▸ hd), hr⟩

/-- Use the negatives of the lower coefficients in increasing order. -/
def ofMonicPolynomial (p : ℤ[X]) : LinearRecurrence ℤ :=
  ⟨p.natDegree, fun i => -p.coeff i⟩

theorem ofMonicPolynomial_charPoly (p : ℤ[X]) (hp : p.Monic) :
    (ofMonicPolynomial p).charPoly = p := by
  have he := p.as_sum_range
  rw [Finset.sum_range_succ, hp.coeff_natDegree, ← Fin.sum_univ_eq_sum_range] at he
  refine Eq.trans ?_ he.symm
  simp [LinearRecurrence.charPoly, ofMonicPolynomial, Finset.sum_neg_distrib, add_comm]
  rfl

/-- Every linear observation of a rational orbit satisfies the recurrence
provided its initial state is killed by the characteristic polynomial. -/
theorem observed_solution {V : Type} [AddCommGroup V] [Module ℚ V]
    (T : Module.End ℚ V) (x : V) (f : V →ₗ[ℚ] ℚ) (R : LinearRecurrence ℤ)
    (h : aeval T (R.charPoly.map (algebraMap ℤ ℚ)) x = 0) :
    (castRecurrence R ℚ).IsSolution (fun n => f ((T ^ n) x)) := by
  change aeval T (R.charPoly.map (Int.castRingHom ℚ)) x = 0 at h
  rw [← castRecurrence_charPoly] at h
  simp only [LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial,
    LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
    one_smul, sub_eq_zero] at h
  intro n
  simp only [pow_add, Module.End.mul_apply, h, map_sum, map_smul, smul_eq_mul]

/-- A positive product of the initial denominators clears the whole orbit. -/
theorem clear_initial_denominators (R : LinearRecurrence ℤ) (s : ℕ → ℚ)
    (hs : (castRecurrence R ℚ).IsSolution s) :
    ∃ (D : ℕ) (w : ℕ → ℤ), D = ∏ i : Fin R.order, (s i).den ∧ 0 < D ∧ R.IsSolution w ∧
      ∀ n, (w n : ℚ) = (D : ℚ) * s n := by
  let D := ∏ i : Fin R.order, (s i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (s i).den_pos
  have hint (i : Fin R.order) : ∃ a : ℤ, (a : ℚ) = (D : ℚ) * s i := by
    have hd : (s i).den ∣ D := Finset.dvd_prod_of_mem (fun j : Fin R.order => (s j).den)
      (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := hd
    refine ⟨(m : ℤ) * (s i).num, ?_⟩
    rw [hm, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm _ (m : ℚ), mul_assoc,
      Rat.den_mul_eq_num]
  choose init hi using hint
  let w := R.mkSol init
  have hw : R.IsSolution w := R.is_sol_mkSol init
  refine ⟨D, w, rfl, hD, hw, ?_⟩
  have hs' : (castRecurrence R ℚ).IsSolution (fun n => (D : ℚ) * s n) := by
    exact (castRecurrence R ℚ).solSpace.smul_mem (D : ℚ) hs
  have he : (fun n => (w n : ℚ)) = fun n => (D : ℚ) * s n := by
    apply ((castRecurrence R ℚ).eq_iff_eqOn_range_order _ _
      (castRecurrence_isSolution R ℚ w hw) hs').mpr
    intro n hn
    let i : Fin R.order := ⟨n, Finset.mem_range.mp hn⟩
    change ((R.mkSol init i : ℤ) : ℚ) = (D : ℚ) * s i
    rw [R.mkSol_eq_init]
    exact hi i
  exact congrFun he

end
end Skolem

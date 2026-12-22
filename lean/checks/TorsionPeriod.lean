import Mathlib

/-! A common period for torsion quotients of m distinct characteristic roots. -/

namespace Skolem

/-- The least common multiple of the candidate orders 1 through 2m⁴. -/
def torsionPeriod (m : ℕ) : ℕ :=
  (Finset.Icc 1 (2 * m ^ 4)).lcm id

theorem torsionPeriod_pos (m : ℕ) : 0 < torsionPeriod m := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr fun _ hj => Nat.ne_of_gt (Finset.mem_Icc.mp hj).1

theorem dvd_torsionPeriod {m j : ℕ} (hj : 0 < j) (hle : j ≤ 2 * m ^ 4) :
    j ∣ torsionPeriod m :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hj, hle⟩)

theorem torsionPeriod_dvd_factorial (m : ℕ) :
    torsionPeriod m ∣ (2 * m ^ 4).factorial := by
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  exact Nat.dvd_factorial hj₁ hj₂

theorem torsionPeriod_le_factorial (m : ℕ) :
    torsionPeriod m ≤ (2 * m ^ 4).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (torsionPeriod_dvd_factorial m)

end Skolem

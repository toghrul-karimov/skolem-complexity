import ConjugationTorsion

/-! Inspect the root and period conventions, degree, order and polynomial
tests in a fresh process. Audit the six modules, including private helpers. -/

#print Skolem.lrsPolynomial
#print Skolem.lrsRoots
#print Skolem.GaloisStable
#check isOfFinOrder_iff_pow_eq_one
#check Polynomial.cyclotomic_eq_minpoly_rat
#check Polynomial.natDegree_cyclotomic
#check Skolem.natDegree_minpoly_le_card
#check Skolem.GaloisStable.quotient_degree_le
#check Skolem.GaloisStable.quotient_degree_le_of_ne
#check Skolem.GaloisStable.erase_zero
#check Skolem.rootQuotient_degree_le
#check Skolem.rootQuotient_finrank_le
#check Skolem.rootQuotient_degree_le_of_ne
#check Skolem.rootQuotient_degree_le_nonzero
#check Skolem.le_twice_totient_sq
#print Skolem.torsionPeriod
#check Skolem.torsionPeriod_pos
#check Skolem.dvd_torsionPeriod
#check Skolem.torsionPeriod_dvd_factorial
#check Skolem.torsionPeriod_le_factorial
#check Skolem.torsion_degree_eq_totient
#check Skolem.torsion_order_le
#check Skolem.torsion_order_le_fourth
#check Skolem.torsion_iff_bounded_power
#check Skolem.torsion_iff_order_dvd_period
#check Skolem.torsion_iff_period_pow_eq_one
#check Skolem.nonzero_rootQuotient_bounds
#check Skolem.rootQuotient_order_le
#check Skolem.rootQuotient_order_le_of_ne
#check Skolem.rootQuotient_bounds
#check Skolem.mem_rootClass_iff_period_pow_eq
#print Skolem.torsionTest
#check Skolem.torsionTest_monic
#check Skolem.isRoot_torsionTest_iff
#check Skolem.isRoot_torsionTest_iff_of_degree
#check Skolem.conjugation_torsion_bounds
#check Skolem.conjugation_root_degree_le
#check Skolem.conjugation_root_torsion_iff
#check Skolem.conjugation_root_torsion_test_pow
#check Skolem.conjugation_torsion_product_period

#print axioms Skolem.rootQuotient_degree_le
#print axioms Skolem.rootQuotient_finrank_le
#print axioms Skolem.rootQuotient_degree_le_of_ne
#print axioms Skolem.le_twice_totient_sq
#print axioms Skolem.torsion_degree_eq_totient
#print axioms Skolem.rootQuotient_order_le
#print axioms Skolem.rootQuotient_order_le_of_ne
#print axioms Skolem.nonzero_rootQuotient_bounds
#print axioms Skolem.rootQuotient_bounds
#print axioms Skolem.mem_rootClass_iff_period_pow_eq
#print axioms Skolem.conjugation_torsion_bounds
#print axioms Skolem.conjugation_root_torsion_test_pow
#print axioms Skolem.conjugation_torsion_product_period

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`RootQuotientDegree, `TotientBound, `TorsionPeriod, `TorsionOrder,
      `RootQuotientBounds, `ConjugationTorsion] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

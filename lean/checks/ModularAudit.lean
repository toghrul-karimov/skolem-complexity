import ModularSkolem

/-! Inspect the statements and every declaration of the finite modular proof.
The all-input conclusion also imports the linear bound and the detector.
See README.md for the clean build and kernel replay commands. -/

#print Skolem.ModularBranch
#print Skolem.modularIndices
#print Skolem.ModularSearch
#print Skolem.Circuit.budget
#print Skolem.Circuit.modularTest
#print Skolem.Circuit.OneSided
#print Skolem.detectorBits
#print Skolem.ModularDecision

#check Skolem.modular_companion_det
#check Skolem.modular_prime
#check Skolem.modular_matrix_period
#check Skolem.modular_matrix_expand
#check Skolem.modular_matrix_dvd
#check Skolem.modular_valuation
#check Skolem.modular_series_congruence
#check Skolem.ModularDigit.exists_child
#check Skolem.digitCandidates_spec
#check Skolem.modular_progression_zero
#check Skolem.modular_branch_exists
#check Skolem.modular_branch_spec
#check Skolem.modular_search_spec
#check Skolem.Circuit.eval_candidates
#check Skolem.Circuit.eval_bound
#check Skolem.Circuit.eval_mod
#check Skolem.modular_bad_count
#check Skolem.modularAccept_card
#check Skolem.modular_error
#check Skolem.Circuit.modularTest_eq
#check Skolem.Circuit.modular_test_correct
#check Skolem.Circuit.modular_error_lt_half
#check Skolem.modular_search_exists
#check Skolem.ModularSearch.correct
#check Skolem.modular_bounded_skolem
#check Skolem.detector_point_iff_linear
#check Skolem.point_test_by_detector_linear
#check Skolem.short_search_by_detector_linear
#check Skolem.modular_horizon
#check Skolem.modular_skolem

#print axioms Skolem.modular_companion_det
#print axioms Skolem.modular_prime
#print axioms Skolem.modular_matrix_period
#print axioms Skolem.modular_matrix_expand
#print axioms Skolem.modular_matrix_dvd
#print axioms Skolem.modular_valuation
#print axioms Skolem.modular_series_congruence
#print axioms Skolem.ModularDigit.exists_child
#print axioms Skolem.digitCandidates_spec
#print axioms Skolem.modular_progression_zero
#print axioms Skolem.modular_branch_exists
#print axioms Skolem.modular_branch_spec
#print axioms Skolem.modular_search_spec
#print axioms Skolem.Circuit.eval_candidates
#print axioms Skolem.Circuit.eval_bound
#print axioms Skolem.Circuit.eval_mod
#print axioms Skolem.modular_bad_count
#print axioms Skolem.modularAccept_card
#print axioms Skolem.modular_error
#print axioms Skolem.Circuit.modularTest_eq
#print axioms Skolem.Circuit.modular_test_correct
#print axioms Skolem.Circuit.modular_error_lt_half
#print axioms Skolem.modular_search_exists
#print axioms Skolem.ModularSearch.correct
#print axioms Skolem.modular_bounded_skolem
#print axioms Skolem.detector_point_iff_linear
#print axioms Skolem.point_test_by_detector_linear
#print axioms Skolem.short_search_by_detector_linear
#print axioms Skolem.modular_horizon
#print axioms Skolem.modular_skolem

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`ModularCircuit,
      `ModularCompanion,
      `ModularDigits,
      `ModularError,
      `ModularHorizon,
      `ModularLRS,
      `ModularMatrix,
      `ModularPrimes,
      `ModularSearch,
      `ModularSeries,
      `ModularSkolem,
      `ModularTest,
      `ModularValuation] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

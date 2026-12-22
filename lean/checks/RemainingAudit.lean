import FullZeroSet
import ImageAlgebra
import CRTImplementation
import DetectorSearch

/-! Print the precise mathematical interfaces and reject any nonstandard axiom
in any new declaration, including generated declarations and private lemmas. -/

#print Skolem.torsionFilter
#print Skolem.torsionProjector
#print Skolem.detectionInput
#print Skolem.detectionRow
#print Skolem.classCentre
#print Skolem.natRoots
#print Skolem.torsionGrowth
#print Skolem.torsionWitnessBound
#print Skolem.ZeroList.Contains
#print Skolem.ZeroList.leastZero
#print Skolem.ZeroList.countZeros
#print Skolem.searchCutoff
#print Skolem.distinctCount
#print Skolem.classCount
#print Skolem.scanBound
#print Skolem.assemble

#check Skolem.sum_companionClass
#check Skolem.companionClass_mul
#check Skolem.companionClass_ne_zero
#check Skolem.coprime_test_complement
#check Skolem.primaryCRT_spec
#check Skolem.primaryCRT_certificates
#check Skolem.exists_bounded_CRT
#check Skolem.CRTEquations.aeval_eq_primaryCRT
#check Skolem.torsionFilter_diagonal
#check Skolem.extendEnd_torsionProjector
#check Skolem.torsionProjector_period
#check Skolem.torsionProjector_idempotent
#check Skolem.detectionRow_identity
#check Skolem.detectionRow_class_square
#check Skolem.detectionRow_zero_iff
#check Skolem.tensor_difference_nilpotent
#check Skolem.least_vector_annihilator
#check Skolem.bounded_vector_annihilator
#check Skolem.torsion_tensor_annihilator
#check Skolem.integral_monic_divisor
#check Skolem.ofMonicPolynomial_charPoly
#check Skolem.clear_initial_denominators
#check Skolem.integer_squares_recurrence
#check Skolem.exists_detection_recurrence
#check Skolem.distinct_root_count
#check Skolem.equivariant_kernel_finrank
#check Skolem.blockCentre_finrank
#check Skolem.classCentre_finrank
#check Skolem.mem_classCentre_iff
#check Skolem.torsionImage_center_finrank
#check Skolem.samples_unique
#check Skolem.integer_sample_root_bound
#check Skolem.rational_root_le_sampleBound
#check Skolem.mem_natRoots
#check Skolem.card_natRoots_le
#check Skolem.torsion_companion_nilpotent
#check Skolem.torsion_residue_integer
#check Skolem.torsion_residue
#check Skolem.orbit_growth
#check Skolem.torsion_entry_growth
#check Skolem.torsion_term_growth
#check Skolem.torsion_factorial_period
#check Skolem.torsion_residue_witness
#check Skolem.torsionWitnessBound_le
#check Skolem.torsion_short_zero
#check Skolem.torsion_short_zero_of_roots
#check Skolem.remove_zero_roots
#check Skolem.tail_parameters
#check Skolem.tail_size_le
#check Skolem.tail_shift_eq_multiplicity
#check Skolem.ZeroList.contains_iff
#check Skolem.ZeroList.term_eq_iff
#check Skolem.ZeroList.term_not_mem_points
#check Skolem.ZeroList.pointTest_iff
#check Skolem.ZeroList.hasZero_iff
#check Skolem.ZeroList.leastZero_none_iff
#check Skolem.ZeroList.leastZero_some_iff
#check Skolem.ZeroList.countZeros_eq
#check Skolem.searchCutoff_le
#check Skolem.period_root
#check Skolem.detector_point_iff
#check Skolem.structural_theorem
#check Skolem.point_test_by_detector
#check Skolem.short_search_by_detector
#check Skolem.assemble_iff
#check Skolem.assemble_size
#check Skolem.tail_residues
#check Skolem.assemble_correct
#check Skolem.input_parameters_le
#check Skolem.full_zero_set
#check Skolem.zero_list_exists
#check Skolem.zero_list_queries

#print axioms Skolem.extendEnd_torsionProjector
#print axioms Skolem.CRTEquations.aeval_eq_primaryCRT
#print axioms Skolem.detectionRow_zero_iff
#print axioms Skolem.exists_detection_recurrence
#print axioms Skolem.distinct_root_count
#print axioms Skolem.torsionImage_center_finrank
#print axioms Skolem.torsion_companion_nilpotent
#print axioms Skolem.torsion_residue
#print axioms Skolem.torsion_entry_growth
#print axioms Skolem.torsion_short_zero_of_roots
#print axioms Skolem.mem_natRoots
#print axioms Skolem.remove_zero_roots
#print axioms Skolem.tail_parameters
#print axioms Skolem.structural_theorem
#print axioms Skolem.short_search_by_detector
#print axioms Skolem.full_zero_set
#print axioms Skolem.zero_list_exists
#print axioms Skolem.zero_list_queries

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`CompanionDiagonal, `PrimaryCRT, `RationalProjector, `CRTImplementation,
      `RowDetection, `TensorAnnihilator, `IntegerAnnihilator, `IntegerSquares,
      `DetectionRecurrence, `DistinctRoots, `CentreBaseChange, `BlockCentre,
      `ClassCount, `IntegerRoots, `TorsionResidue, `TorsionGrowth,
      `TorsionWitness, `ZeroRootTail, `TailParameters, `ZeroList,
      `ZeroQueries, `ImageAlgebra, `StructuralTheorem, `DetectorSearch,
      `ResidueLists, `TailBounds, `TailResidues, `FullZeroSet] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

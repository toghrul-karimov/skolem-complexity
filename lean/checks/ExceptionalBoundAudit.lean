import ExceptionalBound

/-! Inspect the constants and theorem statements in a fresh Lean process.
Audit every declaration from the seven modules, including private helpers. -/

#print Skolem.lrsMagnitude
#print Skolem.lrsSize
#print Skolem.lrsClasses
#print Skolem.z
#print Skolem.companionZ
#print Skolem.nu
#print Skolem.abcConstant
#print Skolem.weightBase
#print Skolem.cutoffR5
#print Skolem.cutoffC5
#print Skolem.cutoffH5
#print Skolem.cutoffF

#check Skolem.remove_coefficients_height
#check Skolem.lrs_classPower_pair_bound
#check Skolem.classBase_height
#check Skolem.classRatio_pow_eq
#check Skolem.index_le_classPower_height
#check Skolem.separationFactor_le_abcConstant
#check Skolem.coeff_and_remainders_le_weight
#check Skolem.mul_log_add_one_le
#check Skolem.index_le_log_cutoff
#check Skolem.cutoff_weight_eq
#check Skolem.cutoffH5_of_pair
#check Skolem.cutoffH5_le
#check Skolem.cutoffF_le
#check Skolem.cutoffF_le_power
#check Skolem.zero_of_all_classes
#check Skolem.exceptional_zero_le_H5
#check Skolem.zero_iff_all_classes_of_card_le_one
#check Skolem.zero_iff_all_classes_of_H5_lt
#check Skolem.zero_set_eq_prefix_union_simultaneous
#check Skolem.exceptional_zero_bound
#check Skolem.exceptional_zero_bound_companion

#print axioms Skolem.lrs_classPower_pair_bound
#print axioms Skolem.index_le_classPower_height
#print axioms Skolem.cutoffH5_of_pair
#print axioms Skolem.cutoffH5_le
#print axioms Skolem.cutoffF_le
#print axioms Skolem.cutoffF_le_power
#print axioms Skolem.exceptional_zero_le_H5
#print axioms Skolem.zero_iff_all_classes_of_card_le_one
#print axioms Skolem.zero_iff_all_classes_of_H5_lt
#print axioms Skolem.zero_set_eq_prefix_union_simultaneous
#print axioms Skolem.exceptional_zero_bound
#print axioms Skolem.exceptional_zero_bound_companion

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`CutoffDefs, `ClassPowerRatio, `ClassPowerHeight, `CutoffScalar,
      `CutoffGrowth, `ExceptionalCutoff, `ExceptionalBound] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

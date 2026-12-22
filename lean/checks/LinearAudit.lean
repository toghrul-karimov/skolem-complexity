import LinearZeroSet

/-!
Check the public statements and all declarations in the six modules,
including private auxiliary results.  The audit uses the same standard
axiom policy and Project 11 replay as RemainingAudit.

Run ./verify.sh from the repository root to reproduce these checks.
-/

#print Skolem.linearX
#print Skolem.linearBase
#print Skolem.linearR
#print Skolem.cutoffF
#print Skolem.fixedOrderFactor
#print Skolem.linearPrefix
#print Skolem.linearScan

#check Skolem.scaledCoeff_height_linear
#check Skolem.linear_radical_bound
#check Skolem.linear_classPower_pair_bound
#check Skolem.index_le_classPower_height_linear
#check Skolem.linear_cutoff_of_pair
#check Skolem.exceptional_zero_linear
#check Skolem.exceptional_zero_linear_companion
#check Skolem.exceptional_zero_fixed_order
#check Skolem.zero_iff_all_classes_after_linear
#check Skolem.full_zero_set_linear
#check Skolem.linearScan_le_fixed_order

#print axioms Skolem.scaledCoeff_height_linear
#print axioms Skolem.linear_radical_bound
#print axioms Skolem.linear_classPower_pair_bound
#print axioms Skolem.index_le_classPower_height_linear
#print axioms Skolem.linear_cutoff_of_pair
#print axioms Skolem.exceptional_zero_linear
#print axioms Skolem.exceptional_zero_linear_companion
#print axioms Skolem.exceptional_zero_fixed_order
#print axioms Skolem.zero_iff_all_classes_after_linear
#print axioms Skolem.full_zero_set_linear
#print axioms Skolem.linearScan_le_fixed_order

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`LinearCoefficient, `LinearPower, `LinearCutoff,
      `LinearWeight, `LinearExceptional, `LinearZeroSet] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

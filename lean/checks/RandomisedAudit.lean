import ModularAudit
import RandomisedZeroSet

/-! Inspect the full listing theorem and check all declarations in its
additional proof modules. ModularAudit checks the decision ingredients. -/

#print Skolem.ModularListing.full
#print Skolem.ModularListing.make
#print Skolem.ModularListing.Prepared
#print Skolem.ModularListing.Covers
#print Skolem.Circuit.screen
#print Skolem.Circuit.screenBudget
#print Skolem.ModularListing.output
#print Skolem.ModularListing.OneSided

#check Skolem.detectorBits_spec
#check Skolem.torsion_late_residue
#check Skolem.modular_late_progression
#check Skolem.modular_progression_moments_iff
#check Skolem.modular_finite_branch
#check Skolem.ModularListing.prepare
#check Skolem.ModularListing.Prepared.correct
#check Skolem.Circuit.screen_correct
#check Skolem.ModularListing.output_iff
#check Skolem.ModularListing.Covers.oneSided
#check Skolem.randomised_zero_set

#print axioms Skolem.detectorBits_spec
#print axioms Skolem.torsion_late_residue
#print axioms Skolem.modular_late_progression
#print axioms Skolem.modular_progression_moments_iff
#print axioms Skolem.modular_finite_branch
#print axioms Skolem.ModularListing.prepare
#print axioms Skolem.ModularListing.Prepared.correct
#print axioms Skolem.Circuit.screen_correct
#print axioms Skolem.ModularListing.output_iff
#print axioms Skolem.ModularListing.Covers.oneSided
#print axioms Skolem.randomised_zero_set

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`ModularLate, `ModularFiniteBranch, `ModularListing,
      `ModularBatch, `RandomisedZeroSet] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

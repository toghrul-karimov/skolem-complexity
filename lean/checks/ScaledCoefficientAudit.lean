import ScaledCoefficientHeight

/-!
Expose the initial matrix, normalisations and paper-facing theorems.
Reject unexpected axiom dependencies throughout the six proof modules.
-/

#print Skolem.RootColumns
#print Skolem.confluentMatrix
#print Skolem.lrsColumns
#print Skolem.delta
#print Skolem.deltaSq
#print Skolem.classBase
#print Skolem.classTerm
#print Skolem.scaledCoeff
#print Skolem.lrsSize
#check Skolem.confluent_sq_independent
#check Skolem.root_count_conjugate
#check Skolem.confluent_sq_integer
#check Skolem.genEigenspace_expansion
#check Skolem.lrs_confluent_expansion
#check Skolem.delta_ne_zero
#check Skolem.delta_sq_nonzero_integer
#check Skolem.replacedDelta_eq
#check Skolem.class_twist_torsion
#check Skolem.scaledCoeff_mul_pow
#check Skolem.scaledCoeff_eq_sum
#check Skolem.scaledCoeff_integral
#check Skolem.scaledCoeffInRing
#check Skolem.delta_norm_le
#check Skolem.replacedDelta_norm_le
#check Skolem.scaledCoeff_norm_le
#check Skolem.scaledCoeff_height
#check Skolem.scaledCoefficient_estimates

#print axioms Skolem.confluent_sq_independent
#print axioms Skolem.lrs_confluent_expansion
#print axioms Skolem.delta_sq_nonzero_integer
#print axioms Skolem.scaledCoeff_eq_sum
#print axioms Skolem.scaledCoeff_integral
#print axioms Skolem.scaledCoeffInRing
#print axioms Skolem.scaledCoeff_height
#print axioms Skolem.scaledCoefficient_estimates

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`ConfluentMatrix, `ConfluentExpansion, `LrsVandermonde,
              `ScaledCoefficient, `CoefficientHeight, `ScaledCoefficientHeight] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

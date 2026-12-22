import ExceptionalRadical

/-! Inspect the normalisation, selected terms and witness, and audit all declarations. -/

#print Arithmetic.Roth.Subspace.logRadical
#print Skolem.coeffHeightBound
#print Skolem.scaledTerm
#print Skolem.ClassSelection
#print Skolem.radicalWitness
#check Skolem.classBase_dvd_coeff
#check Skolem.scaled_local_unit
#check Skolem.finsum_log_absNorm_le
#check Skolem.log_norm_mul_prod_le
#check Skolem.radical_le_log_norm
#check Skolem.radical_bound_of_scaled
#check Skolem.scaledTerm_factor
#check Skolem.lrs_radical_bound
#check Skolem.lrs_abcWeight_le
#check Skolem.lrs_abc_pair_bound
#check Skolem.exists_minimal_subsum
#check Skolem.sum_scaledTerm
#check Skolem.exceptional_minimal_selection
#check Skolem.exceptional_zero_radical

#print axioms Skolem.classBase_dvd_coeff
#print axioms Skolem.radical_bound_of_scaled
#print axioms Skolem.lrs_radical_bound
#print axioms Skolem.lrs_abcWeight_le
#print axioms Skolem.lrs_abc_pair_bound
#print axioms Skolem.exceptional_minimal_selection
#print axioms Skolem.exceptional_zero_radical

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`ClassDivisibility, `RadicalNorm, `ScaledRadical, `LrsRadical, `ExceptionalRadical] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

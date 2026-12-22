import LrsDiscriminant

/-! Inspect the constants and all axiom dependencies in the discriminant proof. -/

#print Skolem.nu
#print Skolem.lrsMagnitude
#print Skolem.lrsSize
#check Skolem.nu_eq_log_add_one
#check Skolem.charRoot_integral
#check Skolem.charRoot_norm_le
#check Skolem.discr_eq_int_sq_mul
#check Skolem.norm_det_sq_le_of_entry_bound
#check Skolem.log_discr_le_of_basis
#check Skolem.exists_monomial_basis
#check Skolem.log_discr_le_of_generators
#check Skolem.classGenerator_adjoin
#check Skolem.classGenerator_norm_le
#check Skolem.classField_log_discr_le
#check Skolem.lrs_log_discr_le_of_coeff_bound
#check Skolem.lrs_log_discr_le_order
#check Skolem.lrs_log_discr_le_linear
#check Skolem.lrs_log_discr_le

#print axioms Skolem.log_discr_le_of_basis
#print axioms Skolem.log_discr_le_of_generators
#print axioms Skolem.classField_log_discr_le
#print axioms Skolem.lrs_log_discr_le_of_coeff_bound
#print axioms Skolem.lrs_log_discr_le_order
#print axioms Skolem.lrs_log_discr_le_linear
#print axioms Skolem.lrs_log_discr_le

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`BasisDiscriminant, `GeneratorDiscriminant, `ClassDiscriminant,
              `RecurrenceBounds, `LrsDiscriminant] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

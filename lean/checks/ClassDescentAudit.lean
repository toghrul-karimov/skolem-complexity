import CompanionDescent
import ClassHeight

/-!
Report the paper-facing statements and check the transitive axiom dependencies
of every declaration in the new modules, including private helpers.
-/

#check Skolem.samePower_iff_isOfFinOrder_div
#check Skolem.fixing_classField_iff
#check Skolem.classProduct_degree_le
#check Skolem.classField_finrank_le
#check Skolem.mem_classField_iff
#check Skolem.exists_primary_components
#check Skolem.classProjector_on_primary
#check Skolem.components_equivariant
#check Skolem.mem_lrsRootClass
#check Skolem.lrsComponent_mem
#check Skolem.sum_z
#check Skolem.z_eq_projector
#check Skolem.z_eq_expansion
#check Skolem.classField_descent
#check Skolem.aeval_tupleSucc_charPoly
#check Skolem.tupleSucc_pow_initial
#check Skolem.z_eq_companion
#check Skolem.companion_descent
#check Skolem.classRatio_nontorsion
#check Skolem.lrsClassRatio_height

#print axioms Skolem.classProduct_degree_le
#print axioms Skolem.lrsClassField_finrank_le
#print axioms Skolem.z_mem
#print axioms Skolem.classField_descent
#print axioms Skolem.z_eq_projector
#print axioms Skolem.z_eq_expansion
#print axioms Skolem.companion_descent
#print axioms Skolem.lrsClassRatio_height

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`ClassField, `PrimaryComponents, `ClassDescent, `CompanionDescent, `ClassHeight] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

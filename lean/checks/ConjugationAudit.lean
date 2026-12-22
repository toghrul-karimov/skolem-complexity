import ConjugationSpectrum

/-! Inspect the conjugation action, its restriction and its scalar extension.
Check every declaration of all six new modules, including private helpers. -/

#print Skolem.primaryProjector
#print Skolem.lrsPolynomial
#print Skolem.lrsRoots
#check Skolem.primaryProjector_sum
#check Skolem.primaryProjector_mem
#check Skolem.primaryProjector_commute_of_commute
#check Skolem.primaryProjector_commute
#check Skolem.primaryProjector_pow_sub
#check Skolem.primaryProjector_mul_pow_sub
#check Skolem.primaryProjector_on_primary
#check Skolem.primaryProjector_idempotent
#check Skolem.primaryProjector_orthogonal
#print Skolem.conjugation
#check Skolem.conjugation_apply
#check Skolem.conjugation_pow_sub_apply_eq_zero
#check Skolem.sum_primary_blocks
#print Skolem.primaryBlock
#check Skolem.mem_primaryBlock
#check Skolem.primaryBlock_ne_bot
#check Skolem.conjugation_primary_block
#check Skolem.primaryBlock_invariant
#check Skolem.primaryBlock_le_genEigenspace
#print Skolem.primaryBlockAction
#check Skolem.primaryBlockAction_genEigenspace_eq_top
#check Skolem.primaryBlockAction_pow_sub
#check Skolem.primaryBlockAction_hasEigenvalue_iff
#print Skolem.companionOp
#check Skolem.companionOp_isUnit
#print Skolem.companionInv
#check Skolem.companionOp_mul_inv
#check Skolem.companionInv_mul_op
#print Skolem.extendEnd
#check Skolem.toMatrix_extendEnd
#check Skolem.extendEnd_injective
#check Skolem.isBaseChange_extendEnd
#check Skolem.span_extendEnd
#check Skolem.extendEnd_companionOp
#check Skolem.extendEnd_companionInv
#check Skolem.extendEnd_companion_conj
#print Skolem.companionConjugation
#check Skolem.extendEnd_companionConjugation
#check Skolem.companionConjugation_baseChange
#check Skolem.companionOp_hasEigenvector
#print Skolem.companionPrimary
#print Skolem.companionBlock
#check Skolem.mem_companionBlock
#check Skolem.companionBlock_ne_bot
#check Skolem.companionBlock_invariant
#print Skolem.companionBlockAction
#check Skolem.companion_block_pow_sub
#check Skolem.companion_block_spectrum
#check Skolem.mem_conjugation_maxGenEigenspace_iff
#check Skolem.quotient_of_conjugation_hasEigenvalue
#check Skolem.companionConjugation_charpoly
#check Skolem.sum_companion_blocks
#check Skolem.mem_companionConjugation_maxGenEigenspace_iff
#check Skolem.companionConjugation_hasEigenvalue_iff
#check Skolem.isRoot_companionConjugation_charpoly_iff
#check Skolem.companionConjugation_charpoly_splits

#print axioms Skolem.conjugation_pow_sub_apply_eq_zero
#print axioms Skolem.primaryBlockAction_pow_sub
#print axioms Skolem.primaryBlockAction_hasEigenvalue_iff
#print axioms Skolem.companionConjugation_baseChange
#print axioms Skolem.companionBlock_ne_bot
#print axioms Skolem.companionBlock_invariant
#print axioms Skolem.companion_block_pow_sub
#print axioms Skolem.companion_block_spectrum
#print axioms Skolem.mem_companionConjugation_maxGenEigenspace_iff
#print axioms Skolem.companionConjugation_hasEigenvalue_iff
#print axioms Skolem.isRoot_companionConjugation_charpoly_iff
#print axioms Skolem.companionConjugation_charpoly_splits

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in [`PrimaryProjector, `ConjugationPower, `ConjugationBlock,
      `CompanionExtension, `CompanionBlock, `ConjugationSpectrum] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
    logInfo m!"Axiom check passed for {mod} (declaration count {names.size})"

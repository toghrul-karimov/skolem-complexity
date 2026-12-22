import ClassDescentAudit
import ConjugationAudit
import DiscriminantAudit
import ExceptionalBoundAudit
import HeightSeparationAudit
import LinearAudit
import ModularAudit
import RadicalAudit
import RandomisedAudit
import RemainingAudit
import ScaledCoefficientAudit
import TorsionAudit
import WeakAbcAudit
import HeightSeparationAbc

/-!
# Verification of the main results

The order of these checks follows Sec. 7 of the paper. All declarations from
the local proof modules are checked below, including private auxiliary results.
The imported Project 11 proof is separately replayed in the Lean kernel.
-/

#check Skolem.weakManyTermAbcSkolem
#check Skolem.exceptional_zero_linear
#check Skolem.linearScan_le_fixed_order
#check Skolem.exists_detection_recurrence
#check Skolem.torsionImage_center_finrank
#check Skolem.full_zero_set_linear
#check Skolem.point_test_by_detector_linear
#check Skolem.torsion_residue_witness
#check Skolem.torsion_late_residue
#check Skolem.modular_horizon
#check Skolem.modular_late_progression
#check Skolem.modular_finite_branch
#check Skolem.Circuit.screen_correct
#check Skolem.randomised_zero_set

#print axioms Skolem.weakManyTermAbcSkolem
#print axioms Skolem.exceptional_zero_linear
#print axioms Skolem.linearScan_le_fixed_order
#print axioms Skolem.exists_detection_recurrence
#print axioms Skolem.torsionImage_center_finrank
#print axioms Skolem.full_zero_set_linear
#print axioms Skolem.point_test_by_detector_linear
#print axioms Skolem.torsion_residue_witness
#print axioms Skolem.torsion_late_residue
#print axioms Skolem.modular_horizon
#print axioms Skolem.modular_late_progression
#print axioms Skolem.modular_finite_branch
#print axioms Skolem.Circuit.screen_correct
#print axioms Skolem.randomised_zero_set

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let modules : List Name := [
    `BasisDiscriminant, `BlockCentre, `CRTImplementation, `CentreBaseChange, `ClassCount,
    `ClassDescent, `ClassDiscriminant, `ClassDivisibility, `ClassField, `ClassHeight,
    `ClassPowerHeight, `ClassPowerRatio, `CoefficientHeight, `CompanionBlock,
    `CompanionDescent, `CompanionDiagonal, `CompanionExtension, `ConfluentExpansion,
    `ConfluentMatrix, `ConjugationBlock, `ConjugationPower, `ConjugationSpectrum,
    `ConjugationTorsion, `CutoffDefs, `CutoffGrowth, `CutoffScalar, `DetectionRecurrence,
    `DetectorSearch, `DiscriminantAbc, `DistinctRoots, `ExceptionalBound, `ExceptionalCutoff,
    `ExceptionalRadical, `FullZeroSet, `GeneratorDiscriminant, `HeightSeparation,
    `HeightSeparationAbc, `ImageAlgebra, `IntegerAnnihilator, `IntegerRoots, `IntegerSquares,
    `LinearCoefficient, `LinearCutoff, `LinearExceptional, `LinearPower, `LinearWeight,
    `LinearZeroSet, `LrsDiscriminant, `LrsRadical, `LrsVandermonde, `ModularBatch,
    `ModularCircuit, `ModularCompanion, `ModularDigits, `ModularError, `ModularFiniteBranch,
    `ModularHorizon, `ModularLRS, `ModularLate, `ModularListing, `ModularMatrix,
    `ModularPrimes, `ModularSearch, `ModularSeries, `ModularSkolem, `ModularTest,
    `ModularValuation, `PrimaryCRT, `PrimaryComponents, `PrimaryProjector, `RadicalNorm,
    `RandomisedZeroSet, `RationalProjector, `RecurrenceBounds, `ResidueLists,
    `RootQuotientBounds, `RootQuotientDegree, `RowDetection, `ScaledCoefficient,
    `ScaledCoefficientHeight, `ScaledRadical, `SharpAlternative, `StructuralTheorem,
    `TailBounds, `TailParameters, `TailResidues, `TensorAnnihilator, `TorsionGrowth,
    `TorsionOrder, `TorsionPeriod, `TorsionResidue, `TorsionWitness, `TotientBound, `WeakAbc,
    `WeakManyTermAbc, `ZeroList, `ZeroQueries, `ZeroRootTail ]
  let mut total := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for n in names do
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    total := total + names.size
  logInfo m!"Axiom check passed for {total} declarations in {modules.length} local proof modules."

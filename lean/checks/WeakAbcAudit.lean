import WeakManyTermAbc

/-! Inspect the constants and all public proof dependencies in a fresh process. -/

#print Arithmetic.Roth.Subspace.singleBound
#print Arithmetic.Roth.Subspace.logRadical
#print Arithmetic.Roth.Subspace.NoVanishingSubsum
#print Skolem.abcWeight
#print Skolem.abcConstant
#check Skolem.weakManyTermAbc
#check Skolem.weakManyTermAbcProjective
#check Skolem.weakManyTermAbcSkolem
#check Skolem.abcConstant_le_double_exp
#check Skolem.weakManyTermAbcDoubleExp

#print axioms ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial.skolemStructuredAlternative
#print axioms Skolem.weakManyTermAbc
#print axioms Skolem.weakManyTermAbcProjective
#print axioms Skolem.weakManyTermAbcSkolem
#print axioms Skolem.abcConstant_le_double_exp
#print axioms Skolem.weakManyTermAbcDoubleExp

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  for n in [``ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial.skolemStructuredAlternative,
            ``Skolem.weakManyTermAbc, ``Skolem.weakManyTermAbcProjective,
            ``Skolem.weakManyTermAbcSkolem, ``Skolem.abcConstant_le_double_exp,
            ``Skolem.weakManyTermAbcDoubleExp] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"

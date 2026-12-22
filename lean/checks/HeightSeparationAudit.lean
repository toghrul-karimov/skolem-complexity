import HeightSeparation

/-! Inspect the mathematical statements and fail on unexpected proof dependencies. -/

#check Skolem.card_small_height_le
#check Skolem.log_two_le_mul_logHeight
#check Skolem.heightSeparationLogTwo
#check Skolem.heightSeparation
#check Skolem.heightSeparationOfNeZero
#check Skolem.index_le_scaled_height_pow

#print axioms Skolem.card_small_height_le
#print axioms Skolem.log_two_le_mul_logHeight
#print axioms Skolem.heightSeparationLogTwo
#print axioms Skolem.heightSeparation
#print axioms Skolem.heightSeparationOfNeZero
#print axioms Skolem.index_le_scaled_height_pow

open Lean in
run_cmd do
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  for n in [``Skolem.card_small_height_le, ``Skolem.log_two_le_mul_logHeight,
            ``Skolem.heightSeparationLogTwo, ``Skolem.heightSeparation,
            ``Skolem.heightSeparationOfNeZero, ``Skolem.index_le_scaled_height_pow] do
    for a in ← collectAxioms n do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"

import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.EffectiveSubspace

/-!
Project 11, readable revision 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14.
Adapted from the proofs of arithmeticRoth_42,
arithmeticAux and arithmeticAuxHclosureHcount by Alpöge, Anonymous and Claude.
Keep the structured alternative before listHeightUnfold_2 extracts a small normal.
-/

namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open AbcPolynomialMethod E E.LamIdentityAbcStatementCondition

theorem skolemStructuredAlternative : NumberFieldFinrankCondition_261 singleBound := by
  have hH := logDiscrArithmetic (arithmeticInProof_39
    (hclosureHcount (mulPosPowPos expInProof_90)) (unfoldCastPos wittVectorTeichmuller_10))
  have hG := lamLogDiscr explicitBounds_109 kappa34 (kappa33 kappa32) hH lamLog_3
    explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv
  have hA : NumberFieldFinrankCondition_261 (matrixBlockSize explicitBounds_109 kappa34
      (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) :=
    submoduleZMod_72 _ kappa34 (kappa35 kappa34) (fun _ _ d => d) kappa36
      infMatrixIsUnit lamLog_3 normLePadicAlgCl dGt logDiscr_8 hG
  intro n R d t hn K _ _ hd L T f g hf x hx hsmall hlarge
  exact hA n R d t hn K hd L T f g hf x hx hsmall
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (singleBoundBound hn))
      (zero_le_one.trans (heightLogHeight_2.2.2.2.2.2.2.1 K n R L T).2.2.2)) hlarge)

#print axioms skolemStructuredAlternative
end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial

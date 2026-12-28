module

public import OAI.NumberTheory.DirichletL.Moments.FirstExceptionalPrefactor
public import OAI.NumberTheory.DirichletL.Moments.FirstNonexceptionalPrefactor

public section

namespace OAI.SevenEighths.CenteredMomentFirstExceptionalPrefactor

open ActualEisensteinCubic ConcretePrimeRowBridge CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentFirstScale IdealMobiusDivisorSum

local notation "O"=>ActualEisensteinCubic.O

variable (C D : Ideal O)

lemma commonPart_of_equal_support(hC:C≠0)
    (hCD:primeSupport C=primeSupport D):commonPart C D=C := (show commonPart C D=commonPart C C by simp only [commonPart,commonSupport,←hCD]).trans (commonPart_self C hC)

lemma nominal_equal_support (E)(hC:C≠0)(hD:D≠0)
    (hCD:primeSupport C=primeSupport D)(K V):
    firstNominalScale C D E K V=
      E.absNorm *(Ideal.span {activeConductor C D}).absNorm*V^2/
        (K* C.absNorm *D.absNorm) := by
  rw [firstNominalScale,commonPart_of_equal_support C D hC hCD,
    commonPart_of_equal_support D C hD hCD.symm]

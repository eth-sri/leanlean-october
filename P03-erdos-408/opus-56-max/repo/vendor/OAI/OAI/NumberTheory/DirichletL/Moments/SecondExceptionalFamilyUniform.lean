module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalFamilyUniform

open HeckeFamily CenteredMomentSecondHeightFamily CenteredMomentSecondRadicalBudget CenteredMomentSecondExceptionalFamily

def fixedExpandedCost  :=
  1296*(fixedFactor:ℝ)*(Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm

theorem expandedFactor_real (η) :
    expandedFactor η =fixedExpandedCost* η.modulus.absNorm := by
  unfold expandedFactor fixedExpandedCost
  push_cast
  ring

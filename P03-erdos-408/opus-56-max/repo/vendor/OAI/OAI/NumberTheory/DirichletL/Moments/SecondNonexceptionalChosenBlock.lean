module

public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptionalPhysical
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFamily
public import OAI.NumberTheory.DirichletL.Moments.SecondEnergySplit
public import OAI.NumberTheory.DirichletL.Moments.SecondDyadicRowSupport
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplificationChoice
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic
public import OAI.NumberTheory.DirichletL.Moments.SecondSupportedChildren
public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalCost
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalAmplitudePair

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondNonexceptionalChosenBlock

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentRestrictedEnergy CenteredMomentSectorLocalization RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

open CenteredMomentRadialEligibleEnergy CenteredMomentSecondOriginalChildren CenteredMomentSecondHeightFamily CenteredMomentSecondExceptionalFamily CenteredMomentFirstAmplificationChoice

def canonicalRadial (τ)(Q:Ideal O)(n:Fin 4→ℤ) :=
  sourceRadial (fun z=>z≠0 ∧ ¬CenteredExceptionalProfile.FixedInducingRow τ Q fixedBadMask 1 z)
    ballProfile (dyadicScale (n 1)) (dyadicScale_pos _) (fun _z=>ballProfile_nonneg _)

lemma sourceRadial_eq_canonical {η }{C D:Ideal O}{hC:Supported C}{hD:Supported D}
    {U }{τ }
    (h:Family η C D hC hD U τ)(χ)(Q)(m:O)
    (hm:m≠0)(hml:ConcretePrimeRowBridge.goodLambda∣m)(hm2:(2:O)∣m)(n):
    sourceRadial (nonexceptional η χ Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U))
      ballProfile (dyadicScale (n 1)) (dyadicScale_pos _) (fun _z=>ballProfile_nonneg _)=
      canonicalRadial (τ χ) Q n :=by
  simp only [canonicalRadial,by
      funext z
      exact propext (h.nonexceptional_iff χ Q m z hm hml hm2)]

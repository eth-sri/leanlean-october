module

public import OAI.NumberTheory.DirichletL.Moments.FirstExceptionalPaidScales
public import OAI.NumberTheory.DirichletL.Moments.FirstCanonicalAllowance

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstMixedAllowance

open CenteredMomentCompleteCommon CenteredMomentCanonicalFirst

local notation "O"=>ActualEisensteinCubic.O

def allowance (C D)(Z) :=
  max (3*Real.logb Z C.absNorm -5*Real.logb Z D.absNorm -
    Real.logb Z ((Ideal.span {activeConductor C D}).absNorm)) 0/6

def extractedAllowance (I J)(Z) :=
  max (3*Real.logb Z ((commonPart I J).absNorm)-
    5*Real.logb Z ((commonPart J I).absNorm)-
    Real.logb Z ((Ideal.span {activeConductor I J}).absNorm)) 0/6

lemma allowance_nonneg (C D)(Z):0≤allowance C D Z :=by
  unfold allowance;positivity

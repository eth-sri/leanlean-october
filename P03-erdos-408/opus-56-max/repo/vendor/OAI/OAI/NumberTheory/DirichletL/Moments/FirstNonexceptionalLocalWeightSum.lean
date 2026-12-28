module

public import OAI.NumberTheory.DirichletL.Moments.FirstNonexceptionalFixedWeightSum
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalDyadicCountSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstNonexceptionalLocalWeightSum

open ActualEisensteinCubic HeckeFamily CenteredMomentFirstNonexceptionalWeightSum CenteredMomentCommonRadialData CenteredMomentCanonicalFirst CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentExceptionalAmplitudePair

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

def localRadius (s:Input ι)(R seed)(K Z ξ)
    (p:Labels s R seed)(E:Finset (CommonIndex p.val.1 p.val.2)) :=
  frequencyRadius (firstNominalScale p.val.1 p.val.2 (∏P∈E,P.val) K (volume s.toData)) Z ξ

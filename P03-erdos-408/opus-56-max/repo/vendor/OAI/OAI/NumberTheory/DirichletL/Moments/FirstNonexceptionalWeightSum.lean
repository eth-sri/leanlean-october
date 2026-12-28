module

public import OAI.NumberTheory.DirichletL.Moments.FirstNonexceptionalPrefactor
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalDyadicCount

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstNonexceptionalWeightSum

open CenteredMomentCommonRadialData CenteredMomentSecondBlockAggregate CenteredMomentSourceMass

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

abbrev Labels (s:Input ι)(R seed):=
  ActiveLabel (finiteColumns (Fintype.piFinset s.pools))
    (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)

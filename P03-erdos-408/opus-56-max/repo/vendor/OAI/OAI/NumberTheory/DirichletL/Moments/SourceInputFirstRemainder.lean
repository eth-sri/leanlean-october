module

public import OAI.NumberTheory.DirichletL.Moments.SourceInputZeroUniform
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailNatural

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceInputFirstRemainder

variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

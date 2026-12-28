module

public import OAI.NumberTheory.DirichletL.Moments.SourceInputTailUniform
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstTailUniform
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceInputFirstSectorTail

variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

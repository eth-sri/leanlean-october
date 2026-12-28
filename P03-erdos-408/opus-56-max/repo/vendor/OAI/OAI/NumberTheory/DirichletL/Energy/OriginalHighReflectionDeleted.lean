module

public import OAI.NumberTheory.DirichletL.Energy.OriginalHighReflectionGeometry
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowReflectionError
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowDirect

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyOriginalHighReflectionDeleted

local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

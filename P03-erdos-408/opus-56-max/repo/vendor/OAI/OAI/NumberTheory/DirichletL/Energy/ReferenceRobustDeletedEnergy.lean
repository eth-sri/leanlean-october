module

public import OAI.NumberTheory.DirichletL.Energy.DeletedRobustGeometry
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowReflectionError
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowDirect

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceRobustDeletedEnergy

local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowMoments
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowWindow
public import OAI.NumberTheory.DirichletL.Energy.ReferenceHomogeneous

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceLowReflection

local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

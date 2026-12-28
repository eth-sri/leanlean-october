module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowChild
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowControl

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceLowMoments

local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

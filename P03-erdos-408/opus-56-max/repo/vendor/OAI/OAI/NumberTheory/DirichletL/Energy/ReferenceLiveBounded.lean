module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceRobustBounded

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceLiveBounded

local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

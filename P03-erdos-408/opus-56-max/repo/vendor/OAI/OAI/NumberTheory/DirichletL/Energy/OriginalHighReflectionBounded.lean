module

public import OAI.NumberTheory.DirichletL.Energy.OriginalHighReflectionOriginal
public import OAI.NumberTheory.DirichletL.Energy.StageReserveBounded
public import OAI.NumberTheory.DirichletL.Energy.ReferenceProfileBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyOriginalHighReflectionBounded

local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

module

public import OAI.NumberTheory.DirichletL.Energy.PositiveHighSource
public import OAI.NumberTheory.DirichletL.Energy.NaturalInputMatches
public import OAI.NumberTheory.DirichletL.Energy.OriginalHighReflectionSymmetric
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLiveBounded
public import OAI.NumberTheory.DirichletL.Energy.FixedRadialReduction
public import OAI.NumberTheory.DirichletL.Energy.PhysicalEntry

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyPositiveHighSourceBounded

local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

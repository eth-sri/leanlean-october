module

public import OAI.NumberTheory.DirichletL.Energy.OriginalHighReflectionSymmetricBounded
public import OAI.NumberTheory.DirichletL.Energy.PositiveHighAssembly
public import OAI.NumberTheory.DirichletL.Energy.PositiveHighSourceBounded

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyPositiveHighAssemblyBounded

local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

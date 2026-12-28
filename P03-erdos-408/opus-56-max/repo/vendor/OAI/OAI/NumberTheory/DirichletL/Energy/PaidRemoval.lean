module

public import OAI.NumberTheory.DirichletL.Energy.PaidBands

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyPaidRemoval

local notation "O" => HeckeFamily.O

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

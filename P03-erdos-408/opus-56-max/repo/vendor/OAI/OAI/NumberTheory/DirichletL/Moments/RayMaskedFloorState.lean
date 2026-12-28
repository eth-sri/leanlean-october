module

public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloor
public import OAI.NumberTheory.DirichletL.Energy.State

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRayMaskedFloor

local notation "O" => HeckeFamily.O

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

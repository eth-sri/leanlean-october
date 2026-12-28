module

public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloorShared
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalControl
public import OAI.NumberTheory.DirichletL.Moments.InductionEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentRayMaskedFloor

local notation "O" => HeckeFamily.O

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

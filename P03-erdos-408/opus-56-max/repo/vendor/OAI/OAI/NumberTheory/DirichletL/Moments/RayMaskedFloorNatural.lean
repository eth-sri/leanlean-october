module

public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloorSlots
public import OAI.NumberTheory.DirichletL.Moments.PlainPositiveEnergy
public import OAI.NumberTheory.DirichletL.Moments.AllocatedNaturalRadial

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentRayMaskedFloor

local notation "O" => HeckeFamily.O

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

module

public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceNaturalPrime

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentNaturalFixedRaySource

open HeckeFamily

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

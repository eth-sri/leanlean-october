module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorClass

@[expose] public noncomputable section

namespace OAI

open Set

namespace SevenEighths.ProbeHighRowFamily

local notation "O" => HeckeFamily.O

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

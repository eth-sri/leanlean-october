module

public import OAI.NumberTheory.DirichletL.Detector.DetectorBatch
public import OAI.NumberTheory.DirichletL.PrimeRows.CubeSupportedWitness

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

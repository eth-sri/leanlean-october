module

public import OAI.NumberTheory.DirichletL.Detector.Physical
public import OAI.NumberTheory.DirichletL.Descent.Completion

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open ProbeRow CanonicalRowCompletion CanonicalQuadraticSieve InitialMeanSquare

local notation "O" => ActualEisensteinCubic.O

def physicalRowBase (η) (Xi : O→*ℂ)
    (s : O) (hs : Supported (Ideal.span {s}))  :=
  targetMonoid η*conjugateMonoid Xi*reciprocityPhaseMonoid s hs

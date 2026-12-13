module

public import OAI.NumberTheory.DirichletL.Detector.Physical
public import OAI.NumberTheory.DirichletL.Descent.Completion

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ProbeRow CanonicalRowCompletion CanonicalQuadraticSieve InitialMeanSquare

def physicalRowBase (η : HeckeFamily.Character) (Xi : Eis→*ℂ)
    (s : Eis) (hs : Supported ⟮s⟯) : Eis→*ℂ :=
  targetMonoid η*conjugateMonoid Xi*reciprocityPhaseMonoid s hs

end OAI.SevenEighths.ProbePhysical

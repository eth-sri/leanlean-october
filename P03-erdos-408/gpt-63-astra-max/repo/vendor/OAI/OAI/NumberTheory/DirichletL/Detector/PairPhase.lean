module

public import OAI.NumberTheory.DirichletL.Detector.PhasePowers

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhase
open ActualEisensteinCubic CanonicalRowCompletion

def sexticPair (p q : Eis) : ℂ :=
  idealRowHom q ⟮p⟯ * idealRowHom p ⟮q⟯

end OAI.SevenEighths.ProbePhase

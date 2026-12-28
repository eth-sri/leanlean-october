module

public import OAI.NumberTheory.DirichletL.Moments.ActualLiveSlotRemoval

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentLiveCapacity

def excess {ι } (J) (w:ι→ℝ) (n₁ n₂ M κ)  :=
  max (n₁+n₂+6*κ* ∑i∈J,w i -M) 0

module

public import OAI.NumberTheory.DirichletL.Descent.FirstNominal
public import OAI.NumberTheory.DirichletL.Descent.ProfileIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

def firstRelativeLog (q s : Fin 9 → ℝ) (i)  := Real.log (q i/s i)

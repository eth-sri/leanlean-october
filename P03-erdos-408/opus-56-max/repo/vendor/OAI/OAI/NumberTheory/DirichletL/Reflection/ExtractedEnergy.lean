module

public import OAI.NumberTheory.DirichletL.Reflection.ExtractedRow

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

def extractedDualScale (D : Ideal Eis) (Y)  := max 1 (Y/(Ideal.absNorm D:ℝ))

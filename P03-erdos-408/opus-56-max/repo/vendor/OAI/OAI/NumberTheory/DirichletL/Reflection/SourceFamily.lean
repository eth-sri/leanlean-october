module

public import OAI.NumberTheory.DirichletL.Reflection.ActualExtractedEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

def SourcePair (rows Pset : Finset (Ideal Eis)) :=
  {x : rows × Pset // IsCoprime x.1.val x.2.val}

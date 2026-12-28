module

public import OAI.NumberTheory.DirichletL.Detector.GramMobiusLattice
public import OAI.NumberTheory.DirichletL.Detector.GramNonexceptionalBlock

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open ConcreteTraceCRT

local notation "O" => ActualEisensteinCubic.O

def frequencyScale (C : SupportedIdeal) (k : O) (Y Q)  :=
  Ideal.absNorm C.val *‖eisEmbedding k‖^2/(Y^2/Q)

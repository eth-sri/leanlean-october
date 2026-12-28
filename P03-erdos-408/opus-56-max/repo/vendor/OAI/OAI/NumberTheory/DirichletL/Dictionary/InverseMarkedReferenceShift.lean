module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawInitialGates
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedPadding

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference

open HeckeInverseAmplification

local notation "O"=>HeckeFamily.O

def shiftedExponent (_data:RowData)(U r)(j:Ideal O)  :=
  r-Real.logb U j.absNorm

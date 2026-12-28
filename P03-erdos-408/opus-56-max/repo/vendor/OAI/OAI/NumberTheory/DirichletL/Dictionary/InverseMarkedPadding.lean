module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawRadial
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawFiberSource
public import OAI.NumberTheory.DirichletL.Descent.Basic

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.DetectorDictionaryInverseMarkedPadding

def radialMajorant  :=
  Classical.choose DetectorDictionaryInverseRawRadial.exists_raw_radial_majorant

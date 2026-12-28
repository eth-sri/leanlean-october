module

public import OAI.NumberTheory.DirichletL.Hecke.BoundaryIntegration
public import OAI.NumberTheory.DirichletL.Hecke.Origin
public import OAI.NumberTheory.DirichletL.IdealLogDerivative

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeLogDerivative

open HeckeFamily

def coeff (χ)  := IdealLogDerivative.coeff (idealCoeff χ)

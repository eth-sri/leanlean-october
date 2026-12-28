module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedUnramified
public import OAI.NumberTheory.DirichletL.Detector.HighRowsRegion

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open CompletedGauss ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

def actualUnramifiedSelected (eta) (p u)
    [(Ideal.span {p}:Ideal O).IsMaximal] (hg : goodLambda∉Ideal.span {p}) (x w z)  :=
  unramifiedSelected (Ideal.absNorm (Ideal.span {p})) (actualAPhase eta p)
    (HeckeFamily.elementCoeff eta p)
    (actualSextic (Ideal.span {p}) hg (Ideal.Quotient.mk _ u)) x w z

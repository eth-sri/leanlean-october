module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsFiniteBounds

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal] (hg : goodLambda∉Ideal.span {p})

def ramifiedClosed (eta a rho x w z : ℂ) (j)  :=
  1+(1-coordV (Ideal.absNorm (Ideal.span {p})) z)*
    rowClosedMarked p hp hg eta a (Ideal.absNorm (Ideal.span {p}) ^(-x))
      (Ideal.absNorm (Ideal.span {p}) ^(-w)) (coordV (Ideal.absNorm (Ideal.span {p})) z) rho j

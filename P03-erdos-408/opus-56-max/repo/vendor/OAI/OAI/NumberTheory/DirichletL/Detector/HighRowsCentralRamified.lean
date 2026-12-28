module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralBase
public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralEntry
public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedRamified

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal] (hg : goodLambda∉Ideal.span {p})

def ramifiedStrictSelected (eta a rho x w z : ℂ) (j)  :=
  star eta* Ideal.absNorm (Ideal.span {p}) ^x*(1-coordV (Ideal.absNorm (Ideal.span {p})) z)*
    (rowMarkedTerm p hp hg eta a (Ideal.absNorm (Ideal.span {p}) ^(-x))
      (Ideal.absNorm (Ideal.span {p}) ^(-w)) (coordV (Ideal.absNorm (Ideal.span {p})) z) rho j 1 0 1 0 /
      (1-evenRatio (Ideal.absNorm (Ideal.span {p})) a (Ideal.absNorm (Ideal.span {p}) ^(-x))
        (coordV (Ideal.absNorm (Ideal.span {p})) z)))

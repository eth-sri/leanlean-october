module

public import OAI.NumberTheory.DirichletL.Detector.MarkedLocal

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss ProbeEuler

def idealMarkedClosed (η) (P : PrimeIdeal) (x w z)  :=
  let Q : ℝ := Ideal.absNorm P.val
  let R := coordR Q (actualAPhase η (primaryGenerator P.val)) x z
  markedFactor R (coordV Q z) Q ⁻¹ (coordK Q (HeckeFamily.idealCoeff η P.val) x w)
    (-coordD Q (HeckeFamily.idealCoeff η P.val) 1 x+coordW Q 1 w*R) 1

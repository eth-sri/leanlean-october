module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedCancellation
public import OAI.NumberTheory.DirichletL.Detector.HighRowsFirstRegion

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

def unramifiedMarked (Q) (A eta v x w z)  :=
  markedFactor (coordR Q A x z) (coordV Q z) Q ⁻¹ (coordK Q eta x w)
    (-coordD Q eta v x+coordW Q v w*coordR Q A x z) 1

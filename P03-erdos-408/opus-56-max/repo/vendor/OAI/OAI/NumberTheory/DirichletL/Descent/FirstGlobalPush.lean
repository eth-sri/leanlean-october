module

public import OAI.NumberTheory.DirichletL.Descent.FirstActualSecondEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic

variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]

def firstGlobalRetainedSource (p) (outer:Finset κ)
    (labels:κ→Finset (Ideal Eis)) (cube:κ→CubeCoordinates ι) (Y) :=
  outer.sigma (fun k=>firstRetainedSource p (labels k) (cube k) Y)

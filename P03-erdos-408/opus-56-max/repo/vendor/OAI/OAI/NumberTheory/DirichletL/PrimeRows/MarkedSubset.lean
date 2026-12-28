module

public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedNormalization
public import OAI.NumberTheory.DirichletL.Detector.TuplePrime

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

def spectralCompensatedRow (S : Finset (Ideal O)) (T : Finset PrimeIdeal)
    (η : Character) (u : O) (x w z : ℂ) (B q : PrimeIdeal→ℂ) : ℂ :=
  ∑J∈T.powerset,(-1:ℂ)^J.card*(∏P∈J,q P)*(∏P∈T\J,B P)*
    markedIdealHighSeries S (∏P∈T\J,P.val) η u x w z

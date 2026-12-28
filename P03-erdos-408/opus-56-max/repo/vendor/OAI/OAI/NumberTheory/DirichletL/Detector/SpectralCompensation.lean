module

public import OAI.NumberTheory.DirichletL.Detector.MarkedProduct
public import OAI.NumberTheory.DirichletL.Detector.MarkedRational
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

def spectralCompensatedHigh (S) (T)
    (η) (x w z) (B q : PrimeIdeal→ℂ)  :=
  ∑J∈T.powerset,(-1)^J.card*(∏P∈J,q P)*(∏P∈T\J,B P)*
    markedIdealHighSeries S (∏P∈T\J,P.val) η 1 x w z

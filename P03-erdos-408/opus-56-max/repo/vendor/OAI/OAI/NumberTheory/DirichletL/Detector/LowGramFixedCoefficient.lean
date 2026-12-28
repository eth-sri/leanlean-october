module

public import OAI.NumberTheory.DirichletL.Detector.LowGramArithmetic

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (S : Finset Id) (hS : ∀P∈S,P.IsMaximal)

def gramFixedModulus  :=
  Ideal.span {(calibrationForSet S hS).generator}*
    calibrationRowModulus (calibrationForSet S hS) (calibrationForSet S hS).generator (calibrationLowData S hS) *
      Ideal.span { 4 }

def gramCoefficientExtension (σ) (n)  :=
  if physicalRay n=σ then (calibrationForSet S hS).tau⁻¹*
    gramPeriodicMonoid (calibrationForSet S hS) (calibrationForSet S hS).generator (calibrationLowData S hS) n
  else 0

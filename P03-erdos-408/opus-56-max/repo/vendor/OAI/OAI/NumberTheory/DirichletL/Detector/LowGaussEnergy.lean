module

public import OAI.NumberTheory.DirichletL.Detector.LowRayAmplitude
public import OAI.NumberTheory.DirichletL.Moments.ReflectedChild

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

def lowGaussColumn (C) (W1 : ℝ→ℂ) (Y : ℝ)
    (σ) (v : ℝ) (s)  :=
  if physicalIdealRay s=σ then
    (Y:ℂ)⁻¹*W1 (Ideal.absNorm s.val /Y)*lowArithmeticCoefficient C s*
      (Ideal.absNorm s.val /Y:ℝ) ^(-(1/2)+ v *Complex.I)
  else 0

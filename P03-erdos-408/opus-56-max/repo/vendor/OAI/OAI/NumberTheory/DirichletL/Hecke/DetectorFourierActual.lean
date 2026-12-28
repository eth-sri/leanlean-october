module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFourierSeparation
public import OAI.NumberTheory.DirichletL.Hecke.DetectorPartition

@[expose] public section

namespace OAI.SevenEighths.HeckeDetectorFourier

open HeckeFamily

noncomputable section

variable (χ : Character)

def inverseCoefficient (V W : ℝ → ℂ) (Dstar D) (s) (I : Ideal O)  :=
  UniqueFactorizationMonoid.moebius I *IdealEuler.weighted (idealCoeff χ) s I*
    V (Ideal.absNorm I /Dstar)*W (Ideal.absNorm I /D)

def plainCoefficient (W : ℝ → ℂ) (N) (s) (I : Ideal O)  :=
  IdealEuler.weighted (idealCoeff χ) s I*W (Ideal.absNorm I /N)

module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFrequencyTail
public import OAI.NumberTheory.DirichletL.Hecke.DetectorLower

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorFrequency

open HeckeFamily HeckeDetectorProfiles HeckeDetectorFourier HeckeDetectorCoefficientBounds

def phaseProduct (χ) (D U) (s) (j k) (t)  :=
  phasePolynomial (expandedSet U)
    (inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) D (2 ^j) s)
    (fun I => Real.log (Ideal.absNorm I / 2 ^j)) t *
  phasePolynomial (expandedSet U)
    (plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) (2 ^k) s)
    (fun I => Real.log (Ideal.absNorm I / 2 ^k)) t

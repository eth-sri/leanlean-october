module

public import OAI.NumberTheory.DirichletL.Detector.EulerHolomorphic
public import OAI.NumberTheory.DirichletL.Detector.NormalProduct

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeEuler

local notation "O" => ActualEisensteinCubic.O

def smallPrimeSet (N : ℕ) : Finset (Ideal O) :=
  (Ideal.finite_setOfPred_absNorm_le N).toFinset.filter Prime

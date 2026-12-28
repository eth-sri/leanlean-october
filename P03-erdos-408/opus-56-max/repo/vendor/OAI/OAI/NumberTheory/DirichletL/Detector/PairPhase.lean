module

public import OAI.NumberTheory.DirichletL.Detector.PhasePowers

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhase

open CanonicalRowCompletion

local notation "O" => ActualEisensteinCubic.O

def sexticPair (p q)  :=
  idealRowHom q (Ideal.span {p}) * idealRowHom p (Ideal.span {q})

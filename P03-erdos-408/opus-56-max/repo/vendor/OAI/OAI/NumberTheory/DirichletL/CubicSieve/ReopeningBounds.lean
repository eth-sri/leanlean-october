module

public import OAI.NumberTheory.DirichletL.Eisenstein.BarrierPotential

@[expose] public noncomputable section

namespace OAI

open NumberField

namespace CanonicalRowCompletion

open CompletedGauss hiding O

open ConcretePrimeRowBridge hiding O

open CanonicalQuadraticSieve hiding O

open SecondPassArithmetic hiding O

def progressingCubes (S : Finset (Ideal ActualEisensteinCubic.O)) (D) (H₀)
    (Q : Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ)) :=
  Q.filter (fun v=>H₀≤(Ideal.absNorm (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v):ℝ))

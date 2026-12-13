module

public import OAI.NumberTheory.DirichletL.Eisenstein.BarrierPotential

@[expose] public noncomputable section

namespace OAI.CanonicalRowCompletion
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open CompletedGauss hiding O
open ConcretePrimeRowBridge hiding O
open CanonicalQuadraticSieve hiding O
open SecondPassArithmetic hiding O

def progressingCubes (S : EisIdeals) (D : ℕ) (H₀ : ℝ)
    (Q : Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ)) :=
  Q.filter fun v=>H₀≤𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)

end OAI.CanonicalRowCompletion

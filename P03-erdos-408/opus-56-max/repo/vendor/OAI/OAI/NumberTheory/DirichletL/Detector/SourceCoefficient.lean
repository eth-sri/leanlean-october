module

public import OAI.NumberTheory.DirichletL.Detector.CompletedCoefficient
public import OAI.NumberTheory.DirichletL.Detector.CalibrationCancellation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve ProbePhase ProbeRow ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

def sourceHighCoefficient (C) (η)
    (I : Ideal O) (hI : primaryGenerator I≠0) (A s : O) (hA : A≠0) (u a)  :=
  actualCongruenceCoefficient C A s hA (u*a^6) * idealRowHom C.generator (Ideal.span {s}) /
    (Real.sqrt (elementNorm C.generator) *C.tau*C.residueMonoid s*star (C.residueMonoid u)) *
    gaussTwo I hI * star (FiniteGaussPhase.angularFactor A * G A) *
    targetMonoid η A * (C.Xi A)⁻¹ * reciprocitySign A s

variable (η : HeckeFamily.Character) (I : Ideal O)

def bareSourceCoefficient
    (hI : primaryGenerator I≠0) (A s : O) (hA : A≠0) (H)  :=
  targetMonoid η A * star (FiniteGaussPhase.angularFactor A) *
    correctedFiniteCoefficient I hI A s hA H

theorem bareSourceCoefficient_product (J)
    (hI : CubicSieve.Admissible I) (hJ : CubicSieve.Admissible J)
    (hIJ : CubicSieve.Admissible (I*J)) (hIJcop : IsCoprime I J)
    (n m s r : O)
    (hc : Supported (Ideal.span {primaryGenerator I})) (hd : Supported (Ideal.span {primaryGenerator J}))
    (hn : Supported (Ideal.span {n})) (hm : Supported (Ideal.span {m}))
    (hs : Supported (Ideal.span {s})) (hr : Supported (Ideal.span {r}))
    (hpc : goodLambda^2∣primaryGenerator I-1) (hpd : goodLambda^2∣primaryGenerator J-1)
    (hpn : goodLambda^2∣n-1) (hpm : goodLambda^2∣m-1)
    (hps : goodLambda^2∣s-1) (hpr : goodLambda^2∣r-1)
    (hcop : IsCoprime (primaryGenerator I*n^3 *s) (primaryGenerator J*m^3 *r)) (H) :
    let A := primaryGenerator I*n^3
    let B := primaryGenerator J*m^3
    let hA := supportedElement_ne_zero A (supported_completed _ _ hc hn)
    let hB := supportedElement_ne_zero B (supported_completed _ _ hd hm)
    bareSourceCoefficient η (I*J) hIJ.2 (A*B) (s*r) (mul_ne_zero hA hB) H =
      bareSourceCoefficient η I hI.2 A s hA H * bareSourceCoefficient η J hJ.2 B r hB H := by
  have he := correctedFiniteCoefficient_product I J hI hJ hIJ hIJcop n m s r
    hc hd hn hm hs hr hpc hpd hpn hpm hps hpr hcop H
  dsimp only at he ⊢
  unfold bareSourceCoefficient
  rw [he,map_mul,angularFactor_mul,star_mul]
  ring

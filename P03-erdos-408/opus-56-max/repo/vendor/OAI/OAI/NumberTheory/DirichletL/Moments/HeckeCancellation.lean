module

public import OAI.NumberTheory.DirichletL.Moments.HeckeVolume
public import OAI.NumberTheory.DirichletL.Moments.Cancellation

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentHeckeCancellation

open HeckeFamily CenteredMomentHeckeVolume IdealMobiusDivisorSum QuadraticInitialBound

local notation "O" => ActualEisensteinCubic.O

def idealSum (χ) (W : ℝ → ℂ) (X)  :=
  ∑' I : Ideal O, idealCoeff χ I*W (Ideal.absNorm I /X)

variable (Q : Ideal O) (χ : Character) (W : 𝓢(ℝ,ℂ))

def volumeControl  :=
  (idealDivisors χ.modulus).card * Nat.card (O ⧸ Ideal.span {fixedPeriod Q}) *pvControl W

lemma volumeControl_nonneg : 0 ≤ volumeControl Q χ W :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pvControl_nonneg W)

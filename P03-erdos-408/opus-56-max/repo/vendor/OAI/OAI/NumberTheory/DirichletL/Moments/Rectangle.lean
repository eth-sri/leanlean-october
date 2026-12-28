module

public import OAI.NumberTheory.DirichletL.Moments.Height

@[expose] public noncomputable section

namespace OAI

open scoped Classical

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentRectangle

open CenteredMomentPrimary

def idealWeight (c) (χ)
    (R) (t : ℝ) (I)  :=
  (if IsCoprime I R then 1 else 0) *
    primaryIdealCharacter c χ I * Ideal.absNorm I ^ (Complex.I * t)

def idealRectangle (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂) (I J : Ideal O)  :=
  W₁ (Ideal.absNorm I / X₁) * W₂ (Ideal.absNorm J / X₂) -
    W₁ (Ideal.absNorm I / Y₁) * W₂ (Ideal.absNorm J / Y₂)

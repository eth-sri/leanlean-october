module

public import OAI.NumberTheory.DirichletL.Moments.Height
public import OAI.NumberTheory.DirichletL.Moments.Support

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRectangle
open scoped Classical ContDiff
open CenteredMomentPrimary

def idealWeight (c : Eis) (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ)
    (R : EisIdeal) (t : ℝ) (I : EisIdeal) : ℂ :=
  (if IsCoprime I R then (1 : ℂ) else 0) *
    primaryIdealCharacter c χ I * (Ideal.absNorm I : ℂ) ^ (Complex.I * t)

def idealRectangle (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (I J : EisIdeal) : ℂ :=
  W₁ (𝒩 I / X₁) * W₂ (𝒩 J / X₂) -
    W₁ (𝒩 I / Y₁) * W₂ (𝒩 J / Y₂)

end OAI.SevenEighths.CenteredMomentRectangle

namespace OAI.SevenEighths.CenteredMomentExtraction
open scoped Classical ContDiff
open CenteredMomentRectangle CenteredMomentPrimary CenteredMomentTwist

theorem idealRectangle_extract (W₁ W₂ : ℝ → ℂ)
    (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ I J : EisIdeal) :
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁ * I) (B₂ * J) =
      idealRectangle W₁ W₂
        (X₁ / Ideal.absNorm B₁) (X₂ / Ideal.absNorm B₂)
        (Y₁ / Ideal.absNorm B₁) (Y₂ / Ideal.absNorm B₂) I J := by
  simp only [idealRectangle, map_mul, Nat.cast_mul, div_div_eq_mul_div]
  ring

theorem idealWeight_norm_le_one (c : Eis) (hc : c ≠ 0)
    (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ) (R : EisIdeal) (t : ℝ)
    (I : EisIdeal) (hI : I ≠ 0) : ‖idealWeight c χ R t I‖ ≤ 1 := by
  have hpow := norm_real_imaginary_power 𝒩 I t <| by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  norm_cast at hpow
  simp only [idealWeight, norm_mul, hpow, mul_one]
  by_cases hcop : IsCoprime I R
  · simpa only [hcop, ite_true, norm_one, one_mul] using primaryIdealCharacter_norm_le_one c hc χ I
  · simp [*]

end OAI.SevenEighths.CenteredMomentExtraction

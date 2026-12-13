module

public import OAI.NumberTheory.DirichletL.Moments.CommonProfile

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceCommonMask
open scoped Classical
open ActualEisensteinCubic CenteredMomentSourceProfileMass CenteredMomentAddedZeroUniform
variable {ι : Type*} [Fintype ι]

theorem profile_nonzero_masks
    (R : EisIdeal) (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (v : Tuple ι)
    (hne : profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v≠0) :
    IsCoprime (finiteTupleProduct v) R ∧ s∣finiteTupleProduct v := by
  constructor
  · by_contra hn
    exact hne <| by simp only [profileCoefficient,hn,ite_false,mul_zero,zero_mul]
  · by_contra hn
    exact hne <| by simp only [profileCoefficient,hn,ite_false,mul_zero]

end OAI.SevenEighths.CenteredMomentSourceCommonMask

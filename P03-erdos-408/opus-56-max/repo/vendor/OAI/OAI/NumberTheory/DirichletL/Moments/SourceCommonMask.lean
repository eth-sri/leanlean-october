module

public import OAI.NumberTheory.DirichletL.Moments.CommonProfile
public import OAI.NumberTheory.DirichletL.Moments.CompleteCommon

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSourceCommonMask

open CenteredMomentSourceProfileMass CenteredMomentAddedZeroUniform

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

theorem profile_nonzero_masks
    (R) (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂ s) (v : Tuple ι)
    (hne : profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v≠0) :
    IsCoprime (finiteTupleProduct v) R ∧ s∣finiteTupleProduct v := by
  constructor
  · by_contra hn
    exact hne (by simp only [profileCoefficient,hn,ite_false,mul_zero,zero_mul])
  · by_contra hn
    exact hne (by simp only [profileCoefficient,hn,ite_false,mul_zero])

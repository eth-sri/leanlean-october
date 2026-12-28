module

public import OAI.NumberTheory.DirichletL.Moments.SourceMass

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSourceProfileMass

open CenteredMomentPrimary CenteredMomentRectangle CenteredMomentAddedZeroUniform

local notation "O" => ActualEisensteinCubic.O

section
variable (χ : MulChar (O ⧸ Ideal.span {(1:O)}) ℂ)

theorem primary_mod_one (I) :
    primaryIdealCharacter 1 χ I=1 := by
  rw [primaryIdealCharacter_apply]
  have he : Ideal.Quotient.mk (Ideal.span {1}) (CompletedGauss.primaryGenerator I)=1 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {1}))]
    apply Ideal.Quotient.eq.mpr
    simp
  grind

theorem idealWeight_mod_one (R I) :
    CenteredMomentRectangle.idealWeight 1 χ R 0 I= if IsCoprime I R then 1 else 0 := by
  simp only [idealWeight,primary_mod_one,Complex.ofReal_zero,mul_zero,Complex.cpow_zero,mul_one]

end

variable {ι : Type*} [Fintype ι] (R : Ideal O) (ν : ι → Ideal O → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ) (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : Ideal O) (v : Tuple ι)

def profileCoefficient  :=
  (∏ j,ν j (v (Sum.inl j))*Wslot j (Ideal.absNorm (v (Sum.inl j)) /P j))*
    (if IsCoprime (finiteTupleProduct v) R then 1 else 0)*
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*v (Sum.inr 0)) (B₂*v (Sum.inr 1))*
    if s∣finiteTupleProduct v then 1 else 0

theorem profileCoefficient_eq_original :
    profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v=
      originalFiniteCoefficient 1 1 R 0
        ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v := by
  rw [originalFiniteCoefficient,idealWeight_mod_one]
  rfl

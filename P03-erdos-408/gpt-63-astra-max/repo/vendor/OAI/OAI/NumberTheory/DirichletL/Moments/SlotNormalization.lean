module

public import OAI.NumberTheory.DirichletL.Moments.WholeSlotDeletion

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSlotNormalization
open scoped Classical
open HeckeFamily CenteredMomentHeckeSlots CenteredMomentRetainedEnergy
open CenteredMomentWholeSlotDeletion CenteredMomentHeckeHeight

variable {ι:Type*} [Fintype ι]

lemma sqrt_product_normalizer (X:ℝ) (P:ι→ℝ)
    (hX:0≤X) (hP:∀i,0≤P i) :
    ((Real.sqrt X:ℂ)⁻¹)*(∏i,(Real.sqrt <| P i:ℂ)⁻¹)=
      (Real.sqrt <| X*∏i,P i:ℂ)⁻¹ := by
  rw [Real.sqrt_mul hX,Real.sqrt_prod _ fun i _=>hP i,Complex.ofReal_mul,
    Complex.ofReal_prod,mul_inv_rev,Finset.prod_inv_distrib]
  ring

theorem selectedProduct_univ [DecidableEq ι]
    (η:Character) (m A z:HeckeO) (W₁ W₂:ℝ→ℂ)
    (S:ι→HeckeIdeals) (β:ι→HeckeIdeal→ℂ) (P:ι→ℝ)
    (t X₁ X₂:ℝ) (hX:0≤X₁*X₂) (hP:∀i,0≤P i) :
    selectedProduct Finset.univ η m A z W₁ W₂ S β P t X₁ X₂=
      positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂ := by
  unfold selectedProduct normalizedSlot positiveSlotRow
  rw [Finset.prod_mul_distrib]
  have he:=sqrt_product_normalizer (X₁*X₂) P hX hP
  grind

end OAI.SevenEighths.CenteredMomentSlotNormalization

module

public import OAI.NumberTheory.DirichletL.Moments.CommonProfile

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonPuncture
open scoped Classical
open ActualEisensteinCubic CenteredMomentSourceProfileMass CenteredMomentAddedZeroUniform
open CenteredMomentCommonAllocationBox CenteredMomentFirstSectors

variable {ι : Type*} [Fintype ι]

section
variable (S : ι → EisIdeals) (C : EisIdeal) (B : ι → EisIdeal) (hB : ∀ i,B i≠0)

theorem residualBoxes_filter :
    residualBoxes S C B hB=
      (Fintype.piFinset fun i => residualPool (B i) (hB i) <| S i).filter
        (fun u => IsCoprime C <| ∏ i,u i) := by
  ext u
  simp only [residualBoxes,Fintype.mem_piFinset,Finset.mem_filter,
    IsCoprime.prod_right_iff,Finset.mem_univ,forall_const]
  exact forall_and

theorem residualBoxes_sum (F : (ι → EisIdeal) → ℂ) :
    (∑ u∈residualBoxes S C B hB,F u)=
      ∑ u∈Fintype.piFinset fun i => residualPool (B i) (hB i) <| S i,
        (if IsCoprime C <| ∏ i,u i then 1 else 0)*F u := by
  rw [residualBoxes_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  simp

end

theorem profileCoefficient_puncture
    (C R : EisIdeal) (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (v : Tuple ι) :
    (if IsCoprime C <| finiteTupleProduct v then 1 else 0)*
      profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v=
      profileCoefficient (R*C) ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v := by
  unfold profileCoefficient
  rw [IsCoprime.mul_right_iff,show IsCoprime C (finiteTupleProduct v) ↔ IsCoprime (finiteTupleProduct v) C from isCoprime_comm]
  grind

end OAI.SevenEighths.CenteredMomentCommonPuncture

module

public import OAI.NumberTheory.DirichletL.Moments.SourceSmoothedAllocation
public import OAI.NumberTheory.DirichletL.Moments.LiveDomain

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentOriginalChildEnergy

open CenteredMomentGaussEnergy CenteredMomentSourceRow CenteredMomentSourceLiveColumn CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentCommonAllocationSum CenteredMomentLiveSupport

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

theorem original_source_punctured_column (S : ι ⊕ Fin 2 → Finset (Ideal O))
    (hS : ∀ i,∀ I∈S i,I≠0) (hp : ∀ i,∀ I∈S (Sum.inl i),Prime I)
    (C R s I) (hC : C≠0) (hI : I≠0) (hsC : s∣C)
    (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂) :
    (if IsCoprime C I then finiteColumnCoefficient (Fintype.piFinset S)
      (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) (C*I) else 0)=
      ∑ B : actualAllocations S C,frozenCoefficient B C R ν Wslot P*
        finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
          (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I := by
  by_cases hc : IsCoprime C I
  · rw [ite_eq_left hc]
    simp only [finiteColumnCoefficient, Finset.sum_filter]
    have halloc := show (∑ v∈Fintype.piFinset S,if ∏ i,v i =C*I then (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) v else 0)= ∑ B : actualAllocations S C, ∑ u∈OAI.SevenEighths.CenteredMomentCommonAllocationBox.residualBoxes S C B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1, if ∏ i,u i =I then (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) (fun i => B.val i*u i) else 0 by
        rw [show (∑ v∈Fintype.piFinset S,if ∏ i,v i =C*I then (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) v else 0)= ∑ B∈actualAllocations S C, ∑ v∈OAI.SevenEighths.CenteredMomentCommonAllocationBox.sourceFiber S C B,if ∏ i,v i =C*I then (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) v else 0 by
            rw [sum_source_fibers S C]
            symm
            apply Finset.sum_filter_of_ne
            intro B hB hn
            obtain ⟨v,hv,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
            have he := (show ∏ i,OAI.SevenEighths.CenteredMomentSupport.supportExtract (v i) (OAI.IdealMobiusDivisorSum.primeSupport C) =C ∧ ∏ i,OAI.SevenEighths.CenteredMomentSupport.supportResidual (v i) (OAI.IdealMobiusDivisorSum.primeSupport C) =I by
                have hv : ∏ i,v i=C*I := (by grind)
                have hi (i : (ι ⊕ Fin 2)) : v i≠0 := Finset.prod_ne_zero_iff.mp (hv.symm ▸ mul_ne_zero hC hI) i (Finset.mem_univ _)
                constructor
                · rw [← OAI.SevenEighths.CenteredMomentSupport.supportExtract_prod Finset.univ v (fun i _ => hi i),hv]
                  exact OAI.SevenEighths.CenteredMomentCommonAllocation.extract_coprime_product C I hC hI hc
                · rw [← OAI.SevenEighths.CenteredMomentSupport.supportResidual_prod Finset.univ v (fun i _ => hi i),hv]
                  apply mul_left_cancel₀ hC
                  have he := OAI.SevenEighths.CenteredMomentSupport.support_reconstruct (C*I) (mul_ne_zero hC hI) (OAI.IdealMobiusDivisorSum.primeSupport C)
                  rwa [OAI.SevenEighths.CenteredMomentCommonAllocation.extract_coprime_product C I hC hI hc] at he).1
            have hb := (Finset.mem_filter.mp hv).2
            grind, ← Finset.sum_coe_sort (actualAllocations S C)
          (fun B => ∑ v∈OAI.SevenEighths.CenteredMomentCommonAllocationBox.sourceFiber S C B,if ∏ i,v i =C*I then (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) v else 0)]
        apply Finset.sum_congr rfl
        intro B hB
        rw [OAI.SevenEighths.CenteredMomentCommonAllocationBox.sourceFiber_sum S hS C hC B ((allocation_data S C B (Finset.mem_filter.mp B.property).1).1) ((allocation_data S C B (Finset.mem_filter.mp B.property).1).2)]
        apply Finset.sum_congr rfl
        intro u hu
        simp only [Finset.prod_mul_distrib, (Finset.mem_filter.mp B.property).2,mul_right_inj' hC]
    change (∑ v ∈ Fintype.piFinset S, if OAI.SevenEighths.CenteredMomentAddedZeroUniform.finiteTupleProduct v = C * I then
      profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v else 0) = _ at halloc
    rw [halloc]
    apply Finset.sum_congr rfl
    intro B hB
    have h := residual_source_column S hp B
      (allocation_data S C B (Finset.mem_filter.mp B.property).1).1 C R s I
      (Finset.mem_filter.mp B.property).1 (Finset.mem_filter.mp B.property).2 hsC
      ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
    simp only [finiteColumnCoefficient, Finset.sum_filter] at h
    exact h
  · rw [ite_eq_right hc]
    symm
    apply Finset.sum_eq_zero
    intro B hB
    have hz : finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
        (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I=0 := by
      by_contra hn
      exact hc (live_column_original_support S hS hp B
        (allocation_data S C B (Finset.mem_filter.mp B.property).1).1 C R I
        (Finset.mem_filter.mp B.property).1 (Finset.mem_filter.mp B.property).2
        ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ hn).2.2
    grind

def sourceGaussEnergy (Q) (c f : Ideal O → ℂ)
    (W) (K)  :=
  gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
    (fun I => c I*f I) W K

module

public import OAI.NumberTheory.DirichletL.Moments.SourceLiveColumn
public import OAI.NumberTheory.DirichletL.Moments.SourceCommonMask

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentLiveSupport

open CenteredMomentSourceLiveColumn CenteredMomentSourceLiveAllocation CenteredMomentRemainingBox CenteredMomentCommonProfile CenteredMomentAddedZeroUniform CenteredMomentSourceMass CenteredMomentCommonAllocationSum CenteredMomentFirstSectors CenteredMomentSourceCommonMask

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

theorem restore_product (B : Tuple ι) (v) :
    finiteTupleProduct (restoreTuple B v)=finiteTupleProduct v := by
  rw [remaining_product B _ (by
      intro i hi
      simp only [restoreTuple,Sum.elim_inl]
      rw [dite_eq_right (by simpa [liveIndices] using hi)]),remaining_restore]

theorem live_column_original_support (S : ι ⊕ Fin 2 → Finset (Ideal O))
    (hS : ∀ i,∀ I∈S i,I≠0) (hp : ∀ i,∀ I∈S (Sum.inl i),Prime I)
    (B : Tuple ι) (hB : ∀ i,B i≠0) (C R a)
    (hlabel : B∈allocationLabels S C) (hprod : finiteTupleProduct B=C)
    (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂)
    (hne : finiteColumnCoefficient (liveBox S B hB)
      (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) a≠0) :
    C*a∈finiteColumns (Fintype.piFinset S) ∧ a≠0 ∧ IsCoprime C a := by
  obtain ⟨v,hv,hvn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hv,ha⟩ := Finset.mem_filter.mp hv
  have hm := profile_nonzero_masks (R*C) (fun i : liveIndices B => ν i.val)
    (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
    (B₁*B _) (B₂*B (Sum.inr 1)) 1 v hvn
  rw [ha,IsCoprime.mul_right_iff] at hm
  have hsrc := show (fun i => B i*restoreTuple B v i)∈Fintype.piFinset S by
      have hu := restore_mem B (fun i => residualPool (B i) (hB i) (S i)) (by
          intro i hi
          rw [mem_residualPool,mul_one]
          exact allocation_frozen_gate S hp C B hlabel i hi) v (by simpa only [liveBox,Fintype.mem_piFinset] using hv)
      apply Fintype.mem_piFinset.mpr
      intro i
      simp only [Fintype.mem_piFinset] at hu
      exact (mem_residualPool _ _ _ _).mp (hu i)
  have he : finiteTupleProduct (fun i => B i*restoreTuple B v i)=C*a := by
    rw [finiteTupleProduct,Finset.prod_mul_distrib]
    change finiteTupleProduct B*finiteTupleProduct (restoreTuple B v)=_
    rw [hprod,restore_product,ha]
  exact ⟨Finset.mem_image.mpr ⟨_,hsrc,he⟩,right_ne_zero_of_mul (by
      rw [← he,finiteTupleProduct]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hS i _ (Fintype.mem_piFinset.mp hsrc i))),hm.1.2.symm⟩

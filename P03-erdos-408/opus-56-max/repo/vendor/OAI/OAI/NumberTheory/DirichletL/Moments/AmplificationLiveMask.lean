module

public import OAI.NumberTheory.DirichletL.Moments.OriginalChildEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentAmplificationLiveMask

open CenteredMomentSourceLiveColumn CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentAddedZeroUniform CenteredMomentCommonAllocationSum CenteredMomentOriginalChildEnergy CenteredMomentCommonProfile

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

theorem profile_mask (R) (ν)
    (Wslot) (P) (W₁ W₂)
    (X₁ X₂ Y₁ Y₂) (B₁ B₂ s : Ideal O) (v : Tuple ι) :
    profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v=
      profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ 1 v*
        if s∣finiteTupleProduct v then 1 else 0 := by
  simp only [profileCoefficient,one_dvd,ite_true,mul_one]

theorem column_mask (S : Finset (Tuple ι)) (R) (ν)
    (Wslot) (P) (W₁ W₂)
    (X₁ X₂ Y₁ Y₂) (B₁ B₂ s I) :
    finiteColumnCoefficient S
      (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) I=
      finiteColumnCoefficient S
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ 1) I*
          if s∣I then 1 else 0 := by
  unfold finiteColumnCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [profile_mask,(Finset.mem_filter.mp hv).2]

def maskedLiveProfile (B) (C R s)
    (ν : ι → Ideal O → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂)  :=
  profileCoefficient (R*C) (fun i : liveIndices B => ν i.val)
    (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
    (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) s

theorem original_masked_live_column (S : ι ⊕ Fin 2 → Finset (Ideal O))
    (hS : ∀ i,∀ I∈S i,I≠0) (hp : ∀ i,∀ I∈S (Sum.inl i),Prime I)
    (C R s I) (hC : C≠0) (hI : I≠0) (hsc : IsCoprime s C)
    (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂) :
    (if IsCoprime C I then finiteColumnCoefficient (Fintype.piFinset S)
      (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) (C*I) else 0)=
      ∑ B : actualAllocations S C,frozenCoefficient B C R ν Wslot P*
        finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
          (maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I := by
  rw [column_mask,hsc.dvd_mul_left_iff]
  have hh := congrArg (fun z => z* if s∣I then 1 else 0) (original_source_punctured_column S hS hp C R 1 I hC hI (one_dvd C)
        ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂)
  rw [Finset.sum_mul] at hh
  convert hh using 1
  · grind
  · apply Finset.sum_congr rfl
    intro B hB
    rw [maskedLiveProfile,column_mask]
    dsimp only [liveProfile]
    ring

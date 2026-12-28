module

public import OAI.NumberTheory.DirichletL.Moments.SourceLiveAllocation

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSourceLiveColumn

open CenteredMomentSourceLiveAllocation CenteredMomentRemainingBox CenteredMomentCommonProfile CenteredMomentAddedZeroUniform CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentCommonAllocationBox CenteredMomentCommonAllocationSum CenteredMomentFirstSectors

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

def frozenCoefficient (B : Tuple ι) (C R : Ideal O)
    (ν : ι → Ideal O → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)  :=
  (∏ i∈Finset.univ.filter (fun i => B (Sum.inl i)≠1),
    ν i (B (Sum.inl i))*Wslot i (Ideal.absNorm (B (Sum.inl i)) /P i))*
    if IsCoprime C R then 1 else 0

def liveBox (S : ι ⊕ Fin 2 → Finset (Ideal O)) (B : Tuple ι) (hB : ∀ i,B i≠0) :
    Finset (Tuple (liveIndices B)) :=
  Fintype.piFinset (remainingSets B (fun i => residualPool (B i) (hB i) (S i)))

def liveProfile (B) (C R)
    (ν : ι → Ideal O → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂)  :=
  profileCoefficient (R*C) (fun i : liveIndices B => ν i.val)
    (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
    (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) 1

theorem residual_source_column (S : ι ⊕ Fin 2 → Finset (Ideal O))
    (hp : ∀ i,∀ I∈S (Sum.inl i),Prime I)
    (B : Tuple ι) (hB : ∀ i,B i≠0) (C R s a)
    (hlabel : B∈allocationLabels S C) (hprod : finiteTupleProduct B=C) (hsC : s∣C)
    (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂) :
    (∑ u∈residualBoxes S C B hB,if finiteTupleProduct u=a then
      profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s (fun i => B i*u i) else 0)=
      frozenCoefficient B C R ν Wslot P*
        finiteColumnCoefficient (liveBox S B hB)
          (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) a := by
  have hh := residual_source_profile S hp B hB C R s hprod hsC ν Wslot P
    W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ (fun v => if finiteTupleProduct v=a then 1 else 0)
  rw [ite_eq_left (allocation_frozen_gate S hp C B hlabel)] at hh
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [remaining_product B u (by
          intro i hi
          have hui := hu
          simp only [residualBoxes,Fintype.mem_piFinset] at hui
          exact prime_residual_frozen B hB S hp i hi _
            (Finset.mem_filter.mp (hui _)).1)]
      simp
    _ = _ := hh.trans (by
      unfold frozenCoefficient finiteColumnCoefficient liveBox liveProfile
      rw [Finset.sum_filter]
      congr 1
      apply Finset.sum_congr
      · grind
      simp)

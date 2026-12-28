module

public import OAI.NumberTheory.DirichletL.Moments.RemainingBox
public import OAI.NumberTheory.DirichletL.Moments.CommonPuncture

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSourceLiveAllocation

open CenteredMomentRemainingBox CenteredMomentCommonProfile CenteredMomentCommonPuncture CenteredMomentAddedZeroUniform CenteredMomentSourceProfileMass CenteredMomentCommonAllocationBox CenteredMomentFirstSectors

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem prime_residual_frozen (B : Tuple ι) (hB : ∀ i,B i≠0)
    (S : ι ⊕ Fin 2 → Finset (Ideal O))
    (hp : ∀ i,∀ I∈S (Sum.inl i),Prime I) :
    ∀ i,B (Sum.inl i)≠1 → ∀ I∈residualPool (B (Sum.inl i)) (hB _) (S (Sum.inl i)),I=1 := by
  intro i hi I hI
  rcases (hp i _ ((mem_residualPool _ _ _ _).mp hI)).irreducible.isUnit_or_isUnit rfl with h|h
  · exact False.elim (hi (by simpa  using h))
  · simpa  using h

variable (S : (ι ⊕ Fin 2) → Finset (Ideal O)) (hp : ∀ i,∀ I∈S (Sum.inl i),Prime I)
include hp

theorem allocation_frozen_gate (C) (B : Tuple ι)
    (hB : B∈CenteredMomentCommonAllocationSum.allocationLabels S C) :
    ∀ i,B (Sum.inl i)≠1 → B (Sum.inl i)∈S (Sum.inl i) := by
  classical
  obtain ⟨v,hv,hvB⟩ := Finset.mem_image.mp hB
  intro i hi
  have he := congrFun hvB (Sum.inl i)
  rw [CenteredMomentSupport.supportExtract_prime _ (hp i _ (by grind))] at he
  grind

theorem residual_source_profile
    (B) (hB : ∀ i,B i≠0) (C R s)
    (hprod : finiteTupleProduct B=C) (hsC : s∣C)
    (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂)
    (F : Tuple (liveIndices B) → ℂ) :
    ∑ u∈residualBoxes S C B hB,
      profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s (fun i => B i*u i)*
        F (remainingTuple B u) =
      (∏ i∈Finset.univ.filter (fun i => B (Sum.inl i)≠1),
          ν i (B (Sum.inl i))*Wslot i ((Ideal.absNorm (B (Sum.inl i)):ℝ)/P i))*
        (if IsCoprime C R then 1 else 0) *
      if ∀ i,B (Sum.inl i)≠1 → B (Sum.inl i)∈S (Sum.inl i) then
        ∑ v∈Fintype.piFinset (remainingSets B (fun i => residualPool (B i) (hB i) (S i))),
          profileCoefficient (R*C) (fun i : liveIndices B => ν i.val)
            (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
            (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) 1 v*F v else 0 := by
  let T := fun i => residualPool (B i) (hB i) (S i)
  have hf := prime_residual_frozen B hB S hp
  let A := (∏ i∈Finset.univ.filter (fun i => B (Sum.inl i)≠1),
          ν i (B (Sum.inl i))*Wslot i (Ideal.absNorm (B (Sum.inl i)) /P i))*
        if IsCoprime C R then 1 else 0
  let G := fun v =>
    profileCoefficient (R*C) (fun i => ν i.val)
      (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
      (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) 1 v*F v
  rw [residualBoxes_sum]
  calc
    _ = ∑ u∈Fintype.piFinset T,A*G _ := by
      apply Finset.sum_congr
      · grind
      · intro u hu
        have hfu : ∀ i,B (Sum.inl i)≠1 → u (Sum.inl i)=1 :=
          by grind
        rw [profile_common_allocation B u C R s hprod hsC hfu]
        change (if IsCoprime C (finiteTupleProduct u) then 1 else 0)*
          (A*_ * F _)=_
        rw [remaining_product B u hfu]
        dsimp only [G]
        rw [← profileCoefficient_puncture C R]
        ring
    _ = A* ∑ u∈Fintype.piFinset T,G _ := by rw [Finset.mul_sum]
    _ = _ := by
      rw [remaining_box_sum_gate B T hf]
      simp only [remaining_restore,T,mem_residualPool,mul_one]
      rfl

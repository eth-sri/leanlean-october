module

public import OAI.NumberTheory.DirichletL.Moments.RemainingBox
public import OAI.NumberTheory.DirichletL.Moments.CommonPuncture

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceLiveAllocation
open scoped Classical
open CenteredMomentRemainingBox CenteredMomentCommonProfile CenteredMomentCommonPuncture
open CenteredMomentAddedZeroUniform CenteredMomentSourceProfileMass
open CenteredMomentCommonAllocationBox CenteredMomentFirstSectors
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem prime_residual_frozen (B : Tuple ι) (hB : ∀ i,B i≠0)
    (S : (ι ⊕ Fin 2) → EisIdeals)
    (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I) :
    ∀ i,B (Sum.inl i)≠1 → ∀ I∈residualPool (B <| Sum.inl i) (hB _) <| S <| Sum.inl i,I=1 := by
  intro i hi I hI
  rcases hp i _ (mem_residualPool _ _ _ _ |>.mp hI) |>.irreducible.isUnit_or_isUnit rfl with h|h
  · exact False.elim <| hi <| by simpa using h
  · simpa using h

variable (S : (ι ⊕ Fin 2) → EisIdeals) (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
include hp

theorem allocation_frozen_gate (C : EisIdeal) (B : Tuple ι)
    (hB : B∈CenteredMomentCommonAllocationSum.allocationLabels S C) :
    ∀ i,B (Sum.inl i)≠1 → B (Sum.inl i)∈S (Sum.inl i) := by
  classical
  obtain ⟨v,hv,hvB⟩ := Finset.mem_image.mp hB
  intro i hi
  have hvi : v (Sum.inl i)∈S (Sum.inl i) := by
    have hh := hv
    simp only [Fintype.mem_piFinset] at hh
    exact hh <| Sum.inl i
  have he := congrFun hvB <| Sum.inl i
  change CenteredMomentSupport.supportExtract (v <| Sum.inl i)
    (IdealMobiusDivisorSum.primeSupport C)=B (Sum.inl i) at he
  rw [CenteredMomentSupport.supportExtract_prime _ <| hp i _ hvi] at he
  split_ifs at he with hm
  · rwa [he] at hvi
  · exact False.elim <| hi he.symm

theorem residual_source_profile (B : Tuple ι) (hB : ∀ i,B i≠0) (C R s : EisIdeal)
    (hprod : finiteTupleProduct B=C) (hsC : s∣C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (F : Tuple (liveIndices B) → ℂ) :
    (∑ u∈residualBoxes S C B hB,
      profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s (fun i => B i*u i)*
        F (remainingTuple B u))=
      (∏ i∈Finset.univ.filter fun i => B (Sum.inl i)≠1,
          ν i (B <| Sum.inl i)*Wslot i (𝒩 (B <| Sum.inl i)/P i))*
        (if IsCoprime C R then 1 else 0)*
      (if (∀ i,B (Sum.inl i)≠1 → B (Sum.inl i)∈S (Sum.inl i)) then
        ∑ v∈Fintype.piFinset <| remainingSets B fun i => residualPool (B i) (hB i) <| S i,
          profileCoefficient (R*C) (fun i : liveIndices B => ν i.val)
            (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
            (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) 1 v*F v else 0) := by
  let T := fun i => residualPool (B i) (hB i) <| S i
  have hf := prime_residual_frozen B hB S hp
  let A := (∏ i∈Finset.univ.filter fun i => B (Sum.inl i)≠1,
          ν i (B <| Sum.inl i)*Wslot i (𝒩 (B <| Sum.inl i)/P i))*
        (if IsCoprime C R then 1 else 0)
  let G := fun v : Tuple <| liveIndices B =>
    profileCoefficient (R*C) (fun i => ν i.val)
      (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
      (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) 1 v*F v
  rw [residualBoxes_sum]
  calc
    _ = ∑ u∈Fintype.piFinset T,A*G (remainingTuple B u) := by
      apply Finset.sum_congr
      · grind
      · intro u hu
        have hfu :=
          fun i hi => hf i hi _ <| Fintype.mem_piFinset.mp hu _
        rw [profile_common_allocation B u C R s hprod hsC hfu]
        change (if IsCoprime C <| finiteTupleProduct u then 1 else 0)*
          (A*_ * F (remainingTuple B u))=_
        rw [remaining_product B u hfu]
        dsimp only [G]
        rw [← profileCoefficient_puncture C R]
        ring
    _ = A*(∑ u∈Fintype.piFinset T,G (remainingTuple B u)) := by rw [Finset.mul_sum]
    _ = _ := by
      rw [remaining_box_sum_gate B T hf]
      simp only [remaining_restore,T,mem_residualPool,mul_one]
      rfl

end OAI.SevenEighths.CenteredMomentSourceLiveAllocation

namespace OAI.SevenEighths.CenteredMomentSourceLiveColumn
open scoped Classical
open CenteredMomentSourceLiveAllocation CenteredMomentRemainingBox CenteredMomentCommonProfile
open CenteredMomentAddedZeroUniform CenteredMomentSourceProfileMass CenteredMomentSourceMass
open CenteredMomentCommonAllocationBox CenteredMomentCommonAllocationSum CenteredMomentFirstSectors
variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

def frozenCoefficient (B : Tuple ι) (C R : EisIdeal)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ) : ℂ :=
  (∏ i∈Finset.univ.filter fun i => B (Sum.inl i)≠1,
    ν i (B <| Sum.inl i)*Wslot i (𝒩 (B <| Sum.inl i)/P i))*
    (if IsCoprime C R then 1 else 0)

def liveBox (S : (ι ⊕ Fin 2) → EisIdeals) (B : Tuple ι) (hB : ∀ i,B i≠0) :
    Finset <| Tuple <| liveIndices B :=
  Fintype.piFinset <| remainingSets B fun i => residualPool (B i) (hB i) <| S i

def liveProfile (B : Tuple ι) (C R : EisIdeal)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    Tuple (liveIndices B) → ℂ :=
  profileCoefficient (R*C) (fun i : liveIndices B => ν i.val)
    (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
    (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) 1

variable (S : (ι ⊕ Fin 2) → EisIdeals) (hS : ∀ i,∀ I∈S i,I≠0)
  (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
include hp

theorem residual_source_column
    (B : Tuple ι) (hB : ∀ i,B i≠0) (C R s a : EisIdeal)
    (hlabel : B∈allocationLabels S C) (hprod : finiteTupleProduct B=C) (hsC : s∣C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    (∑ u∈residualBoxes S C B hB,if finiteTupleProduct u=a then
      profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s fun i => B i*u i else 0)=
      frozenCoefficient B C R ν Wslot P*
        finiteColumnCoefficient (liveBox S B hB)
          (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) a := by
  have hh := residual_source_profile S hp B hB C R s hprod hsC ν Wslot P
    W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ (if finiteTupleProduct ·=a then 1 else 0)
  rw [ite_eq_left <| allocation_frozen_gate S hp C B hlabel] at hh
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro u hu
      rw [remaining_product B u <| by
        intro i hi
        have hui := hu
        simp only [residualBoxes,Fintype.mem_piFinset] at hui
        exact prime_residual_frozen B hB S hp i hi _
          (Finset.mem_filter.mp <| hui <| Sum.inl i).1]
      split_ifs <;> simp)
    (hh.trans (by
      unfold frozenCoefficient finiteColumnCoefficient liveBox liveProfile
      rw [Finset.sum_filter]
      congr 1
      apply Finset.sum_congr
      · ext v;simp only [Fintype.mem_piFinset]
      simp))

include hS in
theorem original_source_column
    (C R s a : EisIdeal) (hC : C≠0) (ha : a≠0) (hCa : IsCoprime C a) (hsC : s∣C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    finiteColumnCoefficient (Fintype.piFinset S)
      (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) (C*a)=
      ∑ B : actualAllocations S C,
        frozenCoefficient B C R ν Wslot P*
          finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
            (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) a := by
  simp only [finiteColumnCoefficient, Finset.sum_filter]
  have halloc := original_coefficient_allocated S hS C a hC ha hCa
    <| profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s
  change (∑ v ∈ Fintype.piFinset S, if finiteTupleProduct v = C * a then
    profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v else 0) = _ at halloc
  rw [halloc]
  apply Finset.sum_congr rfl
  intro B hB
  have h := residual_source_column S hp B
    (allocation_data S C B (Finset.mem_filter.mp B.property).1).1 C R s a
    (Finset.mem_filter.mp B.property).1 (Finset.mem_filter.mp B.property).2 hsC
    ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
  simp only [finiteColumnCoefficient, Finset.sum_filter] at h
  exact h

end OAI.SevenEighths.CenteredMomentSourceLiveColumn

namespace OAI.SevenEighths.CenteredMomentSourceAllocationEnergy
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentGaussEnergy

theorem gaussPolynomial_allocation {α γ : Type*} [Fintype γ]
    (S : Finset α) (a : α → Eis) (ha : ∀ i,Supported ⟮a i⟯)
    (b : γ → ℂ) (d : γ → α → ℂ) (z : Eis) :
    gaussPolynomial S a ha (∑ B,b B*d B ·) z=
      ∑ B,b B*gaussPolynomial S a ha (d B) z := by
  simp only [gaussPolynomial,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

end OAI.SevenEighths.CenteredMomentSourceAllocationEnergy

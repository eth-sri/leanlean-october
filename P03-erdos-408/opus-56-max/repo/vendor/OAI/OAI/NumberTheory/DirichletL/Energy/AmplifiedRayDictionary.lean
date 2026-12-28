module

public import OAI.NumberTheory.DirichletL.Moments.FirstAnnularActiveInput
public import OAI.NumberTheory.DirichletL.Moments.AllocatedRayDictionary
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentEnergyAmplifiedRayDictionary

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentCommonProfile CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps CenteredMomentAllocatedRayDictionary CenteredMomentFirstAnnularInput CenteredMomentHeckeSlots CenteredMomentCommonMaskEnergy CenteredMomentEligibleEnergy

variable {α : Type*} [Fintype α]

lemma actualAllocations_mono {β } [Fintype β]
    (S T : β→Finset (Ideal O)) (h : ∀i,S i⊆T i) (C : Ideal O) :
    actualAllocations S C⊆actualAllocations T C := by
  intro B hB
  obtain ⟨hlabel,hprod⟩ := Finset.mem_filter.mp hB
  obtain ⟨v,hv,hvB⟩ := Finset.mem_image.mp hlabel
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v,?_,hvB⟩,hprod⟩
  grind

section
variable (s : Input α)

section
variable (C : Ideal O) (B : actualAllocations (activeInput s).pools C)

abbrev restoreAllocation : actualAllocations s.pools C :=
  ⟨B.val,actualAllocations_mono _ _ (by
      intro j
      cases j with
      | inl i => exact Finset.filter_subset _ _
      | inr j => exact Finset.Subset.refl _) C B.property⟩

@[simp] lemma restoreAllocation_val : (restoreAllocation s C B).val=B.val := rfl

end

lemma rowSlot_active (i) (η) (m A z : O) (t v) :
    rowSlot η m A z ((activeInput s).slots i)
      (heightCoefficient ((activeInput s).toData.coefficient i) v) t=
    rowSlot η m A z (s.slots i) (heightCoefficient (s.toData.coefficient i) v) t := by
  unfold rowSlot
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro I hI hn
  simp only [heightCoefficient,Data.coefficient,activeInput,show s.W i (I.absNorm/s.P i)=0 by grind,mul_zero,zero_mul]

section
variable (C R : Ideal O) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ) (Q : Ideal O) (k : ℕ) (Bp : actualAllocations (activeInput (child s C R B τ t)).pools (Q^k)) (υ : Character) (v : ℝ)

def restoredError : Input (liveIndices Bp.val) :=
  twiceChild s C R B τ t Q k (restoreAllocation (child s C R B τ t) (Q^k) Bp) υ v

lemma error_source_active :
    child (activeInput (child s C R B τ t)) (Q^k) (R*C) Bp υ v=
      activeInput (restoredError s C R B τ t Q k Bp υ v) := rfl

end

end

section

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

variable {s : Input α} {η₀ : Character} {θ : α→RayQuotient.Characters M H}
  {w σ freq : α→ℝ} {W : ℝ→ℂ} {bslot Z : ℝ}

theorem matches_child (h : Matches M H hH s η₀ θ w σ freq W bslot Z)
    (C R) (B) (τ) (t) :
    Matches M H hH (child s C R B τ t) η₀
      (fun i=>θ i.val) (fun i=>w i.val) (fun i=>σ i.val)
      (fun i=>freq i.val) W bslot Z := by
  constructor
  · intro i I;exact h.character i.val I
  · intro i y;exact h.profile i.val y
  · intro i;exact h.pool i.val
  · intro i;exact h.scale i.val

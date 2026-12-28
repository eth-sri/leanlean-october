module

public import OAI.NumberTheory.DirichletL.Energy.AmplifiedRayDictionary
public import OAI.NumberTheory.DirichletL.Moments.RadialEligibleEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyActiveChildRestoration

open ConcretePrimeRowBridge HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentCommonHeightEnvelope CenteredMomentFirstAnnularInput CenteredMomentEnergyAmplifiedRayDictionary CenteredMomentDivisorAllocation CenteredMomentDivisorRetained CenteredMomentRetainedEnergy CenteredMomentRetainedProfile CenteredMomentCommonMaskEnergy

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α]

local instance {β:Type*}:DecidableEq β:=Classical.decEq _

theorem allocated_row_active (s:Input α)(C R:Ideal O)
    (B:actualAllocations (activeInput s).pools C)(τ:Character)(v:ℝ)
    (D:Ideal O)(a:Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2)))
    (z:O)(W₁ W₂:ℝ→ℂ)(X₁ X₂:ℝ):
    let d : CenteredMomentEligibleEnergy.Data (CenteredMomentCommonProfile.liveIndices B.val) :=
      commonData (withHeight (activeInput s) τ v) C R
        ⟨B.val, by simpa only [withHeight, Input.pools] using B.property⟩
    let e : CenteredMomentEligibleEnergy.Data (CenteredMomentCommonProfile.liveIndices B.val) :=
      commonData (withHeight s τ v) C R
        ⟨B.val, by simpa only [withHeight, Input.pools, restoreAllocation_val]
          using (restoreAllocation s C B).property⟩
    allocatedPositiveRow d.η d.m d.A z d.t d.slots d.coefficient d.P D a W₁ W₂ X₁ X₂=
      allocatedPositiveRow e.η e.m e.A z e.t e.slots e.coefficient e.P D a W₁ W₂ X₁ X₂ := by
  change positiveSlotRow τ
      (CenteredMomentSecondHeightFamily.fixedBadMask * idealGenerator (R * C)) 1 z
      (dilated W₁ (clipDilation (X₁ / Ideal.absNorm (CenteredMomentDivisorRectangle.selectedPlain D a 0))))
      (dilated W₂ (clipDilation (X₂ / Ideal.absNorm (CenteredMomentDivisorRectangle.selectedPlain D a 1))))
      (fun i : CenteredMomentDivisorRaw.liveIndices D a => (activeInput s).slots i.val.val)
      (fun i => (activeInput s).toData.coefficient i.val.val)
      (fun i => (activeInput s).P i.val.val) v _ _ =
    positiveSlotRow τ
      (CenteredMomentSecondHeightFamily.fixedBadMask * idealGenerator (R * C)) 1 z
      (dilated W₁ (clipDilation (X₁ / Ideal.absNorm (CenteredMomentDivisorRectangle.selectedPlain D a 0))))
      (dilated W₂ (clipDilation (X₂ / Ideal.absNorm (CenteredMomentDivisorRectangle.selectedPlain D a 1))))
      (fun i : CenteredMomentDivisorRaw.liveIndices D a => s.slots i.val.val)
      (fun i => s.toData.coefficient i.val.val)
      (fun i => s.P i.val.val) v _ _
  unfold positiveSlotRow
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  have hz (f : Ideal O → ℂ) : heightCoefficient f 0 = f := by
    funext I
    simp [heightCoefficient]
  simpa only [hz] using rowSlot_active s i.val.val τ
    (CenteredMomentSecondHeightFamily.fixedBadMask * idealGenerator (R * C)) 1 z v 0

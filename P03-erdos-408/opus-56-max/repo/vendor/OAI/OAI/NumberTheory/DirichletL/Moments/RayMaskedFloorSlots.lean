module

public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceRayPrime
public import OAI.NumberTheory.DirichletL.Moments.CommonMaskEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRayMaskedFloor

open HeckeFamily CenteredMomentNaturalRowSource CenteredMomentCommonMaskExpansion CenteredMomentCommonMaskEnergy CenteredMomentWholeSlotDeletion CenteredMomentHeckeSlots CenteredMomentSecondHeightFamily

lemma natural_slot_eq {η } {z } (F : NaturalRow η z)
    (pool) (β) (P t) :
    naturalSlot F.character pool (heightCoefficient β t) P=
      normalizedSlot η fixedBadMask 1 z pool β t P := by
  unfold naturalSlot normalizedSlot rowSlot
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  rw [F.ideal]
  simp only [heightCoefficient,one_mul]
  ring

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedEnergy
public import OAI.NumberTheory.DirichletL.Moments.FirstAllocationGaussEnergy
public import OAI.NumberTheory.DirichletL.Moments.FirstMaskedInput

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstPhysicalSource

open HeckeFamily ConcretePrimeRowBridge CenteredMomentFirstAmplificationChoice CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput CenteredMomentCommonAllocationSum

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

variable (s : Input ι)

lemma original_rawVolume (R seed : Ideal O) :
    CenteredMomentFirstAllocationGaussEnergy.rawVolume (original s R seed)=volume s := by
  simp [CenteredMomentFirstAllocationGaussEnergy.rawVolume,original,volume]

variable (C R seed L : Ideal O) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ)

lemma allocated_input_volume :
    CenteredMomentFirstAllocationGaussEnergy.rawVolume (allocatedData (original s R seed) C L B)=
      volume (child s C R B τ t) := by
  simp only [CenteredMomentFirstAllocationGaussEnergy.rawVolume,allocatedData,original,
    volume,child,commonData,one_mul,div_mul_div_comm]

lemma allocated_input_energy (W) (K) :
    CenteredMomentFirstAllocationGaussEnergy.allocatedEnergy (original s R seed) C L B τ t W K /
      CenteredMomentFirstAllocationGaussEnergy.rawVolume (allocatedData (original s R seed) C L B)=
      childNormalizedGaussSource s C R L B τ t W K := by
  obtain ⟨hc,hb⟩ := show (allocatedData (original s R seed) C L B).columns= (original (child s C R B τ t) (R*C) L).columns ∧ (allocatedData (original s R seed) C L B).beta= (original (child s C R B τ t) (R*C) L).beta by
      have hh := child_columns s C R L B τ t
      simpa only [OriginalData.columns,OriginalData.beta,allocated_pools,allocated_profile,original] using hh
  unfold CenteredMomentFirstAllocationGaussEnergy.allocatedEnergy
  rw [hc,hb,allocated_input_volume s C R seed L B τ t]
  rfl

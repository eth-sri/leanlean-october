module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalOriginalMask

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstPhysicalZeroRadius

open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic CenteredMomentFirstPhysicalSource CenteredMomentFirstRetainedNorm CenteredMomentFirstSourceReduction CenteredMomentCanonicalFirst

local notation "O" => HeckeFamily.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (s : Input ι) (R seed : Ideal O) (h₁ : s.W₁ 0=0) (h₂ : s.W₂ 0=0) (hH : sourceRadius s≤0)
include h₁ h₂ hH

omit [DecidableEq ι] in
lemma coefficient_zero (I : Ideal O) :
    CenteredMomentOriginalCommonHarmonic.coefficient s R seed I=0 := by
  by_contra h
  obtain ⟨hI,hN⟩ := original_column_norm s R seed I h₁ h₂ h
  have hn : 1≤(I.absNorm:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  linarith

variable (m A : O)

section
variable (t : ℝ) (S : Finset (Ideal O)) (C D : Ideal O) (hC : Supported C) (hD : Supported D)

omit [DecidableEq ι] in
lemma block_zero (E)
    (rows : Finset O) (W) (V) (K K₀ H₀ A₀ B₀) :
    block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
      C D hC hD E rows W V K K₀ H₀ A₀ B₀=0 := by
  simp [block,CenteredMomentFirstPhysicalSource.coefficient,coefficient_zero s R seed h₁ h₂ hH]

omit [DecidableEq ι] in
lemma sectorMass_zero (W) (K X Z ξ) :
    sectorMass s R seed m A t S C D hC hD W K X Z ξ=0 := by
  unfold sectorMass
  simp only [block_zero s R seed h₁ h₂ hH,norm_zero,Finset.sum_const_zero]

end

omit [DecidableEq ι] in
theorem physicalMass_zero (W) (K Z ξ) :
    physicalMass s R seed m A W K Z ξ=0 := by
  unfold physicalMass
  simp only [sectorMass_zero s R seed h₁ h₂ hH,Finset.sum_const_zero]

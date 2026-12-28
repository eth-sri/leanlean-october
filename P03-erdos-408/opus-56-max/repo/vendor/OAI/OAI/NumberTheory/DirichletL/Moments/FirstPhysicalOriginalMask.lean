module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedFamily
public import OAI.NumberTheory.DirichletL.Moments.FirstSourceReduction
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildInput

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstPhysicalOriginalMask

open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput CenteredMomentFirstPhysicalSource CenteredMomentFirstMaskedFamily CenteredMomentSecondHeightFamily CenteredMomentFirstRetainedNorm CenteredMomentFirstSourceReduction CenteredMomentCanonicalFirst

local notation "O" => HeckeFamily.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (s : Input ι) (R seed : Ideal O)

omit [DecidableEq ι] in
lemma original_coefficient (C I : Ideal O)
    (hI : Supported I) (t) :
    CenteredMomentFirstPhysicalSource.coefficient s.η (fixedBadMask*idealGenerator R) 1 t
      (CenteredMomentOriginalCommonHarmonic.coefficient s R seed) C I =
    CenteredMomentFirstPhysicalSource.coefficient s.η fixedBadMask 1 t
      (CenteredMomentOriginalCommonHarmonic.coefficient s R seed) C I := by
  unfold CenteredMomentFirstPhysicalSource.coefficient
  by_cases h : CenteredMomentOriginalCommonHarmonic.coefficient s R seed (C*I)=0
  · grind
  · have hw := rowWeight_mask_factor s.η (idealGenerator R) I hI t
    change CenteredMomentHeckeExpansion.rowWeight s.η (fixedBadMask*idealGenerator R) 1 1 t I =
      idealMask (idealGenerator R) I * CenteredMomentHeckeExpansion.rowWeight s.η fixedBadMask 1 1 t I at hw
    rw [hw]
    simp only [idealMask, span_idealGenerator, show IsCoprime I R from (beta_coprime (original s R seed) (C*I) h).of_mul_left_right, ite_true, one_mul]

section
variable (t : ℝ) (S : Finset (Ideal O)) (C D : Ideal O) (hC : Supported C) (hD : Supported D)

omit [DecidableEq ι] in
theorem original_block
    (E) (rows : Finset O) (W)
    (V) (K K₀ H₀ A₀ B₀) :
    block s.η (fixedBadMask*idealGenerator R) 1 t S
      (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
      C D hC hD E rows W V K K₀ H₀ A₀ B₀ =
    block s.η fixedBadMask 1 t S
      (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
      C D hC hD E rows W V K K₀ H₀ A₀ B₀ := by
  unfold block
  apply congrArg (fun z : ℂ => inactiveWeight C D E * z)
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  dsimp only
  rw [original_coefficient s R seed C a (column_supported C C hC.1 S a) t,
    original_coefficient s R seed D b (column_supported C D hD.1 S b) t]

omit [DecidableEq ι] in
lemma original_sectorMass
    (W) (K X Z ξ) :
    sectorMass s R seed (fixedBadMask*idealGenerator R) 1 t S C D hC hD W K X Z ξ =
    sectorMass s R seed fixedBadMask 1 t S C D hC hD W K X Z ξ := by
  unfold sectorMass
  simp_rw [original_block]

end

omit [DecidableEq ι] in
theorem original_physicalMass
    (W) (K Z ξ) :
    physicalMass s R seed (fixedBadMask*idealGenerator R) 1 W K Z ξ =
    physicalMass s R seed fixedBadMask 1 W K Z ξ := by
  unfold physicalMass
  simp_rw [original_sectorMass]

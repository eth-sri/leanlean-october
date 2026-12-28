module

public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedAssembly
public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedActive
public import OAI.NumberTheory.DirichletL.Moments.FirstTailAggregate

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstRetainedNorm

open ActualEisensteinCubic ConcretePrimeRowBridge HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstRetainedAssembly CenteredMomentFirstRetainedActive CenteredMomentFirstSectorTransform CenteredMomentFirstSectors CenteredMomentHeckeExpansion CenteredMomentFirstPhysicalSource CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentSourceRow CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentLogDyadic

open CenteredMomentActiveSource (activeSource)

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (s : CenteredMomentCommonRadialData.Input ι) (Rbad seed : Ideal O)

section
variable (m A : O) (t : ℝ) (S : Finset (Ideal O)) (C D : Ideal O) (hC : Supported C) (hD : Supported D) (W : 𝓢(ℝ,ℂ)) (K X Z ξ : ℝ)

def sector :=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    let R:=frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ
    ∑n:Blocks (effectiveScale C D E K) R
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/ C.absNorm)
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/ D.absNorm),
      block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)
        C D hC hD E (CenteredMomentSecondRetainedRows.retainedRows R 1) W
        (fun _=>logAnnulus) K (dyadicScale (n 0)) (dyadicScale (n 1))
        (dyadicScale (n 2)) (dyadicScale (n 3))

def sectorMass :=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    let R:=frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ
    ∑n:Blocks (effectiveScale C D E K) R
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/ C.absNorm)
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/ D.absNorm),
      ‖block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)
        C D hC hD E (CenteredMomentSecondRetainedRows.retainedRows R 1) W
        (fun _=>logAnnulus) K (dyadicScale (n 0)) (dyadicScale (n 1))
        (dyadicScale (n 2)) (dyadicScale (n 3))‖

end

variable (hz₁ : s.W₁ 0=0) (hz₂ : s.W₂ 0=0) (m A : O) (t : ℝ) (S : Finset (Ideal O)) (W : 𝓢(ℝ,ℂ)) (K X Z ξ : ℝ) (hK : 0<K)
include hz₁ hz₂ hK

theorem original_active_sectors:
    let β:=CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed
    let T:=activeSource S β
    CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A t S β W K X Z ξ=
      ∑p:commonLabels (supportedColumns T) (supportedColumns T),
        rowWeight s.η m A 1 t p.val.1*star (rowWeight s.η m A 1 t p.val.2)*
        sector s Rbad seed m A t T p.val.1 p.val.2
          (commonLabels_supported T p).1 (commonLabels_supported T p).2 W K X Z ξ:=by
  dsimp only
  rw [←retained_energy_active s.η m A t S _ W K X Z ξ]
  exact show CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A t (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)) (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed) W K X Z ξ= ∑p:commonLabels (supportedColumns (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed))) (supportedColumns (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed))), rowWeight s.η m A 1 t p.val.1*star (rowWeight s.η m A 1 t p.val.2)* physicalSector s Rbad seed m A t (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)) p.val.1 p.val.2 (commonLabels_supported (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)) p).1 (commonLabels_supported (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)) p).2 W K X Z ξ by
      rw [retained_energy_blocks]
      apply Finset.sum_congr rfl
      intro p hp
      apply congrArg
      unfold infiniteSector physicalSector
      apply Finset.sum_congr rfl
      intro E hE
      exact original_retained_dyadic s Rbad seed hz₁ hz₂ m A t (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)) p.val.1 p.val.2
        (commonLabels_supported (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)) p).1 (commonLabels_supported (OAI.SevenEighths.CenteredMomentActiveSource.activeSource S (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)) p).2 E W K _ hK

theorem original_retained_norm:
    let β:=CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed
    let T:=activeSource S β
    ‖CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A t S β W K X Z ξ‖≤
      ∑p:commonLabels (supportedColumns T) (supportedColumns T),
        sectorMass s Rbad seed m A t T p.val.1 p.val.2
          (commonLabels_supported T p).1 (commonLabels_supported T p).2 W K X Z ξ:=by
  dsimp only
  rw [original_active_sectors s Rbad seed hz₁ hz₂ m A t S W K X Z ξ hK]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro p hp
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by
      rw [norm_mul,norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (CenteredMomentFirstTailAggregate.rowWeight_norm_le_one _ _ _ _ _ _
          (commonLabels_supported _ p).1.1)).trans
        (CenteredMomentFirstTailAggregate.rowWeight_norm_le_one _ _ _ _ _ _
          (commonLabels_supported _ p).2.1))).trans (by
              unfold sector sectorMass
              refine (norm_sum_le _ _).trans ?_
              apply Finset.sum_le_sum
              intro E hE
              exact norm_sum_le _ _)

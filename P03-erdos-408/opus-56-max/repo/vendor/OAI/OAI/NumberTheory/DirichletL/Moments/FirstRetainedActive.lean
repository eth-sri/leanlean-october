module

public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedSector
public import OAI.NumberTheory.DirichletL.Moments.ActiveSource

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstRetainedActive

open ActualEisensteinCubic HeckeFamily CenteredMomentFirstRetainedSector CenteredMomentSourceRow CenteredMomentHeckeExpansion

open CenteredMomentActiveSource (activeSource supportedColumns_active)

local notation "O"=>ActualEisensteinCubic.O

variable (η : Character) (m A : O) (t : ℝ) (S : Finset (Ideal O)) (β : Ideal O→ℂ) (W : 𝓢(ℝ,ℂ)) (K X Z ξ : ℝ)

theorem retained_energy_sum:
    CenteredMomentFirstSectorLocalization.retainedEnergy η m A t S β W K X Z ξ=
      ∑I∈supportedColumns S,∑J∈supportedColumns S,
        β I*rowWeight η m A 1 t I *star (β J*rowWeight η m A 1 t J) *
          CenteredMomentFirstRetainedSector.retainedKernel I J W K X Z ξ:=by
  unfold CenteredMomentFirstSectorLocalization.retainedEnergy
  conv_rhs=>rw [←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro I hI
  conv_rhs=>rw [←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [retainedKernel_eq I J (Finset.mem_filter.mp I.property).2 (Finset.mem_filter.mp J.property).2]

theorem retained_energy_active:
    CenteredMomentFirstSectorLocalization.retainedEnergy η m A t (activeSource S β) β W K X Z ξ=
      CenteredMomentFirstSectorLocalization.retainedEnergy η m A t S β W K X Z ξ:=by
  rw [retained_energy_sum,retained_energy_sum,supportedColumns_active]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hi:β I=0
  · simp [hi]
  grind

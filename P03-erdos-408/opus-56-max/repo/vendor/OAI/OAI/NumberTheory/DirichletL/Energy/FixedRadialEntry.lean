module

public import OAI.NumberTheory.DirichletL.Energy.FixedRadialSource
public import OAI.NumberTheory.DirichletL.Energy.ZeroComparison

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyFixedRadialEntry

open ConcretePrimeRowBridge CenteredMomentSourceMass CenteredMomentCommonRadialData CenteredMomentEnergyOriginalSource CenteredMomentEnergyFixedRadialSource CenteredMomentSourceRow CenteredMomentSecondHeightFamily CenteredMomentAmplificationChildInput CenteredMomentOriginalCommonHarmonic CenteredMomentRadialEligibleEnergy

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=energyOriginalSourceDecidableSum

theorem original_comparison (b)(hb:0<b):
    ∃Ψ:𝓢(ℝ,ℂ),Function.support Ψ ⊆Set.Icc (-1) (b+1) ∧
      (∀x,0≤(Ψ x).re) ∧ ∀s:Input ι,∀R:Ideal O,∀r:Radial,
      Function.support r.profile ⊆Set.Iic b→
      CenteredMomentInductionEnergy.energy s.η (fixedBadMask*idealGenerator R) 1 s.t
        s.W₁ s.W₂ s.slots s.toData.coefficient s.P s.X₁ s.X₂ r.keep r.profile r.scale ≤
      2*QuadraticInitialBound.diagonalControl r.profile*
        ‖finiteHeckeEnergy s.η fixedBadMask 1 s.t
          (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R 1) Ψ r.scale‖/volume s+
      2*CenteredMomentInductionEnergy.energy s.η (fixedBadMask*idealGenerator R) 1 s.t
        s.W₁ s.W₂ s.slots s.toData.coefficient s.P s.Y₁ s.Y₂ r.keep r.profile r.scale :=by
  obtain ⟨Ψ,hs,hn,hh⟩:=show ∃Ψ:𝓢(ℝ,ℂ),Function.support (Ψ:ℝ→ℂ)⊆Set.Icc (-1) (b+1) ∧ (∀x,0≤(Ψ x).re) ∧ ∀Φ:𝓢(ℝ,ℂ),Function.support (Φ:ℝ→ℂ)⊆Set.Iic b→ ∀(η:OAI.SevenEighths.HeckeFamily.Character)(m A:O)(t:ℝ)(S:Finset (Ideal O))(c:Ideal O→ℂ)(K:ℝ),0<K→ ‖finiteHeckeEnergy η m A t S c Φ K‖≤ OAI.QuadraticInitialBound.diagonalControl Φ*‖finiteHeckeEnergy η m A t S c Ψ K‖ by grind [exists_fixed_bump, finite_energy_domination]
  refine ⟨Ψ,hs,hn,?_⟩
  intro s R r hr
  apply (positive_energy_comparison s R r).trans
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (volume_pos s).le
  linarith [mul_le_mul_of_nonneg_left (hh r.profile hr s.η fixedBadMask 1 s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R 1) r.scale r.scale_pos) (by norm_num : (0:ℝ)≤2)]

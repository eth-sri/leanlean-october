module

public import OAI.NumberTheory.DirichletL.Energy.ZeroReferenceChild
public import OAI.NumberTheory.DirichletL.Energy.ZeroGrowth

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyZeroGrowthChild

open HeckeDyadic QuadraticInitialBound CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyZeroGrowth CenteredMomentEnergyZeroReferenceChild CenteredMomentEnergyReferenceLowChild CenteredMomentEnergyReferenceState CenteredMomentEnergyReferenceChild CenteredMomentOriginalRadialComparison CenteredMomentAllocatedNaturalRadial

local notation "O"=>HeckeFamily.O

theorem independent_from_growth
    (a b bΦ Bmask L Mcap ε Z:ℝ)(Q)
    (degree)(S)(C)
    (hlow:ZeroGrowthAt Q a b bΦ Bmask L Mcap ε Z degree S C)
    (hB:0≤Bmask)(ha:0<a)(s:NaturalState Z Bmask bΦ)(hQ:s.fixedModulus=Q)
    (hs:s.width≤Mcap)(W₁ W₂:𝓢(ℝ,ℂ))
    (hs₁:Function.support W₁ ⊆Set.Icc a b)
    (hs₂:Function.support W₂ ⊆Set.Icc a b)
    (t₁ t₂ X₁ X₂)(hX₁:0<X₁)(hX₂:0<X₂)(hc₁:X₁≤Z^L)(hc₂:X₂≤Z^L)
    :
    radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false W₁ X₁ 0 t₁*
      polynomial (naturalCharacter s.character z) false W₂ X₂ 0 t₂)
      (effectiveState s).radial.keep s.radial.profile s.radial.scale≤
      C*diagonalControl s.radial.profile*
        (independentProfiles ha W₁ W₂ hs₁ hs₂ t₁ t₂).control S ^2*Z^(max s.width (length Z X₁+length Z X₂)+ε) :=by
  rw [independent_energy s hB ha W₁ W₂ hs₁ hs₂ t₁ t₂ X₁ X₂ hX₁ hX₂]
  simpa only [unitBudgetState,unpuncturedState,NaturalState.width,
    norm_zero,add_zero,one_pow,mul_one,effectiveState,effectiveRadial] using hlow (unitBudgetState s hB) hQ hs
          (independentProfiles ha W₁ W₂ hs₁ hs₂ t₁ t₂) 0 X₁ X₂ hX₁ hX₂ hc₁ hc₂

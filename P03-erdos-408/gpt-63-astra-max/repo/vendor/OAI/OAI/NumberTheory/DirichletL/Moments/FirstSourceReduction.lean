module

public import OAI.NumberTheory.DirichletL.Moments.SourceInputZeroUniform
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailNatural
public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedNorm

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceInputFirstRemainder
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic
open CenteredMomentSourceMass CenteredMomentSourceRow CenteredMomentExceptionalAmplitudePair
open CenteredMomentSourceInputTailUniform CenteredMomentSourceInputZeroUniform
open CenteredMomentSourceInputFirstSectorTail
variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

omit [DecidableEq ι] in
theorem original_first_remainder (hi:ι→ℝ)(wlo whi B ε ξ saving:ℝ)
    (hhi:∀i,0≤hi i)(hwlo:0<wlo)(hwhi:0≤whi)(hB:0≤B)(hε:0<ε)(hξ:0<ξ):
    ∃Sdiag Stail:Finset (ℕ×ℕ),∃Cdiag Ctail:ℝ,0<Cdiag ∧ 0<Ctail ∧
      ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s:Input ι)(W₁ W₂:𝒮ℂ),
      s.W₁=W₁→s.W₂=W₂→Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→
      Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→(∀i,s.hi i≤hi i)→
      ∀(m A:HeckeO),ConcretePrimeRowBridge.goodLambda∣m→(2:HeckeO)∣m→
      ∀(R seed:HeckeIdeal)(Φ:𝒮ℂ)(K:ℝ),0<K→
      volume s.toData≤Z^B→K⁻¹≤Z^B→
      ‖finiteHeckeEnergy s.η m A s.t (finiteColumns <| Fintype.piFinset s.pools)
          (coefficient s R seed) Φ K-
        CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A s.t
          (finiteColumns <| Fintype.piFinset s.pools) (coefficient s R seed) Φ K
          (volume s.toData) Z ξ‖/volume s.toData≤
      Cdiag*plainControl s W₁ W₂^2*Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^ε+
      Ctail*plainControl s W₁ W₂^2*Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving):=by
  obtain ⟨Sdiag,Cdiag,hCdiag,hdiag⟩:=first_input_zero_capped hi wlo whi B ε hhi hwlo hwhi hB hε
  obtain ⟨Stail,Ctail,hCtail,htail⟩:=local_input_tail hi wlo whi B ξ saving hhi hwlo hwhi hB hξ
  refine ⟨Sdiag,Stail,Cdiag,Ctail,hCdiag,hCtail,?_⟩
  filter_upwards [htail] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A hml hm2 R seed Φ K hK hVcap hKi
  have hd:=hdiag Z hZ.1.le s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi hVcap m A R seed Φ K hK.le
  have ht:=hZ.2 s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K hK hVcap hKi
  rw [CenteredMomentFirstSectorLocalization.finiteHeckeEnergy_sector_localized
    s.η m A s.t hml hm2 (finiteColumns <| Fintype.piFinset s.pools)
    (coefficient s R seed) Φ K (volume s.toData) Z ξ hK,
    show ∀a b c:ℂ,a+b+c-b=a+c by intros;ring]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (volume_pos s).le |>.trans_eq
    (add_div _ _ _) |>.trans <| add_le_add hd ht

end OAI.SevenEighths.CenteredMomentSourceInputFirstRemainder

namespace OAI.SevenEighths.CenteredMomentFirstSourceReduction
open scoped Classical SchwartzMap
open Filter HeckeFamily CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic
open CenteredMomentSourceMass CenteredMomentSourceRow CenteredMomentExceptionalAmplitudePair
open CenteredMomentSourceInputTailUniform CenteredMomentSourceInputFirstRemainder
open CenteredMomentFirstRetainedNorm CenteredMomentFirstSectorTransform CenteredMomentFirstSectors
open CenteredMomentActiveSource (activeSource)
variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

def physicalMass (s:Input ι)(R seed:HeckeIdeal)(m A:HeckeO)(Φ:𝒮ℂ)(K Z ξ:ℝ):ℝ:=
  let β:=coefficient s R seed
  let T:=activeSource (finiteColumns <| Fintype.piFinset s.pools) β
  ∑p:commonLabels (supportedColumns T) (supportedColumns T),
    sectorMass s R seed m A s.t T p.val.1 p.val.2
      (commonLabels_supported T p).1 (commonLabels_supported T p).2 Φ K
      (volume s.toData) Z ξ

theorem original_first_physical_reduction (hi:ι→ℝ)(wlo whi B ε ξ saving:ℝ)
    (hhi:∀i,0≤hi i)(hwlo:0<wlo)(hwhi:0≤whi)(hB:0≤B)(hε:0<ε)(hξ:0<ξ):
    ∃Sdiag Stail:Finset (ℕ×ℕ),∃Cdiag Ctail:ℝ,0<Cdiag ∧ 0<Ctail ∧
      ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s:Input ι)(W₁ W₂:𝒮ℂ),
      s.W₁=W₁→s.W₂=W₂→Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→
      Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→(∀i,s.hi i≤hi i)→
      ∀(m A:HeckeO),ConcretePrimeRowBridge.goodLambda∣m→(2:HeckeO)∣m→
      ∀(R seed:HeckeIdeal)(Φ:𝒮ℂ)(K:ℝ),0<K→
      volume s.toData≤Z^B→K⁻¹≤Z^B→
      ‖finiteHeckeEnergy s.η m A s.t (finiteColumns <| Fintype.piFinset s.pools)
          (coefficient s R seed) Φ K‖/volume s.toData≤
      physicalMass s R seed m A Φ K Z ξ/volume s.toData+
      Cdiag*plainControl s W₁ W₂^2*Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^ε+
      Ctail*plainControl s W₁ W₂^2*Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving):=by
  obtain ⟨Sdiag,Stail,Cdiag,Ctail,hCdiag,hCtail,hrem⟩:=
    original_first_remainder hi wlo whi B ε ξ saving hhi hwlo hwhi hB hε hξ
  refine ⟨Sdiag,Stail,Cdiag,Ctail,hCdiag,hCtail,?_⟩
  filter_upwards [hrem] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A hml hm2 R seed Φ K hK hVcap hKi
  have hz (W:𝒮ℂ)(hs:Function.support (W:ℝ→ℂ)⊆Set.Icc wlo whi):W 0=0:=by
    by_contra hn
    exact not_le_of_gt hwlo (hs hn).1
  have hr:=original_retained_norm s R seed (he₁.symm ▸ hz W₁ hs₁) (he₂.symm ▸ hz W₂ hs₂)
    m A s.t (finiteColumns <| Fintype.piFinset s.pools) Φ K (volume s.toData) Z ξ hK
  change ‖CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A s.t
    (finiteColumns <| Fintype.piFinset s.pools) (coefficient s R seed) Φ K
      (volume s.toData) Z ξ‖≤physicalMass s R seed m A Φ K Z ξ at hr
  have he:=hZ.2 s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A hml hm2 R seed Φ K hK hVcap hKi
  have hdiv:=div_le_div_of_nonneg_right (norm_le_norm_sub_add
    (finiteHeckeEnergy s.η m A s.t (finiteColumns <| Fintype.piFinset s.pools) (coefficient s R seed) Φ K)
    <| CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A s.t
      (finiteColumns <| Fintype.piFinset s.pools) (coefficient s R seed) Φ K (volume s.toData) Z ξ) (volume_pos s).le
  rw [add_div] at hdiv
  have hrdiv:=div_le_div_of_nonneg_right hr (volume_pos s).le
  linarith

end OAI.SevenEighths.CenteredMomentFirstSourceReduction

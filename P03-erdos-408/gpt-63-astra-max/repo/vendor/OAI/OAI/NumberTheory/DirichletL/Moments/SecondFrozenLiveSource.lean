module

public import OAI.NumberTheory.DirichletL.Moments.SecondFrozenSupported
public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptionalChosenBlock
public import OAI.NumberTheory.DirichletL.Moments.SecondRetainedRatioScalar
public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptionalAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondFrozenPhysical
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentSecondSectorColumns CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalScalar
open CenteredMomentRestrictedEnergy CenteredMomentMobiusRegroup CenteredMomentHeckeColumnWindow
open CenteredMomentSectorLocalization RayFourExpansion CenteredMomentSecondWindowBudget
open CenteredMomentSecondNonexceptionalPhysical CenteredMomentSourceLiveColumn Filter
open CenteredMomentCommonHeightEnvelope CenteredMomentCommonRadialData
open CenteredMomentCommonRadialPointwise CenteredMomentRadialEligibleEnergy
open CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentCommonAllocationSum
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2) := Classical.decEq _

open CenteredMomentSecondOriginalChildren CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondWholeKernel CenteredMomentExceptionalAmplitudePair

theorem actual_physical_from_supported_children (lo hi:ι→ℝ) (W : 𝒮ℂ) (decay J₁ J₂ : ℕ) (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C0 Ce:ℝ,0<C0 ∧ 0<Ce ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Kphys:ℝ,0<Kphys → ∀n:Fin 4→ℤ,
      let r:=dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))
      ;
      ∀(η:Character) (τ:RayCharacter→Character) (t:ℝ) (s:Input ι),
      (∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) → ∀R0 seed:EisIdeal,
      let S:=finiteColumns <| Fintype.piFinset s.pools
      let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
        <| profileCoefficient R0 s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
      ∀(C D:EisIdeal) (hC:Supported C) (hD:Supported D),
      seed∣C → seed∣D → 𝒩 C≤Z^B → 𝒩 D≤Z^B →
      primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
      let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
      (∀χ:RayCharacter,∀I:EisIdeal,Supported I → IsCoprime C I ∨ IsCoprime D I → ∀v:ℝ,
        heightCoeff (τ χ) v I=heightCoeff η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)) →
      ∀Hsource:ℝ,(∀I,β I≠0→𝒩 I≤Hsource) →
      Hsource/𝒩 D≤Z^B →
      ∀(R:ℝ) (rows:Finset Eis),
      ∀(Q:EisIdeal) (m:Eis) (χ₀:RayCharacter),Q≤⟮(72:Eis)⟯ →
      ConcretePrimeRowBridge.goodLambda∣m → (2:Eis)∣m →
      (∀z∈rows,nonexceptional η χ₀ Q m A z) →
      ∀(Φ:𝒮ℂ) (H:ℝ),∀hH:0<H,
      ∀hΦ:(∀z:Eis,0≤(Φ <| normValue z/H).re), (∀z∈rows,1≤(Φ <| normValue z/H).re) →
      ∀E₁ E₂:ℝ,
      0≤E₁ → 0≤E₂ →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),𝒩 L≤Hsource/𝒩 D → Squarefree L →
        ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools C,
        frozenCoefficient b.val C R0 s.ν s.W s.P≠0 →
        ∀a∈commonData (withHeight s (τ χ) v) C R0 b |>.toSource.active L,
          childEnergy (commonData (withHeight s (τ χ) v) C R0 b)
            (sourceRadial (nonexceptional η χ Q m A) Φ H hH hΦ) L a≤E₁*(1+‖v‖)^(2*J₁)) →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),𝒩 L≤Hsource/𝒩 D → Squarefree L →
        ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools D,
        frozenCoefficient b.val D R0 s.ν s.W s.P≠0 →
        ∀a∈commonData (withHeight s (τ χ) v) D R0 b |>.toSource.active L,
          childEnergy (commonData (withHeight s (τ χ) v) D R0 b)
            (sourceRadial (nonexceptional η χ Q m A) Φ H hH hΦ) L a≤E₂*(1+‖v‖)^(2*J₂)) →
      ‖physicalBlock η t S β C D hC hD U R rows W Kphys n‖/volume s.toData≤
        C0*Ce*Z^(2*δ)*profileCost s*(outerScalar C D Kphys n*normalizer C D U)/
          Real.sqrt (𝒩 C*D.absNorm)*Real.sqrt (E₁*E₂)*
          heightEnvelope t^(J₁+J₂)*profileMoment J₁*profileMoment J₂/(1+r)^decay := by
  obtain ⟨C0,Ce,hC0,hCe,hkernel⟩:=CenteredMomentSecondFrozenSupported.actual_block_from_supported_children lo hi W decay J₁ J₂ B δ hB hδ
  refine ⟨C0,Ce,hC0,hCe,?_⟩
  filter_upwards [hkernel] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Kphys hKphys n r η τ t s hlo hhi R0 seed S β C D hC hD hsC hsD hnC hnD hCD U A hτ Hsource hβ hn
    R rows Q m χ₀ hQ hmLam hm2 hrows Φ H hH hΦ hmajor E₁ E₂ hE₁ hE₂ hleft hright
  have hr:0<r:=div_pos (mul_pos (dyadicScale_pos _) <| dyadicScale_pos _)
    <| mul_pos (dyadicScale_pos _) <| dyadicScale_pos _
  have hpow:0<(1+r)^decay:=pow_pos (by linarith) _
  have hh:=hZ.2 r hr η τ t s hlo hhi R0 seed C D hC hD hsC hsD hnC hnD hCD U hτ Hsource hβ hn
    R rows (fun _=>Real.log <| secondEffectiveScale C D A Kphys/dyadicScale (n 0))
    (fun z=>Real.log <| normValue z/dyadicScale (n 1))
    (dyadicScale <| n 2) (dyadicScale <| n 3) (dyadicScale_pos _) (dyadicScale_pos _)
    Q m χ₀ hQ hmLam hm2 hrows Φ H hH hΦ hmajor E₁ E₂ hE₁ hE₂ hleft hright
  change (1+r)^decay*‖normalizedBlock η t S β C D hC hD U R rows W Kphys n‖≤_ at hh
  rw [paired_core_budget s C D hC hD Ce Z δ E₁ E₂ t hCe.le
    (zero_lt_one.trans hZ.1).le hE₁ hE₂ J₁ J₂] at hh
  have ho:0≤outerScalar C D Kphys n:=by unfold outerScalar;positivity
  have hno :=normalizer_pos C D hC U |>.le
  have hp:=mul_le_mul_of_nonneg_left hh <| mul_nonneg ho hno
  have hphys:‖physicalBlock η t S β C D hC hD U R rows W Kphys n‖=
      outerScalar C D Kphys n*normalizer C D U*
        ‖normalizedBlock η t S β C D hC hD U R rows W Kphys n‖:=by
    rw [physicalBlock_eq η t S β C D hC hD U R rows (fun z hz=>hrows z hz |>.1) W Kphys hKphys n,
      norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ho,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hno]
  rw [hphys]
  apply div_le_iff₀ (volume_pos s.toData) |>.mpr
  rw [div_mul_eq_mul_div]
  apply le_div_iff₀ hpow |>.mpr
  rw [show Z^(2*δ)=Z^δ*Z^δ by
    rw [show 2*δ=δ+δ by ring,Real.rpow_add <| zero_lt_one.trans hZ.1]]
  convert hp using 1 <;> ring

end OAI.SevenEighths.CenteredMomentSecondFrozenPhysical

namespace OAI.SevenEighths.CenteredMomentSecondFrozenChosen
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentSecondSectorColumns
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalScalar
open CenteredMomentRestrictedEnergy CenteredMomentMobiusRegroup CenteredMomentSectorLocalization
open RayFourExpansion CenteredMomentSecondWindowBudget
open CenteredMomentSecondNonexceptionalChosenBlock CenteredMomentSourceLiveColumn Filter
open CenteredMomentCommonHeightEnvelope CenteredMomentCommonRadialData
open CenteredMomentCommonRadialPointwise CenteredMomentRadialEligibleEnergy
open CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentCommonAllocationSum
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2) := Classical.decEq _

open CenteredMomentSecondOriginalChildren CenteredMomentSecondPhysicalBlock
open CenteredMomentExceptionalAmplitudePair CenteredMomentSecondHeightFamily
open CenteredMomentSecondExceptionalFamily CenteredMomentSecondEnergySplit
open CenteredMomentSecondDyadicRowSupport CenteredMomentFirstAmplificationChoice
open CenteredMomentOriginalCommonHarmonic

def canonicalRadial (τ:Character)(Q:EisIdeal)(n:Fin 4→ℤ):Radial:=
  sourceRadial (fun z=>z≠0 ∧ ¬CenteredExceptionalProfile.FixedInducingRow τ Q fixedBadMask 1 z)
    ballProfile (dyadicScale <| n 1) (dyadicScale_pos _) fun _z=>ballProfile_nonneg _

theorem actual_canonical_children (lo hi:ι→ℝ) (W : 𝒮ℂ) (decay J₁ J₂ : ℕ) (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C0 Ce:ℝ,0<C0 ∧ 0<Ce ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Kphys:ℝ,0<Kphys → ∀n:Fin 4→ℤ,
      let r:=dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))
      ;
      ∀(s:Input ι) (τ:RayCharacter→Character),
      (∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) → ∀R0 seed:EisIdeal,
      let S:=finiteColumns <| Fintype.piFinset s.pools
      let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
        <| profileCoefficient R0 s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
      ∀(C D:EisIdeal) (hC:Supported C) (hD:Supported D),
      seed∣C → seed∣D → 𝒩 C≤Z^B → 𝒩 D≤Z^B →
      primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
      let _A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
      Family s.η C D hC hD U τ →
      s.W₁ 0=0 → s.W₂ 0=0 → sourceRadius s≤Z^B →
      ∀R:ℝ,
      ∀(Q:EisIdeal) (m:Eis) (χ₀:RayCharacter),Q≤⟮(72:Eis)⟯ →
      m≠0 → ConcretePrimeRowBridge.goodLambda∣m → (2:Eis)∣m →
      ∀E₁ E₂:ℝ,
      0≤E₁ → 0≤E₂ →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),𝒩 L≤sourceRadius s/𝒩 D → Squarefree L →
        ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools C,
        frozenCoefficient b.val C R0 s.ν s.W s.P≠0 →
        ∀a∈commonData (withHeight s (τ χ) v) C R0 b |>.toSource.active L,
          childEnergy (commonData (withHeight s (τ χ) v) C R0 b)
            (canonicalRadial (τ χ) Q n) L a≤E₁*(1+‖v‖)^(2*J₁)) →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),𝒩 L≤sourceRadius s/𝒩 D → Squarefree L →
        ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools D,
        frozenCoefficient b.val D R0 s.ν s.W s.P≠0 →
        ∀a∈commonData (withHeight s (τ χ) v) D R0 b |>.toSource.active L,
          childEnergy (commonData (withHeight s (τ χ) v) D R0 b)
            (canonicalRadial (τ χ) Q n) L a≤E₂*(1+‖v‖)^(2*J₂)) →
      ‖physicalBlock s.η s.t S β C D hC hD U R
        (partRows false s.η χ₀ Q m C D U R) W Kphys n‖/volume s.toData≤
        C0*Ce*Z^(2*δ)*profileCost s*(outerScalar C D Kphys n*normalizer C D U)/
          Real.sqrt (𝒩 C*D.absNorm)*Real.sqrt (E₁*E₂)*
          heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂/(1+r)^decay :=by
  obtain ⟨C0,Ce,hC0,hCe,hbound⟩:=
    CenteredMomentSecondFrozenPhysical.actual_physical_from_supported_children
      lo hi W decay J₁ J₂ B δ hB hδ
  refine ⟨C0,Ce,hC0,hCe,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Kphys hKphys n r s τ hlo hhi R0 seed S β C D hC hD hsC hsD hNC hND hCD U hf
    hz1 hz2 hH R Q m χ₀ hQ hm hml hm2 E₁ E₂ hE₁ hE₂ hleft hright
  let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
  let rows:=partRows false s.η χ₀ Q m C D U R
  have hβ:∀I:EisIdeal,β I≠0→𝒩 I≤sourceRadius s:=fun I hi => original_column_norm s R0 seed I hz1 hz2 hi |>.2
  have hHD:sourceRadius s/𝒩 D≤Z^B:=by
    have hDN:1≤𝒩 D:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1
    by_cases hp:0≤sourceRadius s
    · exact div_le_self hp hDN |>.trans hH
    · exact div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (Nat.cast_nonneg _) |>.trans
        <| Real.rpow_nonneg (zero_lt_one.trans hZ.1).le _
  have hrows:∀z∈dyadicRows rows n,nonexceptional s.η χ₀ Q m A z:=by
    intro z hz
    simpa only [rows,partRows,Bool.false_eq_true,ite_false] using Finset.mem_filter.mp (dyadicRows_subset rows n hz) |>.2
  have hmajor:∀z∈dyadicRows rows n,1≤(ballProfile <| normValue z/dyadicScale (n 1)).re:=by
    intro z hz
    simpa only [normValue_eq_embedding] using (ballProfile_majorizes (dyadicScale <| n 1) (dyadicScale_pos _) z
      (dyadicRows_norm rows n z hz).2.le)
  have hleft':∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),
      𝒩 L≤sourceRadius s/𝒩 D → Squarefree L →
      ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools C,
        frozenCoefficient b.val C R0 s.ν s.W s.P≠0 →
      ∀a∈commonData (withHeight s (τ χ) v) C R0 b |>.toSource.active L,
      childEnergy (commonData (withHeight s (τ χ) v) C R0 b)
        (sourceRadial (nonexceptional s.η χ Q m A) ballProfile (dyadicScale <| n 1)
          (dyadicScale_pos _) fun z=>ballProfile_nonneg _) L a≤E₁*(1+‖v‖)^(2*J₁):=by
    intro L hL hLN hsf χ v b hlive a ha
    rw [sourceRadial_eq_canonical hf χ Q m hm hml hm2 n]
    exact hleft L hL hLN hsf χ v b hlive a ha
  have hh:=hZ.2 Kphys hKphys n s.η τ s.t s hlo hhi R0 seed C D hC hD hsC hsD hNC hND hCD U
    hf.height_eq (sourceRadius s) hβ hHD R (dyadicRows rows n) Q m χ₀ hQ hml hm2 hrows
    ballProfile (dyadicScale <| n 1) (dyadicScale_pos _) (fun z=>ballProfile_nonneg _) hmajor
    E₁ E₂ hE₁ hE₂ hleft' <| by
      intro L hL hLN hsf χ v b hlive a ha
      rw [sourceRadial_eq_canonical hf χ Q m hm hml hm2 n]
      exact hright L hL hLN hsf χ v b hlive a ha
  rwa [←physicalBlock_dyadic_rows] at hh

end OAI.SevenEighths.CenteredMomentSecondFrozenChosen

namespace OAI.SevenEighths.CenteredMomentSecondFrozenRatioCost
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentSecondSectorColumns
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentMobiusRegroup
open CenteredMomentSectorLocalization RayFourExpansion CenteredMomentSecondWindowBudget
open CenteredMomentSourceLiveColumn Filter CenteredMomentCommonHeightEnvelope
open CenteredMomentCommonRadialData CenteredMomentCommonRadialPointwise
open CenteredMomentRadialEligibleEnergy CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentCommonAllocationSum
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2) := Classical.decEq _

open CenteredMomentSecondPhysicalBlock CenteredMomentExceptionalAmplitudePair
open CenteredMomentSecondExceptionalFamily CenteredMomentSecondEnergySplit
open CenteredMomentOriginalCommonHarmonic CenteredMomentSecondNonexceptionalChosenBlock
open CenteredMomentSecondNonexceptionalScalar CenteredMomentSecondRadicalBudget
open CenteredMomentSecondRetainedRatioScalar

theorem actual_canonical_child_ratio_cost (lo hi:ι→ℝ) (W : 𝒮ℂ) (J₁ J₂ : ℕ) (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃Ck:ℝ,0<Ck ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Kphys:ℝ,0<Kphys → ∀n:Fin 4→ℤ,
      let _r:=dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))
      ;
      ∀(s:Input ι) (τ:RayCharacter→Character),
      (∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) → ∀R0 seed:EisIdeal,
      let S:=finiteColumns <| Fintype.piFinset s.pools
      let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
        <| profileCoefficient R0 s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
      ∀(C D:EisIdeal) (hC:Supported C) (hD:Supported D),
      seed∣C → seed∣D → 𝒩 C≤Z^B → 𝒩 D≤Z^B →
      primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
      let _A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
      Family s.η C D hC hD U τ →
      s.W₁ 0=0 → s.W₂ 0=0 → 0≤sourceRadius s → sourceRadius s≤Z^B →
      ∀R:ℝ,
      ∀(Q:EisIdeal) (m:Eis) (χ₀:RayCharacter),Q≤⟮(72:Eis)⟯ →
      m≠0 → ConcretePrimeRowBridge.goodLambda∣m → (2:Eis)∣m →
      ∀E₁ E₂:ℝ,
      0≤E₁ → 0≤E₂ →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),𝒩 L≤sourceRadius s/𝒩 D → Squarefree L →
        ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools C,
        frozenCoefficient b.val C R0 s.ν s.W s.P≠0 →
        ∀a∈(commonData (withHeight s (τ χ) v) C R0 b).toSource.active L,
          childEnergy (commonData (withHeight s (τ χ) v) C R0 b)
            (canonicalRadial (τ χ) Q n) L a≤E₁*childEnvelope s.η C D U n*(max 1 <| 1/retainedRatio n)^((1:ℝ)/6)*(1+‖v‖)^(2*J₁)) →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),𝒩 L≤sourceRadius s/𝒩 D → Squarefree L →
        ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools D,
        frozenCoefficient b.val D R0 s.ν s.W s.P≠0 →
        ∀a∈(commonData (withHeight s (τ χ) v) D R0 b).toSource.active L,
          childEnergy (commonData (withHeight s (τ χ) v) D R0 b)
            (canonicalRadial (τ χ) Q n) L a≤E₂*childEnvelope s.η C D U n*(max 1 <| 1/retainedRatio n)^((1:ℝ)/6)*(1+‖v‖)^(2*J₂)) →
      ‖physicalBlock s.η s.t S β C D hC hD U R
        (partRows false s.η χ₀ Q m C D U R) W Kphys n‖/volume s.toData≤
        Ck*Z^(2*δ)*profileCost s*(s.η.modulus.absNorm:ℝ)*sourceRadius s/
          Real.sqrt (𝒩 C*D.absNorm)*Real.sqrt (E₁*E₂)*
          heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂ :=by
  obtain ⟨C0,Ce,hC0,hCe,hbound⟩:=CenteredMomentSecondFrozenChosen.actual_canonical_children lo hi W 1 J₁ J₂ B δ hB hδ
  have hfixed:(0:ℝ)<fixedFactor:=by exact_mod_cast fixedFactor_pos
  refine ⟨4*(fixedFactor:ℝ)*(C0*Ce),by positivity,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Kphys hKphys n s τ hlo hhi R0 seed S β C D hC hD hsC hsD hNC hND hCD U hf
    hz1 hz2 hH0 hH R Q m χ₀ hQ hm hml hm2 E₁ E₂ hE₁ hE₂ hleft hright
  let rows:=partRows false s.η χ₀ Q m C D U R
  have hz:0<Z:=zero_lt_one.trans hZ.1
  have hp:=profileCost_nonneg s
  have hhgt:=heightEnvelope_pos s.t
  have hpm1:=profileMoment_nonneg J₁
  have hpm2:=profileMoment_nonneg J₂
  by_cases hzero:physicalBlock s.η s.t S β C D hC hD U R rows W Kphys n=0
  · rw [hzero,norm_zero,zero_div]
    positivity
  have hβ:∀I:EisIdeal,β I≠0→𝒩 I≤sourceRadius s:=
    fun I hi=>(original_column_norm s R0 seed I hz1 hz2 hi).2
  let E:=childEnvelope s.η C D U n*(max 1 <| 1/retainedRatio n)^((1:ℝ)/6)
  have hdyad:0<dyadicScale (n 1):=dyadicScale_pos _
  have hE:0≤E:=by unfold E childEnvelope;positivity
  have hl:∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),
      𝒩 L≤sourceRadius s/𝒩 D → Squarefree L →
      ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools C,
        frozenCoefficient b.val C R0 s.ν s.W s.P≠0 →
      ∀a∈(commonData (withHeight s (τ χ) v) C R0 b).toSource.active L,
      childEnergy (commonData (withHeight s (τ χ) v) C R0 b) (canonicalRadial (τ χ) Q n) L a≤
        (E₁*E)*(1+‖v‖)^(2*J₁):=by
    intro L hL hLN hsf χ v b hlive a ha
    simpa only [E,mul_assoc] using hleft L hL hLN hsf χ v b hlive a ha
  have hr:∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),
      𝒩 L≤sourceRadius s/𝒩 D → Squarefree L →
      ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools D,
        frozenCoefficient b.val D R0 s.ν s.W s.P≠0 →
      ∀a∈(commonData (withHeight s (τ χ) v) D R0 b).toSource.active L,
      childEnergy (commonData (withHeight s (τ χ) v) D R0 b) (canonicalRadial (τ χ) Q n) L a≤
        (E₂*E)*(1+‖v‖)^(2*J₂):=by
    intro L hL hLN hsf χ v b hlive a ha
    simpa only [E,mul_assoc] using hright L hL hLN hsf χ v b hlive a ha
  have hh:=hZ.2 Kphys hKphys n s τ hlo hhi R0 seed C D hC hD hsC hsD hNC hND hCD U hf
    hz1 hz2 hH R Q m χ₀ hQ hm hml hm2 (E₁*E) (E₂*E) (mul_nonneg hE₁ hE) (mul_nonneg hE₂ hE) hl hr
  have hsqrt:Real.sqrt ((E₁*E)*(E₂*E))=E*Real.sqrt (E₁*E₂):=by
    rw [show (E₁*E)*(E₂*E)=E^2*(E₁*E₂) by ring,
      Real.sqrt_mul <| sq_nonneg E,Real.sqrt_sq hE]
  simp only [pow_one,hsqrt] at hh
  have hscalar:=actual_source_envelope_scalar_ratio s.η s.t S β C D hC hD U R rows W Kphys hKphys n
    (sourceRadius s) hβ hzero ((1:ℝ)/6) (by norm_num) <| by norm_num
  let F:ℝ:=(C0*Ce)*Z^(2*δ)*profileCost s*Real.sqrt (E₁*E₂)*
    heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂
  have hF:0≤F:=by dsimp only [F];positivity
  have hsc:=mul_le_mul_of_nonneg_left hscalar hF
  apply hh.trans
  convert hsc using 1 <;> dsimp only [F,E] <;> ring

end OAI.SevenEighths.CenteredMomentSecondFrozenRatioCost

namespace OAI.SevenEighths.CenteredMomentSecondFrozenLiveSource
open scoped Classical SchwartzMap
open Filter SevenEighths.CenteredMomentSecondNonexceptionalScalar HeckeFamily RayFourExpansion
open CenteredMomentCommonRadialData CenteredMomentSourceMass CenteredMomentOriginalCommonHarmonic
open CenteredMomentSecondFrozenRatioCost CenteredMomentSecondNonexceptionalChosenBlock
open CenteredMomentSecondNonexceptionalAggregate CenteredMomentSecondExceptionalFamily
open CenteredMomentSecondRetainedAggregate CenteredMomentSecondBlockAggregate
open CenteredMomentSecondBlockHarmonicMass CenteredMomentSecondLiveBlock
open CenteredMomentSecondEnergySplit CenteredMomentActiveSource CenteredMomentSecondPhysicalBlock
open CenteredMomentCanonicalFirst CenteredMomentSectorLocalization
open CenteredMomentSecondSectorColumns CenteredMomentCommonHeightEnvelope
open CenteredMomentCommonRadialPointwise CenteredMomentCommonAllocationSum ConcretePrimeRowBridge
open CenteredMomentExceptionalAmplitudePair CenteredMomentMobiusRegroup
open CenteredMomentRadialEligibleEnergy CenteredMomentSecondWindowBudget
open CenteredMomentSecondActivePhysicalDictionary CenteredMomentSourceLiveColumn
open CenteredMomentSecondRetainedRatioScalar
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

theorem original_nonexceptional_energy (lo hi:ι→ℝ)(W:𝒮ℂ)(J₁ J₂:ℕ)
    (B L Cr δ ε:ℝ)(hB:0≤B)(hL:0≤L)(hCr:0<Cr)(hδ:0<δ)(hε:0<ε) :
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
    ∀s:Input ι,(∀i,s.lo i=lo i)→(∀i,s.hi i=hi i)→
      s.W₁ 0=0→s.W₂ 0=0→0≤sourceRadius s→sourceRadius s≤Z^B→
    ∀R0 seed:HeckeIdeal,Squarefree seed→seed≠0→
    let S:=finiteColumns <| Fintype.piFinset s.pools
    let β:=coefficient s R0 seed
    ∃τ:(q:ActiveLabel S β)→Finset (CommonIndex q.val.1 q.val.2)→RayCharacter→Character,
    (∀q U,Family s.η q.val.1 q.val.2
      (commonLabels_supported (activeSource S β) _ _ q.property).1
      (commonLabels_supported (activeSource S β) _ _ q.property).2 U <| τ q U) ∧
    ∀(χ₀:RayCharacter)(Q:HeckeIdeal)(m:HeckeO),Q≤⟮(72:HeckeO)⟯→
      m≠0→goodLambda∣m→(2:HeckeO)∣m→
    ∀Kphys Tsec ξ:ℝ,0<Kphys→frequencyRadius Tsec Z ξ≤Cr*Z^L→
    ∀E₁ E₂:ℝ,0≤E₁→0≤E₂→
    (∀q∈liveLabels s.η S β,∀U:Finset <| CommonIndex q.val.1 q.val.2,
      ∀n:SourceBlocks q.val.1 q.val.2 U Kphys (frequencyRadius Tsec Z ξ) <| sourceRadius s,
      physicalBlock s.η s.t (activeSource S β) β q.val.1 q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).1
        (commonLabels_supported (activeSource S β) _ _ q.property).2 U (frequencyRadius Tsec Z ξ)
        (partRows false s.η χ₀ Q m q.val.1 q.val.2 U <| frequencyRadius Tsec Z ξ) W Kphys
        (fun i=>(n i:ℤ))≠0→
      ∀D0∈divisorPool Finset.univ fun J:sectorPool q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).2.1 S=>(J:HeckeIdeal),
      𝒩 D0≤sourceRadius s/𝒩 q.val.2→Squarefree D0→
      ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools q.val.1,
      frozenCoefficient b.val q.val.1 R0 s.ν s.W s.P≠0 →
      ∀a∈(commonData (withHeight s (τ q U χ) v) q.val.1 R0 b).toSource.active D0,
      childEnergy (commonData (withHeight s (τ q U χ) v) q.val.1 R0 b)
        (canonicalRadial (τ q U χ) Q fun i=>(n i:ℤ)) D0 a≤
          E₁*childEnvelope s.η q.val.1 q.val.2 U (fun i=>(n i:ℤ))*
          (max 1 <| 1/retainedRatio (fun i=>(n i:ℤ)))^((1:ℝ)/6)*(1+‖v‖)^(2*J₁))→
    (∀q∈liveLabels s.η S β,∀U:Finset <| CommonIndex q.val.1 q.val.2,
      ∀n:SourceBlocks q.val.1 q.val.2 U Kphys (frequencyRadius Tsec Z ξ) <| sourceRadius s,
      physicalBlock s.η s.t (activeSource S β) β q.val.1 q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).1
        (commonLabels_supported (activeSource S β) _ _ q.property).2 U (frequencyRadius Tsec Z ξ)
        (partRows false s.η χ₀ Q m q.val.1 q.val.2 U <| frequencyRadius Tsec Z ξ) W Kphys
        (fun i=>(n i:ℤ))≠0→
      ∀D0∈divisorPool Finset.univ fun J:sectorPool q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).2.1 S=>(J:HeckeIdeal),
      𝒩 D0≤sourceRadius s/𝒩 q.val.2→Squarefree D0→
      ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools q.val.2,
      frozenCoefficient b.val q.val.2 R0 s.ν s.W s.P≠0 →
      ∀a∈(commonData (withHeight s (τ q U χ) v) q.val.2 R0 b).toSource.active D0,
      childEnergy (commonData (withHeight s (τ q U χ) v) q.val.2 R0 b)
        (canonicalRadial (τ q U χ) Q fun i=>(n i:ℤ)) D0 a≤
          E₂*childEnvelope s.η q.val.1 q.val.2 U (fun i=>(n i:ℤ))*
          (max 1 <| 1/retainedRatio (fun i=>(n i:ℤ)))^((1:ℝ)/6)*(1+‖v‖)^(2*J₂))→
    ‖partEnergy false s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ <| sourceRadius s‖/volume s.toData≤
      C*Z^(2*δ+ε)*profileCost s*(s.η.modulus.absNorm:ℝ)*sourceRadius s*
        Real.sqrt (E₁*E₂)*heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂/
          𝒩 seed := by
  obtain ⟨Ck,hCk,hblock⟩:=actual_canonical_child_ratio_cost lo hi W J₁ J₂ B δ hB hδ
  obtain ⟨Cm,hCm,hmass⟩:=source_part_harmonic_bound B L Cr ε hB hL hCr hε
  refine ⟨Ck*Cm,mul_pos hCk hCm,?_⟩
  filter_upwards [hblock,hmass] with Z hZ hmassZ
  refine ⟨hZ.1,?_⟩
  intro s hlo hhi hz1 hz2 hH0 hH R0 seed hseed hseed0 S β
  have hg (q:ActiveLabel S β):=actual_common_gates s R0 seed hseed hz1 hz2 q.val.1 q.val.2 q.property
  have hs (q:ActiveLabel S β):=commonLabels_supported (activeSource S β) _ _ q.property
  choose τ hf using fun (q:ActiveLabel S β) (U:Finset (CommonIndex q.val.1 q.val.2))=>
    exists_exceptional_family s.η q.val.1 q.val.2 (hs q).1 (hs q).2 (hg q).2.2.1 U
  refine ⟨τ,hf,?_⟩
  intro χ₀ Q m hQ hm hml hm2 Kphys Tsec ξ hKphys hR E₁ E₂ hE₁ hE₂ hleft hright
  let F:=Ck*Z^(2*δ)*profileCost s*(s.η.modulus.absNorm:ℝ)*sourceRadius s*
    Real.sqrt (E₁*E₂)*heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂
  have hF:0≤F:=by
    have hp:=profileCost_nonneg s
    have ht:=heightEnvelope_pos s.t
    have hm1:=profileMoment_nonneg J₁
    have hm2:=profileMoment_nonneg J₂
    have hz:0<Z:=zero_lt_one.trans hZ.1
    dsimp only [F]
    positivity
  have hsum:=hmassZ seed hseed hseed0 S β
    (fun I _ hI=>original_column_mask s R0 seed I hI)
    (fun I _ hI=>(original_column_norm s R0 seed I hz1 hz2 hI).2.trans hH)
    false s.η χ₀ Q m s.t W Kphys Tsec ξ (sourceRadius s) (volume s.toData) F
    hKphys hR hH (volume_pos s.toData) hF
  have hlocal:∀q∈liveLabels s.η S β,∀U:Finset <| CommonIndex q.val.1 q.val.2,
      ∀n:SourceBlocks q.val.1 q.val.2 U Kphys (frequencyRadius Tsec Z ξ) <| sourceRadius s,
      ‖physicalBlock s.η s.t (activeSource S β) β q.val.1 q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).1
        (commonLabels_supported (activeSource S β) _ _ q.property).2 U (frequencyRadius Tsec Z ξ)
        (partRows false s.η χ₀ Q m q.val.1 q.val.2 U <| frequencyRadius Tsec Z ξ) W Kphys
        fun i=>(n i:ℤ)‖/volume s.toData≤F*pairWeight q.val.1 q.val.2:=by
    intro q hq U n
    by_cases hzero:physicalBlock s.η s.t (activeSource S β) β q.val.1 q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).1
        (commonLabels_supported (activeSource S β) _ _ q.property).2 U (frequencyRadius Tsec Z ξ)
        (partRows false s.η χ₀ Q m q.val.1 q.val.2 U <| frequencyRadius Tsec Z ξ) W Kphys
        (fun i=>(n i:ℤ))=0
    · rw [hzero,norm_zero,zero_div]
      exact mul_nonneg hF <| pairWeight_nonneg _ _
    · have hh:=hZ.2 Kphys hKphys (fun i=>(n i:ℤ)) s (τ q U) hlo hhi R0 seed
        q.val.1 q.val.2 (hs q).1 (hs q).2 (hg q).2.2.2.1 (hg q).2.2.2.2.1
        ((hg q).2.2.2.2.2.1.trans hH) ((hg q).2.2.2.2.2.2.trans hH) (hg q).2.2.1 U (hf q U)
        hz1 hz2 hH0 hH (frequencyRadius Tsec Z ξ) Q m χ₀ hQ hm hml hm2 E₁ E₂ hE₁ hE₂
        (hleft q hq U n hzero) <| hright q hq U n hzero
      rw [←physicalBlock_active]
      exact hh.trans_eq <| by dsimp only [F,pairWeight];ring
  apply (hsum hlocal).trans_eq
  have hp:Z^(2*δ)*Z^ε=Z^(2*δ+ε):=by rw [Real.rpow_add <| zero_lt_one.trans hZ.1]
  dsimp only [F]
  trans (Ck*Cm)*(Z^(2*δ)*Z^ε)*profileCost s*(s.η.modulus.absNorm:ℝ)*sourceRadius s*
        Real.sqrt (E₁*E₂)*heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂/𝒩 seed
  · ring
  · rw [hp]

end OAI.SevenEighths.CenteredMomentSecondFrozenLiveSource

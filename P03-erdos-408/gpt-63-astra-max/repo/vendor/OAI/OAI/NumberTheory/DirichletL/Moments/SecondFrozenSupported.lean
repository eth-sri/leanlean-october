module

public import OAI.NumberTheory.DirichletL.Moments.SecondSupportedChildren

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondFrozenSupported
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentSecondSectorColumns CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalScalar
open CenteredMomentLogDyadic CenteredMomentSmooth CenteredMomentSupport
open CenteredMomentRestrictedEnergy CenteredMomentMobiusRegroup CenteredMomentHeckeColumnWindow
open CenteredMomentSectorLocalization RayFourExpansion CenteredMomentSecondWindowBudget Filter
open CenteredMomentCommonHeightEnvelope CenteredMomentCommonRadialData
open CenteredMomentCommonRadialPointwise CenteredMomentRadialEligibleEnergy
open CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentCommonAllocationSum
open CenteredMomentSecondOriginalChildren CenteredMomentSecondSupportedChildren
open CenteredMomentSourceLiveColumn
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2) := Classical.decEq _

theorem actual_block_from_supported_children (lo hi:ι→ℝ) (W : 𝒮ℂ) (decay J₁ J₂ : ℕ) (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C0 Ce:ℝ,0<C0 ∧ 0<Ce ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀r:ℝ,0<r →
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
      ∀(R:ℝ) (rows:Finset Eis) (ρ x:Eis→ℝ) (X Y:ℝ),0<X → 0<Y →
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
      (1+r)^decay*‖∑z∈rows,retainedScalar C D U R z*
        ∑I:sectorPool C hC.1 S,∑J:sectorPool D hD.1 S,
          (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
            idealCorrelation (C*I) (D*J)
              (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
              (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) <| A*z else 0)*
            (β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J))*
              wholeKernel W (fun _=>logAnnulus) r (ρ z) (x z)
                (Real.log <| 𝒩 (I:EisIdeal)/X)
                (Real.log <| 𝒩 (J:EisIdeal)/Y)‖≤
        C0*Z^δ*(windowBudget J₁ t (core s C Ce Z δ E₁)*windowBudget J₂ t (core s D Ce Z δ E₂)) := by
  obtain ⟨Ce,hCe,hsource⟩:=CenteredMomentCommonLiveHeight.actual_height_envelope lo hi B δ hB hδ
  obtain ⟨C0,hC0,hkernel⟩:=actual_block_from_supported_envelopes W decay J₁ J₂ B δ hB hδ
  refine ⟨C0,Ce,hC0,hCe,?_⟩
  filter_upwards [hkernel] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro r hr η τ t s hlo hhi R0 seed S β C D hC hD hsC hsD hnC hnD hCD U A hτ Hsource hβ hn
    R rows ρ x X Y hX hY Q m χ₀ hQ hmLam hm2 hrows Φ H hH hΦ hmajor E₁ E₂ hE₁ hE₂ hleft hright
  have hcore (G:EisIdeal) (E:ℝ) (hE:0≤E):0≤core s G Ce Z δ E:=by
    unfold core
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCe.le <| Real.rpow_nonneg (zero_lt_one.trans hZ.1).le _)
      <| mul_nonneg (profileCost_nonneg s) hE)
      <| mul_nonneg (mul_nonneg s.X₁_pos.le s.X₂_pos.le) <| Finset.prod_nonneg fun i _=>s.P_pos i |>.le) <| Nat.cast_nonneg _
  apply hZ.2 r hr η τ t S β C D hC hD hCD U hτ Hsource hβ hn R rows ρ x X Y hX hY Q m χ₀ hQ hmLam hm2
    hrows Φ H hH hΦ hmajor (core s C Ce Z δ E₁) (core s D Ce Z δ E₂)
    (hcore C E₁ hE₁) <| hcore D E₂ hE₂
  · intro L hL hcap hsf χ v
    have hh:=hsource s hlo hhi (sourceRadial (nonexceptional η χ Q m A) Φ H hH hΦ) C hC R0 seed L hsC hsf
      E₁ Z hE₁ hZ.1 hnC (hcap.trans hn) J₁ (τ χ) v <| hleft L hL hcap hsf χ v
    simpa only [envelope_eq_core,sourceRadial,S,β,A] using hh
  · intro L hL hcap hsf χ v
    have hh:=hsource s hlo hhi (sourceRadial (nonexceptional η χ Q m A) Φ H hH hΦ) D hD R0 seed L hsD hsf
      E₂ Z hE₂ hZ.1 hnD (hcap.trans hn) J₂ (τ χ) v <| hright L hL hcap hsf χ v
    simpa only [envelope_eq_core,sourceRadial,S,β,A] using hh

end OAI.SevenEighths.CenteredMomentSecondFrozenSupported

module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalBlock
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalFixedQCanonical

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalFixedQ

section
open scoped Classical ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge UniqueFactorizationMonoid
open CenteredMomentCommonRadialData CenteredMomentCommonHeightEnvelope
open CenteredMomentCommonExceptionalCost CenteredMomentCommonWindowColumn
open CenteredMomentHeckeColumnWindow CenteredMomentSecondHeightFamily CenteredMomentLogDyadic
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentForcing CenteredMomentChildRows
open CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalCommon
universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

theorem actual_canonical_common_window (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(ε δ θ B Lbound:ℝ)
    (hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤Lbound):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s v:Input ι)(p q:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,v.lo i=lo i) → (∀i,v.hi i=hi i) →
      (∀i,1≤s.P i) → (∀i,1≤v.P i) →
      s.W₁=p.profile 0 → s.W₂=p.profile 1 → v.W₁=q.profile 0 → v.W₂=q.profile 1 →
      ∀(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R seed:HeckeIdeal),R≠0 → seed∣C → seed∣D →
      ∀rLeft rRight:ℝ,
      Z^rLeft≤s.X₁ → Z^rLeft≤s.X₂ → Z^rLeft≤s.Y₁ → Z^rLeft≤s.Y₂ →
      Z^rRight≤v.X₁ → Z^rRight≤v.X₂ → Z^rRight≤v.Y₁ → Z^rRight≤v.Y₂ →
      ∀rows:Finset HeckeO,(∀z∈rows,z≠0) →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow s.η Q fixedBadMask 1 z) →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow v.η Q fixedBadMask 1 z) →
      (∀z∈rows,(s.η.modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R.absNorm*C.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      (∀z∈rows,(v.η.modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R.absNorm*D.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      ∀(η₀:Character)(χ:RayFourExpansion.RayCharacter)(U:Finset <| CommonIndex C D),
      idealCoeff η₀ C≠0 →
      ∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (childCharacter η₀ χ) Q m
        (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z) →
      ∀Cr M:ℝ,0≤Cr → (∀z∈rows,𝒩 ⟮z⟯≤Cr*Z^M) →
      ∀θ₁ θ₂ X Y:ℝ,0<X → 0<Y →
      ∀Ds:HeckeIdeals,(∀L∈Ds,(moebius L:ℂ)≠0 → 𝒩 L≤Z^Lbound) →
      (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
        ‖windowColumn s C hC R seed L s.η s.t θ₁ X logAnnulus z‖*
        ‖windowColumn v D hD R seed L v.η v.t θ₂ Y logAnnulus z‖)≤
        K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6))*
          Z^((M-4*Real.logb Z 𝒩 (forcingIdeal (fun P:CommonIndex C D=>P.val)
            (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6+
            2*ε+δ-max (max (rLeft-Real.logb Z 𝒩 C) 0)
              (max (rRight-Real.logb Z 𝒩 D) 0))*
          (𝒩 C*D.absNorm)^θ*
          (frozenProfile s*frozenProfile v/(𝒩 C*D.absNorm))*
          mass Sprofile s v p q s.t v.t θ₁ θ₂ J*
          (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2 :=by
  obtain ⟨J,Sprofile,hSprofile,hJ⟩:=actual_common_canonical_bound wlo whi hwlo hwhi lo hi ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSprofile,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hJ Q hQ hQtop hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s v p q hslo hshi hlo hhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
    rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond
    η₀ χ U hη m hm hml hm2 hex Cr M hCr hN θ₁ θ₂ X Y hX hY Ds hDs
  let F:=K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6))*
          Z^((M-4*Real.logb Z 𝒩 (forcingIdeal (fun P =>P.val)
            (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6+
            2*ε+δ-max (max (rLeft-Real.logb Z 𝒩 C) 0)
              (max (rRight-Real.logb Z 𝒩 D) 0))*
    (𝒩 C*D.absNorm)^θ*(frozenProfile s*frozenProfile v/(𝒩 C*D.absNorm))
  have hz :=zero_lt_one.trans hZ.1
  have hF:0≤F:=by
    dsimp only [F]
    exact mul_nonneg (by positivity) <| div_nonneg
      (mul_nonneg (frozenProfile_nonneg s) <| frozenProfile_nonneg v) <| by positivity
  have hh:=whole_window_pair s v C D hC hD R seed Ds (fun L=>(moebius L:ℂ)) rows
    s.η v.η s.t v.t θ₁ θ₂ X Y hX hY logAnnulus logAnnulus
    logAnnulus_compact logAnnulus_compact logAnnulus_smooth logAnnulus_smooth
    J J (F*mass Sprofile s v p q s.t v.t θ₁ θ₂ J)
    (mul_nonneg hF <| mass_nonneg Sprofile s v p q s.t v.t θ₁ θ₂ J) ?_
  · linarith
  intro u w
  have hb:=hZ.2 (withHeight s s.η <| s.t+2*Real.pi*(u-θ₁))
    (withHeight v v.η <| v.t+2*Real.pi*(w-θ₂)) p q hslo hshi hlo hhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂
    C D hC hD R seed hR hsC hsD rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂
    rows hn hsEx hvEx hsCond hvCond η₀ χ U hη m hm hml hm2 hex Cr M hCr hN Ds hDs
  have hm:=shifted_mass Sprofile s v s.η v.η p q s.t v.t θ₁ θ₂ u w J
  apply hb.trans
  exact le_of_eq_of_le (by
      dsimp only [F,frozenProfile,withHeight]
      ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hm hF) <| by ring

open CanonicalRowCompletion CompletedGauss CenteredMomentReflectedSource
open CenteredMomentExceptionalAmplitudePair RayFourExpansion
open CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentSecondExceptionalPairDictionary
open CenteredMomentSecondExceptionalPairBound

theorem actual_canonical_original_pair (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(ε δ θ B Lbound:ℝ)
    (hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤Lbound):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R seed:HeckeIdeal),R≠0 → seed∣C → seed∣D →
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ∀(τ₁ τ₂:Character)(χ ξ:RayCharacter)(A:HeckeO),
      (∀I:HeckeIdeal,Supported I → IsCoprime C I → ∀v:ℝ,
        heightCoeff τ₁ v I=heightCoeff s.η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)) →
      (∀I:HeckeIdeal,Supported I → IsCoprime D I → ∀v:ℝ,
        heightCoeff τ₂ v I=heightCoeff s.η v I*idealRowHom A I*rayCharacter ξ (primaryGenerator I)) →
      ∀rows:Finset HeckeO,(∀z∈rows,z≠0) →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow τ₁ Q fixedBadMask 1 z) →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow τ₂ Q fixedBadMask 1 (-z)) →
      (∀z∈rows,(τ₁.modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R.absNorm*C.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      (∀z∈rows,((reflected τ₂).modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R.absNorm*D.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      ∀(η₀:Character)(χ₀:RayCharacter)(U:Finset <| CommonIndex C D),
      idealCoeff η₀ C≠0 →
      ∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (childCharacter η₀ χ₀) Q m
        (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z) →
      ∀Cr M:ℝ,0≤Cr → (∀z∈rows,𝒩 ⟮z⟯≤Cr*Z^M) →
      ∀(X Y:ℝ),0<X → 0<Y → ∀Ds:HeckeIdeals,
      (∀L∈Ds,(moebius L:ℂ)≠0 → 𝒩 L≤Z^Lbound) → ∀w:ℝ,
      originalPair s s.η χ ξ A C D hC hD R seed s.t w X Y Ds rows≤
        K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6))*
          Z^((M-4*Real.logb Z 𝒩 (forcingIdeal (fun P:CommonIndex C D=>P.val)
            (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6+
            2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0)*
          (𝒩 C*D.absNorm)^θ*
          ((1+2*Real.pi)^(4*J)*profileMass Sprofile s.toData s.toData p p J*
            frozenProfile s*frozenProfile s/(𝒩 C*D.absNorm))*volume s.toData*
          (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2*
          (1+‖w‖)^(2*J):=by
  obtain ⟨J,Sprofile,hSprofile,hJ⟩:=actual_canonical_common_window wlo whi hwlo hwhi lo hi ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSprofile,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hJ Q hQ hQtop hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW₁ hW₂ C D hC hD R seed hR hsC hsD r hX₁ hX₂ hY₁ hY₂
    τ₁ τ₂ χ ξ A hτ₁ hτ₂ rows hn hex₁ hex₂ hcond₁ hcond₂ η₀ χ₀ U hη m hm hml hm2 hex Cr M hCr hN X Y hX hY Ds hDs w
  have hb:=hZ.2 (withHeight s τ₁ s.t) (withHeight s (reflected τ₂) s.t) p p hlo hhi hlo hhi
    hP hP hW₁ hW₂ hW₁ hW₂ C D hC hD R seed hR hsC hsD r r
    hX₁ hX₂ hY₁ hY₂ hX₁ hX₂ hY₁ hY₂ rows hn hex₁ (by
      intro z hz
      exact reflected_inducing τ₂ Q fixedBadMask 1 z (dvd_mul_right _ _) (dvd_mul_left _ _) |>.mp <| hex₂ z hz) hcond₁ hcond₂ η₀ χ₀ U hη m hm hml hm2 hex Cr M hCr hN w (-w) X Y hX hY Ds hDs
  simp only [window_withHeight] at hb
  rw [CenteredMomentCommonExceptionalSymmetry.same_raw_better_cap] at hb
  rw [originalPair,original_pair s s.η τ₁ τ₂ χ ξ A C D hC hD R seed s.t w X Y Ds rows hτ₁ hτ₂]
  apply mul_le_mul_of_nonneg_left hb (volume_pos s.toData).le |>.trans
  have hm:=mass_phase Sprofile s s p p w J
  let F:=volume s.toData*(K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6))*
          Z^((M-4*Real.logb Z 𝒩 (forcingIdeal (fun P =>P.val)
            (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6+
            2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0)*
    (𝒩 C*D.absNorm)^θ*(frozenProfile s*frozenProfile s/(𝒩 C*D.absNorm)))*
    (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2
  have hz :=zero_lt_one.trans hZ.1
  have hF:0≤F:=by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (volume_pos s.toData).le
      <| mul_nonneg (by positivity) <| div_nonneg (mul_nonneg (frozenProfile_nonneg s) <| frozenProfile_nonneg s)
        <| by positivity) <| sq_nonneg _
  calc
    _=_:=by
      dsimp only [F,frozenProfile,withHeight,CenteredMomentFiniteProfileExceptionalCommon.mass,
        CenteredMomentAllocatedDetectorAmplitude.slotControl,CenteredMomentExceptionalAmplitudePair.volume]
      ring
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_left hm hF) <| by ring

end

section
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentCommonRadialData CenteredMomentReflectedSource CenteredMomentSecondSectorColumns
open CenteredMomentHeckeColumnWindow CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentLogDyadic RayFourExpansion CenteredMomentSmooth CenteredMomentSecondHeightFamily
open CenteredMomentSecondExceptionalPairBound CenteredMomentFiniteProfileExceptional
open CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentSecondExceptionalKernel
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentChildRows ConcretePrimeRowBridge
open CenteredMomentMobiusRegroup CenteredMomentSupport CenteredMomentSecondCanonicalScalar
open CenteredMomentSecondDivisorSupport

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

theorem actual_original_exceptional_block (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W:𝒮ℂ)(decay:ℕ)
    (ε δ θ B Lbound:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤Lbound):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∃Ck:ℝ,0≤Ck ∧ ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ →
      ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R0 seed:HeckeIdeal),R0≠0 → seed∣C → seed∣D →
      primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
      let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
      let S:=finiteColumns <| Fintype.piFinset s.pools
      let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
        <| profileCoefficient R0 s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ∀τ:RayCharacter→Character,
      (∀χ:RayCharacter,∀I:HeckeIdeal,Supported I → IsCoprime C I ∨ IsCoprime D I → ∀v:ℝ,
        heightCoeff (τ χ) v I=heightCoeff s.η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)) →
      ∀(rows:Finset HeckeO),(∀z∈rows,z≠0) →
      (∀χ:RayCharacter,∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (τ χ) Q fixedBadMask 1 z) →
      (∀χ:RayCharacter,∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (τ χ) Q fixedBadMask 1 (-z)) →
      (∀χ:RayCharacter,∀z∈rows,((τ χ).modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R0.absNorm*C.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      (∀χ:RayCharacter,∀z∈rows,((reflected <| τ χ).modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R0.absNorm*D.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      ∀χ₀:RayCharacter,idealCoeff s.η C≠0 →
      ∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (childCharacter s.η χ₀) Q m A z) →
      ∀Cr M:ℝ,0≤Cr → (∀z∈rows,𝒩 ⟮z⟯≤Cr*Z^M) →
      ∀X Y:ℝ,0<X → 0<Y →
      ∀H:ℝ,(∀I:HeckeIdeal,β I≠0 → 𝒩 I≤H) → H/𝒩 D≤Z^Lbound →
      ∀(R:ℝ)(ρ x:HeckeO→ℝ)(rK:ℝ),0<rK →
      (1+rK)^decay*‖∑z∈rows,retainedScalar C D U R z*
        ∑I:sectorPool C hC.1 S,∑J:sectorPool D hD.1 S,
          (if IsCoprime (I:HeckeIdeal) (J:HeckeIdeal) then
            idealCorrelation (C*I) (D*J)
              (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
              (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) <| A*z else 0)*
            (β (C*I)*heightCoeff s.η s.t I*star (β (D*J)*heightCoeff s.η s.t J))*
              wholeKernel W (fun _=>logAnnulus) rK (ρ z) (x z)
                (Real.log <| 𝒩 (I:HeckeIdeal)/X)
                (Real.log <| 𝒩 (J:HeckeIdeal)/Y)‖≤
        Ck*sourceBudget Sprofile s p J Q C D U K Z ε δ θ r Cr M:=by
  obtain ⟨J,Sprofile,hSprofile,hJ⟩:=actual_canonical_original_pair wlo whi hwlo hwhi lo hi ε δ θ B Lbound hε hδ hθ hB hL
  obtain ⟨Ck,hCk,hkernel⟩:=actual_exceptional_block_bound W decay <| 2*J
  refine ⟨J,Sprofile,hSprofile,Ck,hCk,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hJ Q hQ hQtop hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hCD U A S β
    r hX₁ hX₂ hY₁ hY₂ τ hτ rows hn hex₁ hex₂ hcond₁ hcond₂ χ₀ hη
    m hm hml hm2 hex Cr M hCr hN X Y hX hY H hβ hHD R ρ x rK hrK
  apply hkernel rK hrK s.η s.t S β C D hC hD hCD U R rows ρ x
    (fun I=>Real.log <| 𝒩 (I:HeckeIdeal)/X)
    (fun I=>Real.log <| 𝒩 (I:HeckeIdeal)/Y) Q m χ₀ hQ72 hml hm2 hex
    (sourceBudget Sprofile s p J Q C D U K Z ε δ θ r Cr M)
    <| sourceBudget_nonneg Sprofile s p J Q C D U K Z ε δ θ r Cr M hK.le (zero_lt_one.trans hZ.1).le hCr
  intro χ ξ _ _ w
  have hp:=hZ.2 s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD r
    hX₁ hX₂ hY₁ hY₂ (τ χ) (τ <| ξ⁻¹) χ (ξ⁻¹) A
    (fun I hI hc v=>hτ χ I hI (Or.inl hc) v)
    (fun I hI hc v=>hτ (ξ⁻¹) I hI (Or.inr hc) v)
    rows hn (hex₁ χ) (hex₂ <| ξ⁻¹) (hcond₁ χ) (hcond₂ <| ξ⁻¹)
    s.η χ₀ U hη m hm hml hm2 hex Cr M hCr hN X Y hX hY
    (divisorPool Finset.univ (fun I:sectorPool D hD.1 S=>(I:HeckeIdeal)) |>.filter
      fun L=>𝒩 L≤H/𝒩 D)
    (fun L hL _=>Finset.mem_filter.mp hL |>.2.trans hHD) w
  change originalPair s s.η χ (ξ⁻¹) A C D hC hD R0 seed s.t w X Y
    (divisorPool Finset.univ fun I:sectorPool D hD.1 S=>(I:HeckeIdeal)) rows≤_
  rw [originalPair_filter_right s s.η χ (ξ⁻¹) A C D hC hD R0 seed s.t w X Y H _ rows hβ]
  exact hp

end
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentCommonRadialData CenteredMomentReflectedSource CenteredMomentHeckeColumnWindow
open CenteredMomentSourceMass CenteredMomentSourceProfileMass RayFourExpansion
open CenteredMomentSecondHeightFamily CenteredMomentFiniteProfileExceptional
open CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentSecondCanonical
open CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentChildRows
open CenteredMomentSecondPhysicalBlock CenteredMomentSecondWholeKernel
open CenteredMomentSectorLocalization ConcretePrimeRowBridge CenteredMomentSecondCanonicalScalar

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

theorem actual_physical_exceptional_block (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W:𝒮ℂ)(decay:ℕ)
    (ε δ θ B Lbound:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤Lbound):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∃Ck:ℝ,0≤Ck ∧ ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ →
      ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R0 seed:HeckeIdeal),R0≠0 → seed∣C → seed∣D →
      primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
      let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
      let S:=finiteColumns <| Fintype.piFinset s.pools
      let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
        <| profileCoefficient R0 s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ∀τ:RayCharacter→Character,
      (∀χ:RayCharacter,∀I:HeckeIdeal,Supported I → IsCoprime C I ∨ IsCoprime D I → ∀v:ℝ,
        heightCoeff (τ χ) v I=heightCoeff s.η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)) →
      ∀(rows:Finset HeckeO),(∀z∈rows,z≠0) →
      (∀χ:RayCharacter,∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (τ χ) Q fixedBadMask 1 z) →
      (∀χ:RayCharacter,∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (τ χ) Q fixedBadMask 1 (-z)) →
      (∀χ:RayCharacter,∀z∈rows,((τ χ).modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R0.absNorm*C.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      (∀χ:RayCharacter,∀z∈rows,((reflected <| τ χ).modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R0.absNorm*D.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      ∀χ₀:RayCharacter,idealCoeff s.η C≠0 →
      ∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (childCharacter s.η χ₀) Q m A z) →
      ∀Cr M:ℝ,0≤Cr → (∀z∈rows,𝒩 ⟮z⟯≤Cr*Z^M) →
      ∀H:ℝ,(∀I:HeckeIdeal,β I≠0 → 𝒩 I≤H) → H/𝒩 D≤Z^Lbound →
      ∀(R Kphys:ℝ),0<Kphys → ∀n:Fin 4→ℤ,
      let rK:=dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))
      (1+rK)^decay*‖physicalBlock s.η s.t S β C D hC hD U R rows W Kphys n‖≤
        outerScalar C D Kphys n*normalizer C D U*
          (Ck*sourceBudget Sprofile s p J Q C D U K Z ε δ θ r Cr M) :=by
  obtain ⟨J,Sprofile,hSprofile,Ck,hCk,hkernel⟩:=actual_original_exceptional_block wlo whi hwlo hwhi lo hi W decay ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSprofile,Ck,hCk,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hkernel Q hQ hQtop hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hCD U A S β
    r hX₁ hX₂ hY₁ hY₂ τ hτ rows hn hex₁ hex₂ hcond₁ hcond₂ χ₀ hη
    m hm hml hm2 hex Cr M hCr hN H hβ hHD R Kphys hKphys n rK
  have hh:=hZ.2 s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hCD U
    r hX₁ hX₂ hY₁ hY₂ τ hτ rows hn hex₁ hex₂ hcond₁ hcond₂ χ₀ hη
    m hm hml hm2 hex Cr M hCr hN (dyadicScale <| n 2) (dyadicScale <| n 3)
    (dyadicScale_pos _) (dyadicScale_pos _) H hβ hHD R
    (fun _=>Real.log <| secondEffectiveScale C D A Kphys/dyadicScale (n 0))
    (fun z=>Real.log <| normValue z/dyadicScale (n 1)) rK <| div_pos (mul_pos (dyadicScale_pos _) <| dyadicScale_pos _)
      <| mul_pos (dyadicScale_pos _) <| dyadicScale_pos _
  change (1+rK)^decay*‖normalizedBlock s.η s.t S β C D hC hD U R rows W Kphys n‖≤_ at hh
  have ho:0≤outerScalar C D Kphys n:=by unfold outerScalar; positivity
  have hno :=normalizer_pos C D hC U |>.le
  rw [physicalBlock_eq s.η s.t S β C D hC hD U R rows hn W Kphys hKphys n,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ho,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hno]
  exact le_of_eq_of_le (by ring)
    <| mul_le_mul_of_nonneg_left hh <| mul_nonneg ho hno

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalFixedQ

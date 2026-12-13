module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalFixedQRows
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalSaving
public import OAI.NumberTheory.DirichletL.Moments.SecondChildRadialWidth
public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptionalAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalFixedQ

section
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentCommonRadialData CenteredMomentReflectedSource CenteredMomentHeckeColumnWindow
open CenteredMomentSourceMass CenteredMomentSourceProfileMass RayFourExpansion
open CenteredMomentSecondHeightFamily CenteredMomentFiniteProfileExceptional
open CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentSecondCanonical
open CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentChildRows
open CenteredMomentSecondPhysicalBlock CenteredMomentSectorLocalization
open CenteredMomentSecondDyadicRowSupport ConcretePrimeRowBridge
open CenteredMomentSecondCanonicalScalar

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

theorem actual_dyadic_exceptional_block (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W:𝒮ℂ)(decay:ℕ)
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
      ∀H:ℝ,(∀I:HeckeIdeal,β I≠0 → 𝒩 I≤H) → H/𝒩 D≤Z^Lbound →
      ∀(R Kphys:ℝ),0<Kphys → ∀n:Fin 4→ℤ,
      let rK:=dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))
      (1+rK)^decay*‖physicalBlock s.η s.t S β C D hC hD U R rows W Kphys n‖≤
        outerScalar C D Kphys n*normalizer C D U*
          (Ck*sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z <| dyadicScale <| n 1)) :=by
  obtain ⟨J,Sprofile,hSprofile,Ck,hCk,hkernel⟩:=actual_physical_exceptional_block wlo whi hwlo hwhi lo hi W decay ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSprofile,Ck,hCk,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hkernel Q hQ hQtop hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hCD U A S β
    r hX₁ hX₂ hY₁ hY₂ τ hτ rows hn hex₁ hex₂ hcond₁ hcond₂ χ₀ hη
    m hm hml hm2 hex H hβ hHD R Kphys hKphys n rK
  rw [physicalBlock_dyadic_rows s.η s.t S β C D hC hD U R rows W Kphys n]
  exact hZ.2 s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hCD U
    r hX₁ hX₂ hY₁ hY₂ τ hτ (dyadicRows rows n)
    (dyadicRows_nonzero rows n)
    (fun χ z hz=>hex₁ χ z <| dyadicRows_subset rows n hz)
    (fun χ z hz=>hex₂ χ z <| dyadicRows_subset rows n hz)
    (fun χ z hz=>hcond₁ χ z <| dyadicRows_subset rows n hz)
    (fun χ z hz=>hcond₂ χ z <| dyadicRows_subset rows n hz)
    χ₀ hη m hm hml hm2 (fun z hz=>hex z <| dyadicRows_subset rows n hz)
    1 (Real.logb Z <| dyadicScale <| n 1) (by norm_num)
    (fun z hz=>by simpa using dyadicRows_power_cap rows n Z hZ.1 z hz)
    H hβ hHD R Kphys hKphys n

end

section
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentCommonRadialData CenteredMomentReflectedSource CenteredMomentHeckeColumnWindow
open CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentExceptionalAmplitudePair RayFourExpansion CenteredMomentSecondHeightFamily
open CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalPhysical
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentChildRows CenteredMomentSecondPhysicalBlock
open CenteredMomentSectorLocalization CenteredMomentRankinRadical ConcretePrimeRowBridge
open CenteredMomentSecondCanonicalScalar

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

theorem actual_saved_exceptional_block (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W:𝒮ℂ)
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
      ∀H:ℝ,(∀I:HeckeIdeal,β I≠0 → 𝒩 I≤H) → H/𝒩 D≤Z^Lbound →
      ∀a:ℝ,0<a → (∀I:HeckeIdeal,β I≠0→a*volume s.toData≤𝒩 I) →
      ∀(R Kphys:ℝ),0<Kphys → ∀n:Fin 4→ℤ,
      ‖physicalBlock s.η s.t S β C D hC hD U R rows W Kphys n‖/volume s.toData≤
        Ck*(profileFactor Sprofile s p J Q K*
          Z^(2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0)*
          (𝒩 C*D.absNorm)^θ*(volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*a ^ᵣ (-2/3)*
          Z^(-(Real.logb Z 𝒩 C+Real.logb Z 𝒩 D)/3)/
          𝒩 (commonRadical C D)) :=by
  obtain ⟨J,Sprofile,hSprofile,Ck,hCk,hkernel⟩:=actual_dyadic_exceptional_block wlo whi hwlo hwhi lo hi W 1 ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSprofile,Ck,hCk,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hkernel Q hQ hQtop hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hCD U A S β
    r hX₁ hX₂ hY₁ hY₂ τ hτ rows hn hex₁ hex₂ hcond₁ hcond₂ χ₀ hη
    m hm hml hm2 hex H hβ hHD a ha hlower R Kphys hKphys n
  let F:=physicalBlock s.η s.t S β C D hC hD U R rows W Kphys n
  by_cases hne:F=0
  · change ‖F‖/_≤_
    rw [hne,norm_zero,zero_div]
    have hp:=profileFactor_nonneg Sprofile s p J Q K hK.le
    have hz :=zero_lt_one.trans hZ.1 |>.le
    have hv :=volume_pos s.toData |>.le
    positivity
  have hp:=hZ.2 s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hCD U
    r hX₁ hX₂ hY₁ hY₂ τ hτ rows hn hex₁ hex₂ hcond₁ hcond₂ χ₀ hη
    m hm hml hm2 hex H hβ hHD R Kphys hKphys n
  let rK:=dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))
  have hd:0<1+rK:=by
    have h0:=dyadicScale_pos <| n 0
    have h1:=dyadicScale_pos <| n 1
    have h2:=dyadicScale_pos <| n 2
    have h3:=dyadicScale_pos <| n 3
    dsimp [rK]; positivity
  have hp':‖F‖≤outerScalar C D Kphys n*normalizer C D U*
      (Ck*sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z <| dyadicScale <| n 1))/(1+rK):=by
    apply le_div_iff₀ hd |>.mpr
    simpa only [pow_one,mul_comm] using hp
  calc
    _ ≤ Ck*(1/volume s.toData*outerScalar C D Kphys n*normalizer C D U*
      sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z <| dyadicScale <| n 1)/(1+rK)) :=
      le_of_le_of_eq (div_le_div_of_nonneg_right hp' (volume_pos s.toData).le) <| by ring
    _≤_:=by
      convert mul_le_mul_of_nonneg_left (original_budget_physical_saving_full Sprofile s p J Q C D hC hD hCD U K Z ε δ θ r Kphys a n
        hK.le hZ.1 hKphys ha s.η s.t S β R rows hn W hlower hne) hCk using 1 ; ring

end
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentCommonRadialData CenteredMomentReflectedSource CenteredMomentHeckeColumnWindow
open CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentExceptionalAmplitudePair RayFourExpansion CenteredMomentSecondHeightFamily
open CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalPhysical
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentChildRows CenteredMomentSecondPhysicalBlock
open CenteredMomentRankinRadical CenteredMomentSecondExceptionalCommonSaving ConcretePrimeRowBridge

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

theorem actual_uniform_exceptional_block (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W:𝒮ℂ)
    (ε δ θ B Lbound:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤Lbound):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∃Ck:ℝ,0≤Ck ∧ ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ →
      ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R0 seed:HeckeIdeal),R0≠0 → seed∣C → seed∣D →
      𝒩 C≤Z^B → 𝒩 D≤Z^B → primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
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
      ∀H:ℝ,(∀I:HeckeIdeal,β I≠0 → 𝒩 I≤H) → H/𝒩 D≤Z^Lbound →
      ∀a:ℝ,0<a → (∀I:HeckeIdeal,β I≠0→a*volume s.toData≤𝒩 I) →
      ∀(R Kphys:ℝ),0<Kphys → ∀n:Fin 4→ℤ,
      ‖physicalBlock s.η s.t S β C D hC hD U R rows W Kphys n‖/volume s.toData≤
        Ck*(profileFactor Sprofile s p J Q K*
          Z^(2*ε+δ+2*B*θ-2*max r 0/3)*
          (volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*a ^ᵣ (-2/3)/
          𝒩 (commonRadical C D)) :=by
  obtain ⟨J,Sprofile,hSprofile,Ck,hCk,hkernel⟩:=actual_saved_exceptional_block wlo whi hwlo hwhi lo hi W ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSprofile,Ck,hCk,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hkernel Q hQ hQtop hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hNC hND hCD U A S β
    r hX₁ hX₂ hY₁ hY₂ τ hτ rows hn hex₁ hex₂ hcond₁ hcond₂ χ₀ hη
    m hm hml hm2 hex H hβ hHD a ha hlower R Kphys hKphys n
  have hs:=hZ.2 s p hlo hhi hP hW₁ hW₂ C D hC hD R0 seed hR hsC hsD hCD U
    r hX₁ hX₂ hY₁ hY₂ τ hτ rows hn hex₁ hex₂ hcond₁ hcond₂ χ₀ hη
    m hm hml hm2 hex H hβ hHD a ha hlower R Kphys hKphys n
  have hc:1≤𝒩 C:=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1
  have hb:=common_weight_bound Z 𝒩 C 𝒩 D θ B ε δ r hZ.1 hc (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1) hθ.le hNC hND
  let F:=Ck*profileFactor Sprofile s p J Q K*(volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*a ^ᵣ (-2/3)/
    𝒩 (commonRadical C D)
  have hF:0≤F:=by
    have hp:=profileFactor_nonneg Sprofile s p J Q K hK.le
    have hv:0≤volume s.toData:=volume_pos s.toData |>.le
    dsimp only [F]
    positivity
  apply hs.trans
  exact le_of_eq_of_le (by
      ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hb hF) <| by ring

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalFixedQ

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalFixedQChosenBlock
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentCommonRadialData
open CenteredMomentReflectedSource CenteredMomentSourceMass CenteredMomentExceptionalAmplitudePair
open RayFourExpansion CenteredMomentFiniteProfileExceptional CenteredMomentCanonicalFirst
open CenteredMomentSecondPhysicalBlock CenteredMomentRankinRadical ConcretePrimeRowBridge

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]
open CenteredMomentSecondExceptionalFamily CenteredMomentSecondExceptionalSourceFamily
open CenteredMomentSecondEnergySplit CenteredMomentSecondLiveBlock
open CenteredMomentOriginalCommonHarmonic CenteredMomentSourceLowerSupport
open CenteredMomentFiniteProfileExceptionalPhysical

theorem chosen_exceptional_block (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W:𝒮ℂ)
    (ε δ θ B Lbound:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤Lbound):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∃Ck:ℝ,0≤Ck ∧
      ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ →
      ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R0 seed:HeckeIdeal),
      R0≠0 → seed∣C → seed∣D → 𝒩 C≤Z^B → 𝒩 D≤Z^B →
      primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ∀χ₀:RayCharacter,idealCoeff s.η C≠0 →
      ∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      sourceRadius s≤Z^Lbound → ∀(R Kphys:ℝ),0<Kphys →
      (expandedFactor s.η:ℝ)*R0.absNorm*C.absNorm*D.absNorm*(4*R)≤Z^B →
      ∀n:Fin 4→ℤ,
      ‖physicalBlock s.η s.t (finiteColumns <| Fintype.piFinset s.pools)
        (coefficient s R0 seed) C D hC hD U R
        (partRows true s.η χ₀ Q m C D U R) W Kphys n‖/volume s.toData≤
        Ck*(profileFactor Sprofile s p J Q K*
          Z^(2*ε+δ+2*B*θ-2*max r 0/3)*
          (volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*((∏i,s.lo i)*wlo*wlo) ^ᵣ (-2/3)/
          𝒩 (commonRadical C D)):=by
  obtain ⟨J,Sprofile,hSp,Ck,hCk,hbound⟩:=
    CenteredMomentFiniteProfileExceptionalFixedQ.actual_uniform_exceptional_block
      wlo whi hwlo hwhi lo hi W ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSp,Ck,hCk,?_⟩
  intro Q hQ hQt hQ72
  obtain ⟨K,hK,hbound⟩:=hbound Q hQ hQt hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW1 hW2 C D hC hD R0 seed hR0 hsC hsD hNC hND hCD U
    r hX1 hX2 hY1 hY2 χ₀ hη m hm hml hm2 hsource R Kphys hKphys hcond n
  let S:=finiteColumns <| Fintype.piFinset s.pools
  let β:=coefficient s R0 seed
  let rows:=partRows true s.η χ₀ Q m C D U R
  have hn :=exceptional_part_nonzero s.η χ₀ Q m C D U R
  have hex:=exceptional_part_inducing s.η χ₀ Q m C D U R
  have hprofile0 (i:Fin 2):p.profile i 0=0:=by
    by_contra hh
    have hp:=p.support i hh |>.1
    linarith
  have hz1:s.W₁ 0=0:=by rw [hW1];exact hprofile0 0
  have hβ :=
    fun I hI=>original_column_norm s R0 seed I hz1 (by rw [hW2];exact hprofile0 1) hI |>.2
  have hHD:sourceRadius s/𝒩 D≤Z^Lbound:=by
    by_cases hh:0≤sourceRadius s
    · exact div_le_self hh (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1) |>.trans hsource
    · exact div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (Nat.cast_nonneg _) |>.trans
        <| Real.rpow_nonneg (zero_lt_one.trans hZ.1).le _
  have ha:0<(∏i,s.lo i)*wlo*wlo:=
    mul_pos (mul_pos (Finset.prod_pos fun i _=>s.lo_pos i) hwlo) hwlo
  have hlower (I:HeckeIdeal)(hI:β I≠0):
      (∏i,s.lo i)*wlo*wlo*volume s.toData≤𝒩 I:=by
    have hh:=profile_column_lower R0 s.ν s.W s.P s.lo s.W₁ s.W₂ wlo wlo
      s.X₁ s.X₂ s.Y₁ s.Y₂ (s.X₁*s.X₂) 1 1 seed s.P_pos (fun i=>s.lo_pos i |>.le)
      hwlo.le hwlo.le s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos one_ne_zero one_ne_zero rfl s.same_product
      (fun i x hx=>s.support i hx |>.1)
      (fun x hx=>p.support 0 (by rwa [hW1] at hx) |>.1)
      (fun x hx=>p.support 1 (by rwa [hW2] at hx) |>.1)
      (Fintype.piFinset s.pools) I hI
    simpa only [CenteredMomentExceptionalAmplitudePair.volume,map_one,Nat.cast_one,mul_one,div_one,mul_assoc] using hh
  by_cases hzero:physicalBlock s.η s.t S β C D hC hD U R rows W Kphys n=0
  · rw [hzero,norm_zero,zero_div]
    have hp:=profileFactor_nonneg Sprofile s p J Q K hK.le
    have hv:=volume_pos s.toData
    exact mul_nonneg hCk <| div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hp <| Real.rpow_nonneg (zero_lt_one.trans hZ.1).le _) <| Real.rpow_nonneg hv.le _)
      <| Real.rpow_nonneg hKphys.le _) <| Real.rpow_nonneg ha.le _) <| Nat.cast_nonneg _
  obtain ⟨τ,hτ⟩:=exists_exceptional_family s.η C D hC hD hCD U
  have he:=actual_family_both_rows s.η χ₀ Q hQ72 m hm hml hm2 C D hC hD U τ hτ R
  have hc (χ ξ:RayCharacter)(z:HeckeO)(hz:z∈rows):
      (expandedConductor (τ χ) R0 C z:ℝ)≤Z^B ∧
      (expandedConductor (reflected <| τ ξ) R0 D z:ℝ)≤Z^B:=by
    have hg:=expanded_conductor_bounds hτ hCD s.t S β R rows W Kphys hKphys n hzero χ ξ R0 z
    have hzlive:z∈liveRows C D U R rows:=by
      rw [show liveRows C D U R rows=rows from exceptional_part_live s.η χ₀ Q m C D U R]
      exact hz
    have hb:(expandedFactor s.η:ℝ)*R0.absNorm*C.absNorm*D.absNorm*⟮z⟯.absNorm≤Z^B:=by
      apply le_trans _ hcond
      exact mul_le_mul_of_nonneg_left (live_norm_le_four_radius C D U R rows z hzlive) <| by positivity
    constructor
    · exact (show (expandedConductor (τ χ) R0 C z:ℝ)≤
        (expandedFactor s.η:ℝ)*R0.absNorm*C.absNorm*D.absNorm*⟮z⟯.absNorm by
        exact_mod_cast hg.1).trans hb
    · exact (show (expandedConductor (reflected <| τ ξ) R0 D z:ℝ)≤
        (expandedFactor s.η:ℝ)*R0.absNorm*C.absNorm*D.absNorm*⟮z⟯.absNorm by
        exact_mod_cast hg.2).trans hb
  exact hZ.2 s p hlo hhi hP hW1 hW2 C D hC hD R0 seed hR0 hsC hsD hNC hND hCD U
    r hX1 hX2 hY1 hY2 τ hτ.height_eq rows hn he.1 he.2
    (fun χ z hz=>by simpa only [expandedConductor,Nat.cast_mul] using hc χ χ z hz |>.1)
    (fun χ z hz=>by simpa only [expandedConductor,Nat.cast_mul] using hc χ χ z hz |>.2)
    χ₀ hη m hm hml hm2 hex (sourceRadius s) hβ hHD
    ((∏i,s.lo i)*wlo*wlo) ha hlower R Kphys hKphys n

end OAI.SevenEighths.CenteredMomentSecondExceptionalFixedQChosenBlock

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalFixedQSource
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CenteredMomentCommonRadialData CenteredMomentSourceMass
open CenteredMomentExceptionalAmplitudePair RayFourExpansion CenteredMomentFiniteProfileExceptional
open CenteredMomentCanonicalFirst CenteredMomentSecondPhysicalBlock
open CenteredMomentSectorLocalization ConcretePrimeRowBridge

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]
open CenteredMomentSecondExceptionalFamily CenteredMomentSecondEnergySplit
open CenteredMomentSecondLiveBlock CenteredMomentOriginalCommonHarmonic
open CenteredMomentFiniteProfileExceptionalPhysical
open CenteredMomentSecondExceptionalFixedQChosenBlock CenteredMomentSecondExceptionalAggregate
open CenteredMomentSecondBlockRadicalHarmonicMass CenteredMomentSecondActivePhysicalDictionary
open CenteredMomentSecondRetainedAggregate CenteredMomentActiveSource

theorem original_exceptional_energy (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W:𝒮ℂ)
    (ε δ θ B L Cr:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤L)(hCr:0<Cr):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∃Ck:ℝ,0≤Ck ∧
      ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ →
      ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(R0 seed:HeckeIdeal),R0≠0 → Squarefree seed → seed≠0 → sourceRadius s≤Z^B →
      let S:=finiteColumns <| Fintype.piFinset s.pools
      let β:=coefficient s R0 seed
      ∀χ₀:RayCharacter,∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      ∀(Tsec ξ Kphys:ℝ),0<Kphys →
      let R:=frequencyRadius Tsec Z ξ
      0<R → R≤Cr*Z^L →
      (expandedFactor s.η:ℝ)*R0.absNorm*sourceRadius s^2*(4*R)≤Z^B →
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ‖partEnergy true s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ <| sourceRadius s‖/volume s.toData≤
        Ck*profileFactor Sprofile s p J Q K*
          Z^(2*ε+2*δ+2*B*θ-2*max r 0/3)*
          (volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*((∏i,s.lo i)*wlo*wlo) ^ᵣ (-2/3)/
          𝒩 seed:=by
  obtain ⟨J,Sprofile,hSp,Ck,hCk,hblock⟩:=chosen_exceptional_block wlo whi hwlo hwhi lo hi W
    ε δ θ B B hε hδ hθ hB hB
  obtain ⟨Cm,hCm,hmass⟩:=source_part_radical_bound B L Cr δ hB hL hCr hδ
  refine ⟨J,Sprofile,hSp,Ck*Cm,mul_nonneg hCk hCm.le,?_⟩
  intro Q hQ hQt hQ72
  obtain ⟨K,hK,hblock⟩:=hblock Q hQ hQt hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hblock,hmass] with Z hZ hmassZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW1 hW2 R0 seed hR0 hseed hseed0 hcap S β χ₀ m hm hml hm2
    Tsec ξ Kphys hKphys R hR hRcap hcond r hX1 hX2 hY1 hY2
  have hp0 (i:Fin 2):p.profile i 0=0:=by
    by_contra hh
    have hh':=p.support i hh |>.1
    linarith
  have hz1:s.W₁ 0=0:=by rw [hW1];exact hp0 0
  have hz2:s.W₂ 0=0:=by rw [hW2];exact hp0 1
  let V:=volume s.toData
  let a :=(∏i,s.lo i)*wlo*wlo
  let F:=Ck*profileFactor Sprofile s p J Q K*
    Z^(2*ε+δ+2*B*θ-2*max r 0/3)*V ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*a ^ᵣ (-2/3)
  have hF:0≤F:=by
    have hp:=profileFactor_nonneg Sprofile s p J Q K hK.le
    have hv:=volume_pos s.toData
    have ha:0<a:=mul_pos (mul_pos (Finset.prod_pos fun i _=>s.lo_pos i) hwlo) hwlo
    have hzp:0<Z:=zero_lt_one.trans hZ.1
    dsimp only [F,V]
    positivity
  have hsum:=hmassZ seed hseed hseed0 S β
    (fun I _ hI=>original_column_mask s R0 seed I hI)
    (fun I _ hI=>original_column_norm s R0 seed I hz1 hz2 hI |>.2.trans hcap)
    true s.η χ₀ Q m s.t W Kphys Tsec ξ (sourceRadius s) V F
    hKphys hRcap hcap (volume_pos s.toData) hF
  have hlocal:∀q∈liveLabels s.η S β,∀U:Finset <| CommonIndex q.val.1 q.val.2,
      ∀n:CenteredMomentSecondBlockAggregate.SourceBlocks q.val.1 q.val.2 U Kphys R <| sourceRadius s,
      ‖physicalBlock s.η s.t (activeSource S β) β q.val.1 q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).1
        (commonLabels_supported (activeSource S β) _ _ q.property).2 U R
        (partRows true s.η χ₀ Q m q.val.1 q.val.2 U R) W Kphys fun i=>(n i:ℤ)‖/V≤
          F*radicalWeight q.val.1 q.val.2:=by
    intro q hq U n
    have hg:=actual_common_gates s R0 seed hseed hz1 hz2 q.val.1 q.val.2 q.property
    have hs:=commonLabels_supported (activeSource S β) _ _ q.property
    have hcnd:(expandedFactor s.η:ℝ)*R0.absNorm*q.val.1.absNorm*q.val.2.absNorm*(4*R)≤Z^B:=by
      apply le_trans _ hcond
      have hH:0≤sourceRadius s:=Nat.cast_nonneg q.val.1.absNorm |>.trans hg.2.2.2.2.2.1
      calc
        _=(expandedFactor s.η:ℝ)*R0.absNorm*(𝒩 q.val.1*q.val.2.absNorm)*(4*R):=by ring
        _≤(expandedFactor s.η:ℝ)*R0.absNorm*(sourceRadius s*sourceRadius s)*(4*R):=by
          gcongr
          · linarith
          linarith
        _=_:=by ring
    have hh:=hZ.2 s p hlo hhi hP hW1 hW2 q.val.1 q.val.2 hs.1 hs.2 R0 seed hR0
      hg.2.2.2.1 hg.2.2.2.2.1 (hg.2.2.2.2.2.1.trans hcap) (hg.2.2.2.2.2.2.trans hcap)
      hg.2.2.1 U r hX1 hX2 hY1 hY2 χ₀ (mem_liveLabels _ _ _ q |>.mp hq).1
      m hm hml hm2 hcap R Kphys hKphys hcnd fun i=>(n i:ℤ)
    rw [←physicalBlock_active]
    exact hh.trans_eq <| by dsimp only [F,V,a,radicalWeight];ring
  apply hsum hlocal |>.trans_eq
  have hp:Z^(2*ε+δ+2*B*θ-2*max r 0/3)*Z^δ=
      Z^(2*ε+2*δ+2*B*θ-2*max r 0/3):=by
    rw [←Real.rpow_add <| zero_lt_one.trans hZ.1]
    congr 1
    ring
  dsimp only [F,V,a]
  trans Ck*Cm*profileFactor Sprofile s p J Q K*
      (Z^(2*ε+δ+2*B*θ-2*max r 0/3)*Z^δ)*
      (volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*((∏i,s.lo i)*wlo*wlo) ^ᵣ (-2/3)/𝒩 seed
  · ring
  · rw [hp]

end OAI.SevenEighths.CenteredMomentSecondExceptionalFixedQSource

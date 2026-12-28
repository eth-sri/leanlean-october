module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFixedQChosenBlock
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalAggregate
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalSourceFamily
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalUniform
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFamily
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic
public import OAI.NumberTheory.DirichletL.Moments.SourceLowerSupport
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalSaved
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalBudget
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalCommonSaving
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalPhysicalSaving
public import OAI.NumberTheory.DirichletL.Moments.SecondDyadicRowSupport
public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalBlock
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalKernel
public import OAI.NumberTheory.DirichletL.Moments.SecondDivisorSupport

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondExceptionalFixedQSource

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonWindowColumn CenteredMomentSourceMass CenteredMomentExceptionalAmplitudePair RayFourExpansion CenteredMomentFiniteProfileExceptional CenteredMomentSectorLocalization ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u

variable {ι:Type u}[Fintype ι][DecidableEq ι]

open CenteredMomentSecondExceptionalFamily CenteredMomentSecondEnergySplit CenteredMomentSecondLiveBlock CenteredMomentOriginalCommonHarmonic CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentSecondBlockRadicalHarmonicMass CenteredMomentSecondActivePhysicalDictionary CenteredMomentSecondRetainedAggregate CenteredMomentActiveSource

theorem original_exceptional_energy (wlo whi)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W)
    (ε δ θ B L Cr:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤L)(hCr:0<Cr):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∃Ck:ℝ,0≤Ck ∧
      ∀Q:Ideal O,Q≠0 → Q≠⊤ → Q≤Ideal.span {(72:O)} →
      ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(R0 seed:Ideal O),R0≠0 → Squarefree seed → seed≠0 → sourceRadius s≤Z^B →
      let S:=finiteColumns (Fintype.piFinset s.pools)
      let β:=coefficient s R0 seed
      ∀χ₀:RayCharacter,∀m:O,m≠0 → goodLambda∣m → (2:O)∣m →
      ∀(Tsec ξ Kphys:ℝ),0<Kphys →
      let R:=frequencyRadius Tsec Z ξ
      0<R → R≤Cr*Z^L →
      (expandedFactor s.η:ℝ)*R0.absNorm* sourceRadius s ^2*(4*R)≤Z^B →
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ‖partEnergy true s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)‖/volume s.toData≤
        Ck*profileFactor Sprofile s p J Q K*
          Z^(2*ε+2*δ+2*B*θ-2*max r 0/3)*
          volume s.toData ^(1/3:ℝ)*Kphys^(5/6:ℝ)*((∏i,s.lo i)*wlo*wlo)^(-2/3:ℝ)/
          (seed.absNorm:ℝ) :=by
  obtain ⟨J,Sprofile,hSp,Ck,hCk,hblock⟩:=show ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∃Ck:ℝ,0≤Ck ∧ ∀Q:Ideal O,Q≠0 → Q≠⊤ → Q≤Ideal.span {(72:O)} → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) → (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 → ∀(C D:Ideal O)(hC:OAI.CanonicalQuadraticSieve.Supported C)(hD:OAI.CanonicalQuadraticSieve.Supported D)(R0 seed:Ideal O), R0≠0 → seed∣C → seed∣D → (C.absNorm:ℝ)≤Z^B → (D.absNorm:ℝ)≤Z^B → OAI.CompletedGauss.primeSupport C=OAI.CompletedGauss.primeSupport D → ∀U:Finset (OAI.SevenEighths.CenteredMomentCanonicalFirst.CommonIndex C D), ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ → ∀χ₀:RayCharacter,idealCoeff s.η C≠0 → ∀m:O,m≠0 → goodLambda∣m → (2:O)∣m → OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.sourceRadius s≤Z^B → ∀(R Kphys:ℝ),0<Kphys → (expandedFactor s.η:ℝ)*R0.absNorm*C.absNorm*D.absNorm*(4*R)≤Z^B → ∀n:Fin 4→ℤ, ‖OAI.SevenEighths.CenteredMomentSecondPhysicalBlock.physicalBlock s.η s.t (finiteColumns (Fintype.piFinset s.pools)) (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s R0 seed) C D hC hD U R (partRows true s.η χ₀ Q m C D U R) W Kphys n‖/volume s.toData≤ Ck*(profileFactor Sprofile s p J Q K* Z^(2*ε+δ+2*B*θ-2*max r 0/3)* volume s.toData ^(1/3:ℝ)*Kphys^(5/6:ℝ)*((∏i,s.lo i)*wlo*wlo)^(-2/3:ℝ)/ (Ideal.absNorm (OAI.SevenEighths.CenteredMomentRankinRadical.commonRadical C D):ℝ)) by
      obtain ⟨J,Sprofile,hSp,Ck,hCk,hbound⟩:=
        CenteredMomentFiniteProfileExceptionalFixedQ.actual_uniform_exceptional_block
          wlo whi hwlo hwhi lo hi W ε δ θ B B hε hδ hθ hB hB
      refine ⟨J,Sprofile,hSp,Ck,hCk,?_⟩
      intro Q hQ hQt hQ72
      obtain ⟨K,hK,hbound⟩:=hbound Q hQ hQt hQ72
      refine ⟨K,hK,?_⟩
      filter_upwards [hbound] with Z hZ
      refine ⟨hZ.1,?_⟩
      intro s p hlo hhi hP hW1 hW2 C D hC hD R0 seed hR0 hsC hsD hNC hND hCD U
        r hX1 hX2 hY1 hY2 χ₀ hη m hm hml hm2 hsource R Kphys hKphys hcond n
      let S:=finiteColumns (Fintype.piFinset s.pools)
      let β:=OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s R0 seed
      let rows:=partRows true s.η χ₀ Q m C D U R
      have hn:∀z∈rows,z≠0:=OAI.SevenEighths.CenteredMomentSecondExceptionalSourceFamily.exceptional_part_nonzero s.η χ₀ Q m C D U R
      have hex:=OAI.SevenEighths.CenteredMomentSecondExceptionalSourceFamily.exceptional_part_inducing s.η χ₀ Q m C D U R
      have hprofile0 (i:Fin 2):p.profile i 0=0:=by
        by_contra hh
        have hp:=(p.support i hh).1
        linarith
      have ha:0<(∏i,s.lo i)*wlo*wlo:=
        mul_pos (mul_pos (Finset.prod_pos (fun i _=>s.lo_pos i)) hwlo) hwlo
      have hlower (I:Ideal O)(hI:β I≠0):
          (∏i,s.lo i)*wlo*wlo *volume s.toData≤(I.absNorm:ℝ):=by
        have hh:=OAI.SevenEighths.CenteredMomentSourceLowerSupport.profile_column_lower R0 s.ν s.W s.P s.lo s.W₁ s.W₂ wlo wlo
          s.X₁ s.X₂ s.Y₁ s.Y₂ (s.X₁*s.X₂) 1 1 seed s.P_pos (fun i=>(s.lo_pos i).le)
          hwlo.le hwlo.le s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos one_ne_zero one_ne_zero rfl s.same_product
          (fun i x hx=>(s.support i hx).1)
          (fun x hx=>(p.support 0 (by rwa [hW1] at hx)).1)
          (fun x hx=>(p.support 1 (by rwa [hW2] at hx)).1)
          (Fintype.piFinset s.pools) I hI
        simpa only [CenteredMomentExceptionalAmplitudePair.volume,map_one,Nat.cast_one,mul_one,div_one,mul_assoc] using hh
      by_cases hzero:OAI.SevenEighths.CenteredMomentSecondPhysicalBlock.physicalBlock s.η s.t S β C D hC hD U R rows W Kphys n=0
      · rw [hzero,norm_zero,zero_div]
        exact mul_nonneg hCk (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (profileFactor_nonneg Sprofile s p J Q K hK.le) (Real.rpow_nonneg (zero_lt_one.trans hZ.1).le _)) (Real.rpow_nonneg (volume_pos s.toData).le _))
          (Real.rpow_nonneg hKphys.le _)) (Real.rpow_nonneg ha.le _)) (Nat.cast_nonneg _))
      obtain ⟨τ,hτ⟩:=exists_exceptional_family s.η C D hC hD hCD U
      have he:=OAI.SevenEighths.CenteredMomentSecondExceptionalSourceFamily.actual_family_both_rows s.η χ₀ Q hQ72 m hm hml hm2 C D hC hD U τ hτ R
      have hc (χ ξ:RayCharacter)(z:O)(hz:z∈rows):
          expandedConductor (τ χ) R0 C z ≤Z^B ∧
          expandedConductor (OAI.SevenEighths.CenteredMomentReflectedSource.reflected (τ ξ)) R0 D z ≤Z^B:=by
        have hg:=show expandedConductor (τ χ) R0 C z≤ expandedFactor s.η*R0.absNorm*C.absNorm*D.absNorm*(Ideal.span {z}).absNorm ∧ expandedConductor (OAI.SevenEighths.CenteredMomentReflectedSource.reflected (τ ξ)) R0 D z≤ expandedFactor s.η*R0.absNorm*C.absNorm*D.absNorm*(Ideal.span {z}).absNorm by
            have hl := (hτ.physical_conductor_bounds hCD s.t S β R rows W Kphys hKphys n hzero χ).2
            have hl' : (τ χ).modulus.absNorm≤1296*(s.η.modulus.absNorm*OAI.SevenEighths.CenteredMomentSecondRadicalBudget.fixedFactor*D.absNorm) := by
              omega
            have hr' := (reflected_modulus_bound _).trans (Nat.mul_le_mul_left 1296 ((hτ.physical_conductor_bounds hCD s.t S β R rows W Kphys hKphys n hzero ξ).1))
            constructor
            · calc
                _≤
                  1296*(s.η.modulus.absNorm*OAI.SevenEighths.CenteredMomentSecondRadicalBudget.fixedFactor*D.absNorm) *
                    (Ideal.span {OAI.SevenEighths.CenteredMomentSecondHeightFamily.fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm*
                    (R0.absNorm*C.absNorm)*(Ideal.span {z}).absNorm := by
                      unfold expandedConductor
                      gcongr
                _=_ := by unfold expandedFactor;ring
            · calc
                _≤
                  1296*(s.η.modulus.absNorm*OAI.SevenEighths.CenteredMomentSecondRadicalBudget.fixedFactor*C.absNorm) *
                    (Ideal.span {OAI.SevenEighths.CenteredMomentSecondHeightFamily.fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm*
                    (R0.absNorm*D.absNorm)*(Ideal.span {z}).absNorm := by
                      unfold expandedConductor
                      gcongr
                _=_ := by unfold expandedFactor;ring
        have hb: expandedFactor s.η *R0.absNorm*C.absNorm*D.absNorm*(Ideal.span {z}).absNorm≤Z^B:=by
          apply le_trans _ hcond
          exact mul_le_mul_of_nonneg_left (live_norm_le_four_radius C D U R rows z (by
                  rwa [show liveRows C D U R rows=rows from OAI.SevenEighths.CenteredMomentSecondExceptionalSourceFamily.exceptional_part_live s.η χ₀ Q m C D U R])) (by positivity)
        constructor
        · exact (show expandedConductor (τ χ) R0 C z ≤
            (expandedFactor s.η:ℝ)*R0.absNorm*C.absNorm*D.absNorm*(Ideal.span {z}).absNorm by
            exact_mod_cast hg.1).trans hb
        · exact (show expandedConductor (OAI.SevenEighths.CenteredMomentReflectedSource.reflected (τ ξ)) R0 D z ≤
            (expandedFactor s.η:ℝ)*R0.absNorm*C.absNorm*D.absNorm*(Ideal.span {z}).absNorm by
            exact_mod_cast hg.2).trans hb
      exact hZ.2 s p hlo hhi hP hW1 hW2 C D hC hD R0 seed hR0 hsC hsD hNC hND hCD U
        r hX1 hX2 hY1 hY2 τ hτ.height_eq rows hn he.1 he.2
        (fun χ z hz=>by simpa only [expandedConductor,Nat.cast_mul] using (hc χ χ z hz).1)
        (fun χ z hz=>by simpa only [expandedConductor,Nat.cast_mul] using (hc χ χ z hz).2)
        χ₀ hη m hm hml hm2 hex (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.sourceRadius s) (fun I hI=>(original_column_norm s R0 seed I (by
                rw [hW1]
                exact hprofile0 0) (by
                rw [hW2]
                exact hprofile0 1) hI).2) (by
            by_cases hh:0≤OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.sourceRadius s
            · exact (div_le_self hh (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hD.1))).trans hsource
            · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (Nat.cast_nonneg _)).trans
                (Real.rpow_nonneg (zero_lt_one.trans hZ.1).le _))
        ((∏i,s.lo i)*wlo*wlo) ha hlower R Kphys hKphys n
  obtain ⟨Cm,hCm,hmass⟩:=show ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in Filter.atTop, ∀(seed:Ideal O),Squarefree seed → seed≠0 → ∀(S:Finset (Ideal O))(β:Ideal O→ℂ), (∀I∈S,β I≠0→seed∣I) → (∀I∈S,β I≠0→(I.absNorm:ℝ)≤Z^B) → ∀(exceptional:Bool)(η:Character)(χ:RayCharacter)(Q:Ideal O)(m:O)(t:ℝ)(W:𝓢(ℝ,ℂ)) (K Tsec ξ H V E:ℝ),0<K → frequencyRadius Tsec Z ξ≤Cr*Z^L → H≤Z^B → 0<V → 0≤E → (∀p∈liveLabels η S β,∀U:Finset (OAI.SevenEighths.CenteredMomentCanonicalFirst.CommonIndex p.val.1 p.val.2), ∀n:OAI.SevenEighths.CenteredMomentSecondBlockAggregate.SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H, ‖OAI.SevenEighths.CenteredMomentSecondPhysicalBlock.physicalBlock η t (activeSource S β) β p.val.1 p.val.2 (commonLabels_supported (activeSource S β) _ _ p.property).1 (commonLabels_supported (activeSource S β) _ _ p.property).2 U (frequencyRadius Tsec Z ξ) (partRows exceptional η χ Q m p.val.1 p.val.2 U (frequencyRadius Tsec Z ξ)) W K (fun i=>(n i:ℤ))‖/V≤E*radicalWeight p.val.1 p.val.2) → ‖partEnergy exceptional η χ Q m t S β W K Tsec Z ξ H‖/V≤E*(C*Z^δ/(seed.absNorm:ℝ)) by
      obtain ⟨C,hC,hmass⟩:=actual_block_radical_mass B L Cr δ hB hL hCr hδ
      refine ⟨C,hC,?_⟩
      filter_upwards [hmass] with Z hZ
      intro seed hs hs0 S β hmask hnorm exceptional η χ Q m t W K Tsec ξ H V E hK hR hH hV hE hb
      exact (show ‖partEnergy exceptional η χ Q m t S β W K Tsec Z ξ H‖/V≤ E* ∑q:OAI.SevenEighths.CenteredMomentSecondBlockHarmonicMass.ActiveBlocks S β K (frequencyRadius Tsec Z ξ) H, radicalWeight q.1.1.val.1 q.1.1.val.2 by
          apply (div_le_div_of_nonneg_right
            (partEnergy_norm_le exceptional η χ Q m t S β W K Tsec Z ξ H) hV.le).trans
          simp only [Finset.sum_div]
          calc
            _≤_:=by
              apply Finset.sum_le_sum
              intro p hp
              apply Finset.sum_le_sum
              intro U hU
              apply Finset.sum_le_sum
              intro n hn
              exact hb p hp U n
            _=_:=by simp only [Finset.mul_sum]
            _≤_:=mul_le_mul_of_nonneg_left (show ∑p∈liveLabels η S β,∑U:Finset (OAI.SevenEighths.CenteredMomentCanonicalFirst.CommonIndex p.val.1 p.val.2), ∑_n:OAI.SevenEighths.CenteredMomentSecondBlockAggregate.SourceBlocks p.val.1 p.val.2 U K (OAI.SevenEighths.CenteredMomentSectorLocalization.frequencyRadius Tsec Z ξ) H,radicalWeight p.val.1 p.val.2 ≤ ∑q:OAI.SevenEighths.CenteredMomentSecondBlockHarmonicMass.ActiveBlocks S β K (OAI.SevenEighths.CenteredMomentSectorLocalization.frequencyRadius Tsec Z ξ) H,radicalWeight q.1.1.val.1 q.1.1.val.2 by
                rw [CenteredMomentSecondBlockRadicalHarmonicMass.active_blocks_sum_eq]
                simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun p _ _=>Finset.sum_nonneg (fun U _=>mul_nonneg (Nat.cast_nonneg _) (radicalWeight_nonneg _ _)))) hE).trans
        (mul_le_mul_of_nonneg_left (hZ seed hs hs0 S β hmask hnorm K
          _ H hK hR hH) hE)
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
    have hh':=(p.support i hh).1
    linarith
  have hz1:s.W₁ 0=0:=by rw [hW1];exact hp0 0
  have hz2:s.W₂ 0=0:=by rw [hW2];exact hp0 1
  let V:=volume s.toData
  let a:ℝ:=(∏i,s.lo i)*wlo*wlo
  let F:=Ck*profileFactor Sprofile s p J Q K*
    Z^(2*ε+δ+2*B*θ-2*max r 0/3)*V^(1/3:ℝ)*Kphys^(5/6:ℝ)*a^(-2/3:ℝ)
  have hh:=(hmassZ seed hseed hseed0 S β
        (fun I _ hI=>original_column_mask s R0 seed I hI)
        (fun I _ hI=>(original_column_norm s R0 seed I hz1 hz2 hI).2.trans hcap)
        true s.η χ₀ Q m s.t W Kphys Tsec ξ _ V F
        hKphys hRcap hcap (volume_pos s.toData) (by
            have hp:=profileFactor_nonneg Sprofile s p J Q K hK.le
            have hv:=volume_pos s.toData
            have ha:0<a:=mul_pos (mul_pos (Finset.prod_pos (fun i _=>s.lo_pos i)) hwlo) hwlo
            have hzp:0<Z:=zero_lt_one.trans hZ.1
            positivity)) (by
      intro q hq U n
      have hg:=actual_common_gates s R0 seed hseed hz1 hz2 q.val.1 q.val.2 q.property
      have hs:=commonLabels_supported (activeSource S β) _ _ q.property
      have hh:=hZ.2 s p hlo hhi hP hW1 hW2 q.val.1 q.val.2 hs.1 hs.2 R0 seed hR0
        hg.2.2.2.1 hg.2.2.2.2.1 (hg.2.2.2.2.2.1.trans hcap) (hg.2.2.2.2.2.2.trans hcap)
        hg.2.2.1 U r hX1 hX2 hY1 hY2 χ₀ ((mem_liveLabels _ _ _ q).mp hq).1
        m hm hml hm2 hcap R Kphys hKphys (by
            apply le_trans _ hcond
            have hH:0≤sourceRadius s:=by linarith
            calc
              _= expandedFactor s.η *R0.absNorm*(q.val.1.absNorm*q.val.2.absNorm)*(4*R):=by ring
              _≤ expandedFactor s.η *R0.absNorm*(sourceRadius s*sourceRadius s)*(4*R):=by
                gcongr
                · exact hg.2.2.2.2.2.1
                · exact hg.2.2.2.2.2.2
              _=_:=by ring) (fun i=>(n i))
      rw [←physicalBlock_active]
      exact hh.trans_eq (by dsimp only [F,V,a,radicalWeight];ring))
  apply hh.trans_eq
  dsimp only [F,V,a]
  calc
    _= Ck*Cm *profileFactor Sprofile s p J Q K*
      (Z^(2*ε+δ+2*B*θ-2*max r 0/3)*Z^δ)*
      volume s.toData ^(1/3:ℝ)*Kphys^(5/6:ℝ)*((∏i,s.lo i)*wlo*wlo)^(-2/3:ℝ)/seed.absNorm:=by ring
    _=_:=by rw [show Z^(2*ε+δ+2*B*θ-2*max r 0/3)*Z^δ= Z^(2*ε+2*δ+2*B*θ-2*max r 0/3) by
        rw [←Real.rpow_add (zero_lt_one.trans hZ.1)]
        congr 1
        ring]

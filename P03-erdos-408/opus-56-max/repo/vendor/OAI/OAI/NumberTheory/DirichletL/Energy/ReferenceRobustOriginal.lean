module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceRobustDeletedEnergy
public import OAI.NumberTheory.DirichletL.Energy.ReferenceDeletionEnergy

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentEnergyReferenceRobustOriginal

open HeckeFamily CenteredMomentEnergyState CenteredMomentEnergyReferenceState CenteredMomentEnergyReferenceLowBands CenteredMomentEnergyReferenceChild CenteredMomentNaturalFixedRaySource CenteredMomentNaturalRowSource CenteredMomentCommonMaskEnergy CenteredMomentFiniteProfileExceptional QuadraticInitialBound CenteredMomentPrimeSlot

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

open CenteredMomentEnergyReferenceDeletionEnergy CenteredMomentInductionEnergy

theorem original_reference_from_low_robust
    (epsilonDelete:ℝ)(hepsilonDelete:0<epsilonDelete)
    (Wslot)(aslot bslot lo hi)
    (haslot:0<aslot)(hsSlot:Function.support Wslot⊆Set.Icc aslot bslot)(hcSlot:Continuous Wslot)
    (a b bΦ epsilon xi defect saving Mcap Bmask L:ℝ)
    (ha:0<a)(hlo:a≤1/4)(hhi:1≤b)(hbΦ:0<bΦ)(hepsilon:0<epsilon)(hxi:0<xi)
    (hdefect:0≤defect)(hBmask:0≤Bmask)(hL:Mcap+Bmask+xi≤L)
    (B)(hB:2≤B)(degree)(S):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧
    ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D Cweight:ℝ,0<C ∧ 0<D ∧ 0<Cweight ∧
      ∀ᶠ Z:ℝ in atTop,1<Z ∧
      ∀(Lslot ε κ:ℝ)(η₀:Character)(Q:Ideal O)(K:ℝ),0≤K →
      PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi
        Mcap ε κ Z η₀ Q degree S K →
      ∀(θ:α→RayQuotient.Characters M H)(w σ freq:α→ℝ)(t height:ℝ),
      (∀i,0≤w i) → (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) →
      0≤height → (∀i,|freq i|≤height) → 3/4≤κ →
      ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=internalQ Q η₀ → s.width≤Mcap → xi+11*defect/7≤s.width/14 →
      ∀(W₁ W₂:𝓢(ℝ,ℂ)),
      ∀hs₁:Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b,
      ∀hs₂:Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b,
      ∀X₁ X₂:ℝ,0<X₁ → 0<X₂ →
      5*s.width/6-defect≤Real.logb Z (X₁*X₂)+ ∑i,w i →
      Real.logb Z (X₁*X₂)+ ∑i,w i +(6*κ-1)* ∑i,w i ≤s.width →
      energy s.character s.mask 1 t W₁ W₂
        (fun i=>primePool M H bslot (Z^ w i))
        (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
          HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I)
        (fun i=>Z^ w i) (comparisonFirst Z s.width) (comparisonSecond Z s.width X₁ X₂)
        s.radial.keep s.radial.profile s.radial.scale ≤
      Cweight*(s.puncture.radical.absNorm:ℝ)^epsilonDelete*(
        K*diagonalControl s.radial.profile*
          (independentProfiles ha W₁ W₂ hs₁ hs₂ t t).control S ^2*
          (1+|t|+height)^degree*Z^(s.width+ε) +
        (C* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^epsilon *
          sourceControl Slong W₂ ^2*(1+‖t‖)^(2*nlong)*
          (1+2*(L*Real.log Z))*
          (K*diagonalControl s.radial.profile*Dchild* sourceControl T W₁ ^2*
            (1+|t|+height)^(degree+2*n)*Z^(s.width+ε)) +
        D* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*epsilon)*
          sourceControl Slong W₂ ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)*
          (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) W₁ ^2*
            diagonalControl s.radial.profile*max 1 s.radial.scale* Z^(s.width/4) *∏i,Z^ w i)) :=by
  obtain ⟨Bslot,hBslot,hslot⟩:=CenteredMomentRayMaskedFloor.slot_coefficient_bounds
    Wslot aslot bslot lo hi haslot hsSlot hcSlot
  obtain ⟨Cweight,hCweight,hweight⟩:=original_energy_weighted_deletion (α:=α)
    (fun _=>bslot) (fun _=>Bslot) (fun _=>hBslot.le) epsilonDelete hepsilonDelete
  obtain ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,href⟩:=show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧ ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D:ℝ,0<C ∧ 0<D ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(Lslot ε κ:ℝ)(η₀:Character)(Q:Ideal O)(K:ℝ),0≤K → PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z η₀ Q degree S K → ∀(θ:α→RayQuotient.Characters M H)(w σ freq:α→ℝ)(t height:ℝ), (∀i,0≤w i) → (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|freq i|≤height) → 3/4≤κ → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=internalQ Q η₀ → s.width≤Mcap → xi+11*defect/7≤s.width/14 → ∀(W₁ W₂:𝓢(ℝ,ℂ)), ∀hs₁:Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b, ∀hs₂:Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b, ∀X₁ X₂:ℝ,0<X₁ → 0<X₂ → 5*s.width/6-defect≤Real.logb Z (X₁*X₂)+ ∑i,w i → Real.logb Z (X₁*X₂)+ ∑i,w i +(6*κ-1)* ∑i,w i ≤s.width → ∀D₁∈(CompletedGauss.primeSupport s.puncture).powerset, ∀D₂∈(CompletedGauss.primeSupport s.puncture).powerset, ∀F:Finset α, let β:=fun i I=>heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) t I; OAI.SevenEighths.CenteredMomentOriginalRadialComparison.radialEnergy (fun z=>OAI.SevenEighths.HeckeDyadic.polynomial (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) false W₁ (comparisonFirst Z s.width/((∏I∈D₁,I).absNorm:ℝ)) 0 t * OAI.SevenEighths.HeckeDyadic.polynomial (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) false W₂ (comparisonSecond Z s.width X₁ X₂/((∏I∈D₂,I).absNorm:ℝ)) 0 t * ∏i∈F,OAI.SevenEighths.CenteredMomentCommonMaskExpansion.naturalSlot (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) (primePool M H bslot (Z^ w i)) (β i) (Z^ w i)) (effectiveState s).radial.keep s.radial.profile s.radial.scale ≤ K*diagonalControl s.radial.profile* (independentProfiles ha W₁ W₂ hs₁ hs₂ t t).control S ^2* (1+|t|+height)^degree*Z^(s.width+ε) + (C* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^epsilon * sourceControl Slong W₂ ^2*(1+‖t‖)^(2*nlong)* (1+2*(L*Real.log Z))* (K*diagonalControl s.radial.profile*Dchild* sourceControl T W₁ ^2* (1+|t|+height)^(degree+2*n)*Z^(s.width+ε)) + D* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*epsilon)* sourceControl Slong W₂ ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) W₁ ^2* diagonalControl s.radial.profile*max 1 s.radial.scale* Z^(s.width/4) *∏i,Z^ w i) by
      obtain ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,href⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceLowReflectionError.reference_from_low_with_error (α:=α) M H hH
        Finset.univ Wslot aslot bslot lo hi haslot hsSlot hcSlot
        a b bΦ epsilon xi saving (Mcap+Bmask) ha hlo hhi hbΦ hepsilon hxi B hB degree S
      refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,?_⟩
      filter_upwards [href] with Z hZ
      refine ⟨hZ.1,?_⟩
      intro Lslot ε κ η₀ Q K hK hlow θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
        s hQ hs hxiM W₁ W₂ hs₁ hs₂ X₁ X₂ hX₁ hX₂ hlarge hcap D₁ hD₁ D₂ hD₂ F
      dsimp only
      let short:=s.width/4-Real.logb Z ((∏I∈D₁,I).absNorm)
      let along:=Real.logb Z (X₁*X₂)-s.width/4-Real.logb Z ((∏I∈D₂,I).absNorm)
      have hg:=OAI.SevenEighths.CenteredMomentEnergyDeletedRobustGeometry.actual_deleted_gates s hZ.1 hBmask Mcap L X₁ X₂ (∑i,w i) (∑i∈F,w i) κ xi defect hs hL
        hX₁ hX₂ (Finset.sum_nonneg (fun i _=>hw i)) (Finset.sum_nonneg (fun i _=>hw i)) (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ F) (fun i _ _=>hw i)) hκ hxi.le hdefect hxiM hlarge hcap D₁ D₂ hD₁ hD₂
      rw [←hg.1,←hg.2.1]
      have hZpos := zero_lt_one.trans hZ.1
      have hdiag:0≤diagonalControl s.radial.profile:=by unfold diagonalControl;positivity
      have hLpos:0≤L:=by linarith
      have hlog:0≤Real.log Z:=(Real.log_pos hZ.1).le
      have hprod: ∏i∈F,Z^ w i ≤∏i,Z^ w i :=Finset.prod_le_prod_of_subset_of_one_le₀
        (Finset.subset_univ F) (fun i _=> (Real.rpow_pos_of_pos hZpos _).le)
        (fun i _ _=>Real.one_le_rpow hZ.1.le (hw i))
      rcases hg.2.2.2.2.2.2.2 with hd|hr
      · exact (OAI.SevenEighths.CenteredMomentEnergyReferenceLowDirect.direct_child_from_low M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z
                η₀ Q degree S K hlow hBmask ha F θ w σ freq t height hw hwL hσlo hσhi hheight hfreq
                s hQ hs W₁ W₂ hs₁ hs₂ (Z^short) (Z^along)
                (Real.rpow_pos_of_pos hZpos _) (Real.rpow_pos_of_pos hZpos _)
                (Real.rpow_le_rpow_of_exponent_le hZ.1.le hg.2.2.2.1)
                (Real.rpow_le_rpow_of_exponent_le hZ.1.le hg.2.2.2.2.1) hd.2 hd.1).trans (le_add_of_nonneg_right (by positivity))
      · have hh:=hZ.2 Bmask L Lslot Mcap ε κ η₀ Q K hK hlow hBmask F (Finset.subset_univ F)
          θ w σ freq t height hw hwL hσlo hσhi hheight hfreq s hQ hs W₂ W₁ hs₂ hs₁ along short
          hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1 hg.2.2.2.1 hr.2 hr.1
        rw [show (fun z=>OAI.SevenEighths.HeckeDyadic.polynomial (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) false W₁ (Z^short) 0 t * OAI.SevenEighths.HeckeDyadic.polynomial (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) false W₂ (Z^along) 0 t * ∏i∈F,OAI.SevenEighths.CenteredMomentCommonMaskExpansion.naturalSlot (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) (primePool M H bslot (Z^ w i)) (heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) t) (Z^ w i)) = fun z=>OAI.SevenEighths.HeckeDyadic.polynomial (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) false W₂ (Z^along) 0 t * OAI.SevenEighths.HeckeDyadic.polynomial (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) false W₁ (Z^short) 0 t * ∏i∈F,OAI.SevenEighths.CenteredMomentCommonMaskExpansion.naturalSlot (OAI.SevenEighths.CenteredMomentAllocatedNaturalRadial.naturalCharacter s.character z) (primePool M H bslot (Z^ w i)) (heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) t) (Z^ w i) by
            funext z
            ring]
        apply hh.trans
        apply le_trans _ (le_add_of_nonneg_left (by positivity))
        apply add_le_add
        · gcongr
          exact hg.2.2.2.2.2.2.1
        · gcongr
          · exact hZ.1.le
          · exact hg.2.2.1
  refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D,Cweight,hC,hD,hCweight,?_⟩
  filter_upwards [href] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Lslot ε κ η₀ Q K hK hlow θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
    s hQ hs hxiM W₁ W₂ hs₁ hs₂ X₁ X₂ hX₁ hX₂ hlarge hcap
  have hZpos:0<Z:=zero_lt_one.trans hZ.1
  have hp:=comparison_positive Z s.width X₁ X₂ hZpos hX₁ hX₂
  apply hweight Z Bmask bΦ a b s W₁ W₂ ha (by linarith) hs₁ hs₂
    _
    _
    _ t _ _ _ 0
  · intro i I hI
    exact (Finset.mem_filter.mp hI).2.1
  · intro i
    positivity
  · intro i I hI
    have hpI:Prime I:=(Finset.mem_filter.mp hI).2.1
    simpa only [heightCoefficient,Complex.ofReal_zero,mul_zero,Complex.cpow_zero,mul_one] using (hslot (relativeCharacter M H hH η₀ (θ i)) (Z^ w i) (σ i) (freq i) 0
          (Real.rpow_pos_of_pos hZpos _) (hσlo i) (hσhi i) I hpI.ne_zero).1
  · intro i I hI hn
    have hpI:Prime I:=(Finset.mem_filter.mp hI).2.1
    apply (hslot (relativeCharacter M H hH η₀ (θ i)) (Z^ w i) (σ i) (freq i) 0
          (Real.rpow_pos_of_pos hZpos _) (hσlo i) (hσhi i) I hpI.ne_zero).2
    simpa only [heightCoefficient,Complex.ofReal_zero,mul_zero,Complex.cpow_zero,mul_one] using hn
  · exact hp.1
  · exact hp.2
  · have hdiag:0≤diagonalControl s.radial.profile:=by unfold diagonalControl;positivity
    have hLpos:0≤L:=by linarith
    have hlog:0≤Real.log Z:=(Real.log_pos hZ.1).le
    positivity
  · norm_num
  · intro D₁ hD₁ D₂ hD₂ J hJ
    simpa  using hZ.2 Lslot ε κ η₀ Q K hK hlow
      θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ s hQ hs hxiM
      W₁ W₂ hs₁ hs₂ X₁ X₂ hX₁ hX₂ hlarge hcap D₁ hD₁ D₂ hD₂ (Finset.univ\J)

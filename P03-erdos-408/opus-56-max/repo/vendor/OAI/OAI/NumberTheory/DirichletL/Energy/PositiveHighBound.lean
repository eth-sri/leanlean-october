module

public import OAI.NumberTheory.DirichletL.Energy.PositiveHighAssemblyBounded
public import OAI.NumberTheory.DirichletL.Energy.PositiveHighParameters
public import OAI.NumberTheory.DirichletL.Energy.BandMonotonicity
public import OAI.NumberTheory.DirichletL.Energy.OriginalHighReflectionSymmetricBounded
public import OAI.NumberTheory.DirichletL.Energy.PositiveHighAssembly
public import OAI.NumberTheory.DirichletL.Energy.PositiveHighSourceBounded

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyPositiveHighBound

open HeckeFamily ConcretePrimeRowBridge QuadraticInitialBound CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentInductionEnergy CenteredMomentEnergyReferenceLowBands

open CenteredMomentEnergyPositiveHighSource (balancedInput)

open CenteredMomentFirstSourceReduction CenteredMomentSourceInputTailUniform CenteredMomentFiniteProfileExceptional CenteredMomentSecondHeightFamily CenteredMomentNaturalFixedRaySource

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

open CenteredMomentEnergyPositiveHighParameters CenteredMomentEnergyBandMonotonicity CenteredMomentEnergyNaturalInputMatches

theorem actual_high_from_physical
    (Wslot)(aslot bslot lo hi)
    (haslot:0<aslot)(hsSlot:Function.support Wslot⊆Set.Icc aslot bslot)(hcSlot:Continuous Wslot)
    (a b bΦ rho ε Mcap Bmask εdiag ξ saving)
    (ha:0<a)(hlo:a≤1/4)(hhi:1≤b)(hbΦ:0<bΦ)(hrho:0<rho)(hε:0<ε)
    (hM:0≤Mcap)(hBmask:0≤Bmask)(hbslot:0≤bslot)(hεdiag:0<εdiag)(hξ:0<ξ):
    ∃L:ℝ,0≤L ∧ L≤Mcap+Bmask+rho/100 ∧
    ∃Ψ:𝓢(ℝ,ℂ),Function.support Ψ ⊆Set.Icc (-1) (bΦ+1) ∧
      (∀x,0≤(Ψ x).re) ∧
    ∀degree:ℕ,∀S:Finset (ℕ×ℕ),∀Jmass:ℕ,∀Smass:Finset (ℕ×ℕ),
    ∃Jout:ℕ,∃U:Finset (ℕ×ℕ),∃Cfixed:ℝ,0<Cfixed ∧
      ∀ᶠ Z:ℝ in atTop,1<Z ∧
      ∀(e emass efinal Lslot κ:ℝ)(η₀:Character)(Q:Ideal O)(K Cmass:ℝ),
        0≤e→0≤K→0≤Cmass→e+ε≤efinal→emass≤efinal→εdiag≤efinal→-saving≤efinal→
      PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi
        Mcap e κ Z η₀ Q degree S K→
      ∀(θ:α→ RayQuotient.Characters M H)(w σ freq:α→ ℝ)(t height:ℝ),
      (∀i,0≤w i)→ (∀i,w i≤Lslot)→ ∀hσlo:(∀i,lo≤σ i),∀hσhi:(∀i,σ i≤hi),
      0≤height→ (∀i,|freq i|≤height)→ 3/4≤κ→
      ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=internalQ Q η₀→ rho≤s.width→ s.width≤Mcap→
      ∀(p:Profiles a b)(X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂),
      5*s.width/6≤length Z X₁+length Z X₂+ ∑i,w i →
      length Z X₁+length Z X₂+6*κ* ∑i,w i ≤s.width→
      let inp:=balancedInput M H hH η₀ θ Wslot hcSlot aslot bslot lo hi haslot hsSlot
        w σ freq (fun i=>⟨hσlo i,hσhi i⟩) s p ha t X₁ X₂ hX₁ hX₂;
      (Z^(s.width/4)≤ inp.X₁ ∧ Z^(s.width/4)≤ inp.X₂ ∧
        Z^(s.width/4)≤ inp.Y₁ ∧ Z^(s.width/4)≤ inp.Y₂ →
        physicalMass inp s.puncture 1 fixedBadMask 1 Ψ s.radial.scale Z ξ/
          CenteredMomentAmplificationChildInput.volume inp≤
          Cmass* p.control Smass ^2*(1+|t|+height)^Jmass*Z^(s.width+emass)) →
      energy s.character s.mask 1 t (p.profile 0) (p.profile 1) inp.slots inp.toData.coefficient inp.P
        X₁ X₂ s.radial.keep s.radial.profile s.radial.scale≤
        Cfixed*(K+Cmass+1)*diagonalControl s.radial.profile* p.control U ^2*
          (1+|t|+height)^Jout*Z^(s.width+efinal) :=by
  obtain ⟨d,L,hd,hL,hLupper,Ψ,hsΨ,hnΨ,Sdiag,Stail,Cdiag,Ctail,hCd,hCt,hstage⟩:=
    show ∃d L:ℝ,0<d ∧ 0≤L ∧ L≤Mcap+Bmask+rho/100 ∧ ∃Ψ:𝓢(ℝ,ℂ),Function.support (Ψ:ℝ→ ℂ)⊆Set.Icc (-1) (bΦ+1) ∧ (∀x,0≤(Ψ x).re) ∧ ∃Sdiag Stail:Finset (ℕ×ℕ),∃Cdiag Ctail:ℝ,0<Cdiag ∧0<Ctail ∧ ∀degree:ℕ,∀S:Finset (ℕ×ℕ), ∃Ju Jr:ℕ,∃Uu Ur:Finset (ℕ×ℕ),∃Cu Cr:ℝ,0<Cu ∧ 0<Cr ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(e Lslot κ:ℝ)(η₀:Character)(Q:Ideal O)(K:ℝ),0≤e→ 0≤K→ PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap e κ Z η₀ Q degree S K→ ∀(θ:α→ RayQuotient.Characters M H)(w σ freq:α→ ℝ)(t height:ℝ), (∀i,0≤w i)→ (∀i,w i≤Lslot)→ ∀hσlo:(∀i,lo≤σ i),∀hσhi:(∀i,σ i≤hi), 0≤height→ (∀i,|freq i|≤height)→ 3/4≤κ→ ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=internalQ Q η₀→ rho≤s.width→ s.width≤Mcap→ ∀(p:Profiles a b)(X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂), 5*s.width/6≤length Z X₁+length Z X₂+ ∑i,w i → length Z X₁+length Z X₂+6*κ* ∑i,w i ≤s.width→ let inp:=balancedInput M H hH η₀ θ Wslot hcSlot aslot bslot lo hi haslot hsSlot w σ freq (fun i=>⟨hσlo i,hσhi i⟩) s p ha t X₁ X₂ hX₁ hX₂; energy s.character s.mask 1 t (p.profile 0) (p.profile 1) inp.slots inp.toData.coefficient inp.P X₁ X₂ s.radial.keep s.radial.profile s.radial.scale≤ Cu*(K+1)*diagonalControl s.radial.profile*(sourceControl Uu (p.profile 0)*sourceControl Uu (p.profile 1))^2* (1+|t|+height)^Ju*Z^(s.width+e+ε) ∨ (Z^(s.width/4)≤ inp.X₁ ∧ Z^(s.width/4)≤ inp.X₂ ∧ Z^(s.width/4)≤ inp.Y₁ ∧ Z^(s.width/4)≤ inp.Y₂) ∧ energy s.character s.mask 1 t (p.profile 0) (p.profile 1) inp.slots inp.toData.coefficient inp.P X₁ X₂ s.radial.keep s.radial.profile s.radial.scale≤ 2*diagonalControl s.radial.profile*( physicalMass inp s.puncture 1 fixedBadMask 1 Ψ s.radial.scale Z ξ/ CenteredMomentAmplificationChildInput.volume inp+ Cdiag* plainControl inp (p.profile 0) (p.profile 1) ^2* Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ*s.radial.scale*Z^εdiag+ Ctail* plainControl inp (p.profile 0) (p.profile 1) ^2* Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ*s.radial.scale*Z^(-saving))+ 2*Cr*(K+1)*diagonalControl s.radial.profile*(sourceControl Ur (p.profile 0)*sourceControl Ur (p.profile 1))^2* (1+|t|+height)^Jr*Z^(s.width+e+ε) by
        obtain ⟨du,xiu,Lu,hdu,hxiu,hxiuR,hLu,hLuUpper,hustage⟩:=OAI.SevenEighths.CenteredMomentEnergyOriginalHighReflectionSymmetricBounded.original_unbalanced_from_low (α:=α)
          M H hH Wslot aslot bslot lo hi haslot hsSlot hcSlot
          a b bΦ rho ε Mcap Bmask ha hlo hhi hbΦ hrho hε hM hBmask
        obtain ⟨dr,xir,Lr,hdr,hxir,hxirR,hLr,hLrUpper,Ψ,hsΨ,hnΨ,Sdiag,Stail,Cdiag,Ctail,hCd,hCt,hrstage⟩:=
          show ∃d xi L:ℝ,0<d ∧ 0<xi ∧ xi≤rho/100 ∧ Mcap+Bmask+xi≤L ∧ L≤Mcap+Bmask+rho/100 ∧ ∃Ψ:𝓢(ℝ,ℂ),Function.support (Ψ:ℝ→ ℂ)⊆Set.Icc (-1) (bΦ+1) ∧ (∀x,0≤(Ψ x).re) ∧ ∃Sdiag Stail:Finset (ℕ×ℕ),∃Cdiag Ctail:ℝ,0<Cdiag ∧0<Ctail ∧ ∀degree:ℕ,∀S:Finset (ℕ×ℕ),∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(e Lslot κ:ℝ)(η₀:Character)(Q:Ideal O)(K:ℝ),0≤e→ 0≤K→ PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap e κ Z η₀ Q degree S K→ ∀(θ:α→ RayQuotient.Characters M H)(w σ freq:α→ ℝ)(t height:ℝ), (∀i,0≤w i)→ (∀i,w i≤Lslot)→ ∀hσlo:(∀i,lo≤σ i),∀hσhi:(∀i,σ i≤hi), 0≤height→ (∀i,|freq i|≤height)→ 3/4≤κ→ ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=internalQ Q η₀→ rho≤s.width→ s.width≤Mcap→ ∀(p:Profiles a b)(X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂), 5*s.width/6≤length Z X₁+length Z X₂+ ∑i,w i → length Z X₁+length Z X₂+6*κ* ∑i,w i ≤s.width→ let inp:=balancedInput M H hH η₀ θ Wslot hcSlot aslot bslot lo hi haslot hsSlot w σ freq (fun i=>⟨hσlo i,hσhi i⟩) s p ha t X₁ X₂ hX₁ hX₂; energy s.character s.mask 1 t (p.profile 0) (p.profile 1) inp.slots inp.toData.coefficient inp.P X₁ X₂ s.radial.keep s.radial.profile s.radial.scale=0 ∨ energy s.character s.mask 1 t (p.profile 0) (p.profile 1) inp.slots inp.toData.coefficient inp.P X₁ X₂ s.radial.keep s.radial.profile s.radial.scale≤ 2*diagonalControl s.radial.profile*( physicalMass inp s.puncture 1 fixedBadMask 1 Ψ s.radial.scale Z ξ/ CenteredMomentAmplificationChildInput.volume inp+ Cdiag* plainControl inp (p.profile 0) (p.profile 1) ^2* Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ*s.radial.scale*Z^εdiag+ Ctail* plainControl inp (p.profile 0) (p.profile 1) ^2* Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ*s.radial.scale*Z^(-saving))+ 2*C*(K+1)*diagonalControl s.radial.profile*(sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2* (1+|t|+height)^J*Z^(s.width+e+ε) by
              obtain ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,hstage⟩:=show ∃d xi L:ℝ,0<d ∧ 0<xi ∧ xi≤rho/100 ∧ Mcap+Bmask+xi≤L ∧ L≤Mcap+Bmask+rho/100 ∧ ∀degree:ℕ,∀S:Finset (ℕ×ℕ), ∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(e Lslot κ:ℝ)(η₀:Character)(Q:Ideal O)(K:ℝ),0≤e → 0≤K → PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap e κ Z η₀ Q degree S K → ∀(θ:α→RayQuotient.Characters M H)(w σ freq:α→ℝ)(t height:ℝ), (∀i,0≤w i) → (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|freq i|≤height) → 3/4≤κ → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=internalQ Q η₀ → rho≤s.width → s.width≤Mcap → ∀p:Profiles a b, ∀X₁ X₂:ℝ,0<X₁ → 0<X₂ → 5*s.width/6≤length Z X₁+length Z X₂+ ∑i,w i → length Z X₁+length Z X₂+6*κ* ∑i,w i ≤s.width → energy s.character s.mask 1 t (p.profile 0) (p.profile 1) (fun i=>OAI.SevenEighths.CenteredMomentPrimeSlot.primePool M H bslot (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) (fun i=>Z^ w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale = 0 ∨ energy s.character s.mask 1 t (p.profile 0) (p.profile 1) (fun i=>OAI.SevenEighths.CenteredMomentPrimeSlot.primePool M H bslot (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) (fun i=>Z^ w i) (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonFirst Z s.width) (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonSecond Z s.width X₁ X₂) s.radial.keep s.radial.profile s.radial.scale ≤ C*(K+1)*diagonalControl s.radial.profile*(sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2* (1+|t|+height)^J*Z^(s.width+e+ε) by
                  obtain ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,hstage⟩:=
                    CenteredMomentEnergyReferenceRobustBounded.original_reference_power_robust
                      (α:=α) M H hH Wslot aslot bslot lo hi haslot hsSlot hcSlot
                      a b bΦ rho ε Mcap Bmask ha hlo hhi hbΦ hrho hε hM hBmask
                  obtain ⟨Z₀,hZ₀,hendpoint⟩:=CenteredMomentEnergyLiveClippingDefect.endpoint_threshold b (rho/100)
                    (by positivity)
                  refine ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,?_⟩
                  intro degree S
                  obtain ⟨J,U,C,hC,hbound⟩:=hstage degree S
                  refine ⟨J,U,C,hC,?_⟩
                  filter_upwards [hbound,eventually_ge_atTop Z₀] with Z hZ hZZ
                  refine ⟨hZ.1,?_⟩
                  intro e Lslot κ η₀ Q K he hK hlow θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
                    s hQ hslo hs p X₁ X₂ hX₁ hX₂ hlarge hcap
                  rcases CenteredMomentEnergyLiveClippingDefect.energy_zero_or_defect s.character s.mask 1 t p
                    (fun i=>OAI.SevenEighths.CenteredMomentPrimeSlot.primePool M H bslot (Z^ w i))
                    (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
                      HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I)
                    (fun i=>Z^ w i) X₁ X₂ Z s.radial.keep s.radial.profile s.radial.scale hZ.1 hX₁ hX₂ with hz|hdft
                  · exact Or.inl hz
                  · apply Or.inr
                    have hg:=CenteredMomentEnergyLiveClippingDefect.raw_gates_of_defect
                      Z s.width X₁ X₂ (∑i,w i) κ (rho/100) hZ.1 hX₁ hX₂
                      (hdft.2.trans (hendpoint Z hZZ)) hlarge hcap
                    exact hZ.2 e Lslot κ η₀ Q K he hK hlow θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
                      s hQ hslo hs (p.profile 0) (p.profile 1) (p.support 0) (p.support 1)
                      X₁ X₂ hX₁ hX₂ hg.1 hg.2
              obtain ⟨Ψ,hsΨ,hnΨ,Sdiag,Stail,Cdiag,Ctail,hCd,hCt,hred⟩:=OAI.SevenEighths.CenteredMomentEnergyFixedRadialReduction.actual_original_reduction
                (ι:=α) bΦ hbΦ (fun _=>bslot) a b Mcap εdiag ξ saving (fun _=>hbslot) ha (by linarith) hM hεdiag hξ
              refine ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,Ψ,hsΨ,hnΨ,Sdiag,Stail,Cdiag,Ctail,hCd,hCt,?_⟩
              intro degree S
              obtain ⟨J,U,C,hC,hbound⟩:=hstage degree S
              refine ⟨J,U,C,hC,?_⟩
              filter_upwards [hbound,hred] with Z hz hr
              refine ⟨hz.1,?_⟩
              intro e Lslot κ η₀ Q K he hK hlow θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
                s hQ hslo hs p X₁ X₂ hX₁ hX₂ hlarge hcap
              let inp:=balancedInput M H hH η₀ θ Wslot hcSlot aslot bslot lo hi haslot hsSlot
                w σ freq (fun i=>⟨hσlo i,hσhi i⟩) s p ha t X₁ X₂ hX₁ hX₂
              rcases hz.2 e Lslot κ η₀ Q K he hK hlow θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
                s hQ hslo hs p X₁ X₂ hX₁ hX₂ hlarge hcap with hzero|hreference
              · exact Or.inl hzero
              · right
                have hphysical:=hr.2 inp (p.profile 0) (p.profile 1) rfl rfl
                  (p.support 0) (p.support 1) (fun _=>le_rfl) s.puncture s.radial s.radial_support
                  (OAI.SevenEighths.CenteredMomentEnergyPositiveHighSource.balanced_volume_bound M H hH η₀ θ Wslot hcSlot aslot bslot lo hi haslot hsSlot
                    w σ freq (fun i=>⟨hσlo i,hσhi i⟩) s p ha t X₁ X₂ hX₁ hX₂ κ Mcap hz.1 hw hκ hcap hs)
                  (OAI.SevenEighths.CenteredMomentEnergyPhysicalEntry.natural_inverse_scale s Mcap hM)
                apply hphysical.trans
                convert add_le_add_left (mul_le_mul_of_nonneg_left (show energy inp.η (fixedBadMask*idealGenerator s.puncture) 1 inp.t inp.W₁ inp.W₂ inp.slots inp.toData.coefficient inp.P inp.Y₁ inp.Y₂ s.radial.keep s.radial.profile s.radial.scale≤ C*(K+1)*diagonalControl s.radial.profile*(sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2* (1+|t|+height)^J*Z^(s.width+e+ε) from hreference) (by norm_num : (0:ℝ)≤2))
                      (2*diagonalControl s.radial.profile*(
                        physicalMass inp s.puncture 1 fixedBadMask 1 Ψ s.radial.scale Z ξ/
                          CenteredMomentAmplificationChildInput.volume inp+
                        Cdiag* plainControl inp (p.profile 0) (p.profile 1) ^2*
                          Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ*s.radial.scale*Z^εdiag+
                        Ctail* plainControl inp (p.profile 0) (p.profile 1) ^2*
                          Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ*s.radial.scale*Z^(-saving))) using 1 <;> ring
        refine ⟨min du dr,max Lu Lr,lt_min hdu hdr,?_,max_le hLuUpper hLrUpper,Ψ,hsΨ,hnΨ,Sdiag,Stail,Cdiag,Ctail,hCd,hCt,?_⟩
        · exact (show 0≤Lu by linarith).trans (le_max_left _ _)
        intro degree S
        obtain ⟨Ju,Uu,Cu,hCu,hu⟩:=hustage degree S
        obtain ⟨Jr,Ur,Cr,hCr,hr⟩:=hrstage degree S
        refine ⟨Ju,Jr,Uu,Ur,Cu,Cr,hCu,hCr,?_⟩
        filter_upwards [hu,hr] with Z hzu hzr
        refine ⟨hzu.1,?_⟩
        intro e Lslot κ η₀ Q K he hK hlow θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
          s hQ hslo hs p X₁ X₂ hX₁ hX₂ hlarge hcap
        by_cases hshort:min (length Z X₁) (length Z X₂)≤s.width/4
        · left
          exact hzu.2 e Lslot κ η₀ Q K he hK (OAI.SevenEighths.CenteredMomentEnergyPositiveHighAssembly.low_restrict (α:=α) M H hH Wslot bslot a b bΦ Bmask (max Lu Lr) Lu
                Lslot lo hi Mcap e e κ Z η₀ Q degree S K hzu.1.le (le_max_left _ _) le_rfl hK hlow) θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
            s hQ hslo hs (p.profile 0) (p.profile 1) (p.support 0) (p.support 1)
            X₁ X₂ hX₁ hX₂ hshort hlarge hcap
        · have hfour:=OAI.SevenEighths.CenteredMomentEnergyOriginalHighReflectionSymmetric.balanced_four_scale_gates Z s.width X₁ X₂ hzu.1 (hrho.trans_le hslo)
            hX₁ hX₂ (le_of_lt (lt_of_not_ge hshort))
          rcases hzr.2 e Lslot κ η₀ Q K he hK (OAI.SevenEighths.CenteredMomentEnergyPositiveHighAssembly.low_restrict (α:=α) M H hH Wslot bslot a b bΦ Bmask (max Lu Lr) Lr
                Lslot lo hi Mcap e e κ Z η₀ Q degree S K hzu.1.le (le_max_right _ _) le_rfl hK hlow) θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ
            s hQ hslo hs p X₁ X₂ hX₁ hX₂ hlarge hcap with hzero|hsource
          · left
            rw [hzero]
            have hd:=diagonalControl_nonneg s.radial.profile
            have hz:=zero_lt_one.trans hzu.1
            positivity
          · exact Or.inr ⟨⟨hfour.1,hfour.2.1,hfour.2.2.1,hfour.2.2.2.1⟩,hsource⟩
  refine ⟨L,hL,hLupper,Ψ,hsΨ,hnΨ,?_⟩
  intro degree S Jmass Smass
  obtain ⟨Ju,Jr,Uu,Ur,Cu,Cr,hCu,hCr,hbound⟩:=hstage degree S
  let U:Finset (ℕ×ℕ):=insert (0,0) (Smass∪Uu∪Ur)
  let Jout:ℕ:=Jmass+Ju+Jr
  let P:ℝ:= profileBound Wslot hcSlot aslot bslot lo hi haslot hsSlot ^(2*Fintype.card α)
  let D:ℝ:=Cdiag*P*Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ
  let T:ℝ:=Ctail*P*Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ
  have hP:0≤P:=pow_nonneg (zero_le_one.trans
    (profileBound_ge_one Wslot hcSlot aslot bslot lo hi haslot hsSlot)) _
  have hD:0≤D:=by positivity
  have hT:0≤T:=by positivity
  let Cfixed:ℝ:=Cu+2*Cr+2*D+2*T+2
  have hCfixed:0<Cfixed:=by positivity
  refine ⟨Jout,U,Cfixed,hCfixed,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro e emass efinal Lslot κ η₀ Q K Cmass he hK hCmass hefinal hmassFinal hdiagFinal htailFinal
    hlow θ w σ freq t height hw hwL hσlo hσhi hheight hfreq hκ s hQ hwidthLo hwidth
    p X₁ X₂ hX₁ hX₂ hlarge hcap
  dsimp only
  intro hphysical
  let inp:=balancedInput M H hH η₀ θ Wslot hcSlot aslot bslot lo hi haslot hsSlot
    w σ freq (fun i=>⟨hσlo i,hσhi i⟩) s p ha t X₁ X₂ hX₁ hX₂
  have hh:=hZ.2 e Lslot κ η₀ Q K he hK hlow θ w σ freq t height hw hwL hσlo hσhi
    hheight hfreq hκ s hQ hwidthLo hwidth p X₁ X₂ hX₁ hX₂ hlarge hcap
  have hz:0<Z:=zero_lt_one.trans hZ.1
  have hscale:0≤s.radial.scale:=s.radial.scale_pos.le
  have hdg:=diagonalControl_nonneg s.radial.profile
  have hbase:1≤1+|t|+height:=by linarith [abs_nonneg t]
  let F:ℝ:= p.control U ^2*(1+|t|+height)^Jout*Z^(s.width+efinal)
  have hF:0≤F:=by positivity
  have henv (Sj:Finset (ℕ×ℕ))(jj:ℕ)(ej:ℝ)(hSj:Sj⊆U)(hjj:jj≤Jout)(hej:ej≤efinal):
      p.control Sj ^2*(1+|t|+height)^jj*Z^(s.width+ej)≤F:=by
    have hp:=profile_control_mono p hSj
    have hp0:=p.control_nonneg Sj
    have hj:=pow_le_pow_right₀ hbase hjj
    have hex:=Real.rpow_le_rpow_of_exponent_le hZ.1.le (show s.width+ej≤s.width+efinal by linarith)
    dsimp [F]
    gcongr
  have huni:Cu*(K+1)≤Cfixed*(K+Cmass+1):=by
    dsimp [Cfixed]
    nlinarith only [hCr.le, hD, hT, hK, mul_nonneg hCmass hCfixed.le]
  rcases hh with hunbalanced|⟨hfour,hsource⟩
  · change _≤Cu*(K+1)*diagonalControl s.radial.profile* p.control Uu ^2*
        (1+|t|+height)^Ju*Z^(s.width+e+ε) at hunbalanced
    have hh':=mul_le_mul_of_nonneg_left (henv Uu Ju _ (by
            intro x hx
            simp only [U,Finset.mem_insert,Finset.mem_union]
            tauto) (by omega) hefinal) (show 0≤Cu*(K+1)*diagonalControl s.radial.profile by positivity)
    have hc:=mul_le_mul_of_nonneg_right huni (mul_nonneg hdg hF)
    apply hunbalanced.trans
    dsimp [F] at hh' hc ⊢
    rw [show s.width+e+ε=s.width+(e+ε) by ring]
    nlinarith only [hh',hc]
  · have hplain: plainControl inp (p.profile 0) (p.profile 1) ^2≤P* p.control U ^2:=by
      simpa only [Finset.insert_eq_of_mem (show (0,0)∈U from Finset.mem_insert_self _ _)] using balanced_control (α:=α) M H hH η₀ θ Wslot hcSlot aslot bslot lo hi haslot hsSlot
            w σ freq (fun i=>⟨hσlo i,hσhi i⟩) s p ha t X₁ X₂ hX₁ hX₂
            (Fintype.card α) le_rfl U
    have hscalePower (x:ℝ)(hx:x≤efinal):s.radial.scale*Z^x≤Z^(s.width+efinal):=by
      rw [s.scale_eq,←Real.rpow_add hz]
      exact Real.rpow_le_rpow_of_exponent_le hZ.1.le (by unfold NaturalState.width;linarith [s.character_nonneg])
    have hterm (c A x:ℝ)(hc:0≤c)(hA:0≤A)(hx:x≤efinal):
        c* plainControl inp (p.profile 0) (p.profile 1) ^2*A*s.radial.scale*Z^x≤c*P*A*F:=by
      calc
        _≤c*(P* p.control U ^2)*A*(s.radial.scale*Z^x):=by rw [←mul_assoc];gcongr
        _≤c*(P* p.control U ^2)*A*Z^(s.width+efinal):=by gcongr;exact hscalePower x hx
        _≤c*P*A*F:=by
          calc
            _ = c*P*A* p.control U ^2*Z^(s.width+efinal) *1 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (show 1≤(1+|t|+height)^Jout from one_le_pow₀ hbase) (by positivity)
            _ = c*P*A*F := by ring
    have href:=mul_le_mul_of_nonneg_left (henv Ur Jr _ (by
            intro x hx
            simp only [U,Finset.mem_insert,Finset.mem_union]
            tauto) (by omega) hefinal) (show 0≤2*Cr*(K+1)*diagonalControl s.radial.profile by positivity)
    have hsum:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add (by
        apply (hphysical hfour).trans
        convert mul_le_mul_of_nonneg_left (henv Smass Jmass emass (by
                  intro x hx
                  simp only [U,Finset.mem_insert,Finset.mem_union]
                  tauto) (by omega) hmassFinal) hCmass using 1
        ring) (hterm Cdiag (Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ) εdiag hCd.le (apply_nonneg _ _) hdiagFinal)) (hterm Ctail (Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ) _ hCt.le (apply_nonneg _ _) htailFinal))
      (show 0≤2*diagonalControl s.radial.profile by positivity)
    have hcoeff:2*Cmass+2*D+2*T+2*Cr*(K+1)≤Cfixed*(K+Cmass+1):=by
      dsimp [Cfixed]
      nlinarith only [hCu.le, hK, mul_nonneg hCu.le hCmass, mul_nonneg hCr.le hCmass, mul_nonneg hD hK, mul_nonneg hD hCmass, mul_nonneg hT hK, mul_nonneg hT hCmass]
    have hfinish:=mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hdg hF)
    apply hsource.trans
    change _≤Cfixed*(K+Cmass+1)*diagonalControl s.radial.profile* p.control U ^2*
      (1+|t|+height)^Jout*Z^(s.width+efinal)
    dsimp [D,T,F] at hsum href hfinish
    change _≤_ at hsum
    change 2*Cr*(K+1)*diagonalControl s.radial.profile*(p.control Ur ^2*
      (1+|t|+height)^Jr*Z^(s.width+(e+ε)))≤_ at href
    change 2*diagonalControl s.radial.profile*(_+_+_)+
      2*Cr*(K+1)*diagonalControl s.radial.profile* p.control Ur ^2*
      (1+|t|+height)^Jr*Z^(s.width+e+ε)≤_
    rw [show s.width+e+ε=s.width+(e+ε) by ring]
    nlinarith only [hsum,href,hfinish]

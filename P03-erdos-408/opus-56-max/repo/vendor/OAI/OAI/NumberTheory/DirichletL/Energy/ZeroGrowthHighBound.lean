module

public import OAI.NumberTheory.DirichletL.Energy.ZeroUnbalancedOriginal
public import OAI.NumberTheory.DirichletL.Energy.ZeroReferencePhysicalBounded
public import OAI.NumberTheory.DirichletL.Energy.OriginalHighReflectionSymmetric
public import OAI.NumberTheory.DirichletL.Energy.OriginalProfileControl
public import OAI.NumberTheory.DirichletL.Energy.BandMonotonicity
public import OAI.NumberTheory.DirichletL.Energy.ZeroGrowth

public section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyZeroGrowthHighBound

open HeckeFamily ConcretePrimeRowBridge QuadraticInitialBound CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyReferenceLowBands

open CenteredMomentEnergyZeroReferencePhysical (balancedInput)

open CenteredMomentEnergyOriginalHighReflectionSymmetric (balanced_four_scale_gates)

open CenteredMomentFirstSourceReduction CenteredMomentSourceInputTailUniform CenteredMomentFiniteProfileExceptional CenteredMomentSecondHeightFamily CenteredMomentEnergyBandMonotonicity CenteredMomentEnergyOriginalProfileControl

local notation "O"=>HeckeFamily.O

lemma low_restrict (Q)(a b bΦ Bmask L L' Mcap e Z)
    (degree)(S)(K)(hZ:1≤Z)(hL:L'≤L)
    (h:ZeroLowAt Q a b bΦ Bmask L Mcap e Z degree S K):
    ZeroLowAt Q a b bΦ Bmask L' Mcap e Z degree S K :=by
  intro s hQ hs p t X₁ X₂ hX₁ hX₂ hc₁ hc₂ hl
  have hp:=Real.rpow_le_rpow_of_exponent_le hZ hL
  exact h s hQ hs p t X₁ X₂ hX₁ hX₂ (hc₁.trans hp) (hc₂.trans hp) hl

theorem actual_high_from_physical
    (a b bΦ rho ε Mcap Bmask B εdiag ξ saving:ℝ)
    (ha:0<a)(hlo:a≤1/4)(hhi:1≤b)(hbΦ:0<bΦ)(hrho:0<rho)(hε:0<ε)
    (hM:0≤Mcap)(hBmask:0≤Bmask)(hB:0≤B)(hεdiag:0<εdiag)(hξ:0<ξ):
    ∃Ψ:𝓢(ℝ,ℂ),Function.support (Ψ:ℝ→ℂ)⊆Set.Icc (-1) (bΦ+1) ∧
      (∀x,0≤(Ψ x).re) ∧
    ∀degree:ℕ,∀S:Finset (ℕ×ℕ),∀Jmass:ℕ,∀Smass:Finset (ℕ×ℕ),
    ∃Jout:ℕ,∃U:Finset (ℕ×ℕ),∃Cfixed:ℝ,0<Cfixed ∧
      ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(e emass efinal:ℝ)(Q:Ideal O)(K Cmass:ℝ),
      0≤e→0≤K→0≤Cmass→e+ε≤efinal→emass≤efinal→εdiag≤efinal→-saving≤efinal→
      ZeroLowAt Q a b bΦ Bmask (Mcap+Bmask+rho/100) Mcap e Z degree S K→
      ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q→ rho≤s.width→s.width≤Mcap→
      ∀(p:Profiles a b)(t X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂),X₁*X₂≤Z^B→
      5*s.width/6≤length Z X₁+length Z X₂→
      let inp:=balancedInput s p ha t X₁ X₂ hX₁ hX₂;
      (Z^(s.width/4)≤ inp.X₁ ∧ Z^(s.width/4)≤ inp.X₂ ∧
        Z^(s.width/4)≤ inp.Y₁ ∧ Z^(s.width/4)≤ inp.Y₂ →
        physicalMass inp s.puncture 1 fixedBadMask 1 Ψ s.radial.scale Z ξ/(X₁*X₂)≤
          Cmass* p.control Smass ^2*(1+|t|)^Jmass*
            Z^(max s.width (length Z X₁+length Z X₂)+emass))→
      s.plainEnergy p t X₁ X₂≤
        Cfixed*(K+Cmass+1)*diagonalControl s.radial.profile* p.control U ^2*
          (1+|t|)^Jout*Z^(max s.width (length Z X₁+length Z X₂)+efinal):=by
  obtain ⟨du,xiu,Lu,hdu,hxiu,hxiuCap,hLu,hLuCap,huStage⟩:=
    show ∃d xi L:ℝ,0<d ∧ 0<xi ∧ xi≤rho/100 ∧ Mcap+Bmask+xi≤L ∧ L≤Mcap+Bmask+rho/100 ∧ ∀S:Finset (ℕ×ℕ),∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(e:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤e → 0≤K → ZeroLowAt Q a b bΦ Bmask L Mcap e Z degree S K → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q → rho≤s.width →s.width≤Mcap → ∀(p:Profiles a b)(t X₁ X₂:ℝ),0<X₁ →0<X₂ → min (length Z X₁) (length Z X₂)≤s.width/4 → 5*s.width/6≤length Z X₁+length Z X₂ → s.plainEnergy p t X₁ X₂ ≤ C*(K+1)*diagonalControl s.radial.profile* p.control U ^2* (1+|t|)^J*Z^(s.width+e+ε) by
        obtain ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,hstage⟩:=show ∃d xi L:ℝ,0<d ∧ 0<xi ∧ xi≤rho/100 ∧ Mcap+Bmask+xi≤L ∧ L≤Mcap+Bmask+rho/100 ∧ ∀S:Finset (ℕ×ℕ),∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(e:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤e → 0≤K → ZeroLowAt Q a b bΦ Bmask L Mcap e Z degree S K → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q → rho≤s.width →s.width≤Mcap → ∀(p:Profiles a b)(t X₁ X₂:ℝ),0<X₁ →0<X₂ →Real.logb Z X₁≤s.width/4 →1≤X₂ → s.plainEnergy p t X₁ X₂ ≤ C*(K+1)*diagonalControl s.radial.profile* (sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2* (1+|t|)^J*Z^(s.width+e+ε) by
            obtain ⟨d,xi,saving,L,Cscalar,hd,hxi,hsaving,hCs,hxirho,hL,hLupper,hscalar⟩:=
              OAI.SevenEighths.CenteredMomentEnergyStageReserveBounded.exists_bounded_separated_reference_reserve rho ε Mcap Bmask bΦ hrho hε hM hBmask
            refine ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,?_⟩
            intro S
            obtain ⟨n,T,Dchild,hDc,nlong,Slong,Cref,Dref,Cweight,hCr,hDr,hCw,href⟩:=
              show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧ ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D Cweight:ℝ,0<C ∧ 0<D ∧ 0<Cweight ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(ε:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤K → ZeroLowAt Q a b bΦ Bmask L Mcap ε Z degree S K → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q →s.width≤Mcap →xi≤s.width/6 → ∀(p:Profiles a b)(t X₁ X₂:ℝ),0<X₁ →0<X₂ →Real.logb Z X₁≤s.width/4 →1≤X₂ → s.plainEnergy p t X₁ X₂ ≤ Cweight*(s.puncture.radical.absNorm:ℝ)^d*( K*diagonalControl s.radial.profile* (OAI.SevenEighths.CenteredMomentEnergyReferenceChild.independentProfiles ha (p.profile 0) (p.profile 1) (p.support 0) (p.support 1) t t).control S ^2*Z^(s.width+ε) + (C* max 1 ((OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^d * sourceControl Slong (p.profile 1) ^2*(1+‖t‖)^(2*nlong)* (1+2*(L*Real.log Z))* (K*diagonalControl s.radial.profile*Dchild* sourceControl T (p.profile 0) ^2* (1+|t|)^(2*n)*Z^(s.width+ε)) + D* max 1 ((OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*d)* sourceControl Slong (p.profile 1) ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) (p.profile 0) ^2* diagonalControl s.radial.profile*max 1 s.radial.scale*Z^(s.width/4))) by
                  obtain ⟨Cweight,hCweight,hweight⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionEnergy.original_energy_weighted_deletion (α:=Fin 0)
                    (fun _=>0) (fun _=>0) (fun _=>le_refl 0) d hd
                  obtain ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,href⟩:=OAI.SevenEighths.CenteredMomentEnergyZeroUnbalancedOriginalDeleted.deleted_from_low
                    a b bΦ d xi saving Mcap Bmask L ha hlo hhi hbΦ hd hxi hBmask hL 2 (by norm_num) S
                  refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D,Cweight,hC,hD,hCweight,?_⟩
                  filter_upwards [href] with Z hZ
                  refine ⟨hZ.1,?_⟩
                  intro ε Q degree K hK hlow s hQ hs hxiM p t X₁ X₂ hX₁ hX₂ hshort hlong
                  have hZpos:0<Z:=zero_lt_one.trans hZ.1
                  apply hweight Z Bmask bΦ a b s (p.profile 0) (p.profile 1) ha (by linarith)
                    (p.support 0) (p.support 1) _ _ _
                    t X₁ X₂ _ 0
                  · simp
                  · simp
                  · simp
                  · simp
                  · exact hX₁
                  · exact hX₂
                  · have hdiag:0≤diagonalControl s.radial.profile:=by unfold diagonalControl;positivity
                    have hLpos:0≤L:=by linarith
                    have hlog:0≤Real.log Z:=(Real.log_pos hZ.1).le
                    positivity
                  · norm_num
                  · intro D₁ hD₁ D₂ hD₂ J hJ
                    simpa  using
                      hZ.2 ε Q degree K hK hlow s hQ hs hxiM (p.profile 0) (p.profile 1)
                        (p.support 0) (p.support 1) t X₁ X₂ hX₁ hX₂ hshort hlong D₁ hD₁ D₂ hD₂
            obtain ⟨J,U,Cprofile,hCp,hprofile⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceProfileBudget.reference_envelopes a b ha S T Slong 0 n nlong
              Cref Dchild Dref hCr hDc hDr
            refine ⟨J,U,Cweight*Cprofile*Cscalar,by positivity,?_⟩
            filter_upwards [href] with Z hZ
            refine ⟨hZ.1,?_⟩
            intro e Q degree K he hK hlow s hQ hslo hs p t X₁ X₂ hX₁ hX₂ hshort hlong
            have hxiM:xi≤s.width/6:=by linarith
            have hh:=hZ.2 e Q degree K hK hlow s hQ hs hxiM p t X₁ X₂ hX₁ hX₂ hshort hlong
            have hledger:=hscalar e he Z hZ.1.le s hs (Fin 0) (fun _=>0) (by simpa using hM)
            have hp:=hprofile (p.profile 0) (p.profile 1) (p.support 0) (p.support 1) t 0 (le_refl 0)
            simp only [add_zero,zero_add,pow_zero,mul_one] at hp
            let A:=Cprofile*(sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2*(1+|t|)^J
            let E:=(K+1)*diagonalControl s.radial.profile*A
            have hdiag:0≤diagonalControl s.radial.profile:=by unfold diagonalControl;positivity
            have hA:0≤A:=by positivity
            have hE:0≤E:=by positivity
            have hz:0<Z:=zero_lt_one.trans hZ.1
            have hlog:0≤Real.log Z:=(Real.log_pos hZ.1).le
            have hLpos:0≤L:=by linarith only [hM, hBmask, hxi, hL]
            let P:=Z^(s.width+e)
            let Qmain:= max 1 (OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor*bΦ*Z^s.width) ^d*(1+2*(L*Real.log Z))*Z^(s.width+e)
            let Qerror:= max 1 (OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor*bΦ*Z^s.width) ^(2*d)*Z^(-2*saving)*
              max 1 s.radial.scale*Z^(s.width/4)
            have hQmain:0≤Qmain:=by positivity
            have hQerror:0≤Qerror:=by positivity
            have htotal:=add_le_add (add_le_add (mul_le_mul_of_nonneg_right (show K*diagonalControl s.radial.profile* (CenteredMomentEnergyReferenceChild.independentProfiles ha (p.profile 0) (p.profile 1) (p.support 0) (p.support 1) t t).control S ^2≤E by
                apply le_trans _ (show K*diagonalControl s.radial.profile*A≤E by
                    dsimp only [E]
                    nlinarith only [mul_nonneg hdiag hA])
                exact mul_le_mul_of_nonneg_left hp.1 (mul_nonneg hK hdiag)) (show 0≤P by positivity))
              (mul_le_mul_of_nonneg_right (show Cref* sourceControl Slong (p.profile 1) ^2*(1+‖t‖)^(2*nlong)* (K*diagonalControl s.radial.profile*Dchild* sourceControl T (p.profile 0) ^2* (1+|t|)^(2*n))≤E by
                  have ht:=mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hK hdiag)
                  apply le_trans _ (show K*diagonalControl s.radial.profile*A≤E by
                      dsimp only [E]
                      nlinarith only [mul_nonneg hdiag hA])
                  convert ht using 1
                  ring) hQmain)) (mul_le_mul_of_nonneg_right (show Dref* sourceControl Slong (p.profile 1) ^2*(1+‖t‖)^(2*nlong)* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) (p.profile 0) ^2*diagonalControl s.radial.profile≤E by
                  apply le_trans _ (show diagonalControl s.radial.profile*A≤E by
                      nlinarith only [mul_nonneg hK (mul_nonneg hdiag hA)])
                  convert mul_le_mul_of_nonneg_left hp.2.2 hdiag using 1
                  ring) hQerror)
            apply hh.trans
            have hfirst:=mul_le_mul_of_nonneg_left htotal
              (show 0≤Cweight*(s.puncture.radical.absNorm:ℝ)^d by positivity)
            have hlast:=mul_le_mul_of_nonneg_left hledger (mul_nonneg hCw.le hE)
            refine le_trans ?_ (hlast.trans_eq ?_)
            · convert hfirst using 1 <;> (ring) <;> ring
            ring
        refine ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,?_⟩
        intro S
        obtain ⟨J,U,C,hC,hbound⟩:=hstage S
        refine ⟨J,U,C,hC,?_⟩
        filter_upwards [hbound] with Z hZ
        refine ⟨hZ.1,?_⟩
        intro e Q degree K he hK hlow s hQ hslo hs p t X₁ X₂ hX₁ hX₂ hshort hlarge
        have hordered (p:Profiles a b)(X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂)
            (hshort:length Z X₁≤s.width/4)
            (hlarge:5*s.width/6≤length Z X₁+length Z X₂):
            s.plainEnergy p t X₁ X₂≤
              C*(K+1)*diagonalControl s.radial.profile* p.control U ^2*
                (1+|t|)^J*Z^(s.width+e+ε):=hZ.2 e Q degree K he hK hlow s hQ hslo hs p t X₁ X₂ hX₁ hX₂
            (OAI.SevenEighths.CenteredMomentEnergyZeroUnbalancedOriginalGates.raw_short_bound Z s.width X₁ hZ.1 hX₁ hshort) (OAI.SevenEighths.CenteredMomentEnergyZeroUnbalancedOriginalGates.original_long_positive Z s.width X₁ X₂ hZ.1
                  (hrho.trans_le hslo) hX₁ hX₂ hshort hlarge).2.2
        rcases min_le_iff.mp hshort with hshort|hshort
        · exact hordered p X₁ X₂ hX₁ hX₂ hshort hlarge
        · let p':Profiles a b:={
            profile:=![p.profile 1,p.profile 0]
            support:=by
              intro i
              fin_cases i
              · simpa using p.support 1
              · simpa using p.support 0 }
          have hpcontrol:p'.control U=p.control U:=by
            simp [p',Profiles.control,mul_comm]
          have hswap:s.plainEnergy p' t X₂ X₁=s.plainEnergy p t X₁ X₂:=by
            unfold NaturalState.plainEnergy CenteredMomentInductionEnergy.energy
            apply tsum_congr
            intro z
            rw [show CenteredMomentRetainedEnergy.positiveSlotRow s.character s.mask 1 z (p'.profile 0) (p'.profile 1) (fun _:Fin 0=>∅) (fun _:Fin 0=>0) (fun _:Fin 0=>1) t X₂ X₁= CenteredMomentRetainedEnergy.positiveSlotRow s.character s.mask 1 z (p.profile 0) (p.profile 1) (fun _:Fin 0=>∅) (fun _=>0) (fun _=>1) t X₁ X₂ by
                simp only [p',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
                unfold CenteredMomentRetainedEnergy.positiveSlotRow
                ring]
          have hh:=hordered p' X₂ X₁ hX₂ hX₁ hshort (by linarith)
          grind
  obtain ⟨dr,xir,Lr,hdr,hxir,hxirCap,hLr,hLrCap,Ψ,hsΨ,hnΨ,Sdiag,Stail,Cdiag,Ctail,hCd,hCt,hrStage⟩:=
    show ∃d xi L:ℝ,0<d ∧0<xi ∧xi≤rho/100 ∧Mcap+Bmask+xi≤L ∧ L≤Mcap+Bmask+rho/100 ∧ ∃Ψ:𝓢(ℝ,ℂ),Function.support (Ψ:ℝ→ℂ)⊆Set.Icc (-1) (bΦ+1) ∧ (∀x,0≤(Ψ x).re) ∧ ∃Sdiag Stail:Finset (ℕ×ℕ),∃Cdiag Ctail:ℝ,0<Cdiag ∧0<Ctail ∧ ∀S:Finset (ℕ×ℕ),∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(e:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤e → 0≤K → ZeroLowAt Q a b bΦ Bmask L Mcap e Z degree S K → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q → rho≤s.width →s.width≤Mcap → ∀(p:Profiles a b)(t X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂),X₁*X₂≤Z^B → 5*s.width/6≤length Z X₁+length Z X₂ → let inp:=balancedInput s p ha t X₁ X₂ hX₁ hX₂; s.plainEnergy p t X₁ X₂=0 ∨ s.plainEnergy p t X₁ X₂≤ 2*diagonalControl s.radial.profile*( physicalMass inp s.puncture 1 fixedBadMask 1 Ψ s.radial.scale Z ξ/(X₁*X₂)+ Cdiag* plainControl inp (p.profile 0) (p.profile 1) ^2* Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ*s.radial.scale*Z^εdiag+ Ctail* plainControl inp (p.profile 0) (p.profile 1) ^2* Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ*s.radial.scale*Z^(-saving))+ 2*C*(K+1)*diagonalControl s.radial.profile* (sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2* (1+|t|)^J*Z^(s.width+e+ε) by
        obtain ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,hstage⟩:=show ∃d xi L:ℝ,0<d ∧0<xi ∧xi≤rho/100 ∧Mcap+Bmask+xi≤L ∧ L≤Mcap+Bmask+rho/100 ∧ ∀S:Finset (ℕ×ℕ),∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(e:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤e → 0≤K → ZeroLowAt Q a b bΦ Bmask L Mcap e Z degree S K → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q → rho≤s.width →s.width≤Mcap → ∀(p:Profiles a b)(t X₁ X₂:ℝ),0<X₁ →0<X₂ → 5*s.width/6≤length Z X₁+length Z X₂ → s.plainEnergy p t X₁ X₂=0 ∨ s.plainEnergy p t (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonFirst Z s.width) (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonSecond Z s.width X₁ X₂) ≤ C*(K+1)*diagonalControl s.radial.profile* (sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2* (1+|t|)^J*Z^(s.width+e+ε) by
            obtain ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,hstage⟩:=show ∃d xi L:ℝ,0<d ∧ 0<xi ∧ xi≤rho/100 ∧ Mcap+Bmask+xi≤L ∧ L≤Mcap+Bmask+rho/100 ∧ ∀S:Finset (ℕ×ℕ),∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(e:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤e → 0≤K → ZeroLowAt Q a b bΦ Bmask L Mcap e Z degree S K → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q → rho≤s.width →s.width≤Mcap → ∀(p:Profiles a b)(t X₁ X₂:ℝ),0<X₁ →0<X₂ →s.width/4≤Real.logb Z (X₁*X₂) → s.plainEnergy p t (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonFirst Z s.width) (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonSecond Z s.width X₁ X₂) ≤ C*(K+1)*diagonalControl s.radial.profile* (sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2* (1+|t|)^J*Z^(s.width+e+ε) by
                obtain ⟨d,xi,saving,L,Cscalar,hd,hxi,hsaving,hCs,hxirho,hL,hLupper,hscalar⟩:=
                  OAI.SevenEighths.CenteredMomentEnergyStageReserveBounded.exists_bounded_separated_reference_reserve rho ε Mcap Bmask bΦ hrho hε hM hBmask
                refine ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,?_⟩
                intro S
                obtain ⟨n,T,Dchild,hDc,nlong,Slong,Cref,Dref,Cweight,hCr,hDr,hCw,href⟩:=
                  show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧ ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D Cweight:ℝ,0<C ∧ 0<D ∧ 0<Cweight ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(ε:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤K → ZeroLowAt Q a b bΦ Bmask L Mcap ε Z degree S K → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q →s.width≤Mcap →xi≤s.width/6 → ∀(p:Profiles a b)(t X₁ X₂:ℝ),0<X₁ →0<X₂ →s.width/4≤Real.logb Z (X₁*X₂) → s.plainEnergy p t (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonFirst Z s.width) (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonSecond Z s.width X₁ X₂) ≤ Cweight*(s.puncture.radical.absNorm:ℝ)^d*( K*diagonalControl s.radial.profile* (OAI.SevenEighths.CenteredMomentEnergyReferenceChild.independentProfiles ha (p.profile 0) (p.profile 1) (p.support 0) (p.support 1) t t).control S ^2*Z^(s.width+ε) + (C* max 1 ((OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^d * sourceControl Slong (p.profile 1) ^2*(1+‖t‖)^(2*nlong)* (1+2*(L*Real.log Z))* (K*diagonalControl s.radial.profile*Dchild* sourceControl T (p.profile 0) ^2* (1+|t|)^(2*n)*Z^(s.width+ε)) + D* max 1 ((OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*d)* sourceControl Slong (p.profile 1) ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) (p.profile 0) ^2* diagonalControl s.radial.profile*max 1 s.radial.scale*Z^(s.width/4))) by
                      obtain ⟨Cweight,hCweight,hweight⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionEnergy.original_energy_weighted_deletion (α:=Fin 0)
                        (fun _=>0) (fun _=>0) (fun _=>le_refl 0) d hd
                      obtain ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,href⟩:=OAI.SevenEighths.CenteredMomentEnergyZeroReferenceDeleted.deleted_from_low
                        a b bΦ d xi saving Mcap Bmask L ha hlo hhi hbΦ hd hxi hBmask hL 2 (by norm_num) S
                      refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D,Cweight,hC,hD,hCweight,?_⟩
                      filter_upwards [href] with Z hZ
                      refine ⟨hZ.1,?_⟩
                      intro ε Q degree K hK hlow s hQ hs hxiM p t X₁ X₂ hX₁ hX₂ hlarge
                      have hZpos:0<Z:=zero_lt_one.trans hZ.1
                      have hp:=OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparison_positive Z s.width X₁ X₂ hZpos hX₁ hX₂
                      apply hweight Z Bmask bΦ a b s (p.profile 0) (p.profile 1) ha (by linarith)
                        (p.support 0) (p.support 1) _ _ _
                        t (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonFirst Z s.width) (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonSecond Z s.width X₁ X₂) _ 0
                      · simp
                      · simp
                      · simp
                      · simp
                      · exact hp.1
                      · exact hp.2
                      · have hdiag:0≤diagonalControl s.radial.profile:=by unfold diagonalControl;positivity
                        have hLpos:0≤L:=by linarith
                        have hlog:0≤Real.log Z:=(Real.log_pos hZ.1).le
                        positivity
                      · norm_num
                      · intro D₁ hD₁ D₂ hD₂ J hJ
                        simpa  using
                          hZ.2 ε Q degree K hK hlow s hQ hs hxiM (p.profile 0) (p.profile 1)
                            (p.support 0) (p.support 1) t X₁ X₂ hX₁ hX₂ hlarge D₁ hD₁ D₂ hD₂
                obtain ⟨J,U,Cprofile,hCp,hprofile⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceProfileBudget.reference_envelopes a b ha S T Slong 0 n nlong
                  Cref Dchild Dref hCr hDc hDr
                refine ⟨J,U,Cweight*Cprofile*Cscalar,by positivity,?_⟩
                filter_upwards [href] with Z hZ
                refine ⟨hZ.1,?_⟩
                intro e Q degree K he hK hlow s hQ hslo hs p t X₁ X₂ hX₁ hX₂ hlarge
                have hxiM:xi≤s.width/6:=by linarith
                have hh:=hZ.2 e Q degree K hK hlow s hQ hs hxiM p t X₁ X₂ hX₁ hX₂ hlarge
                have hledger:=hscalar e he Z hZ.1.le s hs (Fin 0) (fun _=>0) (by simpa using hM)
                have hp:=hprofile (p.profile 0) (p.profile 1) (p.support 0) (p.support 1) t 0 (le_refl 0)
                simp only [add_zero,zero_add,pow_zero,mul_one] at hp
                let A:=Cprofile*(sourceControl U (p.profile 0)*sourceControl U (p.profile 1))^2*(1+|t|)^J
                let E:=(K+1)*diagonalControl s.radial.profile*A
                have hdiag:0≤diagonalControl s.radial.profile:=by unfold diagonalControl;positivity
                have hA:0≤A:=by positivity
                have hE:0≤E:=by positivity
                have hz:0<Z:=zero_lt_one.trans hZ.1
                have hlog:0≤Real.log Z:=(Real.log_pos hZ.1).le
                have hLpos:0≤L:=by linarith only [hM, hBmask, hxi, hL]
                let P:=Z^(s.width+e)
                let Qmain:= max 1 (OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor*bΦ*Z^s.width) ^d*(1+2*(L*Real.log Z))*Z^(s.width+e)
                let Qerror:= max 1 (OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor*bΦ*Z^s.width) ^(2*d)*Z^(-2*saving)*
                  max 1 s.radial.scale*Z^(s.width/4)
                have hQmain:0≤Qmain:=by positivity
                have hQerror:0≤Qerror:=by positivity
                have htotal:=add_le_add (add_le_add (mul_le_mul_of_nonneg_right (show K*diagonalControl s.radial.profile* (CenteredMomentEnergyReferenceChild.independentProfiles ha (p.profile 0) (p.profile 1) (p.support 0) (p.support 1) t t).control S ^2≤E by
                    apply le_trans _ (show K*diagonalControl s.radial.profile*A≤E by
                        dsimp only [E]
                        nlinarith only [mul_nonneg hdiag hA])
                    exact mul_le_mul_of_nonneg_left hp.1 (mul_nonneg hK hdiag)) (show 0≤P by positivity))
                  (mul_le_mul_of_nonneg_right (show Cref* sourceControl Slong (p.profile 1) ^2*(1+‖t‖)^(2*nlong)* (K*diagonalControl s.radial.profile*Dchild* sourceControl T (p.profile 0) ^2* (1+|t|)^(2*n))≤E by
                      have ht:=mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hK hdiag)
                      apply le_trans _ (show K*diagonalControl s.radial.profile*A≤E by
                          dsimp only [E]
                          nlinarith only [mul_nonneg hdiag hA])
                      convert ht using 1
                      ring) hQmain)) (mul_le_mul_of_nonneg_right (show Dref* sourceControl Slong (p.profile 1) ^2*(1+‖t‖)^(2*nlong)* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) (p.profile 0) ^2*diagonalControl s.radial.profile≤E by
                      apply le_trans _ (show diagonalControl s.radial.profile*A≤E by
                          nlinarith only [mul_nonneg hK (mul_nonneg hdiag hA)])
                      convert mul_le_mul_of_nonneg_left hp.2.2 hdiag using 1
                      ring) hQerror)
                apply hh.trans
                have hfirst:=mul_le_mul_of_nonneg_left htotal
                  (show 0≤Cweight*(s.puncture.radical.absNorm:ℝ)^d by positivity)
                have hlast:=mul_le_mul_of_nonneg_left hledger (mul_nonneg hCw.le hE)
                refine le_trans ?_ (hlast.trans_eq ?_)
                · convert hfirst using 1 <;> (ring) <;> ring
                ring
            obtain ⟨Z₀,hZ₀,hendpoint⟩:=CenteredMomentEnergyLiveClippingDefect.endpoint_threshold
              b (rho/100) (by positivity)
            refine ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,?_⟩
            intro S
            obtain ⟨J,U,C,hC,hbound⟩:=hstage S
            refine ⟨J,U,C,hC,?_⟩
            filter_upwards [hbound,eventually_ge_atTop Z₀] with Z hZ hZZ
            refine ⟨hZ.1,?_⟩
            intro e Q degree K he hK hlow s hQ hslo hs p t X₁ X₂ hX₁ hX₂ hlarge
            rcases CenteredMomentEnergyLiveClippingDefect.energy_zero_or_defect s.character s.mask 1 t p
              (fun _:Fin 0=>∅) (fun _=>0) (fun _=>1) X₁ X₂ Z
              s.radial.keep s.radial.profile s.radial.scale hZ.1 hX₁ hX₂ with hz|hdft
            · exact Or.inl hz
            · refine Or.inr (hZ.2 e Q degree K he hK hlow s hQ hslo hs p t X₁ X₂ hX₁ hX₂ ?_)
              grind
        obtain ⟨Ψ,hsΨ,hnΨ,Sdiag,Stail,Cdiag,Ctail,hCd,hCt,hred⟩:=OAI.SevenEighths.CenteredMomentEnergyFixedRadialReduction.actual_original_reduction
          (ι:=Fin 0) bΦ hbΦ (fun _=>1) a b B εdiag ξ saving (by simp) ha (by linarith) hB hεdiag hξ
        refine ⟨d,xi,L,hd,hxi,hxirho,hL,hLupper,Ψ,hsΨ,hnΨ,Sdiag,Stail,Cdiag,Ctail,hCd,hCt,?_⟩
        intro S
        obtain ⟨J,U,C,hC,hbound⟩:=hstage S
        refine ⟨J,U,C,hC,?_⟩
        filter_upwards [hbound,hred] with Z hz hr
        refine ⟨hz.1,?_⟩
        intro e Q degree K he hK hlow s hQ hslo hs p t X₁ X₂ hX₁ hX₂ hV hlarge
        rcases hz.2 e Q degree K he hK hlow s hQ hslo hs p t X₁ X₂ hX₁ hX₂ hlarge with hzero|hreference
        · exact Or.inl hzero
        · right
          let inp:=balancedInput s p ha t X₁ X₂ hX₁ hX₂
          have hphysical:=hr.2 inp (p.profile 0) (p.profile 1) rfl rfl
            (p.support 0) (p.support 1) (by simp) s.puncture s.radial s.radial_support
            (by rwa [OAI.SevenEighths.CenteredMomentEnergyZeroReferencePhysical.balanced_volume]) (OAI.SevenEighths.CenteredMomentEnergyPhysicalEntry.natural_inverse_scale s B hB)
          change s.plainEnergy p t X₁ X₂≤_+2*s.plainEnergy p t
            (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonFirst Z s.width) (OAI.SevenEighths.CenteredMomentEnergyReferenceState.comparisonSecond Z s.width X₁ X₂) at hphysical
          rw [OAI.SevenEighths.CenteredMomentEnergyZeroReferencePhysical.balanced_volume] at hphysical
          dsimp only [inp] at hphysical
          linarith only [hphysical,hreference]
  refine ⟨Ψ,hsΨ,hnΨ,?_⟩
  intro degree S Jmass Smass
  obtain ⟨Ju,Uu,Cu,hCu,huBound⟩:=huStage S
  obtain ⟨Jr,Ur,Cr,hCr,hrBound⟩:=hrStage S
  let U:Finset (ℕ×ℕ):=insert (0,0) (Smass∪Uu∪Ur)
  let Jout:ℕ:=Jmass+Ju+Jr
  let P:ℝ:=1
  let D:ℝ:=Cdiag*P*Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ
  let T:ℝ:=Ctail*P*Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ
  have hP:0≤P:=by positivity
  have hD:0≤D:=by positivity
  have hT:0≤T:=by positivity
  let Cfixed:ℝ:=Cu+2*Cr+2*D+2*T+2
  have hCfixed:0<Cfixed:=by positivity
  refine ⟨Jout,U,Cfixed,hCfixed,?_⟩
  filter_upwards [huBound,hrBound] with Z hZu hZ
  refine ⟨hZ.1,?_⟩
  intro e emass efinal Q K Cmass he hK hCmass hefinal hmassFinal hdiagFinal htailFinal
    hlow s hQ hwidthLo hwidth p t X₁ X₂ hX₁ hX₂ hvolume hlarge
  dsimp only
  intro hphysical
  let inp:=balancedInput s p ha t X₁ X₂ hX₁ hX₂
  have hlowU:=low_restrict Q a b bΦ Bmask _ Lu Mcap e Z degree S K hZ.1.le hLuCap hlow
  have hlowR:=low_restrict Q a b bΦ Bmask _ Lr Mcap e Z degree S K hZ.1.le hLrCap hlow
  have hz:0<Z:=zero_lt_one.trans hZ.1
  have hscale:0≤s.radial.scale:=s.radial.scale_pos.le
  have hdg:=diagonalControl_nonneg s.radial.profile
  have hbase:1≤1+|t|:=by simp
  let Mout:ℝ:=max s.width (length Z X₁+length Z X₂)
  have hwm:s.width≤Mout:=le_max_left _ _
  let F:ℝ:= p.control U ^2*(1+|t|)^Jout*Z^(Mout+efinal)
  have hF:0≤F:=by positivity
  have henv (Sj:Finset (ℕ×ℕ))(jj:ℕ)(ej:ℝ)(hSj:Sj⊆U)(hjj:jj≤Jout)(hej:ej≤efinal):
      p.control Sj ^2*(1+|t|)^jj*Z^(s.width+ej)≤F:=by
    have hp:=profile_control_mono p hSj
    have hp0:=p.control_nonneg Sj
    have hj:=pow_le_pow_right₀ hbase hjj
    have hex:=Real.rpow_le_rpow_of_exponent_le hZ.1.le (add_le_add hwm hej)
    dsimp [F]
    gcongr
  have hu:Uu⊆U:=by intro x hx;simp only [U,Finset.mem_insert,Finset.mem_union];tauto
  have hr:Ur⊆U:=by intro x hx;simp only [U,Finset.mem_insert,Finset.mem_union];tauto
  have hm:Smass⊆U:=by intro x hx;simp only [U,Finset.mem_insert,Finset.mem_union];tauto
  have hju:Ju≤Jout:=by omega
  have hjr:Jr≤Jout:=by omega
  have hjm:Jmass≤Jout:=by omega
  have huni:Cu*(K+1)≤Cfixed*(K+Cmass+1):=by
    have hCuC : Cu ≤ Cfixed := by
      dsimp only [Cfixed]
      linarith only [hCr, hD, hT]
    exact mul_le_mul hCuC (by linarith only [hCmass])
      (by positivity) hCfixed.le
  by_cases hshort:min (length Z X₁) (length Z X₂)≤s.width/4
  · have hunbalanced:=hZu.2 e Q degree K he hK hlowU s hQ hwidthLo hwidth
      p t X₁ X₂ hX₁ hX₂ hshort hlarge
    have heq:=henv Uu Ju (e+ε) hu hju hefinal
    have hh':=mul_le_mul_of_nonneg_left heq (show 0≤Cu*(K+1)*diagonalControl s.radial.profile by positivity)
    have hc:=mul_le_mul_of_nonneg_right huni (mul_nonneg hdg hF)
    apply hunbalanced.trans
    dsimp [F] at hh' hc ⊢
    rw [show s.width+e+ε=s.width+(e+ε) by ring]
    nlinarith only [hh',hc]
  · have hfour':=balanced_four_scale_gates Z s.width X₁ X₂ hZ.1 (hrho.trans_le hwidthLo)
      hX₁ hX₂ (le_of_not_ge hshort)
    have hfour:Z^(s.width/4)≤ inp.X₁ ∧ Z^(s.width/4)≤ inp.X₂ ∧
        Z^(s.width/4)≤ inp.Y₁ ∧ Z^(s.width/4)≤ inp.Y₂:=
      ⟨hfour'.1,hfour'.2.1,hfour'.2.2.1,hfour'.2.2.2.1⟩
    rcases hZ.2 e Q degree K he hK hlowR s hQ hwidthLo hwidth p t X₁ X₂ hX₁ hX₂
      hvolume hlarge with hzero|hsource
    · rw [hzero]
      positivity
    have hmass:=hphysical hfour
    have hmEnv: p.control Smass ^2*(1+|t|)^Jmass*Z^(Mout+emass)≤F:=by
      have hp:=profile_control_mono p hm
      have hp0:=p.control_nonneg Smass
      have hj:=pow_le_pow_right₀ hbase hjm
      have hx:=Real.rpow_le_rpow_of_exponent_le hZ.1.le (show Mout+emass≤Mout+efinal by gcongr)
      dsimp [F]
      gcongr
    have hmass':physicalMass inp s.puncture 1 fixedBadMask 1 Ψ s.radial.scale Z ξ/
        (X₁*X₂)≤Cmass*F:=by
      apply hmass.trans
      convert mul_le_mul_of_nonneg_left hmEnv hCmass using 1 ; ring
    have hplain: plainControl inp (p.profile 0) (p.profile 1) ^2≤P* p.control U ^2:=by
      have hc:=plain_control_sq_le inp p U 0 1 (by norm_num) (by simp) (by simp)
      have h00:(0,0)∈U:=Finset.mem_insert_self _ _
      simpa only [P,Finset.insert_eq_of_mem h00,one_pow,one_mul] using hc
    have hheight1:1≤(1+|t|)^Jout:=one_le_pow₀ hbase
    have hscalePower (x:ℝ)(hx:x≤efinal):s.radial.scale*Z^x≤Z^(Mout+efinal):=by
      rw [s.scale_eq,←Real.rpow_add hz]
      exact Real.rpow_le_rpow_of_exponent_le hZ.1.le (by have hh:=hwm;unfold NaturalState.width at hh;linarith only [hh, hx, s.character_nonneg])
    have hterm (c A x:ℝ)(hc:0≤c)(hA:0≤A)(hx:x≤efinal):
        c* plainControl inp (p.profile 0) (p.profile 1) ^2*A*s.radial.scale*Z^x≤c*P*A*F:=by
      calc
        _≤c*(P* p.control U ^2)*A*(s.radial.scale*Z^x):=by rw [←mul_assoc];gcongr
        _≤c*(P* p.control U ^2)*A*Z^(Mout+efinal):=by gcongr;exact hscalePower x hx
        _≤c*P*A*F:=by
          dsimp [F]
          nlinarith only [mul_nonneg (show 0≤c*P*A* p.control U ^2*Z^(Mout+efinal) by positivity)
            (sub_nonneg.mpr hheight1)]
    have hdterm:=hterm Cdiag (Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ) εdiag hCd.le (apply_nonneg _ _) hdiagFinal
    have htterm:=hterm Ctail (Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Ψ) (-saving) hCt.le (apply_nonneg _ _) htailFinal
    have hrEnv:=henv Ur Jr (e+ε) hr hjr hefinal
    have href:=mul_le_mul_of_nonneg_left hrEnv (show 0≤2*Cr*(K+1)*diagonalControl s.radial.profile by positivity)
    have hsum:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add hmass' hdterm) htterm)
      (show 0≤2*diagonalControl s.radial.profile by positivity)
    have hcoeff:2*Cmass+2*D+2*T+2*Cr*(K+1)≤Cfixed*(K+Cmass+1):=by
      dsimp [Cfixed]
      nlinarith only [hCu, mul_nonneg hCu.le hK, mul_nonneg hCu.le hCmass, mul_nonneg hCr.le hCmass, mul_nonneg hD hK, mul_nonneg hD hCmass, mul_nonneg hT hK, mul_nonneg hT hCmass]
    have hfinish:=mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hdg hF)
    apply hsource.trans
    change _≤Cfixed*(K+Cmass+1)*diagonalControl s.radial.profile* p.control U ^2*
      (1+|t|)^Jout*Z^(Mout+efinal)
    dsimp [D,T,F] at hsum href hfinish
    change _≤_ at hsum
    change 2*Cr*(K+1)*diagonalControl s.radial.profile*(p.control Ur ^2*
      (1+|t|)^Jr*Z^(s.width+(e+ε)))≤_ at href
    change 2*diagonalControl s.radial.profile*(_+_+_)+
      2*Cr*(K+1)*diagonalControl s.radial.profile* p.control Ur ^2*
      (1+|t|)^Jr*Z^(s.width+e+ε)≤_
    have hex:s.width+e+ε=s.width+(e+ε):=by ring
    rw [hex]
    nlinarith only [hsum,href,hfinish]

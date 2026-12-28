module

public import OAI.NumberTheory.DirichletL.Energy.NaturalLowStage
public import OAI.NumberTheory.DirichletL.Energy.CappedRequests

public section

namespace OAI

open Filter

open scoped ContDiff

namespace SevenEighths.CenteredMomentEnergyCappedLowStage

open HeckeFamily CenteredMomentEnergyCappedWidthInduction CenteredMomentEnergyWidthInduction CenteredMomentEnergyWidthSchedule CenteredMomentEnergyWidthRanges CenteredMomentEnergyStageReserveSchedule CenteredMomentEnergyStageMargins CenteredMomentEnergyBandMonotonicity CenteredMomentEnergyReferenceLowBands CenteredMomentEnergyCappedRequests CenteredMomentEnergySourceCapSchedule CenteredMomentNaturalFixedRaySource

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem actual_capped_low
    (W)(aslot bslot a b radial Bmask L lo hi Mcap κ ε)
    (hW:ContDiff ℝ ∞ W)(haslot:0<aslot)
    (hWs:Function.support W⊆Set.Icc aslot bslot)(hbslot:0≤bslot)
    (ha:0<a)(hb:0≤b)(hrad:2≤radial)(hmask:0≤Bmask)(hMcap:0≤Mcap)
    (hκ: 3/4 ≤κ)(hε:0<ε)(hbeta: 51/100 ≤HeckeZeroSupremum.beta)
    (hκbeta:2*HeckeZeroSupremum.beta-1≤κ)(k)(hk:k<count Mcap ε)
    (hold:CenteredMomentEnergyCappedWidthInduction.CertifiedBand (α:=α) M H hH
      W bslot a b radial Bmask L lo hi Mcap κ ε k):
    ∃U,∃J,∀η₀,∀Q,Q≤M→
      internalQ Q η₀≠0→internalQ Q η₀≠⊤→internalQ Q η₀≤Ideal.span { 72 }→
      ∃C,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
        PositiveLowAt (α:=α) M H hH W bslot (lowerAt a b Mcap ε (k+1)) b radial Bmask
          (requestLength Mcap Bmask (lengthAt Mcap Bmask L ε (k+1)))
          (fineMesh Mcap Bmask L κ ε) lo hi
          (bandWidth Mcap (finalSourceCap Mcap Bmask L ε) ε (k+1))
          (physicalLoss Mcap (finalSourceCap Mcap Bmask L ε) ε k) κ Z η₀ Q J U C ∧
        ZeroLowAt (internalQ Q η₀) (lowerAt a b Mcap ε (k+1)) b radial Bmask
          (requestLength Mcap Bmask (lengthAt Mcap Bmask L ε (k+1)))
          (bandWidth Mcap (finalSourceCap Mcap Bmask L ε) ε (k+1))
          (physicalLoss Mcap (finalSourceCap Mcap Bmask L ε) ε k) Z J U C :=by
  let Bs:=finalSourceCap Mcap Bmask L ε
  let Ag:=2*range Mcap Bmask L (count Mcap ε)+Mcap+1
  let Mp:=bandWidth Mcap Bs ε (k+1)
  let Mc:=bandWidth Mcap Bs ε k
  let Lreq:=requestLength Mcap Bmask (lengthAt Mcap Bmask L ε (k+1))
  have hBs:0≤Bs:=sourceCap_nonneg Mcap Bmask L hMcap hmask _
  have hRange:=range_nonneg Mcap Bmask L hMcap hmask (count Mcap ε)
  have hMpCap:Mp≤Mcap:=bandWidth_le Mcap Bs ε (k+1)
  have hMpAg:Mp≤Ag:=by linarith
  have hbounds:=bounds Mcap Bs κ ε hMcap hBs (by linarith) hε
  have hlength := previous_admits Mcap Bmask L ε Mp (reserve Mcap Bs ε/4) hMcap hmask hMpCap (by grind) k hk
  obtain ⟨degree,S,hold⟩:=hold
  obtain ⟨U,J,hstage⟩:=show ∃Uout:Finset (ℕ×ℕ),∃Jout:ℕ, ∀η₀:Character,∀Q:Ideal O,Q≤M→internalQ Q η₀≠0→internalQ Q η₀≠⊤→ internalQ Q η₀≤Ideal.span {(72:O)}→ ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀εchild C₀ C₁:ℝ,εchild≤stageLoss Mcap Bs ε k→0≤C₀→0≤C₁→ OAI.SevenEighths.CenteredMomentEnergyBands.ZeroAt (internalQ Q η₀) (lowerAt a b Mcap ε (k+1) /max 1 b) b radial Bmask (2*max Lreq Mp+reserve Mcap Bs ε/4) Mc εchild Z degree S C₀→ OAI.SevenEighths.CenteredMomentEnergyBands.PositiveAt (α:=α) M H hH W bslot (lowerAt a b Mcap ε (k+1) /max 1 b) b radial Bmask (2*max Lreq Mp+reserve Mcap Bs ε/4) (fineMesh Mcap Bmask L κ ε) lo hi Mc εchild κ Z η₀ Q degree S C₁→ PositiveLowAt (α:=α) M H hH W bslot (lowerAt a b Mcap ε (k+1)) b radial Bmask Lreq (fineMesh Mcap Bmask L κ ε) lo hi Mp (physicalLoss Mcap Bs ε k) κ Z η₀ Q Jout Uout (C*(C₀+C₁+1)) ∧ ZeroLowAt (internalQ Q η₀) (lowerAt a b Mcap ε (k+1)) b radial Bmask Lreq Mp (physicalLoss Mcap Bs ε k) Z Jout Uout (C*(C₀+C₁+1)) by
      have ha := (lowerAt_pos a b Mcap ε ha (k+1))
      have hMp := (bandWidth_nonneg Mcap Bs ε hMcap hBs hε (k+1))
      let r:=reserve Mcap Bs ε
      have hκ0:0≤κ:=by linarith
      have hr:0<r:=(bounds Mcap Bs κ ε hMcap hBs hκ0 hε).2.2.2.1
      have hmarg:=margins Mcap Bs κ ε hMcap hBs hκ0 hε k
      obtain ⟨Ψ,hΨs,hΨn,Cfixed,hCfixed,hentry⟩:=
        CenteredMomentEnergyPositiveLowSourceControlled.actual_low_stages_from_physical (α:=α)
          M H hH W hW.continuous aslot bslot lo hi (lowerAt a b Mcap ε (k+1)) b radial Mp (r/4) (r/4)
          (2*amplification ε+1) haslot hWs hbslot ha hb (by linarith) hMp (by positivity) (by positivity)
      obtain ⟨U,J,hphysical⟩:=OAI.SevenEighths.CenteredMomentEnergyNaturalLowPhysical.actual_natural_low_physical (α:=α) M H hH W hW aslot bslot lo hi (lowerAt a b Mcap ε (k+1)) b radial
        haslot hWs hbslot ha hb Mcap Ag Bs Bmask Mp Mc Lreq (fineMesh Mcap Bmask L κ ε) Mc κ ε k
        hMcap (by positivity) hBs hmask hMp (bandWidth_nonneg Mcap Bs ε hMcap hBs hε k) ((request_bounds Mcap Bmask _ hMcap hmask (range_nonneg Mcap Bmask L hMcap hmask _)).1) hbounds.2.2.2.2.1.le hMpAg (readyBudget_le_schedule Mcap Bmask L ε Ag Bmask hMcap hmask le_rfl le_rfl) hκ hbeta hκbeta hε le_rfl (parent_drop Mcap Bs ε hε k) Ψ degree S
      let Umerge:=S∪U
      let Jmerge:=degree+J
      have hJ:J≤Jmerge:=Nat.le_add_left _ _
      refine ⟨insert (0,0) Umerge,Jmerge,?_⟩
      intro η₀ Q hQM hQ0 hQt hQ72
      obtain ⟨Cp,hCp,hphys⟩:=hphysical η₀ Q hQM hQ0 hQt hQ72
      let Cout:=Cfixed*(Cp+1)+1
      refine ⟨Cout,by positivity,?_⟩
      filter_upwards [hentry,hphys] with Z he hp
      refine ⟨hp.1,?_⟩
      intro εchild C₀ C₁ hell hC₀ hC₁ hzero hpos
      have hm:=hp.2 εchild C₀ C₁ hell hC₀ hC₁ (zeroAt_transport (internalQ Q η₀)
            (lowerAt a b Mcap ε (k+1) /max 1 b) b radial Bmask _ Mc εchild Z
            (lowerAt a b Mcap ε (k+1) /max 1 b) b 2 0 _ Mc εchild degree degree S S C₀ C₀ hp.1.le
            le_rfl le_rfl hrad hmask le_rfl le_rfl le_rfl le_rfl (Finset.Subset.refl _) hC₀ le_rfl hzero) (positiveAt_transport (α:=α) M H hH W bslot
            (lowerAt a b Mcap ε (k+1) /max 1 b) b radial Bmask _ (fineMesh Mcap Bmask L κ ε) lo hi Mc εchild κ Z
            (lowerAt a b Mcap ε (k+1) /max 1 b) b 2 0 _ Mc εchild η₀ Q degree degree S S C₁ C₁ hp.1.le
            le_rfl le_rfl hrad hmask le_rfl le_rfl le_rfl le_rfl (Finset.Subset.refl _) hC₁ le_rfl hpos)
      have hout:=he.2 Bmask Lreq (fineMesh Mcap Bmask L κ ε) Mc κ (physicalLoss Mcap Bs ε k) η₀ Q Umerge Jmerge
        (Cp*(C₀+C₁+1)) C₁ (by linarith) (by positivity) hC₁ hmarg.2.2.1 (by
            linarith [(bounds Mcap Bs κ ε hMcap hBs hκ0 hε).1]) (positiveAt_transport (α:=α) M H hH W bslot
                  (lowerAt a b Mcap ε (k+1) /max 1 b) b radial Bmask _ (fineMesh Mcap Bmask L κ ε) lo hi Mc εchild κ Z
                  (lowerAt a b Mcap ε (k+1)) b radial Bmask Lreq Mc (physicalLoss Mcap Bs ε k) η₀ Q
                  degree Jmerge S Umerge C₁ C₁ hp.1.le (by
                      apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
                      nlinarith [le_max_left 1 b]) le_rfl le_rfl le_rfl (by grind) le_rfl
                  (hell.trans hmarg.2.1) (Nat.le_add_right _ _) Finset.subset_union_left hC₁ le_rfl hpos) (by
            intro T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq state hQ hrho hs
              p X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcap hlow
            have hz:0≤Z:=zero_le_one.trans hp.1.le
            have hcontrol:=profile_control_mono p (show U⊆Umerge from Finset.subset_union_right)
            have hc0:=p.control_nonneg U
            have hheight1:1≤1+|t|+height:=by linarith [abs_nonneg t]
            apply (hm T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq state hQ hrho hs
                  p X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcap hlow).trans
            gcongr)
      have hC:Cfixed*(Cp*(C₀+C₁+1)+1)+C₁≤Cout*(C₀+C₁+1):=by
        nlinarith [mul_nonneg hCfixed.le hC₀,mul_nonneg hCfixed.le hC₁]
      constructor
      · exact CenteredMomentEnergyStageMonotonicity.positiveLowAt_transport (α:=α) M H hH W bslot
          (lowerAt a b Mcap ε (k+1)) b radial Bmask Lreq (fineMesh Mcap Bmask L κ ε) lo hi Mp (physicalLoss Mcap Bs ε k) κ Z
          (lowerAt a b Mcap ε (k+1)) b radial Bmask Lreq Mp (physicalLoss Mcap Bs ε k) η₀ Q Jmerge Jmerge
          (insert (0,0) Umerge) (insert (0,0) Umerge) _ _ hp.1.le
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (Finset.Subset.refl _)
          (by positivity) hC hout.1
      · exact CenteredMomentEnergyStageMonotonicity.zeroLowAt_transport (internalQ Q η₀)
          (lowerAt a b Mcap ε (k+1)) b radial Bmask Lreq Mp (physicalLoss Mcap Bs ε k) Z
          (lowerAt a b Mcap ε (k+1)) b radial Bmask Lreq Mp (physicalLoss Mcap Bs ε k) Jmerge Jmerge
          (insert (0,0) Umerge) (insert (0,0) Umerge) _ _ hp.1.le
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (Finset.Subset.refl _)
          (by positivity) hC hout.2
  refine ⟨U,J,?_⟩
  intro η₀ Q hQM hQ0 hQt hQ72
  obtain ⟨Cz,Cp,hCz,hCp,hold⟩:=hold η₀ Q hQM hQ0 hQt hQ72
  obtain ⟨Cs,hCs,hstage⟩:=hstage η₀ Q hQM hQ0 hQt hQ72
  refine ⟨Cs*(Cz+Cp+1),by positivity,?_⟩
  filter_upwards [hold,hstage] with Z hold hs
  have hz:=hold.2.1
  have hp:=hold.2.2
  rw [child_support a b Mcap ε k hk] at hz hp
  exact ⟨hs.1,hs.2 (stageLoss Mcap Bs ε k) Cz Cp le_rfl hCz.le hCp.le (zeroAt_transport (internalQ Q η₀) _ _ _ _ _ _ _ Z _ _ _ _ _ _ _
        degree degree S S Cz Cz hold.1.le le_rfl le_rfl le_rfl le_rfl hlength le_rfl le_rfl
        le_rfl (Finset.Subset.refl _) hCz.le le_rfl hz) (positiveAt_transport (α:=α) M H hH W bslot _ _ _ _ _ _ _ _ _ _ κ Z
        _ _ _ _ _ _ _ η₀ Q degree degree S S Cp Cp hold.1.le
        le_rfl le_rfl le_rfl le_rfl hlength le_rfl le_rfl le_rfl (Finset.Subset.refl _)
        hCp.le le_rfl hp)⟩

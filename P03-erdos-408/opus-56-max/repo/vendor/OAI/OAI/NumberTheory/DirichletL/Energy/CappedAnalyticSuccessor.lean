module

public import OAI.NumberTheory.DirichletL.Energy.CappedLowStage
public import OAI.NumberTheory.DirichletL.Energy.NaturalHighStage
public import OAI.NumberTheory.DirichletL.Energy.NaturalZeroStage
public import OAI.NumberTheory.DirichletL.Energy.CappedSuccessorPacking
public import OAI.NumberTheory.DirichletL.Energy.CappedRequests
public import OAI.NumberTheory.DirichletL.Energy.CappedBandTransport

public section

namespace OAI

open Filter

open scoped ContDiff

namespace SevenEighths.CenteredMomentEnergyCappedAnalyticSuccessor

open CenteredMomentEnergyWidthSchedule CenteredMomentEnergyWidthRanges

open CenteredMomentEnergyWidthInduction (lowerAt lengthAt lowerAt_pos child_support)

open CenteredMomentEnergyCappedWidthInduction CenteredMomentEnergyStageReserveSchedule CenteredMomentEnergyStageMargins CenteredMomentEnergyBandMonotonicity CenteredMomentEnergyStageMonotonicity CenteredMomentEnergyFirstLiveAdmission CenteredMomentEnergyCappedRequests CenteredMomentEnergySourceCapSchedule CenteredMomentNaturalFixedRaySource

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem actual_successor
    (W)(aslot bslot a b radial Bmask L lo hi Mcap κ ε)
    (haslot:0<aslot)(hWs:Function.support W⊆Set.Icc aslot bslot)(hW:ContDiff ℝ ∞ W)
    (hbslot:0≤bslot)(ha:0<a)(hlo:a≤1/4)(hhi:1≤b)(hrad:2≤radial)
    (hmask:0≤Bmask)(hMcap:0<Mcap)(hκ: 3/4 ≤κ)(hε:0<ε)
    (hbeta: 51/100 ≤HeckeZeroSupremum.beta)(hκbeta:2*HeckeZeroSupremum.beta-1≤κ)
    (k)(hk:k<count Mcap ε)
    (hold:CertifiedBand (α:=α) M H hH W bslot a b radial Bmask L lo hi Mcap κ ε k):
    CertifiedBand (α:=α) M H hH W bslot a b radial Bmask L lo hi Mcap κ ε (k+1) :=by
  let Bs:=finalSourceCap Mcap Bmask L ε
  let Mp:=bandWidth Mcap Bs ε (k+1)
  let Mc:=bandWidth Mcap Bs ε k
  let ac:=lowerAt a b Mcap ε (k+1)
  let Lc:=lengthAt Mcap Bmask L ε (k+1)
  let Lp:=lengthAt Mcap Bmask L ε k
  let Lreq:=requestLength Mcap Bmask Lc
  let A:=2*range Mcap Bmask L (count Mcap ε)+Mcap+1
  let r:=reserve Mcap Bs ε
  have hBs:0≤Bs:=sourceCap_nonneg Mcap Bmask L hMcap.le hmask _
  have hκ0:0≤κ:=by linarith
  have hb:0≤b:=zero_le_one.trans hhi
  have hr:0<r:=(bounds Mcap Bs κ ε hMcap.le hBs hκ0 hε).2.2.2.1
  have hr1:r/4≤1:=by
    have hh:=bounds Mcap Bs κ ε hMcap.le hBs hκ0 hε
    grind
  have hMp:0≤Mp:=bandWidth_nonneg Mcap Bs ε hMcap.le hBs hε _
  have hMc:0<Mc:=show 0<bandWidth Mcap Bs ε k by
      have hh:=bounds Mcap Bs 0 ε hMcap.le hBs (by norm_num) hε
      have hr:=hh.2.2.2.1
      have hs:=hh.1
      unfold bandWidth width
      positivity
  have hMpM:Mp≤Mcap:=bandWidth_le _ _ _ _
  have hac:0<ac:=lowerAt_pos a b Mcap ε ha _
  have haca:ac≤a:=CenteredMomentEnergyProfiles.lower_antitone a b ha (Nat.zero_le _)
  have haclo:ac≤1/4:=haca.trans hlo
  have hLc:0≤Lc:=range_nonneg Mcap Bmask L hMcap.le hmask _
  have hreq:=request_bounds Mcap Bmask Lc hMcap.le hmask hLc
  have hreqFinal:Lreq≤range Mcap Bmask L (count Mcap ε):=
    request_le_final Mcap Bmask L ε hMcap.le hmask k hk
  have hRange:=range_nonneg Mcap Bmask L hMcap.le hmask (count Mcap ε)
  have hMA:Mp≤A:=by grind
  have hready := readyBudget_le_schedule Mcap Bmask L ε A Bmask hMcap.le hmask le_rfl le_rfl
  have hdrop := parent_drop Mcap Bs ε hε k
  have hmesh := ((bounds Mcap (finalSourceCap Mcap Bmask L ε) κ ε hMcap.le
      (sourceCap_nonneg Mcap Bmask L hMcap.le hmask _) hκ0 hε).2.2.2.2.1).le
  have hsupport := child_support a b Mcap ε k hk
  have hrequest:2*max Lreq Mp+r/4≤Lp:=previous_admits Mcap Bmask L ε Mp (r/4)
    hMcap.le hmask hMpM hr1 k hk
  have hhighL:max Lc Mp≤Lp:=by
    grind
  obtain ⟨Jold,Sold,hprev⟩:=hold
  obtain ⟨Slow,Jlow,hlow⟩:=CenteredMomentEnergyCappedLowStage.actual_capped_low (α:=α) M H hH
    W aslot bslot a b radial Bmask L lo hi Mcap κ ε hW haslot hWs hbslot ha hb hrad
    hmask hMcap.le hκ hε hbeta hκbeta k hk ⟨Jold,Sold,hprev⟩
  obtain ⟨Uhigh,Jhigh,hhigh⟩:=show ∃U:Finset (ℕ×ℕ),∃J:ℕ, ∀η₀:OAI.SevenEighths.HeckeFamily.Character,∀Q:Ideal O,Q≤M→internalQ Q η₀≠0→internalQ Q η₀≠⊤→ internalQ Q η₀≤Ideal.span {(72:O)}→ ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀εchild C₀ C₁ Clow:ℝ,εchild≤stageLoss Mcap Bs ε k→0≤C₀→0≤C₁→0≤Clow→ OAI.SevenEighths.CenteredMomentEnergyBands.ZeroAt (internalQ Q η₀) (ac/max 1 b) b 2 0 (max Lc Mp) Mc εchild Z Jold Sold C₀→ OAI.SevenEighths.CenteredMomentEnergyBands.PositiveAt (α:=α) M H hH W bslot (ac/max 1 b) b 2 0 (max Lc Mp) (fineMesh Mcap Bmask L κ ε) lo hi Mc εchild κ Z η₀ Q Jold Sold C₁→ CenteredMomentEnergyReferenceLowBands.PositiveLowAt (α:=α) M H hH W bslot ac b radial Bmask (Mp+Bmask+Mc/100) (fineMesh Mcap Bmask L κ ε) lo hi Mp (physicalLoss Mcap Bs ε k) κ Z η₀ Q Jlow Slow Clow→ OAI.SevenEighths.CenteredMomentEnergyPositiveHighSourceBound.PositiveHighAt (α:=α) M H hH W bslot ac b radial Bmask Lc (fineMesh Mcap Bmask L κ ε) lo hi Mc Mp (reflectedLoss Mcap Bs ε k) κ Z η₀ Q J U (C*(C₀+C₁+Clow+1)) by
      have hMg := hMcap.le
      let r:=reserve Mcap Bs ε
      have hκ0:0≤κ:=by linarith
      have hr:0<r:=(bounds Mcap Bs κ ε hMg hBs hκ0 hε).2.2.2.1
      have hr4:0<r/4:=by positivity
      obtain ⟨Ψ,hΨs,hΨn,hstage⟩:=OAI.SevenEighths.CenteredMomentEnergyPositiveHighSourceBound.actual_high_stage_from_physical (α:=α) M H hH
        W hW.continuous aslot bslot lo hi ac b radial Mc r Mp Bmask (r/4) (r/4)
        (2*amplification ε+1) haslot hWs hbslot hac haclo hhi (by linarith) hMc hr hMp hmask hr4 hr4
      obtain ⟨Up,Jp,hphysical⟩:=CenteredMomentEnergyPositiveHighPhysical.actual_positive_high_physical
        (α:=α) M H hH W hW aslot bslot lo hi ac b radial haslot hWs hbslot hac (zero_le_one.trans hhi)
        Mcap A Bs Bmask Mp Mc Lc (fineMesh Mcap Bmask L κ ε) Mc κ ε k hMg (by
              dsimp [A]
              positivity) hBs hmask hMp hMc.le hLc hmesh
        hMA hready hκ hbeta hκbeta hε le_rfl hdrop Ψ Jold Sold
      obtain ⟨J,U,Cf,hCf,hstageZ⟩:=hstage Jlow Slow Jp Up
      refine ⟨U,J,?_⟩
      intro η₀ Q hQM hQ0 hQt hQ72
      obtain ⟨Cp,hCp,hphysZ⟩:=hphysical η₀ Q hQM hQ0 hQt hQ72
      refine ⟨Cf*(Cp+1),by positivity,?_⟩
      filter_upwards [hstageZ,hphysZ] with Z hstageNow hphysicalNow
      refine ⟨hphysicalNow.1,?_⟩
      intro εchild C₀ C₁ Clow hchild hC₀ hC₁ hClow hzero hpos hlow
      have hm:=margins Mcap Bs κ ε hMg hBs hκ0 hε k
      have hconst:Cf*(Clow+Cp*(C₀+C₁+1)+1)≤ Cf*(Cp+1) *(C₀+C₁+Clow+1):=by
        nlinarith only [mul_nonneg hCf.le (mul_nonneg hCp.le hClow),mul_nonneg hCf.le hC₀,mul_nonneg hCf.le hC₁]
      intro T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq state hQ hslo hsupper
        p X₁ X₂ hX₁ hX₂ hXcap₁ hXcap₂ hcapacity hlarge
      apply ((hstageNow.2 Lc (fineMesh Mcap Bmask L κ ε) κ (physicalLoss Mcap Bs ε k)
            (physicalLoss Mcap Bs ε k) (reflectedLoss Mcap Bs ε k) η₀ Q
            Clow (Cp*(C₀+C₁+1)) hκ hm.1.le hClow (by positivity)
            (by exact le_rfl) hm.2.2.2.1 (hm.2.2.1.trans hm.2.2.2.1)
            (by linarith only [hm.1.le.trans hm.2.2.2.1, (bounds Mcap Bs κ ε hMg hBs hκ0 hε).1]) hlow (hphysicalNow.2 εchild C₀ C₁ hchild hC₀ hC₁ hzero hpos)) T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq state hQ hslo hsupper
        p X₁ X₂ hX₁ hX₂ hXcap₁ hXcap₂ hcapacity hlarge).trans
      have hd:=OAI.QuadraticInitialBound.diagonalControl_nonneg state.radial.profile
      have hz:0≤Z:=zero_le_one.trans hphysicalNow.1.le
      gcongr
  obtain ⟨d,Lgrow,Llow,hd,hd1,hLg,hgoal,hLexact,hLlow,hLupper,hzeroStage⟩:=
    CenteredMomentEnergyNaturalZeroStage.actual_zero_stage (α:=α) M H hH
      W aslot bslot (fineMesh Mcap Bmask L κ ε) lo hi κ ac b radial Bmask Lc Mp Mc Mcap Bs ε Mc k
      haslot hWs hW hmesh hκ hbeta hκbeta hac haclo hhi hrad hmask hLc hMp hMc.le hMcap.le hBs
      hε hMc le_rfl hdrop
  have hLlowReq:Llow≤Lreq:=by
    rw [hLlow,hLexact]
    exact show max (max Lc (Mp+Bmask+2*d)+1) (Mp+Bmask+Mc/100)≤requestLength Mcap Bmask Lc by
        have hM := hMcap.le
        have hr := (show Mc≤Mcap from bandWidth_le _ _ _ _)
        have hmax:max Lc (Mp+Bmask+2*d)≤max Lc (2*Mcap+Bmask+2):=by
          apply max_le_max_left
          linarith
        have hh:=le_max_right Lc (2*Mcap+Bmask+2)
        unfold requestLength
        grind
  have hLgrowLow:Lgrow≤Llow:=by rw [hLlow];simp
  obtain ⟨Jzero,Uzero,hzero⟩:=hzeroStage Lp (range_nonneg Mcap Bmask L hMcap.le hmask _) (by
      have hh:=le_max_left Lreq Mp
      apply max_le <;> linarith) (by
      have hc:max Mp (2*Lgrow)≤A:=by
        apply max_le
        · exact hMA
        · dsimp [A];linarith
      apply le_trans _ hready
      unfold readyBudget
      linarith) Jold Jlow Sold Slow
  have hmarg:=margins Mcap Bs κ ε hMcap.le hBs hκ0 hε k
  apply CenteredMomentEnergyCappedSuccessorPacking.certified_from_stages (α:=α) M H hH
    W bslot a b radial Bmask L lo hi Mcap κ ε ha hmask hMcap.le hκ0 hε k
    (stageLoss Mcap Bs ε (k+1)) (physicalLoss Mcap Bs ε k) (reflectedLoss Mcap Bs ε k)
    le_rfl (hmarg.2.2.2.1.trans hmarg.2.2.2.2) hmarg.2.2.2.2 ⟨Jold,Sold,hprev⟩
  · refine ⟨Jzero,Uzero,?_⟩
    intro η₀ Q hQM hQ0 hQt hQ72
    obtain ⟨C₀,C₁,hC₀,hC₁,hprevZ⟩:=hprev η₀ Q hQM hQ0 hQt hQ72
    obtain ⟨Clow,hClow,hlowZ⟩:=hlow η₀ Q hQM hQ0 hQt hQ72
    obtain ⟨Cz,hCz,hzeroZ⟩:=hzero η₀ Q hQM hQ0 hQt hQ72
    refine ⟨Cz*(Clow+C₀+C₁+1),by positivity,?_⟩
    filter_upwards [hprevZ,hlowZ,hzeroZ] with Z hp hl hz
    have hzz:=hp.2.1
    have hpp:=hp.2.2
    rw [hsupport] at hzz hpp
    exact hz.2 _ C₀ C₁ Clow le_rfl hC₀.le hC₁.le hClow.le hzz hpp (zeroLowAt_transport (internalQ Q η₀)
          ac b radial Bmask Lreq Mp (physicalLoss Mcap Bs ε k) Z
          ac b radial Bmask Llow Mp (physicalLoss Mcap Bs ε k) Jlow Jlow Slow Slow Clow Clow
          hp.1.le le_rfl le_rfl le_rfl le_rfl hLlowReq le_rfl le_rfl le_rfl
          (Finset.Subset.refl _) hClow.le le_rfl hl.2.2)
  · refine ⟨Jlow,Slow,?_⟩
    intro η₀ Q hQM hQ0 hQt hQ72
    obtain ⟨Clow,hClow,hlowZ⟩:=hlow η₀ Q hQM hQ0 hQt hQ72
    refine ⟨Clow,hClow,?_⟩
    filter_upwards [hlowZ] with Z hl
    exact positiveLowAt_transport (α:=α) M H hH W bslot
      ac b radial Bmask Lreq (fineMesh Mcap Bmask L κ ε) lo hi Mp (physicalLoss Mcap Bs ε k) κ Z
      ac b radial Bmask Lc Mp (physicalLoss Mcap Bs ε k) η₀ Q Jlow Jlow Slow Slow Clow Clow
      hl.1.le le_rfl le_rfl le_rfl le_rfl hreq.2.1 le_rfl le_rfl le_rfl
      (Finset.Subset.refl _) hClow.le le_rfl hl.2.1
  · refine ⟨Jhigh,Uhigh,?_⟩
    intro η₀ Q hQM hQ0 hQt hQ72
    obtain ⟨C₀,C₁,hC₀,hC₁,hprevZ⟩:=hprev η₀ Q hQM hQ0 hQt hQ72
    obtain ⟨Clow,hClow,hlowZ⟩:=hlow η₀ Q hQM hQ0 hQt hQ72
    obtain ⟨Ch,hCh,hhighZ⟩:=hhigh η₀ Q hQM hQ0 hQt hQ72
    refine ⟨Ch*(C₀+C₁+Clow+1),by positivity,?_⟩
    filter_upwards [hprevZ,hlowZ,hhighZ] with Z hp hl hh
    have hzz:=hp.2.1
    have hpp:=hp.2.2
    rw [hsupport] at hzz hpp
    exact hh.2 _ C₀ C₁ Clow le_rfl hC₀.le hC₁.le hClow.le (zeroAt_transport (internalQ Q η₀)
          (ac/max 1 b) b radial Bmask Lp Mc (stageLoss Mcap Bs ε k) Z
          (ac/max 1 b) b 2 0 (max Lc Mp) Mc (stageLoss Mcap Bs ε k)
          Jold Jold Sold Sold C₀ C₀ hp.1.le le_rfl le_rfl hrad hmask hhighL le_rfl le_rfl le_rfl
          (Finset.Subset.refl _) hC₀.le le_rfl hzz) (positiveAt_transport (α:=α) M H hH W bslot
          (ac/max 1 b) b radial Bmask Lp (fineMesh Mcap Bmask L κ ε) lo hi Mc (stageLoss Mcap Bs ε k) κ Z
          (ac/max 1 b) b 2 0 (max Lc Mp) Mc (stageLoss Mcap Bs ε k) η₀ Q
          Jold Jold Sold Sold C₁ C₁ hp.1.le le_rfl le_rfl hrad hmask hhighL le_rfl le_rfl le_rfl
          (Finset.Subset.refl _) hC₁.le le_rfl hpp) (positiveLowAt_transport (α:=α) M H hH W bslot
                ac b radial Bmask Lreq (fineMesh Mcap Bmask L κ ε) lo hi Mp (physicalLoss Mcap Bs ε k) κ Z
                ac b radial Bmask (Mp+Bmask+Mc/100) Mp (physicalLoss Mcap Bs ε k) η₀ Q
                Jlow Jlow Slow Slow Clow Clow hp.1.le le_rfl le_rfl le_rfl le_rfl (by
                    grind) le_rfl le_rfl le_rfl
                (Finset.Subset.refl _) hClow.le le_rfl hl.2.1)

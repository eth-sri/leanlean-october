module

public import OAI.NumberTheory.DirichletL.Energy.ZeroGrowthPhysical
public import OAI.NumberTheory.DirichletL.Energy.ZeroGrowthSourceControlled
public import OAI.NumberTheory.DirichletL.Energy.ZeroGrowthContourBounded
public import OAI.NumberTheory.DirichletL.Energy.StageMonotonicity

public section

namespace OAI

open Filter

open scoped ContDiff

namespace SevenEighths.CenteredMomentEnergyNaturalZeroStage

open HeckeFamily CenteredMomentEnergyBands CenteredMomentEnergyReferenceLowBands CenteredMomentEnergyBandMonotonicity CenteredMomentEnergyStageMonotonicity CenteredMomentEnergyWidthSchedule CenteredMomentEnergyStageReserveSchedule CenteredMomentEnergyStageMargins CenteredMomentEnergyFirstLiveAdmission CenteredMomentNaturalFixedRaySource

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem actual_zero_stage
    (W)(aslot bslot Lslot lo hi κ a b bΦ Bmask Lgoal Mparent Mchild
      Mschedule Bschedule ε rho)(k)
    (haslot:0<aslot)(hWs:Function.support W⊆Set.Icc aslot bslot)
    (hW:ContDiff ℝ ∞ W)(hLs:0≤Lslot)(hκ: 3/4 ≤κ)
    (hbeta: 51/100 ≤HeckeZeroSupremum.beta)(hκbeta:2*HeckeZeroSupremum.beta-1≤κ)
    (ha:0<a)(hlo:a≤1/4)(hhi:1≤b)(hbΦ:2≤bΦ)(hBmask:0≤Bmask)(_hLgoal:0≤Lgoal)
    (hMparent:0≤Mparent)(hMchild:0≤Mchild)(hMschedule:0≤Mschedule)(hBschedule:0≤Bschedule)
    (hε:0<ε)(hrho:0<rho)(hrhoChild:rho≤Mchild)
    (hdrop:Mparent-amplification ε/2≤Mchild):
    ∃d Lgrow Llow,0<d ∧ d≤1 ∧ 0<Lgrow ∧ Lgoal≤Lgrow ∧
      Lgrow=max Lgoal (Mparent+Bmask+2*d)+1 ∧
      Llow=max Lgrow (Mparent+Bmask+rho/100) ∧
      Llow≤max Lgoal (Mparent+Bmask+rho/100+2)+1 ∧
    ∀Lchild,0≤Lchild→max Mparent (2*Lgrow)≤Lchild→
      readyBudget (max Mparent (2*Lgrow)) Bmask≤Bschedule→
    ∀degree degreeLow,∀S Slow,∃J,∃U,
    ∀η₀,∀Q,Q≤M→internalQ Q η₀≠0→internalQ Q η₀≠⊤→
      internalQ Q η₀≤Ideal.span { 72 }→
    ∃C,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
    ∀εchild C₀ C₁ Clow,εchild≤stageLoss Mschedule Bschedule ε k→
      0≤C₀→0≤C₁→0≤Clow→
      ZeroAt (internalQ Q η₀) (a/max 1 b) b bΦ Bmask Lchild Mchild εchild Z degree S C₀→
      PositiveAt (α:=α) M H hH W bslot (a/max 1 b) b bΦ Bmask Lchild Lslot lo hi
        Mchild εchild κ Z η₀ Q degree S C₁→
      ZeroLowAt (internalQ Q η₀) a b bΦ Bmask Llow Mparent
        (physicalLoss Mschedule Bschedule ε k) Z degreeLow Slow Clow→
      ZeroAt (internalQ Q η₀) a b bΦ Bmask Lgoal Mparent
        (stageLoss Mschedule Bschedule ε (k+1)) Z J U (C*(Clow+C₀+C₁+1)) :=by
  let r:=reserve Mschedule Bschedule ε
  have hκ0:0≤κ:=by linarith
  have hr := (bounds Mschedule Bschedule κ ε hMschedule hBschedule hκ0 hε).2.2.2.1
  have hrad:0<bΦ:=by linarith
  obtain ⟨d,Lgrow,hd,hd1,hLg,hgoal,hLexact,hLupper,hsharp⟩:=
    show ∃d L:ℝ,0<d ∧ d≤1 ∧ 0<L ∧ Lgoal≤L ∧ L=max Lgoal (Mparent+Bmask+2*d)+1 ∧ L≤max Lgoal (Mparent+Bmask+2)+1 ∧ ∀S:Finset (ℕ×ℕ),∃J:ℕ,∃U:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(ell:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤ell→0≤K→ OAI.SevenEighths.CenteredMomentEnergyZeroGrowth.ZeroGrowthAt Q a b bΦ Bmask L Mparent ell Z degree S K→ ZeroAt Q a b bΦ Bmask Lgoal Mparent (ell+r) Z J U (C*(K+1)) by
        obtain ⟨d,L,saving,Cledger,hd,hd1,hL,hsaving,hCledger,hLexact,hLoriginal,hroom,hledger⟩:=
          show ∃d L saving C:ℝ,0<d ∧ d≤1 ∧ 0<L ∧ 0<saving ∧ 0<C ∧ L=max Lgoal (Mparent+Bmask+2*d)+1 ∧ Lgoal≤L ∧ Mparent+Bmask+d+d≤L ∧ ∀Z:ℝ,1≤Z→∀s:OAI.SevenEighths.CenteredMomentEnergyState.NaturalState Z Bmask bΦ,s.width≤Mparent→ (s.puncture.radical.absNorm:ℝ)^d* (max 1 ((OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^d* (1+2*(L*Real.log Z))*Z^(s.width+d+d+d)+ max 1 ((OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*d)* Z^(-2*saving)*max 1 s.radial.scale*Z^L)≤C*Z^(s.width+r) by
              let d:=min 1 (r/(8*(Bmask+Mparent+4)))
              let L:=max Lgoal (Mparent+Bmask+2*d)+1
              let saving:=L+Bmask*d+2*Mparent*d+1
              have hd:0<d:=by positivity
              have hdε:d*(Bmask+Mparent+4)≤r/8:=by
                have he: d*(8*(Bmask+Mparent+4))≤r:=
                  (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
                linarith
              have hL:0<L:=by positivity
              have hs:0<saving:=by positivity
              have hmain:d*(Bmask+Mparent+1)+d+d+d≤r:=by linarith
              have herr:Bmask*d+Mparent*(2*d)-2*saving+L≤r:=by
                linarith
              obtain ⟨C,hC,hbound⟩:=CenteredMomentEnergyZeroGrowthReserve.ledger_bound
                Mparent Bmask bΦ L d d d d saving r hMparent hBmask hL.le hd hmain herr
              refine ⟨d,L,saving,C,hd,min_le_left _ _,hL,hs,hC,rfl,?_,?_,hbound⟩
              · grind
              grind
        refine ⟨d,L,hd,hd1,hL,hLoriginal,hLexact,?_,?_⟩
        · grind
        intro S
        obtain ⟨J,U,Csource,hCsource,hsource⟩:=
          CenteredMomentEnergyZeroGrowthOriginal.original_from_growth
            a b bΦ d d d saving L ha hlo hhi hrad hd hd hd S
        refine ⟨J,U,Csource*Cledger,mul_pos hCsource hCledger,?_⟩
        filter_upwards [hsource] with Z hZ
        refine ⟨hZ.1,?_⟩
        intro ell Q degree K hell hK hgrowth s hQ hs p t X₁ X₂ hX₁ hX₂ hc₁ hc₂
        have hz:0<Z:=zero_lt_one.trans hZ.1
        have hscale := Real.rpow_le_rpow_of_exponent_le hZ.1.le hLoriginal
        let Rcap:=max 1 (OAI.SevenEighths.CenteredMomentNaturalRowSource.fixedConductorFactor*bΦ*Z^s.width)
        let A:=Rcap^d*(1+2*(L*Real.log Z))
        let B:=Rcap^(2*d)*Z^(-2*saving)*max 1 s.radial.scale*Z^L
        let P:=(s.puncture.radical.absNorm:ℝ)^d
        have hlog:0≤Real.log Z:=(Real.log_pos hZ.1).le
        calc
          _≤Csource*(K+1)*OAI.QuadraticInitialBound.diagonalControl s.radial.profile* p.control U ^2*(1+|t|)^J*
              (Cledger*Z^(s.width+(ell+r))):=by
            apply (hZ.2 Bmask L Mparent ell Q degree K hK hgrowth hBmask hroom
                  (by linarith) s hQ hs p t X₁ X₂ hX₁ hX₂ (hc₁.trans hscale) (hc₂.trans hscale)).trans
            convert mul_le_mul_of_nonneg_left (by
                apply (show P*(A*Z^(s.width+ell+d+d)+B)≤Z^ell*(P*(A*Z^(s.width+d+d+d)+B)) by
                    have hZ := hZ.1.le
                    have hd := hd.le
                    have hA : 0≤A := (by positivity)
                    have hBmask : 0≤B := (by positivity)
                    have hP : 0≤P := (by positivity)
                    have hp:1≤Z^ell:=Real.one_le_rpow hZ hell
                    have hm:Z^(s.width+ell+d+d)≤Z^ell*Z^(s.width+d+d+d):=by
                      rw [←Real.rpow_add (zero_lt_one.trans_le hZ)]
                      exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
                    calc
                      _≤P*(A*(Z^ell*Z^(s.width+d+d+d))+Z^ell*B):=by
                        apply mul_le_mul_of_nonneg_left _ hP
                        nlinarith
                      _=_:=by ring).trans
                calc
                  _≤_:= mul_le_mul_of_nonneg_left (hledger Z hZ.1.le s hs) (Real.rpow_nonneg hz.le ell)
                  _=Cledger*(Z^ell*Z^(s.width+r)):=by ring
                  _=Cledger*Z^(s.width+(ell+r)):=by rw [←Real.rpow_add hz];congr 2;ring) (show 0≤Csource*(K+1)*OAI.QuadraticInitialBound.diagonalControl s.radial.profile* p.control U ^2*(1+|t|)^J by
                have hd:=OAI.QuadraticInitialBound.diagonalControl_nonneg s.radial.profile
                positivity) using 1 ; ring
          _=_:=by rw [Real.norm_eq_abs];ring
  let Llow:=max Lgrow (Mparent+Bmask+rho/100)
  refine ⟨d,Lgrow,Llow,hd,hd1,hLg,hgoal,hLexact,rfl,?_,?_⟩
  · grind
  intro Lchild hLc hcap hready degree degreeLow S Slow
  obtain ⟨Ψ,hsΨ,hnΨ,hgrowth⟩:=
    CenteredMomentEnergyZeroGrowthSourceControlled.actual_growth_from_physical
      a b bΦ rho r Mparent Bmask (2*Lgrow) Lgrow (r/4) (r/4) (2*amplification ε+1)
      ha hlo hhi hrad hrho hr hMparent hBmask (by positivity) le_rfl (by positivity) (by positivity)
  obtain ⟨Smass,Jmass,hphysical⟩:=
    CenteredMomentEnergyZeroGrowthPhysical.actual_growth_physical (α:=α) M H hH
      W aslot bslot Lslot lo hi κ a b bΦ Bmask Lgrow Lchild Mparent Mchild Mschedule Bschedule ε
      haslot hWs hW hLs hκ hbeta hκbeta ha (by linarith) hBmask hLg.le hLc hMparent hMchild
      hMschedule hBschedule hε hcap hready hdrop Ψ degree S
  obtain ⟨Jgrowth,Ugrowth,Cgrowth,hCg,hgrowth⟩:=hgrowth _ _ Jmass Smass
  obtain ⟨J,U,Csharp,hCs,hsharp⟩:=hsharp Ugrowth
  refine ⟨J,U,?_⟩
  intro η₀ Q hQM hQ0 hQt hQ72
  obtain ⟨Cmass,hCm,Zmass,hZm,hmass⟩:=hphysical η₀ Q hQM hQ0 hQt hQ72
  let C:=Csharp*(Cgrowth*(Cmass+2)+1)
  refine ⟨C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop Zmass,hgrowth,hsharp] with Z hZmZ hg hs
  have hZ := hZm.trans_le hZmZ
  refine ⟨hZ,?_⟩
  intro εchild C₀ C₁ Clow hchild hC₀ hC₁ hClow hz hp hl
  have hmarg:=margins Mschedule Bschedule κ ε hMschedule hBschedule hκ0 hε k
  have hpLoss := hmarg.1.le
  have hrLoss := hpLoss.trans hmarg.2.2.2.1
  have hgrowthNow:=hg.2 (physicalLoss Mschedule Bschedule ε k)
    (physicalLoss Mschedule Bschedule ε k) (reflectedLoss Mschedule Bschedule ε k)
    (internalQ Q η₀) Clow (Cmass*(C₀+C₁+1)) C₀ hpLoss hClow (by positivity) hC₀
    (by unfold reflectedLoss;exact le_rfl) hmarg.2.2.2.1
    (hmarg.2.2.1.trans hmarg.2.2.2.1)
    (by linarith only [hrLoss, (bounds Mschedule Bschedule κ ε hMschedule hBschedule hκ0 hε).1]) (zeroAt_transport (internalQ Q η₀) _ _ _ _ _ _ _ Z a b bΦ Bmask Lgrow rho
          (reflectedLoss Mschedule Bschedule ε k) degree (degree+degreeLow) S (S∪Slow) C₀ C₀
          hZ.le (div_le_self ha.le (le_max_left _ _)) le_rfl le_rfl le_rfl (by linarith [le_max_right Mparent (2*Lgrow)]) hrhoChild
          (hchild.trans (hmarg.2.1.trans hmarg.2.2.2.1)) (Nat.le_add_right _ _)
          Finset.subset_union_left hC₀ le_rfl hz) (zeroLowAt_transport (internalQ Q η₀) _ _ _ _ _ _ _ Z _ _ _ _ _ _ _
              degreeLow (degree+degreeLow) Slow (S∪Slow) Clow Clow hZ.le
              le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_add_left _ _)
              Finset.subset_union_right hClow le_rfl hl) (hmass Z hZmZ k εchild C₀ C₁ rho hchild hC₀ hC₁ (zeroAt_transport (internalQ Q η₀) _ _ _ _ _ _ _ Z _ _ 2 0 _ _ _
                        degree degree S S C₀ C₀ hZ.le le_rfl le_rfl hbΦ hBmask le_rfl le_rfl le_rfl
                        le_rfl (Finset.Subset.refl _) hC₀ le_rfl hz) (positiveAt_transport (α:=α) M H hH W bslot _ _ _ _ _ _ _ _ _ _ κ Z
                        _ _ 2 0 _ _ _ η₀ Q degree degree S S C₁ C₁ hZ.le
                        le_rfl le_rfl hbΦ hBmask le_rfl le_rfl le_rfl le_rfl (Finset.Subset.refl _) hC₁ le_rfl hp))
  have hfinal:=hs.2 (reflectedLoss Mschedule Bschedule ε k) (internalQ Q η₀) Jgrowth
    (Cgrowth*(Clow+Cmass*(C₀+C₁+1)+C₀+1)) hrLoss (by positivity) hgrowthNow
  rw [reflected_then_zero] at hfinal
  exact zeroAt_transport (internalQ Q η₀) _ _ _ _ _ _ _ Z _ _ _ _ _ _ _
    J J U U _ _ hZ.le le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl (Finset.Subset.refl _) (by positivity) (by
        have hinner:Clow+Cmass*(C₀+C₁+1)+C₀+1≤(Cmass+2)*(Clow+C₀+C₁+1):=by
          nlinarith [mul_nonneg hCm.le hClow]
        calc
          _≤Csharp*(Cgrowth*((Cmass+2)*(Clow+C₀+C₁+1))+(Clow+C₀+C₁+1)):=by
            gcongr
            linarith
          _=_:=by ring) hfinal

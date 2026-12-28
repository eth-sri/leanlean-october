module

public import OAI.NumberTheory.DirichletL.Energy.PositiveLowBandSource
public import OAI.NumberTheory.DirichletL.Energy.BandMonotonicity
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowBands
public import OAI.NumberTheory.DirichletL.Energy.LowBandEmpty

public section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyPositiveLowSourceControlled

open HeckeFamily CenteredMomentEnergyBands CenteredMomentEnergyReferenceLowBands CenteredMomentNaturalFixedRaySource

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

open CenteredMomentEnergyPositiveLowBandSource (PhysicalLowAt)

open CenteredMomentEnergyBandMonotonicity

theorem actual_low_stages_from_physical
    (W)(hW:Continuous W)(aslot bslot lo hi a b bΦ Mcap εdiag ξ saving)
    (haslot:0<aslot)(hWs:Function.support W⊆Set.Icc aslot bslot)
    (hbslot:0≤bslot)(ha:0<a)(hb:0≤b)(hbΦ:0<bΦ)(hMcap:0≤Mcap)
    (hεdiag:0<εdiag)(hξ:0<ξ):
    ∃Ψ,
      (∀T,Function.support (Ψ T)⊆Set.Icc (-1) (bΦ+1)) ∧
      (∀T x,0≤(Ψ T x).re) ∧∃Cfixed,0<Cfixed ∧
    ∀ᶠZ:ℝ in atTop,1<Z ∧
    ∀ Bmask L Lslot rho κ e η₀ Q S J Cphysical Cprevious,
      1/6≤κ→0≤Cphysical→0≤Cprevious→εdiag≤e→-saving≤e→
      PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi rho e κ Z η₀ Q
        J S Cprevious→
      PhysicalLowAt (α:=α) M H hH W hW aslot bslot lo hi haslot hWs
        a b bΦ Bmask L Lslot rho Mcap κ ξ e Z ha Ψ η₀ Q S J Cphysical→
      PositiveLowAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi Mcap e κ Z η₀ Q
        J (insert (0,0) S) (Cfixed*(Cphysical+1)+Cprevious) ∧
      ZeroLowAt (internalQ Q η₀) a b bΦ Bmask L Mcap e Z J (insert (0,0) S)
        (Cfixed*(Cphysical+1)+Cprevious) :=by
  obtain ⟨Ψ,hΨs,hΨn,Cfixed,hCfixed,hbound⟩:=
    show ∃Ψ:(T:Finset α)→𝓢(ℝ,ℂ), (∀T,Function.support (Ψ T:ℝ→ℂ)⊆Set.Icc (-1) (bΦ+1)) ∧ (∀T x,0≤(Ψ T x).re) ∧∃Cfixed:ℝ,0<Cfixed ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(Bmask L Lslot rho κ e:ℝ)(η₀:Character)(Q:Ideal O)(S:Finset (ℕ×ℕ))(J:ℕ)(Cphysical:ℝ), 1/6≤κ→0≤Cphysical→εdiag≤e→-saving≤e→ PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi rho e κ Z η₀ Q J (insert (0,0) S) (Cfixed*(Cphysical+1))→ PhysicalLowAt (α:=α) M H hH W hW aslot bslot lo hi haslot hWs a b bΦ Bmask L Lslot rho Mcap κ ξ e Z ha Ψ η₀ Q S J Cphysical→ PositiveLowAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi Mcap e κ Z η₀ Q J (insert (0,0) S) (Cfixed*(Cphysical+1)) ∧ ZeroLowAt (internalQ Q η₀) a b bΦ Bmask L Mcap e Z J (insert (0,0) S) (Cfixed*(Cphysical+1)) by
        have hfixed (T:Finset α):=OAI.SevenEighths.CenteredMomentEnergyNaturalLowSourceBound.natural_low_source_bound (ι:=T) W hW aslot bslot lo hi
          a b bΦ Mcap εdiag ξ saving haslot hWs hbslot ha hb hbΦ hMcap hεdiag hξ
        choose Ψ hΨs hΨn Cj hCj hbound using hfixed
        let Cfixed:ℝ:=1+∑T:Finset α,Cj T
        have hCC (T:Finset α):Cj T≤Cfixed:=by
          linarith [Finset.single_le_sum (fun T _=>(hCj T).le) (Finset.mem_univ T)]
        refine ⟨Ψ,hΨs,hΨn,Cfixed,by
            have hh:=Finset.sum_nonneg (fun T (_:T∈Finset.univ)=>(hCj T).le)
            positivity,?_⟩
        filter_upwards [Filter.eventually_all.mpr hbound,eventually_gt_atTop 1] with Z hZ hZ1
        refine ⟨hZ1,?_⟩
        intro Bmask L Lslot rho κ e η₀ Q S J Cphysical hκ hCphysical he hsave hold hmass
        have hpositive:PositiveLowAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi Mcap e κ Z η₀ Q
            J (insert (0,0) S) (Cfixed*(Cphysical+1)):=by
          intro T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq state hQ hwidth
            p X₁ X₂ hX₁ hX₂ hcap₁ hcap₂ hcapacity hlow
          by_cases hsmall:state.width≤ rho
          · exact hold T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq
              state hQ hsmall p X₁ X₂ hX₁ hX₂ hcap₁ hcap₂ hcapacity
          have hc:=hCC T
          have hd:=OAI.QuadraticInitialBound.diagonalControl_nonneg state.radial.profile
          apply ((hZ T).2 M H hH η₀ θ w σ freq hw (fun i=>⟨hσlo i,hσhi i⟩)
                Bmask state p t X₁ X₂ hX₁ hX₂ κ hκ (hcapacity.trans hwidth)
                S J Cphysical height e hCphysical hheight he hsave (hmass T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq
                      state hQ (le_of_not_ge hsmall) hwidth p X₁ X₂ hX₁ hX₂ hcap₁ hcap₂ hcapacity hlow)).trans
          gcongr
        exact ⟨hpositive,CenteredMomentEnergyLowBandEmpty.positive_low_zero (α:=α) M H hH
          W bslot a b bΦ Bmask L Lslot lo hi Mcap e κ Z η₀ Q J (insert (0,0) S)
          (Cfixed*(Cphysical+1)) hpositive⟩
  refine ⟨Ψ,hΨs,hΨn,Cfixed,hCfixed,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Bmask L Lslot rho κ e η₀ Q S J Cphysical Cprevious hκ hCphysical hCprevious he hsave hold hmass
  let Cm:=Cphysical+Cprevious/Cfixed
  have hdiv:0≤Cprevious/Cfixed:=div_nonneg hCprevious hCfixed.le
  have hcc:Cphysical≤Cm:=by linarith
  have heq:Cfixed*(Cm+1)=Cfixed*(Cphysical+1)+Cprevious:=by
    dsimp [Cm]
    field_simp
    ; ring
  have hprev:Cprevious≤Cfixed*(Cm+1):=by
    nlinarith
  simpa only [heq] using hZ.2 Bmask L Lslot rho κ e η₀ Q S J Cm hκ (by positivity) he hsave (positiveAt_transport (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi rho e κ Z
            a b bΦ Bmask L rho e η₀ Q J J S (insert (0,0) S) Cprevious (Cfixed*(Cm+1)) hZ.1.le
            le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (Finset.subset_insert _ _)
            hCprevious hprev hold) (by
          intro T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq state hQ hlo hs
            p X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcap hlow
          have hz:0≤Z:=zero_le_one.trans hZ.1.le
          apply (hmass T θ w σ freq t height hw hwL hσlo hσhi hheight hfreq state hQ hlo hs
                p X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcap hlow).trans
          gcongr)

module

public import OAI.NumberTheory.DirichletL.Energy.CappedAnalyticSuccessor
public import OAI.NumberTheory.DirichletL.Energy.CappedRadialTransport

public section

namespace OAI

open scoped ContDiff

namespace SevenEighths.CenteredMomentEnergyCertifiedExistence

open CenteredMomentEnergyCappedWidthInduction CenteredMomentEnergyCappedAnalyticSuccessor CenteredMomentEnergyCappedRadialTransport CenteredMomentEnergyWidthSchedule

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

variable (W : ℝ→ℂ) (aslot bslot a b radial Bmask L lo hi Mcap κ ε : ℝ) (haslot : 0<aslot) (hWs : Function.support W⊆Set.Icc aslot bslot) (hW : ContDiff ℝ ∞ W) (hbslot : 0≤bslot) (ha : 0<a) (haUpper : a≤1/4) (hb : 1≤b)
include aslot haslot hWs hW hbslot ha haUpper hb

theorem certified_bands(hrad:2≤radial)
    (hmask:0≤Bmask)(hMcap:0<Mcap)(hκ0: 3/4 ≤κ)(hε:0<ε)
    (hbeta: 51/100 ≤HeckeZeroSupremum.beta)(hκ:2*HeckeZeroSupremum.beta-1≤κ):
    ∀k,k≤count Mcap ε→
      CertifiedBand (α:=α) M H hH W bslot a b radial Bmask L lo hi Mcap κ ε k :=by
  intro k
  induction k with
  | zero =>
    intro _
    have hMcap := hMcap.le
    let Bs:=OAI.SevenEighths.CenteredMomentEnergyWidthRanges.finalSourceCap Mcap Bmask L ε
    obtain ⟨degree,S,Czero,Cpositive,hCzero,hCpositive,hfloor⟩:=
      OAI.SevenEighths.CenteredMomentEnergyWidthFloor.actual_joint_floor (α:=α) M H hH Mcap Bs κ ε hMcap (OAI.SevenEighths.CenteredMomentEnergyWidthRanges.sourceCap_nonneg Mcap Bmask L hMcap hmask _) (by linarith) hε W aslot bslot
        haslot hWs hW (OAI.SevenEighths.CenteredMomentEnergyWidthInduction.lowerAt a b Mcap ε 0) b radial Bmask (OAI.SevenEighths.CenteredMomentEnergyWidthInduction.lengthAt Mcap Bmask L ε 0)
        lo hi (OAI.SevenEighths.CenteredMomentEnergyWidthInduction.lowerAt_pos a b Mcap ε ha 0) (by linarith) (by linarith) hmask hbeta hκ
    refine ⟨degree,S,?_⟩
    intro η₀ Q hQM _ _ _
    refine ⟨Czero,Cpositive,hCzero,hCpositive,?_⟩
    filter_upwards [hfloor η₀] with Z hZ
    have hh:=hZ.2 Q hQM
    have hloss:loss Mcap Bs ε 0≤OAI.SevenEighths.CenteredMomentEnergyStageReserveSchedule.stageLoss Mcap Bs ε 0:=by
      unfold OAI.SevenEighths.CenteredMomentEnergyStageReserveSchedule.stageLoss
      linarith
    refine ⟨hZ.1,?_,?_⟩
    · exact OAI.SevenEighths.CenteredMomentEnergyBandMonotonicity.zeroAt_transport (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.internalQ Q η₀) _ _ _ _ _ _ _ Z _ _ _ _ _ _ _
        degree degree S S Czero Czero hZ.1.le le_rfl le_rfl le_rfl le_rfl
        le_rfl (bandWidth_le_schedule Mcap Bs ε 0) hloss le_rfl (Finset.Subset.refl _) hCzero.le le_rfl hh.1
    · exact OAI.SevenEighths.CenteredMomentEnergyBandMonotonicity.positiveAt_transport (α:=α) M H hH W bslot _ _ _ _ _ _ _ _ _ _ κ Z
        _ _ _ _ _ _ _ η₀ Q degree degree S S Cpositive Cpositive hZ.1.le
        le_rfl le_rfl le_rfl le_rfl le_rfl (bandWidth_le_schedule Mcap Bs ε 0) hloss le_rfl (Finset.Subset.refl _)
        hCpositive.le le_rfl hh.2
  | succ k ih =>
    intro hk
    exact actual_successor (α:=α) M H hH W aslot bslot a b radial Bmask L lo hi Mcap κ ε
      haslot hWs hW hbslot ha haUpper hb hrad hmask hMcap hκ0 hε hbeta hκ
      k (by omega) (ih (Nat.le_of_succ_le hk))

theorem terminal_certificate(_hrad:0<radial)
    (hmask:0≤Bmask)(hMcap:0<Mcap)(hκ0: 3/4 ≤κ)(hε:0<ε)
    (hbeta: 51/100 ≤HeckeZeroSupremum.beta)(hκ:2*HeckeZeroSupremum.beta-1≤κ):
    CertifiedBand (α:=α) M H hH W bslot a b radial Bmask L lo hi Mcap κ ε (count Mcap ε) :=by
  apply certified_from_max_two (α:=α) M H hH W bslot a b radial Bmask L lo hi Mcap κ ε
  grind [certified_bands]

module

public import OAI.NumberTheory.DirichletL.Energy.WidthInduction
public import OAI.NumberTheory.DirichletL.Energy.WidthFloor
public import OAI.NumberTheory.DirichletL.Energy.StageReserveSchedule
public import OAI.NumberTheory.DirichletL.Energy.BandMonotonicity

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentEnergyCappedWidthInduction

open HeckeFamily CenteredMomentEnergyBands CenteredMomentEnergyWidthSchedule CenteredMomentEnergyWidthRanges CenteredMomentEnergyStageReserveSchedule CenteredMomentEnergyBandMonotonicity CenteredMomentNaturalFixedRaySource

open CenteredMomentEnergyWidthInduction (remaining lowerAt lengthAt)

section
variable (M B ε : ℝ)

section
variable (k : ℕ)

def bandWidth :=min M (width M B ε k)

lemma bandWidth_le:bandWidth M B ε k≤M:=min_le_left _ _

lemma bandWidth_le_schedule:bandWidth M B ε k≤width M B ε k:=min_le_right _ _

end

lemma bandWidth_nonneg(hM:0≤M)(hB:0≤B)(hε:0<ε)(k):
    0≤bandWidth M B ε k :=by
  have hr:0<reserve M B ε:=(bounds M B 0 ε hM hB (by norm_num) hε).2.2.2.1
  have hs:0<amplification ε:=(bounds M B 0 ε hM hB (by norm_num) hε).1
  unfold bandWidth width
  positivity

lemma actual_child_band (parent child)(hε:0<ε)(k)
    (hp:parent≤bandWidth M B ε (k+1))(hc:child≤parent-amplification ε/2):
    child≤bandWidth M B ε k :=by
  have hs:0<amplification ε:=lt_min (by norm_num) (by positivity)
  apply le_min
  · grind [bandWidth_le]
  · have hp := (hp.trans (bandWidth_le_schedule M B ε _))
    rw [← show width M B ε (k+1)-amplification ε/2=width M B ε k by
        simp only [width,Nat.cast_add,Nat.cast_one]
        ring]
    linarith

end

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

variable (W : ℝ→ℂ) (bslot a b radial Bmask L lo hi Mcap κ ε : ℝ)

def CertifiedBand(k) :=
  ∃degree,∃S,∀η₀,∀Q,Q≤M→
    internalQ Q η₀≠0→internalQ Q η₀≠⊤→internalQ Q η₀≤Ideal.span { 72 }→
    ∃Czero Cpositive,0<Czero ∧ 0<Cpositive ∧
    ∀ᶠZ:ℝ in atTop,1<Z ∧
      ZeroAt (internalQ Q η₀) (lowerAt a b Mcap ε k) b radial Bmask
        (lengthAt Mcap Bmask L ε k)
        (bandWidth Mcap (finalSourceCap Mcap Bmask L ε) ε k)
        (stageLoss Mcap (finalSourceCap Mcap Bmask L ε) ε k) Z degree S Czero ∧
      PositiveAt (α:=α) M H hH W bslot (lowerAt a b Mcap ε k) b radial Bmask
        (lengthAt Mcap Bmask L ε k) (fineMesh Mcap Bmask L κ ε) lo hi
        (bandWidth Mcap (finalSourceCap Mcap Bmask L ε) ε k)
        (stageLoss Mcap (finalSourceCap Mcap Bmask L ε) ε k) κ Z η₀ Q degree S Cpositive

omit [Fintype α] [DecidableEq α] in
theorem certified_terminal
    (hmask:0≤Bmask)(hMcap:0≤Mcap)(hκ0:0≤κ)(hε:0<ε)
    (h:CertifiedBand (α:=α) M H hH W bslot a b radial Bmask L lo hi Mcap κ ε (count Mcap ε)):
    ∃degree,∃S,∀η₀,∀Q,Q≤M→
      internalQ Q η₀≠0→internalQ Q η₀≠⊤→internalQ Q η₀≤Ideal.span { 72 }→
      ∃Czero Cpositive,0<Czero ∧ 0<Cpositive ∧
      ∀ᶠZ:ℝ in atTop,1<Z ∧
        ZeroAt (internalQ Q η₀) a b radial Bmask L Mcap ε Z degree S Czero ∧
        PositiveAt (α:=α) M H hH W bslot a b radial Bmask L
          (fineMesh Mcap Bmask L κ ε) lo hi Mcap ε κ Z η₀ Q degree S Cpositive :=by
  let Bs:=finalSourceCap Mcap Bmask L ε
  have hBs:0≤Bs:=sourceCap_nonneg Mcap Bmask L hMcap hmask _
  obtain ⟨hs,hs1,hse,hr,hm,hmm,hκm,h20,hcover,hloss⟩:=bounds Mcap Bs κ ε hMcap hBs hκ0 hε
  have he:stageLoss Mcap Bs ε (count Mcap ε)≤ε:=by
    linarith [show stageLoss Mcap Bs ε (count Mcap ε)≤ε/500 by
        unfold stageLoss
        linarith [show loss Mcap Bs ε (count Mcap ε)≤ε/1000 by
            have hb:=bounds Mcap Bs κ ε hMcap hBs hκ0 hε
            have hr:=hb.2.2.2.1
            apply le_trans _ hb.2.2.2.2.2.2.2.2.2
            unfold loss
            gcongr]]
  obtain ⟨degree,S,hbound⟩:=h
  refine ⟨degree,S,?_⟩
  intro η₀ Q hQM hQ0 hQt hQ72
  obtain ⟨Czero,Cpositive,hCzero,hCpositive,hcert⟩:=hbound η₀ Q hQM hQ0 hQt hQ72
  refine ⟨Czero,Cpositive,hCzero,hCpositive,?_⟩
  filter_upwards [hcert] with Z hZ
  have hz:=hZ.2.1
  have hp:=hZ.2.2
  simp only [lowerAt,lengthAt,remaining,Nat.sub_self,CenteredMomentEnergyProfiles.lower,range] at hz hp
  have hterminal:=min_eq_left ((bounds Mcap Bs 0 ε hMcap hBs (by norm_num) hε).2.2.2.2.2.2.2.2.1).le
  change bandWidth Mcap (finalSourceCap Mcap Bmask L ε) ε (count Mcap ε)=Mcap at hterminal
  rw [hterminal] at hz hp
  refine ⟨hZ.1,?_,?_⟩
  · exact zeroAt_transport (internalQ Q η₀) _ _ _ _ _ _ _ Z _ _ _ _ _ _ _
      degree degree S S Czero Czero hZ.1.le le_rfl le_rfl le_rfl le_rfl
      (le_max_right _ _) le_rfl he le_rfl (Finset.Subset.refl _) hCzero.le le_rfl hz
  · exact positiveAt_transport (α:=α) M H hH W bslot _ _ _ _ _ _ _ _ _ _ κ Z
      _ _ _ _ _ _ _ η₀ Q degree degree S S Cpositive Cpositive hZ.1.le
      le_rfl le_rfl le_rfl le_rfl (le_max_right _ _) le_rfl he le_rfl (Finset.Subset.refl _)
      hCpositive.le le_rfl hp

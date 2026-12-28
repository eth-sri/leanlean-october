module

public import OAI.NumberTheory.DirichletL.Energy.CappedWidthInduction
public import OAI.NumberTheory.DirichletL.Energy.SourceCapSchedule

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyCappedRequests

open CenteredMomentEnergyWidthSchedule CenteredMomentEnergyWidthRanges CenteredMomentEnergyWidthInduction CenteredMomentEnergyCappedWidthInduction

section
variable (M B L : ℝ)

def requestLength :=max L (2*M+B+2)+1

lemma request_bounds(hM:0≤M)(hB:0≤B)(_hL:0≤L):
    0≤requestLength M B L ∧ L≤requestLength M B L ∧ M≤requestLength M B L:=by
  have hh:=le_max_left L (2*M+B+2)
  have hg:=le_max_right L (2*M+B+2)
  unfold requestLength
  grind

lemma previous_admits (ε parent e)(hM:0≤M)(hB:0≤B)
    (hp:parent≤M)(he:e≤1)(k)(hk:k<count M ε):
    2*max (requestLength M B (lengthAt M B L ε (k+1))) parent+e≤lengthAt M B L ε k :=by
  have hL:=range_nonneg M B L hM hB (remaining M ε (k+1))
  change 0≤lengthAt M B L ε (k+1) at hL
  rw [max_eq_left (hp.trans (request_bounds M B _ hM hB hL).2.2), show lengthAt M B L ε k=step M B (lengthAt M B L ε (k+1)) by
      simp only [lengthAt,show remaining M ε k=remaining M ε (k+1)+1 by
          unfold remaining
          omega,range]]
  have hh:max (OAI.SevenEighths.CenteredMomentEnergyWidthInduction.lengthAt M B L ε (k + 1)) (2*M+B+2)≤ OAI.SevenEighths.CenteredMomentEnergyWidthInduction.lengthAt M B L ε (k + 1) +2*M+B+2:=by
    grind
  unfold requestLength step
  linarith

lemma request_le_final (ε)(hM:0≤M)(hB:0≤B)(k)(hk:k<count M ε):
    requestLength M B (lengthAt M B L ε (k+1))≤range M B L (count M ε) :=by
  have hh:=previous_admits M B L ε M 0 hM hB le_rfl (by norm_num) k hk
  have hl:=range_nonneg M B L hM hB (remaining M ε (k+1))
  have hr:0≤requestLength M B (lengthAt M B L ε (k+1)):=
    (request_bounds M B _ hM hB hl).1
  have hprev:lengthAt M B L ε k≤range M B L (count M ε):=
    range_mono M B L hM hB (Nat.sub_le _ _)
  have hmax:=le_max_left (requestLength M B (lengthAt M B L ε (k+1))) M
  linarith

end

lemma parent_drop (M B ε)(hε:0<ε)(k):
    bandWidth M B ε (k+1)-amplification ε/2≤bandWidth M B ε k :=
  actual_child_band M B ε _ _ hε k le_rfl le_rfl

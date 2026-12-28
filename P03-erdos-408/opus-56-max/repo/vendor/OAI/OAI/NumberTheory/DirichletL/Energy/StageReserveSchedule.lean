module

public import OAI.NumberTheory.DirichletL.Energy.StageReserve
public import OAI.NumberTheory.DirichletL.Energy.WidthSchedule

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyStageReserveSchedule

open CenteredMomentEnergyWidthSchedule CenteredMomentSuccessorPaidParameters

def stageLoss (M B ε)(k) :=ε/1000+loss M B ε k

variable (M B κ ε : ℝ) (hM : 0≤M) (hB : 0≤B) (hκ : 0≤κ) (hε : 0<ε) (k : ℕ)
include κ hM hB hκ hε

lemma one_time_with_new_cost(sourceLoss extra)(hsource:sourceLoss≤ε/1000)
    (hextra:extra≤50*reserve M B ε):
    sourceLoss+extra≤stageLoss M B ε (k+1) :=by
  simp only [stageLoss,loss,Nat.cast_add,Nat.cast_one]
  nlinarith [(bounds M B κ ε hM hB hκ hε).2.2.2.1]

lemma actual_one_time_with_new_cost(df es d theta other A extra)
    (hdf:df≤reserve M B ε)(hes:es≤reserve M B ε)(hd:d≤reserve M B ε)
    (ht:theta≤reserve M B ε)(ho:other≤reserve M B ε)(he0:0≤es)(hA:A≤M)
    (hextra:extra≤50*reserve M B ε):
    CenteredMomentSuccessorPaidParameters.exceptional (amplification ε) df es d B theta+extra≤
      stageLoss M B ε (k+1) ∧
    CenteredMomentSuccessorPaidParameters.diagonal (amplification ε) d other es A+extra≤
      stageLoss M B ε (k+1) :=by
  have hh:=show exceptional (amplification ε) df es d B theta≤ε/1000 ∧ diagonal (amplification ε) d other es A≤ε/1000 by
      have hb:=bounds M B κ ε hM hB hκ hε
      have hx:=reserve_cost M B ε (10*B+7) hM hB hε (by unfold scale;linarith)
      have hy:=reserve_cost M B ε (M+2) hM hB hε (by unfold scale;grind)
      have hmul:es*A≤reserve M B ε*M:=
        (mul_le_mul_of_nonneg_left hA he0).trans (mul_le_mul_of_nonneg_right hes hM)
      constructor
      · unfold exceptional
        nlinarith
      · unfold diagonal
        nlinarith
  grind [one_time_with_new_cost]

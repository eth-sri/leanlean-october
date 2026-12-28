module

public import OAI.NumberTheory.DirichletL.Energy.StageReserveSchedule

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyStageMargins

open CenteredMomentEnergyWidthSchedule CenteredMomentEnergyStageReserveSchedule

section
variable (M B ε : ℝ) (k : ℕ)

def physicalLoss :=stageLoss M B ε (k+1)-2*reserve M B ε

def reflectedLoss :=physicalLoss M B ε k+reserve M B ε

lemma reflected_then_zero:
    reflectedLoss M B ε k+reserve M B ε=stageLoss M B ε (k+1):=by
  unfold reflectedLoss physicalLoss
  ring

end

lemma margins (M B κ ε:ℝ)(hM:0≤M)(hB:0≤B)(hκ:0≤κ)(hε:0<ε)(k):
    0<physicalLoss M B ε k ∧
    stageLoss M B ε k≤physicalLoss M B ε k ∧
    reserve M B ε/4≤physicalLoss M B ε k ∧
    physicalLoss M B ε k≤reflectedLoss M B ε k ∧
    reflectedLoss M B ε k≤stageLoss M B ε (k+1) :=by
  have hr:0<reserve M B ε:=(bounds M B κ ε hM hB hκ hε).2.2.2.1
  have he:=show 0<stageLoss M B ε k by
      have hr:0<reserve M B ε:=(bounds M B κ ε hM hB hκ hε).2.2.2.1
      unfold stageLoss loss
      positivity
  have hp:=show physicalLoss M B ε k=stageLoss M B ε k+62*reserve M B ε by
      unfold physicalLoss stageLoss
      rw [loss_succ]
      ring
  have hf:=reflected_then_zero M B ε k
  unfold reflectedLoss at *
  grind

module

public import OAI.NumberTheory.DirichletL.Descent.SecondAssignedSum

public section

namespace OAI.SevenEighths.InverseMoment

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) [∀ i, (Ideal.span {p i}).IsMaximal]

variable {Jo Jn : ℕ} (u v : Eisˣ) (x : MarkedSecondSource ι Jo Jn)

theorem actualSecondChild_erase :
    actualSecondChild p u v (eraseSecondSlots x) = actualSecondChild p u v x := rfl

theorem actualSecondChild_neg_frequency :
    actualSecondChild p u v {x with second := {x.second with frequency := -x.second.frequency}} =
      ((actualSecondChild p u v x).1,(actualSecondChild p u v x).2.1,-(actualSecondChild p u v x).2.2) := by
  simp only [actualSecondChild,secondChild,originalSecondTuple,markedSecondOriginal,cubeSecondSource,
    secondUnitFrequency_neg,mul_neg]

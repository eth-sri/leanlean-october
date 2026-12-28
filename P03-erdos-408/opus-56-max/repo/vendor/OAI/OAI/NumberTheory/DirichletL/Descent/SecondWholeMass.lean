module

public import OAI.NumberTheory.DirichletL.Descent.SecondSupportedEnergy

public section

namespace OAI.SevenEighths.InverseMoment

open scoped Classical

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) [∀ i,(Ideal.span {p i}).IsMaximal]

theorem actualSecondChild_label_units {Jo Jn : ℕ} (u v : Eisˣ)
    (x : MarkedSecondSource ι Jo Jn) :
    (actualSecondChild p u v x).2.1 = (actualSecondChild p 1 1 x).2.1 := rfl

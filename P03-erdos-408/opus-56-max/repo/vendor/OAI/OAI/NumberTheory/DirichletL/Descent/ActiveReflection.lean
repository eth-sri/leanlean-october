module

public import OAI.NumberTheory.DirichletL.Descent.MixedRow

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open scoped Classical

noncomputable section

noncomputable local instance activeReflectionQuotientFintype (P : Ideal Eis) [P.IsMaximal] :
    Fintype (Eis ⧸ P) := Fintype.ofFinite _

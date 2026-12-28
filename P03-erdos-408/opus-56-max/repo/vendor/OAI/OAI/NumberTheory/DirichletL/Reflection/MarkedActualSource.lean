module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedSource

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CanonicalRowCompletion

open scoped Classical

noncomputable section

abbrev markedRowFamily {σ } {m f z }
    (D : GoodMaskRowData m f z) (S : PrimeFamily σ) (Q) :=
  (freePrimeFamily D.movingIdeal (Q*Ideal.span { 72 }) D.movingSupported).sum S

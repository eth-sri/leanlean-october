module

public import OAI.NumberTheory.DirichletL.Inversion.InitialTotalFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialInputReindex
open scoped Classical
open ActualEisensteinCubic FirstCauchyArithmetic SecondPassArithmetic InverseInitialArithmetic

theorem input_puncture_span {ι:Type*}[DecidableEq ι](p:ι→Eis)
    [MaximalSpans p]
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (pool:Finset ι)(Ψ:Eis→*ℂ)(j₁ j₂:Eis)(hspan:⟮j₁⟯=⟮j₂⟯)
    (test:Finset ι→ℂ)(u:Eis):
    inputConjugateRow p hg pool Ψ j₁ 1 1 test u=
      inputConjugateRow p hg pool Ψ j₂ 1 1 test u:=by
  rw [initial_input_row p hg,initial_input_row p hg]
  unfold supportConjugateSum
  apply Finset.sum_congr rfl
  intro A hA
  dsimp only
  rw [rowCoprimeMask_eq_of_span_eq (spans p) A hspan]

end OAI.SevenEighths.InverseInitialInputReindex

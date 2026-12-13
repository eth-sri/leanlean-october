module

public import OAI.NumberTheory.DirichletL.MeanSquare.ThetaDensity

@[expose] public noncomputable section

namespace OAI.SixthPowerAverage
open scoped Topology Classical LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open ConcretePrimeRowBridge hiding O
open ShortDraftHeckeBridge

lemma prime_coprime_span_iff (P : EisIdeal) [P.IsMaximal]
    (b : ActualEisensteinCubic.O) : IsCoprime P ⟮b⟯ ↔ b∉P := by
  rw [Ideal.isCoprime_iff_codisjoint,
    ←Ideal.isMaximal_def.mp (inferInstance : P.IsMaximal) |>.not_le_iff_codisjoint,
    Ideal.span_singleton_le_iff_mem]

end OAI.SixthPowerAverage

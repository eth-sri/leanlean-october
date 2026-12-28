module

public import OAI.NumberTheory.DirichletL.MeanSquare.ThetaDensity

public section

namespace OAI.SixthPowerAverage

open NumberField

section

open ConcretePrimeRowBridge hiding O

lemma prime_coprime_span_iff (P : Ideal ActualEisensteinCubic.O) [P.IsMaximal]
    (b) : IsCoprime P (Ideal.span {b}) ↔ b∉P := by
  rw [Ideal.isCoprime_iff_codisjoint,
    ←(Ideal.isMaximal_def.mp inferInstance).not_le_iff_codisjoint,
    Ideal.span_singleton_le_iff_mem]

end

open ConcretePrimeRowBridge hiding O

open CanonicalQuadraticSieve hiding O

open SecondPassArithmetic hiding O

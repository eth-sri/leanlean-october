module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsClosed

public section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss ConcretePrimeRowBridge ProbePrimePower CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

theorem actualSextic_unit_six (p b) [(Ideal.span {p}:Ideal O).IsMaximal]
    (hg : goodLambda∉Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p})≠2)
    (hb : IsCoprime b p) :
    actualSextic (Ideal.span {p}) hg (Ideal.Quotient.mk _ b) ^6=1 := by
  simpa only [MulChar.pow_apply' _ (by decide : 6≠0),
    MulChar.one_apply ((isUnit_quotient_span_iff p b).mpr hb.symm)] using congrArg (fun χ : MulChar (O ⧸ Ideal.span {p}) ℂ =>
          χ (Ideal.Quotient.mk _ b)) (actualSextic_six _ hg hc)

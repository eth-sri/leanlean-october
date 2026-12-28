module

public import OAI.NumberTheory.DirichletL.Detector.PrimePhase

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower

open CompletedGauss ConcretePrimeRowBridge CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

section
variable (p : O) (hp : p ≠ 0) [(Ideal.span {p} : Ideal O).IsMaximal] (hg : goodLambda ∉ Ideal.span {p})

def localGamma (r : ℕ)  :=
  ConcreteBreveE.normalizedTraceGauss p hp (actualSextic (Ideal.span {p}) hg ^ r)

lemma localGamma_norm_one (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (r) (hr : r ≠ 0) (hr6 : r < 6) : ‖localGamma p hp hg r‖ = 1 :=
  MixedGaussConversion.norm_localGauss p hp hg hc r hr hr6

end

section
variable (P : Ideal O) [P.IsMaximal] (hg : goodLambda ∉ P)

lemma actualSextic_six (hc : ringChar (O ⧸ P) ≠ 2) : actualSextic P hg ^ 6 = 1 :=
  (actualSextic_pow_eq_one_iff P hg hc 6).mpr (by decide)

lemma actualSextic_neg_one_sq : actualSextic P hg (-1)^2 = 1 := by
  rw [← map_pow]
  norm_num

lemma actualSextic_pow_six_mul_add (hc : ringChar (O ⧸ P) ≠ 2) (r j) :
    actualSextic P hg ^ (6*r+j) = actualSextic P hg ^ j := by
  rw [pow_add, pow_mul, actualSextic_six P hg hc, one_pow, one_mul]

end

lemma primeGauss_inverse_pair (p) (hp : p ≠ 0)
    [(Ideal.span {p} : Ideal O).IsMaximal]
    (χ) (hχ : χ ≠ 1) :
    primeGauss p hp χ 1 * primeGauss p hp χ⁻¹ 1 =
      χ (-1) * Ideal.absNorm (Ideal.span {p}) := by
  let : Field (O ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  let : Fintype (O ⧸ Ideal.span {p}) := Fintype.ofFinite _
  simpa only [primeGauss, tsum_fintype, map_one, one_mul, gaussSum,
    ← Nat.card_eq_fintype_card, show Nat.card (O ⧸ Ideal.span {p}) = Ideal.absNorm (Ideal.span {p}) from rfl] using ProbeGauss.gauss_inverse_pair χ (quotientTrace p hp) hχ
          (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp)

module

public import OAI.NumberTheory.DirichletL.Detector.PrimePhase

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge CubicEisenstein

section
variable (p : Eis) (hp : p ≠ 0) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯)

def localGamma (r : ℕ) : ℂ :=
  ConcreteBreveE.normalizedTraceGauss p hp <| actualSextic ⟮p⟯ hg ^ r

lemma localGamma_norm_one (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (r : ℕ) (hr : r ≠ 0) (hr6 : r < 6) : ‖localGamma p hp hg r‖ = 1 :=
  MixedGaussConversion.norm_localGauss p hp hg hc r hr hr6

end

section
variable (P : EisIdeal) [P.IsMaximal] (hg : goodLambda ∉ P)

lemma actualSextic_six (hc : ringChar (Eis ⧸ P) ≠ 2) : actualSextic P hg ^ 6 = 1 :=
  actualSextic_pow_eq_one_iff P hg hc 6 |>.mpr <| by decide

lemma actualSextic_neg_one_sq : actualSextic P hg (-1)^2 = 1 := by
  rw [← map_pow]
  norm_num

end

theorem localGamma_one_two_signal (p : Eis) (hp : p ≠ 0)
    [(⟮p⟯ : EisIdeal).IsMaximal]
    (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (hprimary : goodLambda^2 ∣ p-1) :
    localGamma p hp hg 1 * localGamma p hp hg 2 =
      -FiniteGaussPhase.angularFactor p * MixedGaussConversion.localG p hp hg := by
  simpa only [localGamma, ConcreteBreveE.normalizedTraceGauss, pow_one,
    breveGamma1, breveGamma2, MixedGaussConversion.localG, FiniteGaussPhase.angularFactor,
    neg_div] using (breveGamma1_gamma2_eq_neg_alpha_G ⟮p⟯ hg hc p rfl hp hprimary)

section
variable (P : EisIdeal) [P.IsMaximal] (hg : goodLambda ∉ P) (hc : ringChar (Eis ⧸ P) ≠ 2)
include hc

lemma actualSextic_pow_six_mul_add (r j : ℕ) :
    actualSextic P hg ^ (6*r+j) = actualSextic P hg ^ j := by
  rw [pow_add, pow_mul, actualSextic_six P hg hc, one_pow, one_mul]

lemma actualSextic_fifth_inverse :
    actualSextic P hg ^ 5 = (actualSextic P hg)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ']
  exact actualSextic_six P hg hc

end

lemma primeGauss_inverse_pair (p : Eis) (hp : p ≠ 0)
    [(⟮p⟯ : EisIdeal).IsMaximal]
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (hχ : χ ≠ 1) :
    primeGauss p hp χ 1 * primeGauss p hp χ⁻¹ 1 =
      χ (-1) * (Ideal.absNorm ⟮p⟯:ℂ) := by
  let : Field <| Eis ⧸ ⟮p⟯ := Ideal.Quotient.field _
  let : Fintype <| Eis ⧸ ⟮p⟯ := Fintype.ofFinite _
  have ht := ProbeGauss.gauss_inverse_pair χ (quotientTrace p hp) hχ
    <| GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp
  have hcard : Nat.card (Eis ⧸ ⟮p⟯) = Ideal.absNorm ⟮p⟯ := rfl
  simpa only [primeGauss, tsum_fintype, map_one, one_mul, gaussSum,
    ← Nat.card_eq_fintype_card, hcard] using ht

end OAI.SevenEighths.ProbePrimePower

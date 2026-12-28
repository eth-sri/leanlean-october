module

public import OAI.NumberTheory.DirichletL.GaussSum.ThetaLocalRows

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT

open scoped LSeries.notation

namespace ShortDraftHeckeBridge

abbrev O := ActualEisensteinSieve.O

noncomputable def normFiberCoeff (weight : Ideal O → ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := O) n).toFinset, weight I

variable {q r : ℕ}

section
variable (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)

noncomputable def pairInverseCoeff  :=
  (fun n => χ n * ArithmeticFunction.moebius n) ⍟
    fun n => ψ n * ArithmeticFunction.moebius n

theorem normFiber_LSeries_eq_pair_inverse
    (weight)
    (hcoeff : ∀ n, n ≠ 0 → normFiberCoeff weight n = pairInverseCoeff χ ψ n)
    (s) :
    LSeries (normFiberCoeff weight) s = LSeries (pairInverseCoeff χ ψ) s := LSeries_congr (fun {n} hn => hcoeff n hn) s

end

theorem pair_inverse_euler_identity [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (s) (hs : 1 < s.re) :
    χ.LFunction s * ψ.LFunction s * LSeries (pairInverseCoeff χ ψ) s = 1 := by
  rw [pairInverseCoeff, LSeries_convolution' (by
      exact DirichletCharacter.LSeriesSummable_mul χ
        (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)) (by
      exact DirichletCharacter.LSeriesSummable_mul ψ
        (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)),
    χ.LFunction_eq_LSeries hs, ψ.LFunction_eq_LSeries hs]
  have hχ := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hψ := DirichletCharacter.LSeries.mul_mu_eq_one ψ hs
  change LSeries (χ ·) s * LSeries (fun n => χ n * ArithmeticFunction.moebius n) s = 1 at hχ
  change LSeries (ψ ·) s * LSeries (fun n => ψ n * ArithmeticFunction.moebius n) s = 1 at hψ
  grind

end ShortDraftHeckeBridge

private theorem pairing_algebra
    (g1 g2 gm G alpha eps t : ℂ)
    (halpha : alpha * star alpha = 1)
    (hg1 : g1 * star g1 = 1)
    (hprod : g1 * g2 = -alpha * G)
    (hpair : g1 * gm = eps) :
    -star g1 * G * t = star alpha * g2 * t ∧
    -gm * G * t = eps * (star alpha * g2) * t ∧
    -g1 * star G * t⁻¹ = alpha * star g2 * t⁻¹ ∧
    -star gm * star G * t⁻¹ = star eps * (alpha * star g2) * t⁻¹ := by
  have h2 : g2 = - star g1 * alpha * G := by
    grind
  have hm : gm = eps * star g1 := by
    grind
  have hC : -g1 * star G = alpha * star g2 := by
    have h := congrArg star (show star alpha * g2 = -star g1 * G by grind)
    simp only [star_mul, star_neg, star_star] at h
    grind
  have hD : -star gm * star G = star eps * (alpha * star g2) := by
    have h := congrArg star (show -gm * G = eps * (star alpha * g2) by grind)
    simpa  using h
  grind

namespace ActualEisensteinCubic

open PrimitiveTrace

theorem first_poisson_prime_sign_pairing
    (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (p) (hP : P = Ideal.span {p}) (hp : p ≠ 0)
    (hprimary : lambda ^ 2 ∣ p - 1) (h : O) :
    let alpha : ℂ := eisEmbedding p / ‖eisEmbedding p‖
    let g1 := breveGamma1 P hgood p hP hp
    let g2 := breveGamma2 P hgood p hP hp
    let gm := breveGammaMinus1 P hgood p hP hp
    let G := breveLocalG P hgood p hP hp
    let t := canonicalSextic P hgood (Ideal.Quotient.mk P h)
    let eps := canonicalSextic P hgood (Ideal.Quotient.mk P (-1))
    (-star g1) * G * t = star alpha * g2 * t ∧
    -gm * G * t = eps * (star alpha * g2) * t ∧
    -g1 * star G * t⁻¹ = alpha * star g2 * t⁻¹ ∧
    -star gm * star G * t⁻¹ = star eps * (alpha * star g2) * t⁻¹ := by
  have hz := eisEmbedding_ne_zero hp
  have hprod := breveGamma1_gamma2_eq_neg_alpha_G
    P hgood hchar p hP hp hprimary
  dsimp only
  exact pairing_algebra
    _
    _
    _
    _
    _
    _
    _
    (by
        rw [← starRingEnd_apply, Complex.mul_conj', show ‖eisEmbedding p / (‖eisEmbedding p‖)‖ = 1 by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg (eisEmbedding p))]
            exact div_self (norm_ne_zero_iff.mpr hz)]
        norm_num) (by
            subst P
            let χ := canonicalSextic (Ideal.span {p}) hgood
            let ψ := eisTraceModChar ShortDraftTrace.breveE
              ConcreteBreveE.breveE_period_coordinates p hp
            let s : ℝ := ‖eisEmbedding p‖
            have hnormC := congrArg eisEmbedding (primary_generator_mul_conj_eq_card
                  (Ideal.span {p}) hgood p rfl hprimary)
            rw [map_mul, eisEmbedding_conjO, map_natCast] at hnormC
            have hsreal : s ^ 2 = Fintype.card (O ⧸ Ideal.span {p}) := Complex.ofReal_injective (by exact_mod_cast (show (s : ℂ) ^ 2 = (Fintype.card (O ⧸ Ideal.span {p}) : ℂ) by
                  simpa only [s, ← starRingEnd_apply, Complex.mul_conj',
                    Nat.card_eq_fintype_card] using hnormC))
            have hcard : 0 < (Fintype.card (O ⧸ Ideal.span {p}) : ℝ) := by positivity
            have hsroot : s = Real.sqrt (Fintype.card (O ⧸ Ideal.span {p})) := by
              nlinarith [Real.sq_sqrt hcard.le, Real.sqrt_nonneg
                (Fintype.card (O ⧸ Ideal.span {p})), norm_nonneg (eisEmbedding p)]
            have hs0 : s ≠ 0 := by
              grind
            rw [← starRingEnd_apply, Complex.mul_conj', show ‖breveGamma1 (Ideal.span {p}) hgood p rfl hp‖ = 1 by
                change ‖gaussSum χ ψ / s‖ = 1
                rw [norm_div, ShortDraftGauss.norm_gaussSum_eq_sqrt_card χ ψ (by
                    simpa  using
                      canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
                        (by decide : 1 ≠ 0) (by decide : 1 < 6)) (eisTraceModChar_breveE_primitive (Ideal.span {p}) p rfl hp), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (eisEmbedding p))]
                grind]
            norm_num) (by grind) (by
            subst P
            let χ := canonicalSextic (Ideal.span {p}) hgood
            let ψ := eisTraceModChar ShortDraftTrace.breveE
              ConcreteBreveE.breveE_period_coordinates p hp
            let s : ℂ := ‖eisEmbedding p‖
            have hψ : ψ.IsPrimitive :=
              eisTraceModChar_breveE_primitive (Ideal.span {p}) p rfl hp
            have hprod := gaussSum_mul_gaussSum_pow_orderOf_sub_one (by
                simpa  using
                  canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
                    (by decide : 1 ≠ 0) (by decide : 1 < 6)) hψ
            rw [show orderOf (canonicalSextic (Ideal.span {p}) hgood) = 6 by
                let Φ : MulChar (O ⧸ Ideal.span {p}) O →* MulChar (O ⧸ Ideal.span {p}) ℂ :=
                  MulChar.ringHomCompHom eisEmbedding
                change orderOf (Φ _) = 6
                rw [orderOf_injective Φ (by
                    intro x y h
                    apply MulChar.ext
                    intro t
                    apply eisEmbedding_injective
                    exact congrArg (fun f => f t) h), sexticChar_order (Ideal.span {p}) hgood hchar], show 6 - 1 = 5 by decide, show χ ^ 5 = χ⁻¹ by
                apply (inv_eq_of_mul_eq_one_right ?_).symm
                calc
                  _ = χ ^ 6 := by group
                  _ = 1 := canonicalSextic_pow_six (Ideal.span {p}) hgood] at hprod
            have hs : s ^ 2 = (Fintype.card (O ⧸ Ideal.span {p}) : ℂ) := by
              have hnormO := primary_generator_mul_conj_eq_card
                (Ideal.span {p}) hgood p rfl hprimary
              have hnormC := congrArg eisEmbedding hnormO
              rw [map_mul, eisEmbedding_conjO, map_natCast] at hnormC
              simpa only [s, ← starRingEnd_apply, Complex.mul_conj',
                Nat.card_eq_fintype_card] using hnormC
            have hs0 : s ≠ 0 := by
              dsimp [s]
              exact_mod_cast norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp)
            change gaussSum χ ψ / s * (gaussSum χ⁻¹ ψ / s) = χ _
            grind)

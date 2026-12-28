module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.FiniteFourier

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.TraceCharacter

abbrev O := ActualEisensteinCubic.O

open ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT EisensteinSchwartzPoisson FiniteFourier

section
variable (c : O) (hc : c ≠ 0)

def traceCharacter : AddChar (O ⧸ Ideal.span {c}) ℂ :=
  eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc

theorem traceCharacter_isPrimitive :
    (traceCharacter c hc).IsPrimitive :=
  GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc

end

variable (c : O) [NeZero c]

local instance residueFinite : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span (NeZero.ne c)

local instance residueFintype : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _

def gaussScalar (χ : MulChar (O ⧸ Ideal.span {c}) ℂ)  :=
  gaussSum χ (traceCharacter c (NeZero.ne c))

theorem transform_eq (χ)
    (hχ : IsPrimitiveOnIdeals χ) (a) :
    ∑ x : O ⧸ Ideal.span {c}, χ x * traceCharacter c (NeZero.ne c) (a * x) =
      χ⁻¹ a * gaussScalar c χ :=
  transform_primitive_character χ hχ (traceCharacter c (NeZero.ne c)) a

section
variable (χ : MulChar (O ⧸ Ideal.span {c}) ℂ)

def normalizedGauss  :=
  gaussScalar c χ / ‖eisEmbedding c‖

theorem normalizedGauss_norm
    (hχ : IsPrimitiveOnIdeals χ) : ‖normalizedGauss c χ‖ = 1 := by
  rw [normalizedGauss, norm_div, show ‖gaussScalar c χ‖ = ‖eisEmbedding c‖ by
      rw [show ‖gaussScalar c χ‖ = Real.sqrt (Ideal.absNorm (Ideal.span {c}) : ℝ) by
          rw [← show ‖gaussScalar c χ‖ ^ 2 = (Ideal.absNorm (Ideal.span {c}) : ℝ) by
              simpa only [gaussScalar, show Fintype.card (O ⧸ Ideal.span {c}) = Ideal.absNorm (Ideal.span {c}) by simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]] using
                primitive_gaussSum_norm_sq χ hχ (traceCharacter c (NeZero.ne c))
                  (traceCharacter_isPrimitive c _), Real.sqrt_sq (norm_nonneg _)], ← eisEmbedding_norm_sq_eq_absNorm_span,
        Real.sqrt_sq (norm_nonneg _)],
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero (NeZero.ne c)))]

end

theorem primitive_radial_paper_poisson_normalized (W : 𝓢(ℝ, ℂ)) (scale)
    (hscale : 0 < scale) (χ : MulChar (O ⧸ Ideal.span {c}) ℂ)
    (hχ : IsPrimitiveOnIdeals χ) :
    ∑' z : O, χ (Ideal.Quotient.mk (Ideal.span {c}) z) *
      W (‖eisEmbedding z‖ ^ 2 / scale) =
      scale * normalizedGauss c χ / ‖eisEmbedding c‖ *
        ∑' h : O, χ⁻¹ (Ideal.Quotient.mk (Ideal.span {c}) h) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  have hp := show ∑' z : O, χ (Ideal.Quotient.mk (Ideal.span {c}) z) * W (‖eisEmbedding z‖ ^ 2 / scale) = (scale : ℂ) * gaussScalar c χ / (Ideal.absNorm (Ideal.span {c}) : ℂ) * ∑' h : O, χ⁻¹ (Ideal.Quotient.mk (Ideal.span {c}) h) * paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / (Ideal.absNorm (Ideal.span {c}) : ℝ)) by
      have hp := actual_radial_paper_poisson_trace W scale hscale c (NeZero.ne c) χ
      change _ = (scale / ‖eisEmbedding c‖ ^ 2) • ∑' h : O,
        (∑ x : O ⧸ Ideal.span {c}, χ x *
          traceCharacter c (NeZero.ne c) (Ideal.Quotient.mk (Ideal.span {c}) h * x)) *
            paperRadialFourier W
              (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) at hp
      simp_rw [transform_eq c χ hχ, eisEmbedding_norm_sq_eq_absNorm_span c] at hp
      rw [hp, ← tsum_mul_left]
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [← tsum_mul_left]
      grind
  rw [← eisEmbedding_norm_sq_eq_absNorm_span c, show (Ideal.absNorm (Ideal.span {c}) : ℂ) = ‖eisEmbedding c‖ ^ 2 by exact_mod_cast (eisEmbedding_norm_sq_eq_absNorm_span c).symm] at hp
  rw [hp]
  congr 1
  rw [normalizedGauss]
  grind

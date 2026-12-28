module

public import OAI.NumberTheory.DirichletL.GaussSum.CubicNormalization

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset

open scoped Classical

namespace ActualEisensteinCubic

section

open EisensteinEmbedding ConcreteTraceCRT

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

section
variable (p : O) (hP : P = Ideal.span {p}) (hp : p ≠ 0)

noncomputable def breveGamma1  :=
  gaussSum (canonicalSextic P hgood)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      ‖eisEmbedding p‖

noncomputable def breveGamma3  :=
  gaussSum (canonicalSextic P hgood ^ 3)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

end

theorem canonicalSextic_pow_three_quadratic :
    canonicalSextic P hgood ^ 3 =
      (quadraticChar (O ⧸ P)).ringHomComp (Int.castRingHom ℂ) := by
  change (sexticChar P hgood).ringHomComp eisEmbedding ^ 3 = _
  rw [MulChar.ringHomComp_pow, (sexticChar_powers P hgood).2.1]
  ext x
  change eisEmbedding (quadraticChar (O ⧸ P) x) =
    quadraticChar (O ⧸ P) x
  simp

end

section

open EisensteinEmbedding ConcreteTraceCRT

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

noncomputable def breveLocalG (p) (hP : P = Ideal.span {p})
    (hp : p ≠ 0)  :=
  (canonicalSextic P hgood (Ideal.Quotient.mk P 4))⁻¹ *
    breveGamma3 P hgood p hP hp

theorem breveGamma1_gamma2_eq_neg_alpha_G (hchar : ringChar (O ⧸ P) ≠ 2)
    (p) (hP : P = Ideal.span {p}) (hp : p ≠ 0)
    (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma1 P hgood p hP hp * breveGamma2 P hgood p hP hp =
      - eisEmbedding p / ‖eisEmbedding p‖ *
        breveLocalG P hgood p hP hp := by
  rw [show breveGamma1 P hgood p hP hp * breveGamma2 P hgood p hP hp = (canonicalSextic P hgood (Ideal.Quotient.mk P (4 : O)))⁻¹ * breveGamma3 P hgood p hP hp * breveGamma2 P hgood p hP hp ^ 3 by
      subst P
      let χ := canonicalSextic (Ideal.span {p}) hgood
      let ψ := eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates p hp
      let s : ℂ := ‖eisEmbedding p‖
      have hmul := JacobiQuadratic.normalized_gauss_sextic_relation
        χ ψ hchar (OAI.PrimitiveTrace.eisTraceModChar_breveE_primitive (Ideal.span {p}) p rfl hp) (by
            simpa  using
              canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
                (by decide : 1 ≠ 0) (by decide : 1 < 6)) (canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
                      (by decide) (by decide)) (canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
                      (by decide) (by decide)) (canonicalSextic_pow_three_quadratic (Ideal.span {p}) hgood) (canonicalSextic_pow_six (Ideal.span {p}) hgood) s (by
            have hnormO := primary_generator_mul_conj_eq_card
              (Ideal.span {p}) hgood p rfl hprimary
            have hnormC := congrArg eisEmbedding hnormO
            rw [map_mul, eisEmbedding_conjO, map_natCast] at hnormC
            simpa only [s, ← starRingEnd_apply, Complex.mul_conj',
              Nat.card_eq_fintype_card] using hnormC) (by
            dsimp [s]
            exact_mod_cast norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp))
      have hχfour : χ 4 ≠ 0 :=
        χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (by
            convert pow_ne_zero 2 (Ring.two_ne_zero hchar) using 1
            norm_num))
      change χ 4 * breveGamma1 (Ideal.span {p}) hgood p rfl hp *
        breveGamma2 (Ideal.span {p}) hgood p rfl hp =
        breveGamma3 (Ideal.span {p}) hgood p rfl hp *
          breveGamma2 (Ideal.span {p}) hgood p rfl hp ^ 3 at hmul
      change breveGamma1 (Ideal.span {p}) hgood p rfl hp *
        breveGamma2 (Ideal.span {p}) hgood p rfl hp =
        (χ 4)⁻¹ * breveGamma3 (Ideal.span {p}) hgood p rfl hp *
          breveGamma2 (Ideal.span {p}) hgood p rfl hp ^ 3
      grind,
    show breveGamma2 P hgood p hP hp ^ 3 = - eisEmbedding p / (‖eisEmbedding p‖ : ℂ) by
        unfold breveGamma2
        rw [canonicalSextic_pow_two]
        subst P
        exact cubicGauss_normalized_cube_eis (Ideal.span {p}) hgood p rfl hprimary
          (eisTraceModChar ShortDraftTrace.breveE
            ConcreteBreveE.breveE_period_coordinates p hp)
          (OAI.PrimitiveTrace.eisTraceModChar_breveE_primitive (Ideal.span {p}) p rfl hp)]
  unfold breveLocalG
  ring

end

end ActualEisensteinCubic

namespace ConcreteBreveE

open EisensteinEmbedding ConcreteTraceCRT

noncomputable def normalizedTraceGauss
    (a : O) (ha : a ≠ 0) (χ : MulChar (O ⧸ Ideal.span {a}) ℂ) : ℂ := by
  letI : Finite (O ⧸ Ideal.span {a}) := finite_quotient_span ha
  letI : Fintype (O ⧸ Ideal.span {a}) := Fintype.ofFinite _
  exact gaussSum χ (eisTraceModChar ShortDraftTrace.breveE
    breveE_period_coordinates a ha) / (‖eisEmbedding a‖ : ℂ)

end ConcreteBreveE

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

noncomputable def breveGammaMinus1 (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p) (hP : P = Ideal.span {p})
    (hp : p ≠ 0)  :=
  gaussSum (canonicalSextic P hgood)⁻¹
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      ‖eisEmbedding p‖

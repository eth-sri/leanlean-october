module

public import OAI.NumberTheory.DirichletL.ChineseRemainder.AdditiveCharacters
public import OAI.NumberTheory.DirichletL.GaussSum.FiniteFourier
public import OAI.NumberTheory.DirichletL.GaussSum.ChineseRemainder

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Real Finset

open scoped Classical

namespace EisensteinEmbedding

abbrev K := CyclotomicField 3 ℚ

abbrev O := NumberField.RingOfIntegers K

private instance : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

noncomputable def pb : PowerBasis ℤ O :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).integralPowerBasis

noncomputable def omega3  := (-1 + Real.sqrt 3 * Complex.I) / 2

theorem omega3_sq : omega3 ^ 2 + omega3 + 1 = 0 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := by simp
  have hquad : omega3 ^ 2 + omega3 + 1 =
      (3 + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by
    unfold omega3
    ring
  rw [show (Real.sqrt 3 : ℂ) ^ 2 = 3 by norm_cast, Complex.I_sq] at hquad
  grind

theorem omega3_im : omega3.im = Real.sqrt 3 / 2 := by
  simp [omega3]

theorem omega3_im_ne_zero : omega3.im ≠ 0 := by
  grind [omega3_im]

theorem pb_minpoly : minpoly ℤ pb.gen =
    (Polynomial.X : Polynomial ℤ) ^ 2 + Polynomial.X + 1 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  rw [show pb.gen = hζ.toInteger by simpa only [pb] using hζ.integralPowerBasis_gen]
  calc
    _ =
        _ :=
          (NumberField.RingOfIntegers.minpoly_coe hζ.toInteger).symm
    _ = _ := by
          exact congrArg (minpoly ℤ) hζ.coe_toInteger
    _ = _ :=
          (Polynomial.cyclotomic_eq_minpoly hζ (by decide)).symm
    _ = _ := Polynomial.cyclotomic_three ℤ

noncomputable def embedding (w : ℂ) (hw : w ^ 2 + w + 1 = 0) : O →+* ℂ :=
  (pb.lift w (by
    rw [pb_minpoly]
    simpa only [map_add, map_pow, map_one, Polynomial.aeval_X] using hw)).toRingHom

theorem embedding_gen (w) (hw : w ^ 2 + w + 1 = 0) :
    embedding w hw pb.gen = w := pb.lift_gen w (by
    rw [pb_minpoly]
    simpa  using hw)

theorem pb_dim : pb.dim = 2 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  simpa only [pb, show Nat.totient 3 = 2 by decide] using hζ.integralPowerBasis_dim

theorem exists_ab (x) : ∃ a b : ℤ, x = a + b * pb.gen := by
  let i0 : Fin pb.dim := ⟨0, by rw [pb_dim]; decide⟩
  let i1 : Fin pb.dim := ⟨1, by rw [pb_dim]; decide⟩
  let c := pb.basis.repr x
  have h := pb.basis.sum_repr x
  rw [show Finset.univ = {i0, i1} by grind [pb_dim], Finset.sum_insert (by grind), Finset.sum_singleton] at h
  refine ⟨c i0, c i1, ?_⟩
  simpa only [pb.coe_basis, i0, i1, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, zsmul_eq_mul, mul_one] using h.symm

variable (w : ℂ) (hw : w ^ 2 + w + 1 = 0)

theorem embedding_apply_ab
    (a b : ℤ) :
    embedding w hw (a + b * pb.gen : O) =
      (a : ℂ) + (b : ℂ) * w := by
  simp only [map_add, map_mul, map_intCast, embedding_gen]

theorem embedding_injective
    (him : w.im ≠ 0) : Function.Injective (embedding w hw) := by
  intro x y hxy
  have hz : embedding w hw (x - y) = 0 := by
    grind
  obtain ⟨a, b, hrepr⟩ := exists_ab (x - y)
  rw [hrepr, embedding_apply_ab] at hz
  have himz := congrArg Complex.im hz
  have hb : b = 0 := by
    simp only [Complex.add_im, Complex.intCast_im, zero_add,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at himz
    exact_mod_cast show (b : ℝ) = 0 by grind
  exact sub_eq_zero.mp (by
      rw [hrepr, show a = 0 by
          rw [hb, Int.cast_zero, zero_mul, add_zero] at hz
          exact_mod_cast hz, hb]
      simp)

theorem trace_period_on_ringOfIntegers
    (ψ : AddChar ℂ ℂ) (lam)
    (hperiod : ∀ a b : ℤ,
      ψ (((a : ℂ) + b * w) / lam) = 1) :
    ∀ x : O, ψ (embedding w hw x / lam) = 1 := by
  intro x
  obtain ⟨a, b, hrepr⟩ := exists_ab x
  rw [hrepr, embedding_apply_ab]
  grind

end EisensteinEmbedding

namespace ConcreteTraceCRT

open EisensteinEmbedding IdealGaussCRT

noncomputable def eisEmbedding  := embedding omega3 omega3_sq

theorem eisEmbedding_injective : Function.Injective eisEmbedding :=
  embedding_injective omega3 omega3_sq omega3_im_ne_zero

theorem eisEmbedding_ne_zero {a } (ha : a ≠ 0) : eisEmbedding a ≠ 0 := by
  intro h
  exact ha (eisEmbedding_injective (by simpa using h))

noncomputable def eisLam  := 1 + 2 * omega3

theorem eisLam_ne_zero : eisLam ≠ 0 := show 1 + 2 * omega3 ≠ 0 by
    have hw := omega3_sq
    grind

theorem eisPeriod (ψ : AddChar ℂ ℂ)
    (hperiod : ∀ a b : ℤ,
      ψ (((a : ℂ) + b * omega3) / eisLam) = 1) :
    ∀ x : O, ψ (eisEmbedding x / eisLam) = 1 :=
  trace_period_on_ringOfIntegers omega3 omega3_sq ψ eisLam hperiod

def coordinateSubring : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omega3}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro x ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    ring
  mul_mem' := by
    rintro x y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast
    linear_combination (b : ℂ) * (d : ℂ) * omega3_sq

noncomputable def toCoordinateSubring : O →+* coordinateSubring :=
  eisEmbedding.codRestrict coordinateSubring (by
    intro x
    obtain ⟨a, b, hrepr⟩ := exists_ab x
    rw [hrepr]
    change embedding omega3 omega3_sq (a + b * pb.gen : O) ∈ coordinateSubring
    rw [embedding_apply_ab]
    exact ⟨a, b, rfl⟩)

theorem toCoordinateSubring_surjective : Function.Surjective toCoordinateSubring := by
  rintro ⟨z, a, b, hz⟩
  refine ⟨a + b * pb.gen, ?_⟩
  apply Subtype.ext
  change embedding omega3 omega3_sq (a + b * pb.gen) = z
  rw [embedding_apply_ab]
  exact hz.symm

section
variable (ψ : AddChar ℂ ℂ)

section
variable (hperiod : ∀ a b : ℤ, ψ (((a : ℂ) + (b : ℂ) * omega3) / eisLam) = 1) (a : O)

noncomputable def eisTraceModChar (ha : a ≠ 0)  :=
  traceModChar eisEmbedding ψ eisLam a
    (eisEmbedding_ne_zero ha) eisLam_ne_zero (eisPeriod ψ hperiod)

noncomputable def eisTraceProdChar (b : O) (ha : a ≠ 0) (hb : b ≠ 0)  :=
  traceProdChar eisEmbedding ψ eisLam a b
    (eisEmbedding_ne_zero ha) (eisEmbedding_ne_zero hb)
    eisLam_ne_zero (eisPeriod ψ hperiod)

end

theorem gauss_sum_actual_O
    (hperiod : ∀ c d : ℤ,
      ψ (((c : ℂ) + (d : ℂ) * omega3) / eisLam) = 1)
    (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : IsCoprime (Ideal.span {a}) (Ideal.span {b}))
    [Fintype (O ⧸ Ideal.span {a} * Ideal.span {b})]
    [Fintype (O ⧸ Ideal.span {a})]
    [Fintype (O ⧸ Ideal.span {b})]
    (χa : MulChar (O ⧸ Ideal.span {a}) ℂ)
    (χb : MulChar (O ⧸ Ideal.span {b}) ℂ) :
    ∑ x : O ⧸ Ideal.span {a} * Ideal.span {b},
      χa (Ideal.Quotient.factor
        (Ideal.mul_le_left : Ideal.span {a} * Ideal.span {b} ≤ Ideal.span {a}) x) *
      χb (Ideal.Quotient.factor
        (Ideal.mul_le_right : Ideal.span {a} * Ideal.span {b} ≤ Ideal.span {b}) x) *
      eisTraceProdChar ψ hperiod a b ha hb x =
      χa (Ideal.Quotient.mk (Ideal.span {a}) b) *
      χb (Ideal.Quotient.mk (Ideal.span {b}) a) *
      gaussSum χa (eisTraceModChar ψ hperiod a ha) *
      gaussSum χb (eisTraceModChar ψ hperiod b hb) := by
  simpa only [eisTraceProdChar, eisTraceModChar] using
    by
        have ha := (eisEmbedding_ne_zero ha)
        have hb := (eisEmbedding_ne_zero hb)
        have hlam := eisLam_ne_zero
        have hbase := (eisPeriod ψ hperiod)
        obtain ⟨u, v, hbez⟩ := bezout_of_principal_coprime hcop
        let e := Ideal.quotientMulEquivQuotientProd (Ideal.span {a})
          (Ideal.span {b}) (principal_coprime_of_bezout hbez)
        have h := gauss_sum_ideal_crt _ _
          (principal_coprime_of_bezout hbez) χa χb
          (traceProdChar eisEmbedding ψ eisLam a b ha hb hlam hbase)
        rw [show leftAddChar (Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b}) (principal_coprime_of_bezout hbez)) (traceProdChar eisEmbedding ψ eisLam a b ha hb hlam hbase) = (traceModChar eisEmbedding ψ eisLam a ha hlam hbase).mulShift (Ideal.Quotient.mk (Ideal.span {a}) v) by
            ext z
            refine Quotient.inductionOn' z ?_
            intro x
            change traceProdChar eisEmbedding ψ eisLam a b ha hb hlam hbase
                ((Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b})
                  (principal_coprime_of_bezout hbez)).symm
                  (Ideal.Quotient.mk (Ideal.span {a}) x, 0)) =
              (traceModChar eisEmbedding ψ eisLam a ha hlam hbase).mulShift
                (Ideal.Quotient.mk (Ideal.span {a}) v)
                (Ideal.Quotient.mk (Ideal.span {a}) x)
            rw [show (Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b}) (principal_coprime_of_bezout hbez)).symm (Ideal.Quotient.mk (Ideal.span {a}) x, 0) = Ideal.Quotient.mk (Ideal.span {a} * Ideal.span {b}) (x * v * b) by
                let I : Ideal OAI.EisensteinEmbedding.O := Ideal.span {a}
                let J : Ideal OAI.EisensteinEmbedding.O := Ideal.span {b}
                let e := Ideal.quotientMulEquivQuotientProd I J
                  (principal_coprime_of_bezout hbez)
                apply e.injective
                apply Prod.ext
                · rw [e.apply_symm_apply]
                  apply Ideal.Quotient.eq.mpr
                  rw [Ideal.mem_span_singleton]
                  refine ⟨x * u, ?_⟩
                  grind
                · rw [e.apply_symm_apply]
                  simp only [e, Ideal.quotientMulEquivQuotientProd_snd,
                    Ideal.Quotient.factor_mk]
                  symm
                  apply (Ideal.Quotient.eq_zero_iff_mem).mpr
                  exact Ideal.mem_span_singleton.mpr ⟨x * v, by ring⟩]
            simp only [traceProdChar_mk, AddChar.mulShift_apply, ← map_mul,
              traceModChar_mk]
            grind,
            show rightAddChar (Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b}) (principal_coprime_of_bezout hbez)) (traceProdChar eisEmbedding ψ eisLam a b ha hb hlam hbase) = (traceModChar eisEmbedding ψ eisLam b hb hlam hbase).mulShift (Ideal.Quotient.mk (Ideal.span {b}) u) by
                ext z
                refine Quotient.inductionOn' z ?_
                intro y
                change traceProdChar eisEmbedding ψ eisLam a b ha hb hlam hbase
                    ((Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b})
                      (principal_coprime_of_bezout hbez)).symm
                      (0, Ideal.Quotient.mk (Ideal.span {b}) y)) =
                  (traceModChar eisEmbedding ψ eisLam b hb hlam hbase).mulShift
                    (Ideal.Quotient.mk (Ideal.span {b}) u)
                    (Ideal.Quotient.mk (Ideal.span {b}) y)
                rw [show (Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b}) (principal_coprime_of_bezout hbez)).symm (0, Ideal.Quotient.mk (Ideal.span {b}) y) = Ideal.Quotient.mk (Ideal.span {a} * Ideal.span {b}) (y * u * a) by
                    let I : Ideal OAI.EisensteinEmbedding.O := Ideal.span {a}
                    let J : Ideal OAI.EisensteinEmbedding.O := Ideal.span {b}
                    let e := Ideal.quotientMulEquivQuotientProd I J
                      (principal_coprime_of_bezout hbez)
                    apply e.injective
                    apply Prod.ext
                    · rw [e.apply_symm_apply]
                      simp only [e, Ideal.quotientMulEquivQuotientProd_fst,
                        Ideal.Quotient.factor_mk]
                      symm
                      apply (Ideal.Quotient.eq_zero_iff_mem).mpr
                      exact Ideal.mem_span_singleton.mpr ⟨y * u, by ring⟩
                    · rw [e.apply_symm_apply]
                      apply Ideal.Quotient.eq.mpr
                      rw [Ideal.mem_span_singleton]
                      refine ⟨y * v, ?_⟩
                      grind]
                simp only [traceProdChar_mk, AddChar.mulShift_apply, ← map_mul,
                  traceModChar_mk]
                grind,
            gauss_shift_bezout_left hbez χa _,
            gauss_shift_bezout_right hbez χb _] at h
        grind

end

theorem finite_quotient_span {a : O} (ha : a ≠ 0) :
    Finite (O ⧸ Ideal.span {a}) := by
  apply Ring.HasFiniteQuotients.finiteQuotient
  intro h
  exact ha (Ideal.span_singleton_eq_bot.mp h)

theorem finite_quotient_product {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) :
    Finite (O ⧸ Ideal.span {a} * Ideal.span {b}) := by
  apply Ring.HasFiniteQuotients.finiteQuotient
  intro h
  exact mul_ne_zero ha hb (Ideal.span_singleton_eq_bot.mp (by
        simpa  using h))

end ConcreteTraceCRT

namespace ConcreteBreveE

open EisensteinEmbedding ConcreteTraceCRT

theorem breveE_period_coordinates :
    ∀ c d : ℤ,
      ShortDraftTrace.breveE
        ((c + d * omega3) / eisLam) = 1 := by
  intro c d
  apply OAI.ShortDraftTrace.trace_character_period OAI.ShortDraftTrace.ω₃
  · rw [OAI.ShortDraftTrace.omega_sq]; ring
  · exact OAI.ShortDraftTrace.omega_conj

end ConcreteBreveE

namespace ActualEisensteinCubic

theorem eisEmbedding_conjO (x) :
    ConcreteTraceCRT.eisEmbedding (conjO x) =
      star (ConcreteTraceCRT.eisEmbedding x) := by
  let ι := ConcreteTraceCRT.eisEmbedding
  let z := ι omega
  have hz3 : z ^ 3 = 1 := by
    rw [← map_pow, omega_primitive.pow_eq_one, map_one]
  have hx := congrArg (fun f : O →+* ℂ => f x) (show ι.comp conjO.toRingHom = (starRingEnd ℂ).comp ι by
      apply RingHom.toIntAlgHom_injective
      apply (IsCyclotomicExtension.zeta_spec 3 ℚ K).integralPowerBasis.algHom_ext
      rw [(IsCyclotomicExtension.zeta_spec 3 ℚ K).integralPowerBasis_gen]
      change ι (conjO omega) = star (ι omega)
      rw [conjO_omega, map_pow]
      exact (show star z = z ^ 2 by
          apply mul_left_cancel₀ (show z ≠ 0 by grind)
          calc
            z * star z = 1 := by rw [← starRingEnd_apply, Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hz3 (by decide)]; norm_num
            _ = z * z ^ 2 := by grind).symm)
  exact hx

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

theorem cubicGauss_normalized_cube_eis (p) (hP : P = Ideal.span {p})
    (hprimary : lambda ^ 2 ∣ p - 1)
    (ψ : AddChar (O ⧸ P) ℂ) (hψ : ψ.IsPrimitive) :
    (gaussSum ((cubicChar P hgood).ringHomComp ConcreteTraceCRT.eisEmbedding) ψ /
      ‖ConcreteTraceCRT.eisEmbedding p‖) ^ 3 =
      - ConcreteTraceCRT.eisEmbedding p /
        ‖ConcreteTraceCRT.eisEmbedding p‖ := by
  let z := ConcreteTraceCRT.eisEmbedding p
  let g := gaussSum ((cubicChar P hgood).ringHomComp
    ConcreteTraceCRT.eisEmbedding) ψ
  have hnormO := primary_generator_mul_conj_eq_card P hgood p hP hprimary
  have hnormC := congrArg ConcreteTraceCRT.eisEmbedding hnormO
  rw [map_mul, eisEmbedding_conjO, map_natCast] at hnormC
  have hq : (Nat.card (O ⧸ P) : ℂ) = (‖z‖ : ℂ) ^ 2 := by
    simpa only [z, ← starRingEnd_apply, Complex.mul_conj'] using hnormC.symm
  have hqne : (Nat.card (O ⧸ P) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have hn0 : (‖z‖ : ℂ) ≠ 0 := by
    grind
  have hg : g ^ 3 = -z * (Nat.card (O ⧸ P) : ℂ) :=
    by
        have hι := ConcreteTraceCRT.eisEmbedding_injective
        classical
        let : Field (O ⧸ P) := Ideal.Quotient.field P
        let : Fintype (O ⧸ P) := Fintype.ofFinite _
        let χ := cubicChar P hgood
        let ξ := χ.ringHomComp ConcreteTraceCRT.eisEmbedding
        have hχ3 : χ ^ 3 = 1 := cubicChar_pow_three P hgood
        have hχne : χ ≠ 1 := cubicChar_ne_one P hgood
        have hξne : ξ ≠ 1 := (MulChar.ringHomComp_ne_one_iff hι).mpr hχne
        have hχinv : χ⁻¹ = χ ^ 2 := by
          apply inv_eq_iff_mul_eq_one.mpr
          simpa only [pow_succ, mul_comm] using hχ3
        have hξinv : ξ⁻¹ = ξ ^ 2 := by
          rw [MulChar.ringHomComp_inv, MulChar.ringHomComp_pow, hχinv]
        have hχneg : χ (-1) = 1 :=
          MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) hχ3
        have hξneg : ξ (-1) = 1 := by
          change ConcreteTraceCRT.eisEmbedding _ = 1
          rw [hχneg, map_one]
        have hJ : jacobiSum ξ ξ = - ConcreteTraceCRT.eisEmbedding p := by
          rw [jacobiSum_ringHomComp, cubicJacobi_eq_neg_primary_generator_of_principal P hgood p hP hprimary,
            map_neg]
        calc
          _ = gaussSum ξ ψ * gaussSum ξ ψ * gaussSum ξ ψ := by ring
          _ = gaussSum ξ⁻¹ ψ * jacobiSum ξ ξ * gaussSum ξ ψ := by rw [show gaussSum ξ⁻¹ ψ * jacobiSum ξ ξ = gaussSum ξ ψ * gaussSum ξ ψ by
              simpa only [show ξ * ξ = ξ⁻¹ by rw [hξinv, pow_two]] using jacobiSum_mul_nontrivial (show ξ * ξ ≠ 1 by
                  rw [show ξ * ξ = (χ * χ).ringHomComp ConcreteTraceCRT.eisEmbedding by
                    exact (MulChar.ringHomComp_mul χ χ ConcreteTraceCRT.eisEmbedding).symm]
                  exact (MulChar.ringHomComp_ne_one_iff hι).mpr (by
                      intro h
                      have hd : orderOf χ ∣ 2 := by
                        rw [← pow_two] at h
                        exact orderOf_dvd_of_pow_eq_one h
                      rw [cubicChar_order P hgood] at hd
                      norm_num at hd)) ψ]
          _ = gaussSum ξ ψ * gaussSum ξ⁻¹ ψ * jacobiSum ξ ξ := by ring
          _ = _ := by rw [show gaussSum ξ ψ * gaussSum ξ⁻¹ ψ = (Nat.card (O ⧸ P) : ℂ) by
              have h := gaussSum_mul_gaussSum_eq_card hξne hψ
              have hshift := mul_gaussSum_inv_eq_gaussSum ξ⁻¹ ψ
              rw [show ξ⁻¹ (-1) = 1 by rw [MulChar.inv_apply_eq_inv', hξneg, inv_one], one_mul] at hshift
              rw [hshift] at h
              simpa only [Nat.card_eq_fintype_card] using h, hJ]; ring
  grind

noncomputable def canonicalSextic : MulChar (O ⧸ P) ℂ :=
  (sexticChar P hgood).ringHomComp ConcreteTraceCRT.eisEmbedding

theorem canonicalSextic_pow_six : canonicalSextic P hgood ^ 6 = 1 := by
  change (sexticChar P hgood).ringHomComp ConcreteTraceCRT.eisEmbedding ^ 6 = 1
  rw [MulChar.ringHomComp_pow, (sexticChar_powers P hgood).2.2,
    MulChar.ringHomComp_one]

variable (hchar : ringChar (O ⧸ P) ≠ 2)
include hchar

theorem canonicalSextic_pow_ne_one
    {j } (hj0 : j ≠ 0) (hj6 : j < 6) :
    canonicalSextic P hgood ^ j ≠ 1 := by
  change (sexticChar P hgood).ringHomComp ConcreteTraceCRT.eisEmbedding ^ j ≠ 1
  rw [MulChar.ringHomComp_pow]
  apply (MulChar.ringHomComp_ne_one_iff
    ConcreteTraceCRT.eisEmbedding_injective).2
  apply pow_ne_one_of_lt_orderOf hj0
  rwa [sexticChar_order P hgood hchar]

variable (ψ : AddChar (O ⧸ P) ℂ) (hψ : ψ ≠ 1) (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P)
include hψ

theorem canonical_A5_jfour :
    let χ := canonicalSextic P hgood
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      ∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, (χ ^ 4) t * ψ (-(h * t))) *
        (χ⁻¹ ^ 2) (σ * h) *
        ψ (ε * x * h⁻¹) =
      (χ⁻¹ ^ 2) σ *
      ((Nat.card (O ⧸ P) : ℂ)⁻¹ *
        gaussSum (χ ^ 4) (ψ.mulShift (-1)) *
        if ε * x = 0 then (Fintype.card (O ⧸ P)ˣ : ℂ) else -1) := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let χ := canonicalSextic P hgood
  dsimp
  rw [show ∑ h : (O ⧸ P)ˣ, (∑ t : O ⧸ P, (χ ^ 4) t * ψ _) * (χ⁻¹ ^ 2) (σ * h) * ψ _ = (χ⁻¹ ^ 2) σ * gaussSum (χ ^ 4) (ψ.mulShift (-1)) * ∑ h : (O ⧸ P)ˣ, (χ⁻¹ ^ 4 * χ⁻¹ ^ 2) h * ψ _ by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [ShortDraftLocal.nontrivial_fourier_coefficient (χ ^ 4) ψ (by grind [canonicalSextic_pow_ne_one]) h,
        map_mul]
      simp only [inv_pow, MulChar.mul_apply]
      ring, ShortDraftLocal.sextic_fourth_mask χ ψ (canonicalSextic_pow_six P hgood) hψ (ε * x)]
  ring

theorem canonical_A5_jzero_active :
    let χ := canonicalSextic P hgood
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      ∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, (χ ^ 0) t * ψ (-(h * t))) *
        (χ⁻¹ ^ 2) (σ * h) *
        ψ (ε * x * h⁻¹) =
      - (χ⁻¹ ^ 2) σ *
      ((Nat.card (O ⧸ P) : ℂ)⁻¹ *
        ((χ ^ 2)⁻¹ ε * gaussSum (χ ^ 2) ψ * (χ ^ 2)⁻¹ x)) := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let χ := canonicalSextic P hgood
  dsimp
  rw [show ∑ h : (O ⧸ P)ˣ, (∑ t : O ⧸ P, (χ ^ 0) t * ψ _) * (χ⁻¹ ^ 2) (σ * h) * ψ _ = - (χ⁻¹ ^ 2) σ * ∑ h : (O ⧸ P)ˣ, (χ⁻¹ ^ 2) h * ψ _ by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [pow_zero, ShortDraftLocal.trivial_fourier_coefficient ψ hψ h,
        ite_eq_right (Units.ne_zero h), map_mul]
      ring, ShortDraftLocal.active_zero_local_row χ ψ (by grind [canonicalSextic_pow_ne_one]) ε x]
  ring

end ActualEisensteinCubic

namespace PrimitiveTrace

open EisensteinEmbedding ConcreteTraceCRT

open scoped ComplexConjugate

private theorem phase_integer {z }
    (hz : ShortDraftTrace.breveE (z / eisLam) = 1) :
    ∃ n : ℤ, z / eisLam + conj (z / eisLam) = n := by
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz
        refine ⟨n, ?_⟩
        have hnonzero : 2 * Real.pi * Complex.I ≠ 0 := by
          simp
        grind

theorem omega_conj : conj omega3 = omega3 ^ 2 := by
  rw [show omega3 ^ 2 = -omega3 - 1 by linear_combination omega3_sq]
  unfold omega3
  simp only [map_div₀, map_add, map_neg, map_one, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

section
variable (z : ℂ)

theorem reconstruction :
    z = z / eisLam + conj (z / eisLam) +
      (omega3 * z / eisLam + conj (omega3 * z / eisLam)) +
      (z / eisLam + conj (z / eisLam)) * omega3 := by
  have hquad := omega3_sq
  have hl : eisLam ≠ 0 := eisLam_ne_zero
  simp only [map_div₀, map_mul, omega_conj, show conj eisLam = -eisLam by
      simp only [eisLam, map_add, map_one, map_mul, map_ofNat, omega_conj]
      grind, div_neg]
  dsimp [eisLam] at *
  grind

theorem in_coordinate_lattice_of_two_phases
    (hz : ShortDraftTrace.breveE (z / eisLam) = 1)
    (hwz : ShortDraftTrace.breveE (omega3 * z / eisLam) = 1) :
    z ∈ coordinateSubring := by
  obtain ⟨b, hb⟩ := phase_integer hz
  obtain ⟨c, hc⟩ := phase_integer hwz
  refine ⟨b + c, b, ?_⟩
  grind [reconstruction]

end

theorem eisTraceModChar_breveE_primitive
    (P : Ideal O) [P.IsMaximal] (p)
    (hP : P = Ideal.span {p}) (hp : p ≠ 0) :
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp).IsPrimitive := by
  have : (Ideal.span {p}).IsMaximal := hP ▸ inferInstance
  let : Field (O ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  exact AddChar.IsPrimitive.of_ne_one
    (by
        intro hψ
        let ι := eisEmbedding
        let z : ℂ := (ι p)⁻¹
        have hpι : ι p ≠ 0 := eisEmbedding_ne_zero hp
        have hbase1 : ∀ x : O,
            ShortDraftTrace.breveE (ι x / (ι p * eisLam)) = 1 := by
          intro x
          simpa only [eisTraceModChar, IdealGaussCRT.traceModChar_mk,
            AddChar.one_apply] using congrArg
                  (fun f : AddChar (O ⧸ Ideal.span {p}) ℂ =>
                    f (Ideal.Quotient.mk (Ideal.span {p}) x)) hψ
        obtain ⟨q, hq⟩ := toCoordinateSubring_surjective ⟨z, in_coordinate_lattice_of_two_phases z (by
                convert hbase1 1 using 1
                grind) (by
                convert hbase1 pb.gen using 1
                · rw [show ι pb.gen = omega3 from embedding_gen omega3 omega3_sq]
                  grind)⟩
        have hιq : ι q = z := congrArg Subtype.val hq
        exact (inferInstance : P.IsMaximal).ne_top (by
            rw [hP]
            exact Ideal.span_singleton_eq_top.mpr (isUnit_iff_dvd_one.mpr ⟨q, (show p * q = 1 by
                    apply eisEmbedding_injective
                    grind).symm⟩)))

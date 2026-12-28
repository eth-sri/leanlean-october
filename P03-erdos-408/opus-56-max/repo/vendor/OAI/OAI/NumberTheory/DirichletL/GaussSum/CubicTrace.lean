module

public import OAI.NumberTheory.DirichletL.PrimeRows.ActiveGaussFactorization

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField

namespace ActualEisensteinCubic

theorem cubicChar_reduce_ne_one (P Q : Ideal O) [P.IsMaximal] [Q.IsMaximal]
    (hPgood : lambda ∉ P) (hQgood : lambda ∉ Q) :
    (cubicChar P hPgood).ringHomComp (Ideal.Quotient.mk Q) ≠ 1 := by
  intro hred
  apply cubicChar_ne_one P hPgood
  apply MulChar.ext
  intro u
  apply cubic_roots_reduce_injective Q hQgood
  · rw [← (cubicChar P hPgood).pow_apply_coe, cubicChar_pow_three]
    exact MulChar.one_apply_coe u
  · simp
  · simpa  using congrArg (fun χ => χ u) hred

theorem cubicGauss_cube_of_nontrivial {E } [Field E] (ι : O →+* E)
    (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)
    (p) (hP : P = Ideal.span {p}) (hprimary : lambda ^ 2 ∣ p - 1)
    (hξ : (cubicChar P hgood).ringHomComp ι ≠ 1)
    (ψ : AddChar (O ⧸ P) E) (hψ : ψ.IsPrimitive) :
    gaussSum ((cubicChar P hgood).ringHomComp ι) ψ ^ 3 =
      - ι p * (Nat.card (O ⧸ P) : E) := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let χ := cubicChar P hgood
  let ξ := χ.ringHomComp ι
  have hξ3 : ξ ^ 3 = 1 := by
    rw [MulChar.ringHomComp_pow, cubicChar_pow_three, MulChar.ringHomComp_one]
  have hξ2 : ξ * ξ ≠ 1 := by
    intro h2
    apply hξ
    calc
      ξ = ξ * (ξ * ξ) := by grind
      _ = _ := by rw [pow_succ, pow_two]; ac_rfl
      _ = 1 := hξ3
  have hξneg : ξ _ = 1 :=
    MulChar.val_neg_one_eq_one_of_odd_order (by decide) hξ3
  have hgs : gaussSum ξ ψ * gaussSum ξ⁻¹ ψ = Nat.card (O ⧸ P) := by
    have h := gaussSum_mul_gaussSum_eq_card hξ hψ
    have hshift := mul_gaussSum_inv_eq_gaussSum ξ⁻¹ ψ
    rw [show ξ⁻¹ (-1) = 1 by rw [MulChar.inv_apply_eq_inv', hξneg, inv_one], one_mul] at hshift
    rw [hshift] at h
    simpa  using h
  have hJ : jacobiSum ξ ξ = - ι p := by
    rw [jacobiSum_ringHomComp, cubicJacobi_eq_neg_primary_generator_of_principal P hgood p hP hprimary, map_neg]
  have hgj : gaussSum ξ⁻¹ ψ * jacobiSum ξ ξ = gaussSum ξ ψ * gaussSum ξ ψ := by
    simpa only [show ξ * ξ = ξ⁻¹ by rw [show ξ⁻¹ = ξ ^ 2 by
        apply inv_eq_iff_mul_eq_one.mpr
        simpa only [pow_succ, mul_comm] using hξ3, pow_two]] using jacobiSum_mul_nontrivial hξ2 ψ
  grind

end ActualEisensteinCubic

namespace CubicFrobenius

variable (F F' : Type*)

theorem card_cast_ne_zero [Field F] [Fintype F]
    [Field F'] [Fintype F'] (hchar : ringChar F' ≠ ringChar F) :
    (Fintype.card F : F') ≠ 0 := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  rw [hcard, Nat.cast_pow]
  apply pow_ne_zero
  intro hz
  have hd := (CharP.cast_eq_zero_iff F' (ringChar F') (ringChar F)).mp hz
  exact hchar ((Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F' _) hp).mp hd)

theorem gauss_cube_residue_relation (E) [Field F] [Fintype F]
    [Field F'] [Fintype F'] [Field E] [Algebra F' E]
    (hchar : ringChar F' ≠ ringChar F)
    (χ : MulChar F F') (hχ : χ ≠ 1) (ψ : AddChar F E) (hψ : ψ.IsPrimitive)
    (a) (m) (hm : Fintype.card F' = 3 * m + 1)
    (hcube : gaussSum (χ.ringHomComp (algebraMap F' E)) ψ ^ 3 = algebraMap F' E a) :
    χ (Fintype.card F' : F) * a ^ m = 1 := by
  let ξ := χ.ringHomComp (algebraMap F' E)
  have hξ : ξ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (algebraMap F' E).injective).mpr hχ
  have hcard : (Fintype.card F : E) ≠ 0 := by
    rw [← map_natCast (algebraMap F' E)]
    exact (map_ne_zero (algebraMap F' E)).mpr (card_cast_ne_zero F F' hchar)
  have hg : gaussSum ξ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial hcard hξ hψ
  have hq : (Fintype.card F' : F) ≠ 0 := card_cast_ne_zero F' F hchar.symm
  let u : Fˣ := (isUnit_iff_ne_zero.mpr hq).unit
  have hu : (u : F) = Fintype.card F' := (isUnit_iff_ne_zero.mpr hq).unit_spec
  have hshift := gaussSum_mulShift ξ ψ u
  rw [hu, ← show gaussSum (χ.ringHomComp (algebraMap F' E)) ψ ^ Fintype.card F' = gaussSum (χ.ringHomComp (algebraMap F' E)) (ψ.mulShift (Fintype.card F' : F)) by
      obtain ⟨n, hp, hcard⟩ := FiniteField.card F' (ringChar F')
      have hchar := Algebra.ringChar_eq F' E
      let : Fact (ringChar E).Prime := ⟨hchar ▸ hp⟩
      have hcardE : Fintype.card F' = ringChar E ^ (n : ℕ) := by grind
      unfold gaussSum
      rw [hcardE, sum_pow_char_pow]
      apply Finset.sum_congr rfl
      intro x hx
      rw [mul_pow, ← hcardE]
      change algebraMap F' E (χ x) ^ Fintype.card F' * ψ x ^ Fintype.card F' = _
      rw [← map_pow, FiniteField.pow_card, ← AddChar.mulShift_spec']
      rfl] at hshift
  have hp : gaussSum ξ ψ ^ Fintype.card F' =
      algebraMap F' E (a ^ m) * gaussSum ξ ψ := by
    rw [hm, pow_succ, pow_mul, hcube, map_pow]
  rw [hp] at hshift
  apply (algebraMap F' E).injective
  simpa only [ξ, map_mul, map_one, MulChar.ringHomComp_apply] using show ξ (Fintype.card F') * algebraMap F' E (a ^ m) = 1 by grind

end CubicFrobenius

namespace ActualEisensteinCubic

variable (P Q : Ideal O) [P.IsMaximal] [Q.IsMaximal] (hPgood : lambda ∉ P) (hQgood : lambda ∉ Q) (hchar : ringChar (O ⧸ Q) ≠ ringChar (O ⧸ P)) (p : O)
include hchar

theorem cubic_primary_frobenius_relation (hP : P = Ideal.span {p}) (hprimary : lambda ^ 2 ∣ p - 1) :
    cubicChar P hPgood (Nat.card (O ⧸ Q)) *
      cubicChar Q hQgood (Ideal.Quotient.mk Q (p * Nat.card (O ⧸ P))) = 1 := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Field (O ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let : Fintype (O ⧸ Q) := Fintype.ofFinite _
  let ψ := AddChar.FiniteField.primitiveChar (O ⧸ P) (O ⧸ Q) hchar
  let E := CyclotomicField ψ.n (O ⧸ Q)
  let η : O ⧸ Q →+* E := algebraMap (O ⧸ Q) E
  let χ := (cubicChar P hPgood).ringHomComp (Ideal.Quotient.mk Q)
  let a : O ⧸ Q := - Ideal.Quotient.mk Q p * (Fintype.card (O ⧸ P) : O ⧸ Q)
  let m := (Fintype.card (O ⧸ Q) - 1) / 3
  have hqdiv : 3 ∣ Fintype.card (O ⧸ Q) - 1 := by
    simpa only [Nat.card_eq_fintype_card] using card_sub_one_div_three Q hQgood
  have hqpos : 0 < Fintype.card (O ⧸ Q) := Fintype.card_pos
  have hrel := CubicFrobenius.gauss_cube_residue_relation _ _ E
    hchar χ (cubicChar_reduce_ne_one P Q hPgood hQgood) ψ.char ψ.prim a m (by omega) (show gaussSum (χ.ringHomComp η) ψ.char ^ 3 = η a by
        convert show gaussSum ((cubicChar P hPgood).ringHomComp (η.comp (Ideal.Quotient.mk Q))) ψ.char ^ 3 = - η (Ideal.Quotient.mk Q p) * (Nat.card (O ⧸ P) : E) by
            apply cubicGauss_cube_of_nontrivial _ P hPgood p hP hprimary _ ψ.char ψ.prim
            exact (MulChar.ringHomComp_ne_one_iff η.injective).mpr
                  (cubicChar_reduce_ne_one P Q hPgood hQgood) using 1
        · rfl
        · simp only [a, map_mul, map_neg, map_natCast, Nat.card_eq_fintype_card])
  have heuler := cubicChar_reduce Q hQgood
    (Ideal.Quotient.mk Q (-p * Nat.card (O ⧸ P)))
  rw [← show Ideal.Quotient.mk Q (cubicChar Q hQgood (Ideal.Quotient.mk Q (-p * (Nat.card (O ⧸ P) : O)))) = a ^ m by simpa only [a, m, map_mul, map_neg, map_natCast, Nat.card_eq_fintype_card] using heuler] at hrel
  change Ideal.Quotient.mk Q (cubicChar P hPgood (Fintype.card (O ⧸ Q))) *
    Ideal.Quotient.mk Q (cubicChar Q hQgood
      (Ideal.Quotient.mk Q (-p * Nat.card (O ⧸ P)))) = 1 at hrel
  have hprod : cubicChar P hPgood (Fintype.card (O ⧸ Q)) *
      cubicChar Q hQgood (Ideal.Quotient.mk Q (-p * Nat.card (O ⧸ P))) = 1 := by
    apply cubic_roots_reduce_injective Q hQgood
    · rw [mul_pow, show cubicChar P hPgood (Fintype.card (O ⧸ Q)) ^ 3 = 1 by
        rw [← MulChar.pow_apply' _ (by decide), cubicChar_pow_three]
        exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (CubicFrobenius.card_cast_ne_zero _ _ hchar.symm)), show cubicChar Q hQgood (Ideal.Quotient.mk Q (-p * Nat.card (O ⧸ P))) ^ 3 = 1 by
        rw [← MulChar.pow_apply' _ (by decide), cubicChar_pow_three]
        exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (by
            intro hz
            rw [hz, MulChar.map_zero, map_zero, mul_zero] at hrel
            exact zero_ne_one hrel)), mul_one]
    · simp
    · simpa  using hrel
  rw [show Ideal.Quotient.mk Q (-p * Nat.card (O ⧸ P)) = -1 * Ideal.Quotient.mk Q (p * Nat.card (O ⧸ P)) by
      simp only [map_mul, map_neg, map_natCast]
      ring, map_mul, MulChar.val_neg_one_eq_one_of_odd_order (by decide) (cubicChar_pow_three Q hQgood), one_mul] at hprod
  simpa  using hprod

theorem cubic_reciprocity_distinct_residue_char (q) (hP : P = Ideal.span {p}) (hQ : Q = Ideal.span {q})
    (hpprimary : lambda ^ 2 ∣ p - 1) (hqprimary : lambda ^ 2 ∣ q - 1) :
    cubicChar P hPgood (Ideal.Quotient.mk P q) =
      cubicChar Q hQgood (Ideal.Quotient.mk Q p) := by
  have hPQ := cubic_primary_frobenius_relation P Q hPgood hQgood hchar p hP hpprimary
  have hQP := cubic_primary_frobenius_relation Q P hQgood hPgood hchar.symm q hQ hqprimary
  simp only [map_mul, map_natCast] at hPQ hQP
  grind

end ActualEisensteinCubic

namespace GaussGeneratorTransport

abbrev O := ActualEisensteinCubic.O

open EisensteinSchwartzPoisson FiniteGaussPhase

section
variable (u : Oˣ)

theorem norm_eisEmbedding_unit : ‖eisEmbedding (u : O)‖ = 1 := by
  have h := eisEmbedding_norm_sq_eq_absNorm_span u
  rw [Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top, Nat.cast_one] at h
  nlinarith [norm_nonneg (eisEmbedding u)]

@[simp] theorem norm_eisEmbedding_unit_mul (a : O) :
    ‖eisEmbedding ((u : O) * a)‖ = ‖eisEmbedding a‖ := by
  rw [map_mul, norm_mul, norm_eisEmbedding_unit, one_mul]

end

section
variable {ι : Type*} [Fintype ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]

theorem finiteSexticRow_unit_mul_star
    (hgood : ∀ i, lambda ∉ P i) (j) (u : Oˣ) :
    finiteSexticRow P hgood j u * star (finiteSexticRow P hgood j u) = 1 := by
  unfold finiteSexticRow
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [MulChar.star_apply', ← MulChar.mul_apply, mul_inv_cancel]
  exact MulChar.one_apply (u.isUnit.map (Ideal.Quotient.mk (P i)))

def principalNormalizedGauss
    (hcop : Pairwise (Function.onFun IsCoprime P))
    (hgood : ∀ i, lambda ∉ P i) (j : ι → ℕ)
    (c : O) (hc : Ideal.span {c} = ∏ i, P i) (hc0 : c ≠ 0) : ℂ := by
  letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
  letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  exact (∑ r : O ⧸ Ideal.span {c}, principalSexticRow P hcop hgood j c hc r *
    eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates c hc0 r) /
      (‖eisEmbedding c‖ : ℂ)

end

theorem canonicalNormalizedGauss_eq_principal {ι } [Fintype ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P))
    (hgood : ∀ i, lambda ∉ P i) (j) :
    canonicalNormalizedGauss P hcop hgood j =
      principalNormalizedGauss P hcop hgood j (finitePrimeModulus P)
        (span_finitePrimeModulus P) (finitePrimeModulus_ne_zero P) := rfl

section
variable {ι : Type*} [Fintype ι]

theorem principalNormalizedGauss_unit_change
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P))
    (hgood : ∀ i, lambda ∉ P i) (j)
    (c n) (hc : Ideal.span {c} = ∏ i, P i) (hn : Ideal.span {n} = ∏ i, P i)
    (hc0 : c ≠ 0) (hn0 : n ≠ 0) (u : Oˣ) (hcn : c = (u : O) * n) :
    principalNormalizedGauss P hcop hgood j c hc hc0 =
      finiteSexticRow P hgood j (u : O) *
        principalNormalizedGauss P hcop hgood j n hn hn0 := by
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let : Finite (O ⧸ Ideal.span {n}) := finite_quotient_span hn0
  let : Fintype (O ⧸ Ideal.span {n}) := Fintype.ofFinite _
  unfold principalNormalizedGauss
  rw [show ∑ r : O ⧸ Ideal.span {c}, principalSexticRow P hcop hgood j c hc r * eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates c hc0 r = finiteSexticRow P hgood j (u : O) * ∑ r : O ⧸ Ideal.span {n}, principalSexticRow P hcop hgood j n hn r * eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates n hn0 r by
      let e₀ := Ideal.quotEquivOfEq (hn.trans hc.symm)
      let ū : (O ⧸ Ideal.span {n})ˣ := Units.map (Ideal.Quotient.mk (Ideal.span {n})).toMonoidHom u
      let e : O ⧸ Ideal.span {n} ≃ O ⧸ Ideal.span {c} := ū.mulLeft.trans e₀.toEquiv
      have he (a : O) : e (Ideal.Quotient.mk (Ideal.span {n}) a) =
          Ideal.Quotient.mk (Ideal.span {c}) (u * a) := by
        change e₀ (Ideal.Quotient.mk (Ideal.span {n}) u *
          Ideal.Quotient.mk (Ideal.span {n}) a) = _
        rw [← map_mul, Ideal.quotEquivOfEq_mk]
      rw [← Equiv.sum_comp e, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [he, principalSexticRow_mk, principalSexticRow_mk, finiteSexticRow_mul]
      have hphase : eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc0
          (Ideal.Quotient.mk (Ideal.span {c}) (u * a)) =
          eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates n hn0
            (Ideal.Quotient.mk (Ideal.span {n}) a) := by
        rw [eisTraceModChar_eq_paperE, eisTraceModChar_eq_paperE, hcn, map_mul, map_mul]
        congr 1
        field_simp [eisEmbedding_ne_zero u.ne_zero]
      grind, hcn, norm_eisEmbedding_unit_mul]
  ring

section
variable (p : ι → O)

theorem principalNormalizedGauss_eq_product (hp : ∀ i, p i ≠ 0)
    [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i}) (j) :
    principalNormalizedGauss (fun i => Ideal.span {p i}) hcop hgood j (∏ i, p i)
      (span_finset_prod Finset.univ p) (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)) =
      canonicalProductGauss p hp hcop hgood j := rfl

theorem exists_modulus_unit :
    ∃ u : Oˣ, finitePrimeModulus (fun i => Ideal.span {p i}) = u * ∏ i, p i := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {∏ i, p i} = Ideal.span {finitePrimeModulus (fun i => Ideal.span {p i})} by rw [span_finitePrimeModulus, span_finset_prod])
  grind

def modulusUnit  :=
  Classical.choose (exists_modulus_unit p)

theorem modulusUnit_spec :
    finitePrimeModulus (fun i => Ideal.span {p i}) = modulusUnit p * ∏ i, p i :=
  Classical.choose_spec (exists_modulus_unit p)

end

end

theorem canonicalNormalizedGauss_frequency_transport {ι } [Fintype ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i}) (j : ι → ℕ) (h : O) :
    canonicalNormalizedGauss (fun i => Ideal.span {p i}) hcop hgood j *
      star (finiteSexticRow (fun i => Ideal.span {p i}) hgood j ((modulusUnit p : O) * h)) =
      canonicalProductGauss p hp hcop hgood j *
        star (finiteSexticRow (fun i => Ideal.span {p i}) hgood j h) := by
  rw [show canonicalNormalizedGauss (fun i => Ideal.span {p i}) hcop hgood j = finiteSexticRow (fun i => Ideal.span {p i}) hgood j (modulusUnit p : O) * canonicalProductGauss p hp hcop hgood j by
      rw [canonicalNormalizedGauss_eq_principal,
        principalNormalizedGauss_unit_change (fun i => Ideal.span {p i}) hcop hgood j
          (finitePrimeModulus (fun i => Ideal.span {p i})) (∏ i, p i)
          (span_finitePrimeModulus _) (span_finset_prod Finset.univ p)
          (finitePrimeModulus_ne_zero _) (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
          (modulusUnit p) (modulusUnit_spec p), principalNormalizedGauss_eq_product],
    finiteSexticRow_mul, star_mul]
  grind [finiteSexticRow_unit_mul_star]

theorem gauss_weighted_radial_sum_transport {ι } [Fintype ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i}) (j : ι → ℕ) (F : ℝ → ℂ) :
    canonicalNormalizedGauss (fun i => Ideal.span {p i}) hcop hgood j *
      ∑' h : O, star (finiteSexticRow (fun i => Ideal.span {p i}) hgood j h) *
        F (‖eisEmbedding h‖ ^ 2) =
      canonicalProductGauss p hp hcop hgood j *
        ∑' h : O, star (finiteSexticRow (fun i => Ideal.span {p i}) hgood j h) *
          F (‖eisEmbedding h‖ ^ 2) := by
  rw [← tsum_mul_left, ← tsum_mul_left]
  calc
    _ = ∑' h : O, canonicalNormalizedGauss (fun i => Ideal.span {p i}) hcop hgood j *
        (star (finiteSexticRow (fun i => Ideal.span {p i}) hgood j
          (modulusUnit p * h)) * F (‖eisEmbedding (modulusUnit p * h)‖ ^ 2)) :=
      ((modulusUnit p).mulLeft.tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro h
      rw [norm_eisEmbedding_unit_mul, ← mul_assoc,
        canonicalNormalizedGauss_frequency_transport p hp hcop hgood j, mul_assoc]

theorem gauss_weighted_finite_radial_sum_transport {ι κ } [Fintype ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i}) (j : ι → ℕ)
    (D) (a : κ → ℂ) (F : κ → ℝ → ℂ) :
    canonicalNormalizedGauss (fun i => Ideal.span {p i}) hcop hgood j *
      ∑ k ∈ D, a k * ∑' h : O,
        star (finiteSexticRow (fun i => Ideal.span {p i}) hgood j h) *
          F k (‖eisEmbedding h‖ ^ 2) =
      canonicalProductGauss p hp hcop hgood j *
        ∑ k ∈ D, a k * ∑' h : O,
          star (finiteSexticRow (fun i => Ideal.span {p i}) hgood j h) *
            F k (‖eisEmbedding h‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = a k * (canonicalNormalizedGauss (fun i => Ideal.span {p i}) hcop hgood j *
        ∑' h : O, star (finiteSexticRow (fun i => Ideal.span {p i}) hgood j h) *
          F k _) := by ring
    _ = _ := by rw [gauss_weighted_radial_sum_transport p hp hcop hgood j]; ring

theorem finitePrimeModulus_norm_eq_product {ι } [Fintype ι] (p : ι → O) :
    ‖eisEmbedding (finitePrimeModulus (fun i => Ideal.span {p i}))‖ =
      ‖eisEmbedding (∏ i, p i)‖ := by
  rw [modulusUnit_spec p, norm_eisEmbedding_unit_mul]

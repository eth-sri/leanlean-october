module

public import OAI.NumberTheory.DirichletL.Foundation

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson QuadraticInitialBound CompletedGauss ConcretePrimeRowBridge

open scoped SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

section
variable {ι : Type*} [Fintype ι]

section
variable (P : ι → Ideal O) [∀ i, (P i).IsMaximal]

theorem canonical_finite_prime_gauss_transform_scalar_of_nontrivial
    (hc : Pairwise (Function.onFun IsCoprime P))
    [Fintype (O ⧸ ∏ i, P i)] [∀ i, Fintype (O ⧸ P i)]
    (hgood : ∀ i, goodLambda ∉ P i)
    (j)
    (hχ : ∀ i, actualSextic (P i) (hgood i) ^ j i ≠ 1)
    (ψ : AddChar (O ⧸ ∏ i, P i) ℂ) (h : O ⧸ ∏ i, P i) :
    ∑ x : O ⧸ ∏ i, P i, finiteSexticQuotientRow P hc hgood j x * ψ (h * x) =
      (finiteSexticQuotientRow P hc hgood j h)⁻¹ *
        ∑ x : O ⧸ ∏ i, P i, finiteSexticQuotientRow P hc hgood j x * ψ x := by
  let (i : ι) : Field (O ⧸ P i) := Ideal.Quotient.field (P i)
  exact IdealGaussCRT.gauss_transform_finite_crt_scalar (fun i => O ⧸ P i)
    (IdealGaussCRT.quotientProdEquivPi P hc)
    (fun i => actualSextic (P i) (hgood i) ^ j i) ψ
    hχ h

section
variable (hcop : Pairwise (Function.onFun IsCoprime P))

theorem canonical_principal_gauss_transform_of_nontrivial
    [Fintype (O ⧸ ∏ i, P i)] [∀ i, Fintype (O ⧸ P i)]
    (hgood : ∀ i, goodLambda ∉ P i)
    (j)
    (hχ : ∀ i, actualSextic (P i) (hgood i) ^ j i ≠ 1)
    (c) (hc : Ideal.span {c} = ∏ i, P i)
    [Fintype (O ⧸ Ideal.span {c})]
    (ψ : AddChar (O ⧸ Ideal.span {c}) ℂ) (h : O ⧸ Ideal.span {c}) :
    ∑ r : O ⧸ Ideal.span {c}, principalSexticRow P hcop hgood j c hc r * ψ (h * r) =
      star (principalSexticRow P hcop hgood j c hc h) *
        ∑ r : O ⧸ Ideal.span {c}, principalSexticRow P hcop hgood j c hc r * ψ r := by
  let e := Ideal.quotEquivOfEq hc
  let row := finiteSexticQuotientRow P hcop hgood j
  let φ : AddChar (O ⧸ ∏ i, P i) ℂ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  change ∑ r : O ⧸ Ideal.span {c}, row _ * ψ _ =
    star (row _) * ∑ r : O ⧸ Ideal.span {c}, row _ * ψ r
  rw [show ∑ r : O ⧸ Ideal.span {c}, row (e r) * ψ (h * r) = ∑ x : O ⧸ ∏ i, P i, row x * φ (e h * x) by
      rw [← Equiv.sum_comp e.toEquiv (fun x => row x * φ (e h * x))]
      apply Finset.sum_congr rfl
      intro r _
      change row (e r) * ψ (h * r) = row (e r) * ψ _
      simp, show ∑ r : O ⧸ Ideal.span {c}, row (e r) * ψ r = ∑ x : O ⧸ ∏ i, P i, row x * φ x by
      rw [← Equiv.sum_comp e.toEquiv (fun x => row x * φ x)]
      apply Finset.sum_congr rfl
      intro r _
      change row _ * ψ r = row _ * ψ _
      simp]
  rw [canonical_finite_prime_gauss_transform_scalar_of_nontrivial P hcop hgood j hχ φ,
    finiteSexticQuotientRow_inv_eq_star P hcop hgood j (e h)]

section
variable (hgood : ∀ i, goodLambda ∉ P i) (j : ι → ℕ) (hχ : ∀ i, actualSextic (P i) (hgood i) ^ j i ≠ 1) (W : 𝓢(ℝ, ℂ)) (scale : ℝ) (hscale : 0 < scale)
include hχ hscale

theorem canonical_radial_poisson_of_nontrivial :
    let c := finitePrimeModulus P
    let hc0 := finitePrimeModulus_ne_zero P
    let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
    let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    let row := principalSexticRow P hcop hgood j c (span_finitePrimeModulus P)
    let ψ := eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc0
    ∑' z : O, finiteSexticRow P hgood j z * W (‖eisEmbedding z‖ ^ 2 / scale) =
      (scale / ‖eisEmbedding c‖ ^ 2) • ∑' h : O,
        star (finiteSexticRow P hgood j h) * (∑ r, row r * ψ r) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  classical
  let c := finitePrimeModulus P
  have hc0 : c ≠ 0 := finitePrimeModulus_ne_zero P
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq (span_finitePrimeModulus P)
  let : Fintype (O ⧸ ∏ i, P i) := Fintype.ofEquiv (O ⧸ Ideal.span {c}) e.toEquiv
  let (i : ι) : Fintype (O ⧸ P i) := Fintype.ofFinite _
  let row := principalSexticRow P hcop hgood j c (span_finitePrimeModulus P)
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc0
  have ht (h : O) :
      ∑ r : O ⧸ Ideal.span {c}, row r * ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r) =
        star (finiteSexticRow P hgood j h) * ∑ r, row r * ψ r := by
    rw [canonical_principal_gauss_transform_of_nontrivial P hcop hgood j hχ c
      (span_finitePrimeModulus P) ψ,
      principalSexticRow_mk P hcop hgood j c (span_finitePrimeModulus P) h]
  have hp := actual_radial_paper_poisson_trace W scale hscale c hc0 row
  change ∑' z : O, row (Ideal.Quotient.mk (Ideal.span {c}) z) *
    W (‖eisEmbedding z‖ ^ 2 / scale) =
      (scale / ‖eisEmbedding c‖ ^ 2 : ℝ) • ∑' h : O,
        (∑ r : O ⧸ Ideal.span {c}, row r *
          ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r)) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) at hp
  simp_rw [ht] at hp
  simpa only [row, principalSexticRow_mk P hcop hgood j c
    (span_finitePrimeModulus P)] using hp

theorem canonical_radial_poisson_normalized_of_nontrivial :
    let c := finitePrimeModulus P
    ∑' z : O, finiteSexticRow P hgood j z * W (‖eisEmbedding z‖ ^ 2 / scale) =
      scale * canonicalNormalizedGauss P hcop hgood j / ‖eisEmbedding c‖ *
        ∑' h : O, star (finiteSexticRow P hgood j h) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  classical
  let c := finitePrimeModulus P
  let G := canonicalGaussSum P hcop hgood j
  let F : O → ℂ := fun h => star (finiteSexticRow P hgood j h) *
    paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2)
  have hp := canonical_radial_poisson_of_nontrivial P hcop hgood j hχ W scale hscale
  change ∑' z : O, finiteSexticRow P hgood j z * W _ =
    (scale / ‖eisEmbedding c‖ ^ 2) • ∑' h : O,
      star (finiteSexticRow P hgood j h) * G *
        paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) at hp
  rw [show ∑' h : O, star (finiteSexticRow P hgood j h) * G * paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) = G * ∑' h : O, F h by
      rw [← tsum_mul_left]
      grind] at hp
  rw [hp]
  change (scale / ‖eisEmbedding c‖ ^ 2 : ℝ) * (G * ∑' h : O, F h) =
    scale * (G / ‖eisEmbedding c‖) / ‖eisEmbedding c‖ *
      ∑' h : O, F h
  have hn : (‖eisEmbedding c‖ : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
      (eisEmbedding_ne_zero (finitePrimeModulus_ne_zero P)))
  push_cast
  field_simp

end

end

end

theorem canonical_polya_vinogradov_of_nontrivial [Nonempty ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P))
    (hg : ∀ i, goodLambda ∉ P i) (j)
    (hχ : ∀ i, actualSextic (P i) (hg i) ^ j i ≠ 1)
    (W) (M) (hM : 0 < M) :
    ‖∑' z : O, finiteSexticRow P hg j z * W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤
      pvControl W * ‖eisEmbedding (finitePrimeModulus P)‖ := by
  let c := finitePrimeModulus P
  let q := ‖eisEmbedding c‖
  have hq := norm_pos_iff.mpr (eisEmbedding_ne_zero (finitePrimeModulus_ne_zero P))
  let t := M / q ^ 2
  have ht : 0 < t := by positivity
  let F : O → ℂ := fun h => star (finiteSexticRow P hg j h) *
    paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)
  have hF (h : O) : ‖F h‖ ≤ ‖paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)‖ := by
    dsimp only [F]
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (finiteSexticRow_norm_le_one P hg j h)
  have hs := paperRadialFourier_lattice_summable_norm W t ht
  have hFs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hs
  rw [canonical_radial_poisson_normalized_of_nontrivial P hcop hg j hχ W M hM]
  have hargs (h : O) : M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2 =
      t * ‖eisEmbedding h‖ ^ 2 := by ring
  change ‖ M * canonicalNormalizedGauss P hcop hg j / q *
    ∑' h : O, star (finiteSexticRow P hg j h) *
      paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2)‖ ≤ _
  simp_rw [hargs]
  change ‖ M * canonicalNormalizedGauss P hcop hg j / q * ∑' h : O, F h‖ ≤ _
  rw [norm_mul, norm_div, norm_mul, show ‖canonicalNormalizedGauss P hcop hg j‖ = 1 by
      change ‖canonicalGaussSum P hcop hg j /
        (‖eisEmbedding (finitePrimeModulus P)‖)‖ = 1
      rw [norm_div,
        show ‖canonicalGaussSum P hcop hg j‖ = ‖eisEmbedding (finitePrimeModulus P)‖ by
            classical
            let c := finitePrimeModulus P
            have hc0 := finitePrimeModulus_ne_zero P
            let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
            let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
            let (i : ι) : Fintype (O ⧸ P i) := Fintype.ofFinite _
            let (i : ι) : Field (O ⧸ P i) := Ideal.Quotient.field (P i)
            let e : O ⧸ Ideal.span {c} ≃+* ∀ i, O ⧸ P i :=
              (Ideal.quotEquivOfEq (span_finitePrimeModulus P)).trans
                (IdealGaussCRT.quotientProdEquivPi P hcop)
            let χ : ∀ i, MulChar (O ⧸ P i) ℂ := fun i => actualSextic (P i) (hg i) ^ j i
            let ψ := eisTraceModChar ShortDraftTrace.breveE
              ConcreteBreveE.breveE_period_coordinates c hc0
            have hnormsq := IdealGaussCRT.norm_gauss_finite_crt_sq (fun i => O ⧸ P i)
              e χ ψ hχ (fun i => IdealGaussCRT.coordinateAddChar_isPrimitive
                (fun i => O ⧸ P i) e ψ (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc0) i)
            rw [show (Fintype.card (O ⧸ Ideal.span {c}) : ℝ) = ‖eisEmbedding c‖ ^ 2 by
                symm
                simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] using
                  eisEmbedding_norm_sq_eq_absNorm_span c] at hnormsq
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormsq,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero (finitePrimeModulus_ne_zero P)))],
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  change M / q * ‖∑' h : O, F h‖ ≤ pvControl W * q
  calc
    _ = _ := by grind
    _ ≤ _ := mul_le_mul_of_nonneg_left (show t * ‖∑' h : O, F h‖ ≤ pvControl W from (mul_le_mul_of_nonneg_left (by
            rw [show ∑' h : O, F h = ∑' h : {h : O // h ≠ 0}, F h by
                symm
                apply tsum_subtype_eq_of_support_subset
                intro h hh hz
                subst h
                exact hh (by simp only [F, finiteSexticRow_zero P hg j, star_zero, zero_mul])]
            exact (norm_tsum_le_tsum_norm (hFs.subtype _)).trans
              ((hFs.subtype _).tsum_le_tsum (fun h => hF h) (hs.subtype _))) ht.le).trans (pv_lattice_bound W t ht)) hq.le
    _ = _ := mul_comm _ _

end

theorem canonical_masked_polya_vinogradov_of_nontrivial
    {α ι } [DecidableEq α] [Fintype ι] [Nonempty ι]
    (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hinj : Function.Injective P)
    (S) (Q : ι → Ideal O) [∀ i, (Q i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime Q))
    (hg : ∀ i, goodLambda ∉ Q i) (j)
    (hχ : ∀ i, actualSextic (Q i) (hg i) ^ j i ≠ 1)
    (W) (M) (hM : 0 < M) :
    ‖∑' z : O, rowCoprimeMask P S z * finiteSexticRow Q hg j z *
        W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤
      2 ^ S.card * (pvControl W * ‖eisEmbedding (finitePrimeModulus Q)‖) := by
  rw [canonical_masked_radial_dilations P hinj S Q hcop hg j W M hM]
  calc
    _ ≤ _ :=
      norm_sum_le _ _
    _ ≤ ∑ _E ∈ S.powerset, pvControl W * ‖eisEmbedding (finitePrimeModulus Q)‖ := by
      apply Finset.sum_le_sum
      intro E hE
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by
          calc
            _ ≤ _ := mul_le_mul (norm_ideal_moebius_le_one _)
              (finiteSexticRow_norm_le_one Q hg j _) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul _)).trans (canonical_polya_vinogradov_of_nontrivial Q hcop hg j hχ W _
                  (primeSubset_reducedScale_pos P E hM))
    _ = _ := by simp

def cubicExponent (negative : Bool)  := if negative then 4 else 2

theorem cubicExponent_nonprincipal (P : Ideal O) [P.IsMaximal]
    (hg : goodLambda ∉ P) (negative) :
    actualSextic P hg ^ cubicExponent negative ≠ 1 := by
  let χ := actualSextic P hg ^ 2
  have hχ : χ ≠ 1 := by
    dsimp [χ]
    rw [canonicalSextic_pow_two P hg]
    exact (MulChar.ringHomComp_ne_one_iff eisEmbedding_injective).mpr (cubicChar_ne_one P hg)
  cases negative with
  | false => simpa only [cubicExponent, Bool.false_eq_true, ite_false,
      ] using hχ
  | true =>
      simpa only [cubicExponent, ite_true, show actualSextic P hg ^ 4 = χ ^ 2 by rw [show 4 = 2 * 2 by decide, pow_mul]] using by
          intro h
          apply hχ
          calc
            χ = χ ^ 2 * χ := by grind
            _ = χ ^ 3 := (pow_succ χ 2).symm
            _ = 1 := by
                dsimp [χ]
                rw [canonicalSextic_pow_two P hg, MulChar.ringHomComp_pow, cubicChar_pow_three P hg, MulChar.ringHomComp_one]

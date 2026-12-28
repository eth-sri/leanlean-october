module

public import OAI.NumberTheory.DirichletL.CubicSieve.PairPrimes

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson GaussGeneratorTransport

open scoped SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

section
variable (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) (hcop : IsCoprime I J)

def pairPrincipalRow : O ⧸ Ideal.span {primaryGenerator I * primaryGenerator J} → ℂ :=
  principalSexticRow (pairPrime I J) (pairPrime_coprime I J hI hJ hcop)
    (pairPrime_good I J hI hJ) (pairExponent I J) (primaryGenerator I * primaryGenerator J)
    (pairPrime_modulus I J hI hJ)

lemma pairPrincipalRow_mk (z) :
    pairPrincipalRow I J hI hJ hcop (Ideal.Quotient.mk _ z) =
      star (cubicRow I z) * cubicRow J z := by
  unfold pairPrincipalRow
  rw [principalSexticRow_mk (pairPrime I J) (pairPrime_coprime I J hI hJ hcop)
    (pairPrime_good I J hI hJ) (pairExponent I J) _ (pairPrime_modulus I J hI hJ) z,
    pairPrime_row I J hI hJ]

end

theorem cubic_pair_poisson (I J) (hI : Admissible I) (hJ : Admissible J)
    (hcop : IsCoprime I J) (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    ∑' z : O, star (cubicRow I z) * cubicRow J z * W (‖eisEmbedding z‖ ^ 2 / M) =
      M * (star (gaussTwo I hI.2) * gaussTwo J hJ.2) /
        ‖eisEmbedding (primaryGenerator I * primaryGenerator J)‖ *
      ∑' h : O, cubicRow I h * star (cubicRow J h) *
        paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 /
          ‖eisEmbedding (primaryGenerator I * primaryGenerator J)‖ ^ 2) := by
  let c := primaryGenerator I * primaryGenerator J
  have hc0 : c ≠ 0 := mul_ne_zero hI.2 hJ.2
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq (pairPrime_modulus I J hI hJ)
  let : Fintype (O ⧸ ∏ P, pairPrime I J P) := Fintype.ofEquiv (O ⧸ Ideal.span {c}) e.toEquiv
  let (P : PrimeIndex I ⊕ PrimeIndex J) : Fintype (O ⧸ pairPrime I J P) := Fintype.ofFinite _
  let row := pairPrincipalRow I J hI hJ hcop
  let ψ := eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates c hc0
  let G := ∑ r : O ⧸ Ideal.span {c}, row r * ψ r
  have ht (h : O) :
      ∑ r : O ⧸ Ideal.span {c}, row r * ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r) =
        cubicRow I h * star (cubicRow J h) * G := by
    have hh := canonical_principal_gauss_transform_of_nontrivial (pairPrime I J)
      (pairPrime_coprime I J hI hJ hcop) (pairPrime_good I J hI hJ) (pairExponent I J)
      (by
          intro P
          cases P with
          | inl P => exact cubicExponent_nonprincipal P.val (primeIndex_good I hI.2 P) true
          | inr P => exact cubicExponent_nonprincipal P.val (primeIndex_good J hJ.2 P) false) c (pairPrime_modulus I J hI hJ) ψ
      (Ideal.Quotient.mk (Ideal.span {c}) h)
    change ∑ r, row r * ψ _ =
      star (pairPrincipalRow I J hI hJ hcop (Ideal.Quotient.mk _ h)) * G at hh
    rwa [pairPrincipalRow_mk I J hI hJ hcop h, star_mul, star_star,
      mul_comm (star (cubicRow J h)) (cubicRow I h)] at hh
  have hp := actual_radial_paper_poisson_trace W M hM c hc0 row
  change ∑' z : O, row _ * W _ =
      (M / ‖eisEmbedding c‖ ^ 2) • ∑' h : O,
        (∑ r : O ⧸ Ideal.span {c}, row r * ψ _) *
          paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) at hp
  simp_rw [ht] at hp
  rw [show ∑' h : O, cubicRow I h * star (cubicRow J h) * G * paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) = G * ∑' h : O, cubicRow I h * star (cubicRow J h) * paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) by
      rw [← tsum_mul_left]
      grind] at hp
  have hrow (z : O) : row (Ideal.Quotient.mk (Ideal.span {c}) z) =
      star (cubicRow I z) * cubicRow J z :=
    pairPrincipalRow_mk I J hI hJ hcop z
  simp_rw [hrow] at hp
  rw [hp]
  have hGauss := show principalNormalizedGauss (pairPrime I J) (pairPrime_coprime I J hI hJ hcop) (pairPrime_good I J hI hJ) (pairExponent I J) (primaryGenerator I * primaryGenerator J) (pairPrime_modulus I J hI hJ) (mul_ne_zero hI.2 hJ.2) = star (gaussTwo I hI.2) * gaussTwo J hJ.2 by
      rw [show principalNormalizedGauss (pairPrime I J) (pairPrime_coprime I J hI hJ hcop) (pairPrime_good I J hI hJ) (pairExponent I J) (primaryGenerator I * primaryGenerator J) (pairPrime_modulus I J hI hJ) (mul_ne_zero hI.2 hJ.2) = cubicPairGauss I J hI hJ by
          let a := primaryGenerator I
          let b := primaryGenerator J
          let : Finite (O ⧸ Ideal.span {a * b}) := finite_quotient_span (mul_ne_zero hI.2 hJ.2)
          let : Fintype (O ⧸ Ideal.span {a * b}) := Fintype.ofFinite _
          let : Finite (O ⧸ Ideal.span {a} * Ideal.span {b}) := finite_quotient_product hI.2 hJ.2
          let : Fintype (O ⧸ Ideal.span {a} * Ideal.span {b}) := Fintype.ofFinite _
          let : Finite (O ⧸ Ideal.span {a}) := finite_quotient_span hI.2
          let e : O ⧸ Ideal.span {a * b} ≃+* O ⧸ Ideal.span {a} * Ideal.span {b} :=
            Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton a b).symm
          dsimp only [principalNormalizedGauss, cubicPairGauss]
          rw [show (‖eisEmbedding (a * b)‖ : ℂ) = ‖eisEmbedding a‖ * ‖eisEmbedding b‖ by simp]
          congr 1
          rw [← Equiv.sum_comp e.toEquiv]
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
          change pairPrincipalRow I J hI hJ hcop (Ideal.Quotient.mk _ z) * _ = _
          rw [pairPrincipalRow_mk]
          simp only [e, a, b, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, Ideal.quotEquivOfEq_mk, Ideal.Quotient.factor_mk]
          rw [← MulChar.star_apply', principalCubicCharacter_mk I hI, principalCubicCharacter_mk J hJ]
          congr 1, show cubicPairGauss I J hI hJ = star (gaussTwo I hI.2) * gaussTwo J hJ.2 by
          let : Finite (O ⧸ Ideal.span {primaryGenerator I}) := finite_quotient_span hI.2
          let : Fintype (O ⧸ Ideal.span {primaryGenerator I}) := Fintype.ofFinite _
          let : Finite (O ⧸ Ideal.span {primaryGenerator J}) := finite_quotient_span hJ.2
          let : Fintype (O ⧸ Ideal.span {primaryGenerator J}) := Fintype.ofFinite _
          let : Finite (O ⧸ Ideal.span {primaryGenerator I} * Ideal.span {primaryGenerator J}) :=
            finite_quotient_product hI.2 hJ.2
          let : Fintype (O ⧸ Ideal.span {primaryGenerator I} * Ideal.span {primaryGenerator J}) := Fintype.ofFinite _
          have hc : IsCoprime (Ideal.span {primaryGenerator I}) (Ideal.span {primaryGenerator J}) := by
            rwa [(primaryGenerator_spec I hI.2).1, (primaryGenerator_spec J hJ.2).1]
          dsimp only [cubicPairGauss]
          rw [gauss_sum_actual_O ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
            (primaryGenerator I) (primaryGenerator J) hI.2 hJ.2 hc,
            show (principalCubicCharacter I hI)⁻¹ (Ideal.Quotient.mk _ (primaryGenerator J)) * principalCubicCharacter J hJ (Ideal.Quotient.mk _ (primaryGenerator I)) = 1 by
                let : Finite (O ⧸ Ideal.span {primaryGenerator I}) := finite_quotient_span hI.2
                rw [← MulChar.star_apply', principalCubicCharacter_mk, principalCubicCharacter_mk]
                change star (idealKernel I J) * idealKernel J I = 1
                rw [← idealKernel_reciprocity I J hI.2 hJ.2]
                change star (cubicRow I (primaryGenerator J)) * cubicRow I (primaryGenerator J) = 1
                rw [cubicRow_common_mask I hI.2, (primaryGenerator_spec J hJ.2).1, ite_eq_left hcop], one_mul,
            gaussSum_inverse_of_even _ _ (by
                change cubicQuotientCharacter I hI ((Ideal.quotEquivOfEq (primaryGenerator_spec I hI.2).1) (-1)) = 1
                rw [map_neg, map_one, cubicQuotientCharacter_neg_one]),
            gaussTwo_eq_gaussSum I hI, gaussTwo_eq_gaussSum J hJ]
          have halg (a b : ℂ) (x y : ℝ) :
              star a * b / (x * y) = star (a / x) * (b / y) := by
            simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
            ring
          grind]
  change G / ‖eisEmbedding c‖ = star (gaussTwo I hI.2) * gaussTwo J hJ.2 at hGauss
  change (M / ‖eisEmbedding c‖ ^ 2 : ℝ) * (G * _) = _
  rw [← mul_assoc]
  congr 1
  change (M / ‖eisEmbedding c‖ ^ 2 : ℝ) * G =
    M * (star (gaussTwo I hI.2) * gaussTwo J hJ.2) / ‖eisEmbedding c‖
  rw [(div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hc0)))).mp hGauss]
  push_cast
  grind

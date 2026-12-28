module

public import OAI.NumberTheory.DirichletL.CubicSieve.Gauss

public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable (I : Ideal O) (hI : Admissible I)
include hI

lemma primeIndex_product :
    ∏ P : PrimeIndex I, P.val = I := by
  have hI0 := primaryGenerator_ne_zero_ideal I hI.2
  have hnodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI0).mp hI.1
  calc
    _ = _ := Finset.prod_coe_sort _ _
    _ = _ := (Finset.prod_val _).symm
    _ = I := by rw [show (CompletedGauss.primeSupport I).val = UniqueFactorizationMonoid.normalizedFactors I by simpa only [CompletedGauss.primeSupport, Multiset.toFinset_val] using hnodup.dedup]; exact Ideal.prod_normalizedFactors_eq_self hI0

theorem gaussTwo_norm_one : ‖gaussTwo I hI.2‖ = 1 := by
  let c := primaryGenerator I
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hI.2
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let (P : PrimeIndex I) : Fintype (O ⧸ P.val) := Fintype.ofFinite _
  let (P : PrimeIndex I) : Field (O ⧸ P.val) := Ideal.Quotient.field P.val
  have hc : Ideal.span {c} = ∏ P : PrimeIndex I, P.val :=
    (primaryGenerator_spec I hI.2).1.trans (primeIndex_product I hI).symm
  let e : O ⧸ Ideal.span {c} ≃+* ∀ P : PrimeIndex I, O ⧸ P.val :=
    (Ideal.quotEquivOfEq hc).trans
      (IdealGaussCRT.quotientProdEquivPi (fun P : PrimeIndex I => P.val)
        (CanonicalRowCompletion.primeIndex_pairwise_coprime I))
  let χ : ∀ P : PrimeIndex I, MulChar (O ⧸ P.val) ℂ :=
    fun P => actualSextic P.val (primeIndex_good I hI.2 P) ^ 2
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hI.2
  have hnormsq := IdealGaussCRT.norm_gauss_finite_crt_sq (fun P => O ⧸ P.val)
    e χ ψ (fun P =>
          cubicExponent_nonprincipal P.val (primeIndex_good I hI.2 P) false) (fun P => IdealGaussCRT.coordinateAddChar_isPrimitive
      (fun P => O ⧸ P.val) e ψ (show ψ.IsPrimitive from GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hI.2) P)
  have hrow (x : O ⧸ Ideal.span {c}) : ∏ P : PrimeIndex I, χ P (e x P) =
      CompletedGauss.cubicRow I hI.2 ((Ideal.quotEquivOfEq (primaryGenerator_spec I hI.2).1) x) := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [e, c, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      IdealGaussCRT.quotientProdEquivPi_mk, CompletedGauss.cubicRow_mk, χ]
  simp_rw [hrow] at hnormsq
  rw [show (Fintype.card (O ⧸ Ideal.span {c}) : ℝ) = ‖eisEmbedding c‖ ^ 2 by
      symm
      simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] using
        eisEmbedding_norm_sq_eq_absNorm_span c] at hnormsq
  change ‖(∑ x : O ⧸ Ideal.span {c},
    CompletedGauss.cubicRow I hI.2 ((Ideal.quotEquivOfEq (primaryGenerator_spec I hI.2).1) x) * ψ x) /
    (‖eisEmbedding c‖)‖ = 1
  rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hI.2))

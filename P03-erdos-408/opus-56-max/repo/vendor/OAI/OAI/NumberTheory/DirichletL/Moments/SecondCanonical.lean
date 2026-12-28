module

public import OAI.NumberTheory.DirichletL.Moments.SecondLedger
public import OAI.NumberTheory.DirichletL.Moments.FirstCanonicalFamily
public import OAI.NumberTheory.DirichletL.Moments.SecondSectorColumns

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondCanonical

open CanonicalQuadraticSieve CompletedGauss CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentFirstCanonicalFamily CenteredMomentSourceRow UniqueFactorizationMonoid

local notation "O" => ActualEisensteinCubic.O

variable (C D : Ideal O)

def commonPrime (P : CommonIndex C D) : O := primaryGenerator P.val

section
variable (hC : Supported C)
include hC

section
variable (P : CommonIndex C D)

theorem commonPrime_supported_ideal :
    Supported P.val :=
  supported_of_dvd P.val C hC
    (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1))

theorem commonPrime_span :
    Ideal.span {commonPrime C D P}=P.val :=
  primary_span_supported P.val (commonPrime_supported_ideal C D hC P)

theorem commonPrime_supported :
    Supported (Ideal.span {commonPrime C D P}) := by
  grind [commonPrime_span, commonPrime_supported_ideal]

end

theorem commonPrime_coprime :
    Pairwise (Function.onFun IsCoprime (commonPrime C D)) := by
  intro P Q hPQ
  change IsCoprime (commonPrime C D P) (commonPrime C D Q)
  rw [←Ideal.isCoprime_span_singleton_iff,commonPrime_span C D hC P,commonPrime_span C D hC Q]
  exact Ideal.isCoprime_of_isMaximal (fun he=>hPQ (Subtype.ext he))

end

theorem commonPart_eq_left (hC : C≠0)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) : commonPart C D=C := by
  have hs : commonSupport C D=commonSupport C C := by
    change CompletedGauss.primeSupport C∩CompletedGauss.primeSupport D=
      CompletedGauss.primeSupport C∩CompletedGauss.primeSupport C
    grind
  calc
    _=_ := by unfold commonPart;grind
    _=C := commonPart_self C hC

section
variable (hC : Supported C)
include hC

theorem left_ideal_product
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    ∏ P : CommonIndex C D,Ideal.span {commonPrime C D P}^leftExponent C D P =C := by
  simp_rw [commonPrime_span C D hC]
  rw [←commonPart_left_product,commonPart_eq_left C D hC.1 hCD]

theorem right_ideal_product (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    ∏ P : CommonIndex C D,Ideal.span {commonPrime C D P}^rightExponent C D P =D := by
  simp_rw [commonPrime_span C D hC]
  rw [←commonPart_right_product,commonPart_eq_left D C hD.1 hCD.symm]

theorem left_generator_product
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    ∏ P : CommonIndex C D,commonPrime C D P^leftExponent C D P =primaryGenerator C := by
  have he := congrArg primaryGeneratorHom (left_ideal_product C D hC hCD)
  simp_rw [commonPrime_span C D hC] at he
  simpa only [map_prod,map_pow,primaryGeneratorHom,MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk,commonPrime] using he

theorem right_generator_product (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    ∏ P : CommonIndex C D,commonPrime C D P^rightExponent C D P =primaryGenerator D := by
  have he := congrArg primaryGeneratorHom (right_ideal_product C D hC hD hCD)
  simp_rw [commonPrime_span C D hC] at he
  simpa only [map_prod,map_pow,primaryGeneratorHom,MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk,commonPrime] using he

end

def commonFrequencyGenerator  :=
  ∏ P : CommonIndex C D,commonPrime C D P^min (leftExponent C D P) (rightExponent C D P)

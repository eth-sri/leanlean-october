module

public import OAI.NumberTheory.DirichletL.Moments.FirstSectorTransform
public import OAI.NumberTheory.DirichletL.Moments.SecondSourcePoisson
public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptional
public import OAI.NumberTheory.DirichletL.Moments.SecondLedger
public import OAI.NumberTheory.DirichletL.Moments.RankinLabels

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondSectorColumns
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss CenteredMomentSourceRow CenteredMomentFirstSectors
open CenteredMomentFirstSectorTransform

section
variable (C : EisIdeal) (hC : C≠0) (S : EisIdeals)

def sectorPool : EisIdeals :=
  residualPool C hC (supportedColumns S) |>.filter <| IsCoprime C

variable (a : sectorPool C hC S)

theorem sectorPool_supported : Supported (a:EisIdeal) :=
  residualPool_supported C hC S ⟨a,Finset.mem_filter.mp a.property |>.1⟩

def sectorElement : Eis := primaryGenerator a

theorem sectorElement_span : ⟮sectorElement C hC S a⟯=a :=
  primary_span_supported a <| sectorPool_supported C hC S a

theorem sectorElement_supported : Supported ⟮sectorElement C hC S a⟯ := by
  rw [sectorElement_span]
  apply sectorPool_supported

theorem sectorElement_primary : ConcretePrimeRowBridge.goodLambda^2∣sectorElement C hC S a-1 :=
  primaryGenerator_spec a (supported_primaryGenerator_ne_zero a <| sectorPool_supported C hC S a) |>.2

end

theorem coprime_of_same_support (C D a : EisIdeal) (hC : C≠0) (hD : D≠0) (ha : a≠0)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    IsCoprime C a ↔ IsCoprime D a := by
  change IdealMobiusDivisorSum.primeSupport C=IdealMobiusDivisorSum.primeSupport D at hCD
  rw [←IdealCoprimeSieveOperator.primeSupport_disjoint_iff hC ha,
    ←IdealCoprimeSieveOperator.primeSupport_disjoint_iff hD ha,hCD]

variable (C D : EisIdeal)

theorem sectorElement_coprime (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (S : EisIdeals) (a : sectorPool C hC.1 S) :
    IsCoprime (primaryGenerator C*primaryGenerator D) <| sectorElement C hC.1 S a := by
  apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
  rw [←Ideal.span_singleton_mul_span_singleton,primary_span_supported C hC,
    primary_span_supported D hD,sectorElement_span]
  have hc := Finset.mem_filter.mp a.property |>.2
  exact hc.mul_left <| coprime_of_same_support C D a hC.1 hD.1
    (sectorPool_supported C hC.1 S a).1 hCD |>.mp hc

theorem independent_sector_pools (hC : C≠0) (hD : D≠0)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (S : EisIdeals) (F : EisIdeal → EisIdeal → ℂ) :
    (∑ a∈residualPool C hC <| supportedColumns S,∑ b∈residualPool D hD <| supportedColumns S,
      if IsCoprime C a ∧ IsCoprime C b ∧ IsCoprime a b then F a b else 0)=
    ∑ a : sectorPool C hC S,∑ b : sectorPool D hD S,
      if IsCoprime (a:EisIdeal) (b:EisIdeal) then F a b else 0 := by
  have he (a : EisIdeal) :=
    Finset.sum_coe_sort (sectorPool D hD S) fun b => if IsCoprime a b then F a b else 0
  simp_rw [he]
  rw [Finset.sum_coe_sort (sectorPool C hC S)
    fun a => ∑ b∈sectorPool D hD S,if IsCoprime a b then F a b else 0]
  simp only [sectorPool,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hCa : IsCoprime C a
  · simp only [hCa,ite_true,true_and]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hDb : IsCoprime D b <;> simp [coprime_of_same_support C D b hC hD
      (residualPool_supported D hD S ⟨b,hb⟩).1 hCD,hDb]
  · simp [*]

end OAI.SevenEighths.CenteredMomentSecondSectorColumns

namespace OAI.SevenEighths.CenteredMomentSecondCanonical
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss ConcretePrimeRowBridge CenteredMomentCanonicalFirst
open CenteredMomentCompleteCommon CenteredMomentFirstCanonicalFamily CenteredMomentSecondLedger
open CenteredMomentPartition CenteredMomentSupportedCorrelation CenteredMomentSourceRow
open UniqueFactorizationMonoid CenteredMomentSupport CenteredMomentUnequal

variable (C D : EisIdeal)

def commonPrime (P : CommonIndex C D) : Eis := primaryGenerator P.val

section
variable (hC : Supported C)
include hC

section
variable (P : CommonIndex C D)

theorem commonPrime_supported_ideal :
    Supported P.val :=
  supported_of_dvd P.val C hC
    <| dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1

theorem commonPrime_span :
    ⟮commonPrime C D P⟯=P.val :=
  primary_span_supported P.val <| commonPrime_supported_ideal C D hC P

theorem commonPrime_supported :
    Supported ⟮commonPrime C D P⟯ := by
  rw [commonPrime_span C D hC P]
  exact commonPrime_supported_ideal C D hC P

end

theorem commonPrime_coprime :
    Pairwise <| Function.onFun IsCoprime <| commonPrime C D := by
  intro P Q hPQ
  change IsCoprime (commonPrime C D P) <| commonPrime C D Q
  rw [←Ideal.isCoprime_span_singleton_iff,commonPrime_span C D hC P,commonPrime_span C D hC Q]
  exact Ideal.isCoprime_of_isMaximal fun he=>hPQ <| Subtype.ext he

end

theorem commonPart_eq_left (hC : C≠0)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) : commonPart C D=C := by
  exact Eq.trans (by unfold commonPart;rw [show commonSupport C D=commonSupport C C by
      change CompletedGauss.primeSupport C∩CompletedGauss.primeSupport D=
        CompletedGauss.primeSupport C∩CompletedGauss.primeSupport C
      rw [hCD]]) <| commonPart_self C hC

section
variable (hC : Supported C)
include hC

theorem left_ideal_product
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    (∏ P : CommonIndex C D,⟮commonPrime C D P⟯^leftExponent C D P)=C := by
  simp_rw [commonPrime_span C D hC]
  rw [←commonPart_left_product,commonPart_eq_left C D hC.1 hCD]

theorem right_ideal_product (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    (∏ P : CommonIndex C D,⟮commonPrime C D P⟯^rightExponent C D P)=D := by
  simp_rw [commonPrime_span C D hC]
  rw [←commonPart_right_product,commonPart_eq_left D C hD.1 hCD.symm]

theorem left_generator_product
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    (∏ P : CommonIndex C D,commonPrime C D P^leftExponent C D P)=primaryGenerator C := by
  have he := congrArg primaryGeneratorHom <| left_ideal_product C D hC hCD
  simp_rw [commonPrime_span C D hC] at he
  simpa only [map_prod,map_pow,primaryGeneratorHom,MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk,commonPrime] using he

theorem right_generator_product (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) :
    (∏ P : CommonIndex C D,commonPrime C D P^rightExponent C D P)=primaryGenerator D := by
  have he := congrArg primaryGeneratorHom <| right_ideal_product C D hC hD hCD
  simp_rw [commonPrime_span C D hC] at he
  simpa only [map_prod,map_pow,primaryGeneratorHom,MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk,commonPrime] using he

end

def commonFrequencyGenerator : Eis :=
  ∏ P : CommonIndex C D,commonPrime C D P^min (leftExponent C D P) (rightExponent C D P)

theorem actual_ideal_secondSaving_lower (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (w : Eis) (Z : ℝ) (hZ : 1<Z)
    (hne : idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0) :
    (Real.logb Z 𝒩 C+Real.logb Z 𝒩 D)/3≤
      secondSaving (commonPrime C D) (leftExponent C D) (rightExponent C D) w Z := by
  let (P : CommonIndex C D) : ⟮commonPrime C D P⟯.IsMaximal := by
    rw [commonPrime_span C D hC P]
    infer_instance
  have hg (P : CommonIndex C D) : goodLambda∉⟮commonPrime C D P⟯ := by
    rw [commonPrime_span C D hC P]
    exact common_good C D hC P
  have hc (P : CommonIndex C D) : ringChar (Eis⧸⟮commonPrime C D P⟯)≠2 := by
    rw [commonPrime_span C D hC P]
    exact common_odd C D hC P
  have hn : actualCorrelation (∏ P : CommonIndex C D,commonPrime C D P^leftExponent C D P)
      (∏ P : CommonIndex C D,commonPrime C D P^rightExponent C D P)
      (supported_product _ fun P=>supported_power _ (commonPrime_supported C D hC P) _)
      (supported_product _ fun P=>supported_power _ (commonPrime_supported C D hC P) _)
      (commonFrequencyGenerator C D*w)≠0 := by
    simpa only [left_generator_product C D hC hCD,right_generator_product C D hC hD hCD,
      idealCorrelation] using hne
  have hh := actual_secondSaving_lower (commonPrime C D) (commonPrime_supported C D hC) hg hc
    (commonPrime_coprime C D hC) (leftExponent C D) (rightExponent C D)
    (leftExponent_pos C D) (rightExponent_pos C D) w Z hZ hn
  rw [left_ideal_product C D hC hCD,right_ideal_product C D hC hD hCD] at hh
  exact hh

end OAI.SevenEighths.CenteredMomentSecondCanonical

namespace OAI.SevenEighths.CenteredMomentSecondCanonicalFrequency
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss ConcretePrimeRowBridge ConcreteTraceCRT
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst CenteredMomentSecondLedger
open CenteredMomentPartition CenteredMomentSupport CenteredMomentSupportedCorrelation
open CenteredMomentCorrelation

variable (C D : EisIdeal)

section
variable (hC : Supported C)
include hC

theorem commonFrequencyGenerator_ne_zero :
    commonFrequencyGenerator C D≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro P hP
  exact pow_ne_zero _ <| supported_element_ne_zero _ <| commonPrime_supported C D hC P

variable (hD : Supported D) (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
include hD hCD

theorem commonFrequencyGenerator_dvd :
    commonFrequencyGenerator C D∣primaryGenerator C ∧
    commonFrequencyGenerator C D∣primaryGenerator D := by
  rw [←left_generator_product C D hC hCD,←right_generator_product C D hC hD hCD]
  constructor
  · exact Finset.prod_dvd_prod_of_dvd _ _ fun P _=>pow_dvd_pow _ <| min_le_left _ _
  · exact Finset.prod_dvd_prod_of_dvd _ _ fun P _=>pow_dvd_pow _ <| min_le_right _ _

theorem idealCorrelation_zero_outside_common
    (j : Eis) (hj : ¬commonFrequencyGenerator C D∣j) : idealCorrelation C D hC hD j=0 := by
  have hd := commonFrequencyGenerator_dvd C D hC hD hCD
  let := finite_quotient_span <| supported_primaryGenerator_ne_zero C hC
  let := finite_quotient_span <| supported_primaryGenerator_ne_zero D hD
  let : Fintype <| Eis⧸⟮primaryGenerator C⟯ := Fintype.ofFinite _
  let : Fintype <| Eis⧸⟮primaryGenerator D⟯ := Fintype.ofFinite _
  exact fullModulusCorrelation_eq_zero_of_common_not_dvd _ _ _ _ _ _ hd.1 hd.2 hj

end

section
variable (U : Finset <| CommonIndex C D) (w : Eis)

def canonicalPartition : Prop :=
  actualUnitSet (commonPrime C D) (leftExponent C D) (rightExponent C D) w=U

def canonicalPartitionScalar : ℂ :=
  if canonicalPartition C D U w then
    (partitionNormalizer (commonPrime C D) (leftExponent C D) (rightExponent C D) U:ℂ)⁻¹ else 0

end

theorem actual_ideal_partition_scalar (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (U : Finset <| CommonIndex C D) (w : Eis) :
    ‖canonicalPartitionScalar C D U w*
      idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)‖≤1 := by
  let (P : CommonIndex C D) : ⟮commonPrime C D P⟯.IsMaximal := by
    rw [commonPrime_span C D hC P];infer_instance
  have hg (P : CommonIndex C D) : goodLambda∉⟮commonPrime C D P⟯ := by
    rw [commonPrime_span C D hC P];exact common_good C D hC P
  have hc (P : CommonIndex C D) : ringChar (Eis⧸⟮commonPrime C D P⟯)≠2 := by
    rw [commonPrime_span C D hC P];exact common_odd C D hC P
  have hh := normalized_partition_norm_le_one (commonPrime C D) (commonPrime_supported C D hC)
    hg hc (commonPrime_coprime C D hC) (leftExponent C D) (rightExponent C D)
    (leftExponent_pos C D) (rightExponent_pos C D) U (canonicalPartition C D U) w <| by
      intro h i hi
      rw [canonicalPartition] at h
      rw [←h] at hi
      exact Finset.mem_filter.mp hi |>.2
  simp only [left_generator_product C D hC hCD,right_generator_product C D hC hD hCD] at hh
  by_cases hw : canonicalPartition C D U w
  · simpa only [canonicalPartitionScalar,ite_eq_left hw,div_eq_mul_inv,mul_comm,
      idealCorrelation,commonFrequencyGenerator] using hh
  · simp only [canonicalPartitionScalar,ite_eq_right hw,zero_mul,norm_zero,zero_le_one]

end OAI.SevenEighths.CenteredMomentSecondCanonicalFrequency

namespace OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency
open CenteredMomentCanonicalFirst CenteredMomentSecondLedger CenteredMomentPartition
open CenteredMomentProductCRT

variable (C D : EisIdeal)

def equalActiveSet : Finset <| CommonIndex C D :=
  Finset.univ.filter fun P=>leftExponent C D P=rightExponent C D P ∧ ¬6∣leftExponent C D P

section
variable (U : Finset <| CommonIndex C D)

def nonunitPartitionSet : Finset <| CommonIndex C D :=
  equalActiveSet C D\U

def nonunitFrequencyGenerator : Eis :=
  ∏ P∈nonunitPartitionSet C D U,commonPrime C D P

end

theorem commonPrime_dividedFrequency_iff (hC : Supported C)
    (w : Eis) (P : CommonIndex C D) :
    commonPrime C D P∣dividedFrequency (commonPrime C D) (leftExponent C D) (rightExponent C D) w P ↔
      commonPrime C D P∣w := by
  have hc : IsCoprime (commonPrime C D P)
      <| cofactor (fun Q=>commonPrime C D Q^min (leftExponent C D Q) (rightExponent C D Q)) P := by
    unfold cofactor
    apply IsCoprime.prod_right
    intro Q hQ
    exact commonPrime_coprime C D hC (Finset.mem_erase.mp hQ).1.symm |>.pow_right
  constructor
  · exact hc.dvd_of_dvd_mul_left
  · exact fun h=>h.trans <| dvd_mul_left _ _

theorem nonunitPartitionSet_eq_actual (U : Finset <| CommonIndex C D)
    (w : Eis) (hpart : canonicalPartition C D U w) :
    nonunitPartitionSet C D U=actualNonunitSet (commonPrime C D) (leftExponent C D) (rightExponent C D) w := by
  rw [nonunitPartitionSet,←hpart]
  ext P
  simp only [equalActiveSet,actualUnitSet,actualNonunitSet,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_univ,true_and]
  tauto

variable (hC : Supported C) (U : Finset <| CommonIndex C D)
include hC

theorem nonunitFrequencyGenerator_ne_zero : nonunitFrequencyGenerator C D U≠0 :=
  Finset.prod_ne_zero_iff.mpr fun P _=>
    CenteredMomentSupportedCorrelation.supported_element_ne_zero _ <| commonPrime_supported C D hC P

theorem nonunitFrequencyGenerator_dvd (w : Eis) (hpart : canonicalPartition C D U w) :
    nonunitFrequencyGenerator C D U∣w := by
  apply Finset.prod_dvd_of_coprime ?_ ?_
  · intro P hP Q hQ hPQ
    exact commonPrime_coprime C D hC hPQ
  · intro P hP
    rw [nonunitPartitionSet_eq_actual C D U w hpart] at hP
    exact commonPrime_dividedFrequency_iff C D hC w P |>.mp (Finset.mem_filter.mp hP).2.2.2

end OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit

namespace OAI.SevenEighths.CenteredMomentSecondCanonicalLedger
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency
open CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst CenteredMomentSecondLedger
open CenteredMomentPartition CenteredMomentPartitionNorm CenteredMomentSupport
open CenteredMomentForcing

theorem span_finset_product {ι : Type*} (S : Finset ι) (p : ι→Eis) :
    ⟮∏ i∈S,p i⟯=∏ i∈S,⟮p i⟯ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,
      ←Ideal.span_singleton_mul_span_singleton,ih]

variable (C D : EisIdeal)

theorem commonFrequencyGenerator_span (_hC : Supported C) :
    ⟮commonFrequencyGenerator C D⟯=
      commonIdeal (commonPrime C D) (leftExponent C D) (rightExponent C D) := by
  simp only [commonFrequencyGenerator,span_finset_product,←Ideal.span_singleton_pow,commonIdeal]

theorem nonunitFrequencyGenerator_span (U : Finset <| CommonIndex C D) :
    ⟮nonunitFrequencyGenerator C D U⟯=
      unitIdeal (commonPrime C D) (nonunitPartitionSet C D U) := by
  simp only [nonunitFrequencyGenerator,span_finset_product,unitIdeal]

variable (hC : Supported C) (hD : Supported D)
  (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
  (U : Finset <| CommonIndex C D)
include hC

theorem actual_partitionNormalizer :
    partitionNormalizer (commonPrime C D) (leftExponent C D) (rightExponent C D) U=
      𝒩 ⟮commonFrequencyGenerator C D⟯/
        Ideal.absNorm (∏ P∈U,P.val) := by
  rw [partitionNormalizer_eq_norm_ratio _ (commonPrime_supported C D hC) _ _
    (leftExponent_pos C D) <| rightExponent_pos C D,←commonFrequencyGenerator_span C D hC]
  simp only [unitIdeal,commonPrime_span C D hC]

include hCD in
theorem actual_second_ledger_lower (w : Eis) (hpart : canonicalPartition C D U w)
    (Z : ℝ) (hZ : 1<Z)
    (hne : idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0) :
    (Real.logb Z 𝒩 C+Real.logb Z 𝒩 D)/3≤
      Real.logb Z 𝒩 C+Real.logb Z 𝒩 D-
      5*Real.logb Z 𝒩 ⟮commonFrequencyGenerator C D⟯/6-
      Real.logb Z 𝒩 (∏ P : CommonIndex C D,P.val)+
      Real.logb Z 𝒩 (∏ P∈U,P.val)+
      Real.logb Z 𝒩 ⟮nonunitFrequencyGenerator C D U⟯/6+
      Real.logb Z 𝒩 (forcingIdeal (fun P : CommonIndex C D=>P.val)
        (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U)/3 := by
  have hh := actual_ideal_secondSaving_lower C D hC hD hCD w Z hZ hne
  rw [secondSaving_eq_norm_ledger _ <| commonPrime_supported C D hC,
    left_ideal_product C D hC hCD,right_ideal_product C D hC hD hCD,
    ←commonFrequencyGenerator_span C D hC] at hh
  rw [hpart,←nonunitPartitionSet_eq_actual C D U w hpart,
    ←nonunitFrequencyGenerator_span C D U] at hh
  simpa only [unitIdeal,commonPrime_span C D hC,forcingIdeal] using hh

end OAI.SevenEighths.CenteredMomentSecondCanonicalLedger

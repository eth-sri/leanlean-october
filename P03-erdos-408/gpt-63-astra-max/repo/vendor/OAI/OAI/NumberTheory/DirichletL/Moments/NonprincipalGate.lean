module

public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalLedger
public import OAI.NumberTheory.DirichletL.Moments.FixedRayInducingTransport
public import OAI.NumberTheory.DirichletL.Moments.RadicalFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondMovingSupport
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit
open CenteredMomentCanonicalFirst CenteredMomentSecondLedger CenteredMomentPartition
open CenteredMomentSupport CenteredMomentSupportedCorrelation CenteredMomentUnequal

variable (C D : EisIdeal)

theorem actual_unequal_min_six (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) (w : Eis)
    (hne : idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0)
    (P : CommonIndex C D) (hneq : leftExponent C D P≠rightExponent C D P) :
    6∣min (leftExponent C D P) (rightExponent C D P) := by
  let (P : CommonIndex C D) : ⟮commonPrime C D P⟯.IsMaximal := by
    rw [commonPrime_span C D hC P];infer_instance
  have hl := local_nonzero_of_global (commonPrime C D) (commonPrime_supported C D hC)
    (commonPrime_coprime C D hC) (leftExponent C D) (rightExponent C D) w (by
      simpa only [left_generator_product C D hC hCD,right_generator_product C D hC hD hCD,
        commonFrequencyGenerator,idealCorrelation] using hne) P
  exact nonzero_unequal_min_six (commonPrime C D P) (commonPrime_supported C D hC P)
    (by rw [commonPrime_span C D hC P];exact common_good C D hC P)
    (by rw [commonPrime_span C D hC P];exact common_odd C D hC P)
    _ _ (leftExponent_pos C D P) (rightExponent_pos C D P) hneq _ hl

section
variable (U : Finset <| CommonIndex C D)

def fixedExponent (P : CommonIndex C D) : ℕ :=
  min (leftExponent C D P) (rightExponent C D P)+if P∈nonunitPartitionSet C D U then 1 else 0

def fixedActiveSet : Finset <| CommonIndex C D :=
  Finset.univ.filter fun P=>¬6∣fixedExponent C D U P

end

theorem fixedActiveSet_subset (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (U : Finset <| CommonIndex C D) (w : Eis)
    (hne : idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0) :
    fixedActiveSet C D U⊆U∪nonunitPartitionSet C D U := by
  intro P hP
  have ha := Finset.mem_filter.mp hP |>.2
  by_contra hn
  have hU := fun h=>hn <| Finset.mem_union_left _ h
  have hV := fun h=>hn <| Finset.mem_union_right _ h
  have heq : ¬(leftExponent C D P=rightExponent C D P ∧ ¬6∣leftExponent C D P) := fun he => hV <| Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hU⟩
  rw [fixedExponent,ite_eq_right hV,add_zero] at ha
  by_cases hc : leftExponent C D P=rightExponent C D P
  · grind
  · exact ha <| actual_unequal_min_six C D hC hD hCD w hne P hc

end OAI.SevenEighths.CenteredMomentSecondMovingSupport

namespace OAI.SevenEighths.CenteredMomentSecondSixthReduction
open scoped Classical
open HeckeFamily HeckeRowClosure CanonicalRowCompletion CanonicalQuadraticSieve
open CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit
open CenteredMomentCanonicalFirst CenteredMomentSecondMovingSupport CenteredMomentFixedRowMask
open CenteredExceptionalProfile CenteredMomentSupportedCorrelation

section
variable (C D : EisIdeal)

section
variable (U : Finset <| CommonIndex C D)

def reducedNumerator : Eis :=
  ∏ P : CommonIndex C D,commonPrime C D P^(fixedExponent C D U P%6)

def sixthFactor : Eis :=
  ∏ P : CommonIndex C D,commonPrime C D P^(fixedExponent C D U P/6)

theorem fixed_numerator_product :
    commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U=
      ∏ P : CommonIndex C D,commonPrime C D P^fixedExponent C D U P := by
  rw [commonFrequencyGenerator,show nonunitFrequencyGenerator C D U=
      ∏ P : CommonIndex C D,if P∈nonunitPartitionSet C D U then commonPrime C D P else 1 by
    simp only [nonunitFrequencyGenerator,Finset.prod_ite_mem,Finset.univ_inter],←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P hP
  simp only [fixedExponent,pow_add]
  split_ifs <;> simp

theorem fixed_sixth_factorization :
    commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U=
      reducedNumerator C D U*sixthFactor C D U^6 := by
  rw [fixed_numerator_product,reducedNumerator,sixthFactor,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P hP
  rw [←pow_mul,←pow_add]
  congr 1
  omega

end

variable (hC : Supported C) (U : Finset <| CommonIndex C D)
include hC

theorem reducedNumerator_ne_zero :
    reducedNumerator C D U≠0 :=
  Finset.prod_ne_zero_iff.mpr fun P _=>pow_ne_zero _
    <| supported_element_ne_zero _ <| commonPrime_supported C D hC P

theorem sixthFactor_ne_zero :
    sixthFactor C D U≠0 :=
  Finset.prod_ne_zero_iff.mpr fun P _=>pow_ne_zero _
    <| supported_element_ne_zero _ <| commonPrime_supported C D hC P

end

theorem fixed_sixth_row (η : Character) (m h n : Eis) (C D : EisIdeal)
    (U : Finset <| CommonIndex C D) :
    rowTwist (elementHom η) m 1
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*h) n=
    rowTwist (elementHom η) (m*sixthFactor C D U) 1 (reducedNumerator C D U*h) n := by
  rw [fixed_sixth_factorization]
  exact congrArg
    (elementHom η n * idealRowHom · ⟮n⟯) <| by ring

theorem fixed_sixth_inducing_iff (η : Character) (Q : EisIdeal) (m h : Eis)
    (hm : m≠0) (hh : h≠0) (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (C D : EisIdeal) (hC : Supported C) (U : Finset <| CommonIndex C D) :
    FixedInducingRow η Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) h ↔
      FixedInducingRow η Q m (reducedNumerator C D U) h := by
  have he : FixedInducingRow η Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) h ↔
      FixedInducingRow η Q (m*sixthFactor C D U) (reducedNumerator C D U) h := by
    unfold FixedInducingRow
    simp only [fixed_sixth_row]
  exact he.trans <| fixedInducingRow_mul_mask_iff η Q m (sixthFactor C D U)
    (reducedNumerator C D U) h hm (sixthFactor_ne_zero C D hC U)
    (reducedNumerator_ne_zero C D hC U) hh hmLam hm2

end OAI.SevenEighths.CenteredMomentSecondSixthReduction

namespace OAI.SevenEighths.CenteredMomentSecondSixthSource
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalLedger
open CenteredMomentSecondMovingSupport CenteredMomentSecondSixthReduction
open CenteredMomentCanonicalFirst

variable (C D : EisIdeal)

theorem sixthFactor_span_dvd (hC : Supported C)
    (hCD : primeSupport C=primeSupport D) (U : Finset <| CommonIndex C D) :
    ⟮sixthFactor C D U⟯∣C := by
  conv_rhs => rw [←left_ideal_product C D hC hCD]
  simp only [sixthFactor,span_finset_product,←Ideal.span_singleton_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro P hP
  apply pow_dvd_pow
  have hc := leftExponent_pos C D P
  have hm : min (leftExponent C D P) (rightExponent C D P)≤leftExponent C D P := min_le_left _ _
  unfold fixedExponent
  split_ifs <;> omega

section
variable (hC : Supported C) (hCD : primeSupport C=primeSupport D) (U : Finset <| CommonIndex C D)
  (I : EisIdeal) (hI : Supported I)
include hI

theorem fixed_sixth_coefficient :
    idealRowHom (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) I=
      idealRowHom (reducedNumerator C D U) I*
        (if IsCoprime I ⟮sixthFactor C D U⟯ then 1 else 0) := by
  rw [fixed_sixth_factorization,idealRowHom_argument_mul,idealRowHom_sixth_mask _ I hI]

include hC hCD in
theorem residual_sixth_coefficient (hcop : IsCoprime C I) :
    idealRowHom (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) I=
      idealRowHom (reducedNumerator C D U) I := by
  rw [fixed_sixth_coefficient C D U I hI,ite_eq_left
    <| hcop.symm.of_isCoprime_of_dvd_right <| sixthFactor_span_dvd C D hC hCD U,mul_one]

end

variable (U : Finset <| CommonIndex C D)

abbrev ActiveIndex := ↥(fixedActiveSet C D U)

section
variable (P : ActiveIndex C D U)

def activePrime : Eis := commonPrime C D P.val
def activeExponent : ℕ := fixedExponent C D U P.val%6

theorem activeExponent_pos : 0<activeExponent C D U P := by
  exact Nat.pos_of_ne_zero fun h=>Finset.mem_filter.mp P.property |>.2 <| Nat.dvd_of_mod_eq_zero h

end

theorem reducedNumerator_active_product :
    reducedNumerator C D U=∏ P : ActiveIndex C D U,activePrime C D U P^activeExponent C D U P := by
  simp only [activePrime,activeExponent]
  rw [Finset.prod_coe_sort (fixedActiveSet C D U)
    fun P =>commonPrime C D P^(fixedExponent C D U P%6)]
  unfold reducedNumerator
  symm
  apply Finset.prod_subset <| Finset.subset_univ _
  intro P hP hn
  simp only [Nat.mod_eq_zero_of_dvd <| by
    simpa only [fixedActiveSet,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hn,pow_zero]

end OAI.SevenEighths.CenteredMomentSecondSixthSource

namespace OAI.SevenEighths.CenteredMomentSecondRadicalFamily
open scoped Classical
open HeckeFamily HeckeRowClosure CanonicalRowCompletion CanonicalQuadraticSieve CompletedGauss
open CenteredMomentSecondCanonical
open CenteredMomentCanonicalFirst (CommonIndex)
open CenteredMomentSecondMovingSupport CenteredMomentSecondSixthReduction
open CenteredMomentSecondSixthSource CenteredMomentRadicalFamily CenteredMomentSecondHeightFamily
open CenteredMomentSecondChildProfile CenteredMomentChildRows CenteredMomentHeckeColumnWindow
open CenteredMomentHeckeExpansion RayFourExpansion

variable (η : Character) (χ : RayCharacter) (C D : EisIdeal) (hC : Supported C)
  (U : Finset <| CommonIndex C D)
include hC

theorem active_radical_product :
    (∏ P : ActiveIndex C D U,⟮activePrime C D U P⟯)=
      ∏ P∈fixedActiveSet C D U,P.val := by
  simp only [activePrime,commonPrime_span C D hC]
  apply Finset.prod_coe_sort

theorem exists_second_radical_family :
    ∃τ : Character,
      τ.modulus.absNorm≤(childCharacter η χ).modulus.absNorm*
        ⟮fixedBadMask⟯.absNorm*⟮(72:Eis)⟯.absNorm*
          (∏P∈fixedActiveSet C D U,P.val).absNorm ∧
      (∀n:Eis,elementCoeff τ n=rowTwist (elementHom <| childCharacter η χ)
        fixedBadMask 1 (reducedNumerator C D U) n) ∧
      ∀I:EisIdeal,Supported I → ∀t:ℝ,
        heightCoeff τ t I=heightCoeff η t I*idealRowHom (reducedNumerator C D U) I*
          rayCharacter χ (primaryGenerator I) := by
  obtain ⟨τ,hM,hN,hτ⟩ := exists_radical_row_presentation (childCharacter η χ) fixedBadMask
    fixedBadMask_ne_zero (dvd_mul_right _ _) (dvd_mul_left _ _)
    (activePrime C D U) (commonPrime_supported C D hC ·.val)
    (activeExponent C D U) <| activeExponent_pos C D U
  have he (n:Eis) : elementCoeff τ n=rowTwist (elementHom <| childCharacter η χ)
      fixedBadMask 1 (reducedNumerator C D U) n := by
    rw [reducedNumerator_active_product]
    exact hτ n
  refine ⟨τ,?_,he,?_⟩
  · rw [←map_prod,active_radical_product C D hC U] at hN
    exact hN
  · intro I hI t
    have ht := idealCoeff_eq_row (childCharacter η χ) τ fixedBadMask 1
      (reducedNumerator C D U) he I
    change idealCoeff τ I*(Ideal.absNorm I:ℂ)^(Complex.I*t)=_
    rw [ht,child_ideal_primary η χ I hI,idealRowHom_argument_mul]
    simp only [one_pow,mul_one]
    rw [heightCoeff_eq_fixed_rowWeight η t I hI]
    simp only [rowWeight,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
    ring_nf

end OAI.SevenEighths.CenteredMomentSecondRadicalFamily

namespace OAI.SevenEighths.CenteredMomentSecondRadicalColumns
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalLedger
open CenteredMomentSecondMovingSupport CenteredMomentSecondSixthReduction
open CenteredMomentSecondSixthSource CenteredMomentCanonicalFirst

variable (C D : EisIdeal) (hC : Supported C) (hD : Supported D)
  (hCD : primeSupport C=primeSupport D) (U : Finset <| CommonIndex C D)
include hC hD hCD

theorem sixthFactor_span_dvd_right :
    ⟮sixthFactor C D U⟯∣D := by
  conv_rhs => rw [←right_ideal_product C D hC hD hCD]
  simp only [sixthFactor,span_finset_product,←Ideal.span_singleton_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro P hP
  apply pow_dvd_pow
  have hd := rightExponent_pos C D P
  have hm : min (leftExponent C D P) (rightExponent C D P)≤rightExponent C D P := min_le_right _ _
  unfold fixedExponent
  split_ifs <;> omega

theorem residual_sixth_coefficient_right
    (I : EisIdeal) (hI : Supported I) (hcop : IsCoprime D I) :
    idealRowHom (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) I=
      idealRowHom (reducedNumerator C D U) I := by
  rw [fixed_sixth_coefficient C D U I hI,ite_eq_left
    <| hcop.symm.of_isCoprime_of_dvd_right <| sixthFactor_span_dvd_right C D hC hD hCD U,mul_one]

end OAI.SevenEighths.CenteredMomentSecondRadicalColumns

namespace OAI.SevenEighths.CenteredMomentSecondReducedPredicate
open scoped Classical
open HeckeFamily HeckeRowClosure CanonicalQuadraticSieve CanonicalRowCompletion
open CenteredExceptionalProfile CenteredMomentFixedRowMask CenteredMomentRestrictedEnergy
open CenteredMomentSecondFamilyTransport CenteredMomentSecondHeightFamily CenteredMomentChildRows
open CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondSixthReduction CenteredMomentCanonicalFirst RayFourExpansion

theorem fixed_mask_change (η : Character) (Q : EisIdeal) (m n A z : Eis)
    (hm:m≠0) (hn:n≠0) (hA:A≠0) (hz:z≠0)
    (hmLam:ConcretePrimeRowBridge.goodLambda∣m) (hm2:(2:Eis)∣m)
    (hnLam:ConcretePrimeRowBridge.goodLambda∣n) (hn2:(2:Eis)∣n) :
    FixedInducingRow η Q m A z ↔ FixedInducingRow η Q n A z := by
  have h1:=fixedInducingRow_mul_mask_iff η Q m n A z hm hn hA hz hmLam hm2
  have h2:=fixedInducingRow_mul_mask_iff η Q n m A z hn hm hA hz hnLam hn2
  rw [mul_comm n m] at h2
  exact h1.symm.trans h2

variable (η τ : Character) (χ : RayCharacter) (C D : EisIdeal) (hC:Supported C)
  (U:Finset <| CommonIndex C D)
  (hτ:∀n:Eis,elementCoeff τ n=rowTwist (elementHom <| childCharacter η χ)
    fixedBadMask 1 (reducedNumerator C D U) n)
  (Q:EisIdeal) (m z:Eis) (hm:m≠0)
include hC hτ hm

theorem actual_reduced_inducing_iff (hz:z≠0)
    (hmLam:ConcretePrimeRowBridge.goodLambda∣m) (hm2:(2:Eis)∣m) :
    FixedInducingRow (childCharacter η χ) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z ↔
      FixedInducingRow τ Q fixedBadMask 1 z := by
  rw [fixed_sixth_inducing_iff _ Q m z hm hz hmLam hm2 C D hC U]
  exact fixed_mask_change (childCharacter η χ) Q m fixedBadMask (reducedNumerator C D U) z
    hm fixedBadMask_ne_zero (reducedNumerator_ne_zero C D hC U) hz hmLam hm2
    (dvd_mul_right _ _) (dvd_mul_left _ _) |>.trans
      (fixedInducingRow_transport η τ χ _ hτ Q z).symm

theorem actual_nonexceptional_iff
    (hmLam:ConcretePrimeRowBridge.goodLambda∣m) (hm2:(2:Eis)∣m) :
    nonexceptional η χ Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z ↔
      z≠0 ∧ ¬FixedInducingRow τ Q fixedBadMask 1 z := by
  unfold nonexceptional
  by_cases hz:z=0
  · simp [*]
  · rw [actual_reduced_inducing_iff η τ χ C D hC U hτ Q m z hm hz hmLam hm2]

end OAI.SevenEighths.CenteredMomentSecondReducedPredicate

namespace OAI.SevenEighths.CenteredMomentNonprincipalGate
open scoped Classical
open HeckeFamily HeckeRowClosure CenteredExceptionalProfile CanonicalRowCompletion
open ConcretePrimeRowBridge

def unitCharacter : Character := Character.ofResidue ⊤ top_ne_bot 1 <| by
  intro u
  exact MulChar.one_apply <| IsUnit.map (Ideal.Quotient.mk ⊤) u.isUnit

theorem unitCharacter_primitive : FiniteFourier.IsPrimitiveOnIdeals unitCharacter.residue := by
  change FiniteFourier.IsPrimitiveOnIdeals (1:MulChar (HeckeO⧸(⊤:HeckeIdeal)) ℂ)
  intro I hI
  exact hI (Subsingleton.elim _ _) |>.elim

theorem unitCharacter_ideal (I:HeckeIdeal) (hI:I≠0) : idealCoeff unitCharacter I=1 := by
  rw [←span_idealGenerator I,idealCoeff_span _ <| idealGenerator_ne_zero I hI]
  change (1:MulChar (HeckeO⧸(⊤:HeckeIdeal)) ℂ) (Ideal.Quotient.mk _ <| idealGenerator I)=1
  rw [show Ideal.Quotient.mk (⊤:HeckeIdeal) (idealGenerator I)=1 from Subsingleton.elim _ _]
  exact map_one _

theorem principal_inducedBy_unit (χ:Character) (hχ:χ.residue=1) : InducedBy χ unitCharacter := by
  intro I
  by_cases hI:I=0
  · grind
  · have hn:=idealGenerator_ne_zero I hI
    rw [unitCharacter_ideal I hI, ←span_idealGenerator I,idealCoeff_span χ hn]
    change χ.residue (Ideal.Quotient.mk χ.modulus <| idealGenerator I)=_
    rw [hχ]
    by_cases hc:IsCoprime ⟮idealGenerator I⟯ χ.modulus
    · rw [ite_eq_left hc]
      exact MulChar.one_apply <| IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mpr hc
    · rw [ite_eq_right hc]
      exact MulChar.map_nonunit _ fun h=>hc <| IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mp h

variable (η χ:Character) (Q:HeckeIdeal) (m A z:HeckeO)
  (hrow:∀n:HeckeO,elementCoeff χ n=rowTwist (elementHom η) m 1 (A*z) n)
include hrow

theorem principal_row_fixed (hχ:χ.residue=1) : FixedInducingRow η Q m A z :=
  ⟨χ,unitCharacter,unitCharacter_primitive,principal_inducedBy_unit χ hχ,le_top,hrow⟩

theorem actual_row_nonprincipal
    (hex:¬FixedInducingRow η Q m A z) : χ.residue≠1 :=
  fun h=>hex <| principal_row_fixed η χ Q m A z hrow h

end OAI.SevenEighths.CenteredMomentNonprincipalGate

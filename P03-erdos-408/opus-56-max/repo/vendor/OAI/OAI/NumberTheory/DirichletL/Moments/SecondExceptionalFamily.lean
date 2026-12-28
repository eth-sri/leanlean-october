module

public import OAI.NumberTheory.DirichletL.Moments.SecondLiveFamily
public import OAI.NumberTheory.DirichletL.Moments.ReflectedSource
public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalBudget
public import OAI.NumberTheory.DirichletL.Hecke.PrimeScale

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondExceptionalFamily

open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss CenteredMomentSecondCanonical CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalLedger CenteredMomentPartitionNorm CenteredMomentSecondHeightFamily CenteredMomentSecondRadicalBudget CenteredMomentSecondRetainedWidth CenteredMomentSecondSixthReduction CenteredMomentSecondSixthSource CenteredMomentSecondReducedPredicate CenteredMomentSecondLiveBlock CenteredMomentSecondPhysicalBlock CenteredMomentHeckeColumnWindow CenteredMomentChildRows CenteredMomentRestrictedEnergy CenteredMomentSectorLocalization RayFourExpansion CenteredExceptionalProfile CenteredMomentReflectedSource

local notation "O" => HeckeFamily.O

theorem span_thirty_six_norm : (Ideal.span {(36:O)}).absNorm=1296 := by
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
  exact ActualEisensteinCubic.rational_modulus_card 36 (by norm_num)

theorem reflected_modulus_bound (τ) :
    (reflected τ).modulus.absNorm≤1296*τ.modulus.absNorm := by
  have h := HeckePrimeScale.product_modulus_bound τ (HeckeUnitRows.character (-1:Oˣ))
  change (reflected τ).modulus.absNorm≤τ.modulus.absNorm*(Ideal.span {(36:O)}).absNorm at h
  simpa only [span_thirty_six_norm,mul_comm] using h

section
variable (C D : Ideal O) (hC : Supported C)
include hC

theorem common_subproduct_dvd_left
    (hCD:primeSupport C=primeSupport D) (S:Finset (CommonIndex C D)) :
    ∏P∈S,P.val ∣C := by
  have h₂ : ∏P:CommonIndex C D,P.val ∣
      ∏P:CommonIndex C D,Ideal.span {commonPrime C D P}^leftExponent C D P := by
    apply Finset.prod_dvd_prod_of_dvd
    intro P _
    rw [commonPrime_span C D hC]
    exact dvd_pow_self _ (Nat.ne_zero_of_lt (leftExponent_pos C D P))
  rw [left_ideal_product C D hC hCD] at h₂
  exact (Finset.prod_dvd_prod_of_subset S Finset.univ
        (fun P=>P.val) (Finset.subset_univ S)).trans h₂

theorem common_subproduct_dvd_right (hD:Supported D)
    (hCD:primeSupport C=primeSupport D) (S:Finset (CommonIndex C D)) :
    ∏P∈S,P.val ∣D := by
  have h₂ : ∏P:CommonIndex C D,P.val ∣
      ∏P:CommonIndex C D,Ideal.span {commonPrime C D P}^rightExponent C D P := by
    apply Finset.prod_dvd_prod_of_dvd
    intro P _
    rw [commonPrime_span C D hC]
    exact dvd_pow_self _ (Nat.ne_zero_of_lt (rightExponent_pos C D P))
  rw [right_ideal_product C D hC hD hCD] at h₂
  exact (Finset.prod_dvd_prod_of_subset S Finset.univ
        (fun P=>P.val) (Finset.subset_univ S)).trans h₂

theorem selected_nonunit_product
    (U) :
    (∏P∈U,P.val)*Ideal.span {nonunitFrequencyGenerator C D U}=
      ∏P∈U∪nonunitPartitionSet C D U,P.val := by
  rw [Finset.prod_union (by
      apply Finset.disjoint_left.mpr
      intro P hP hV
      exact (Finset.mem_sdiff.mp hV).2 hP),nonunitFrequencyGenerator_span]
  simp only [unitIdeal,commonPrime_span C D hC]

end

structure Family (η:Character) (C D:Ideal O) (hC:Supported C) (hD:Supported D)
    (U:Finset (CommonIndex C D)) (τ:RayCharacter→Character) : Prop where
  element_eq : ∀χ n,elementCoeff (τ χ) n=
    rowTwist (HeckeRowClosure.elementHom (childCharacter η χ))
      fixedBadMask 1 (reducedNumerator C D U) n
  height_eq : ∀χ I,Supported I→ IsCoprime C I ∨ IsCoprime D I →∀t,
    heightCoeff (τ χ) t I=heightCoeff η t I*
      idealRowHom (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) I*
      rayCharacter χ (primaryGenerator I)
  physical_budget : ∀(t:ℝ)(S:Finset (Ideal O))(β:Ideal O→ℂ)(R:ℝ)(rows:Finset O)
      (W:𝓢(ℝ,ℂ))(K:ℝ),0<K→∀n:Fin 4→ℤ,
    physicalBlock η t S β C D hC hD U R rows W K n≠0→∀χ,
    (τ χ).modulus.absNorm≤η.modulus.absNorm*fixedFactor*(∏P∈U,P.val).absNorm*
      (Ideal.span {nonunitFrequencyGenerator C D U}).absNorm ∧
    ∀Z:ℝ,1<Z→∀z∈liveRows C D U R rows,
      Real.logb Z (normValue z)+Real.logb Z ((τ χ).modulus.absNorm:ℝ)≤
        Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-
        Real.logb Z (normValue (commonFrequencyGenerator C D))+
        Real.logb Z ((∏P∈U,P.val).absNorm:ℝ)+Real.logb Z (4*(fixedFactor:ℝ))

theorem exists_exceptional_family (η) (C D:Ideal O)
    (hC:Supported C) (hD:Supported D) (hCD:primeSupport C=primeSupport D)
    (U) : ∃τ,Family η C D hC hD U τ := by
  choose τ he ht hrest using fun χ=>show ∃τ : Character, (∀n:O,elementCoeff τ n=rowTwist (HeckeRowClosure.elementHom (childCharacter η χ)) fixedBadMask 1 (CenteredMomentSecondSixthReduction.reducedNumerator C D U) n) ∧ (∀I:Ideal O,Supported I → ∀t:ℝ,heightCoeff τ t I=heightCoeff η t I* idealRowHom (CenteredMomentSecondSixthReduction.reducedNumerator C D U) I* rayCharacter χ (primaryGenerator I)) ∧ ∀hD : Supported D,CompletedGauss.primeSupport C=CompletedGauss.primeSupport D → ∀w:O,OAI.SevenEighths.CenteredMomentSupport.idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0 → τ.modulus.absNorm≤η.modulus.absNorm*fixedFactor*(∏P∈U,P.val).absNorm* (Ideal.span {nonunitFrequencyGenerator C D U}).absNorm ∧ ∀Z R:ℝ,1<Z → ∀z:O, retainedWeight R (normValue (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *z))≠0 → 0<R ∧ z≠0 ∧ 1≤normValue z ∧ normValue z≤4*R/(normValue (commonFrequencyGenerator C D)*normValue (nonunitFrequencyGenerator C D U)) ∧ Real.logb Z (max 1 (4*R/(normValue (commonFrequencyGenerator C D)* normValue (nonunitFrequencyGenerator C D U))))+Real.logb Z (τ.modulus.absNorm:ℝ)≤ Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-Real.logb Z (normValue (commonFrequencyGenerator C D))+ Real.logb Z ((∏P∈U,P.val).absNorm:ℝ)+Real.logb Z (4*(fixedFactor:ℝ)) ∧ Real.logb Z (normValue z)+Real.logb Z (τ.modulus.absNorm:ℝ)≤ Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-Real.logb Z (normValue (commonFrequencyGenerator C D))+ Real.logb Z ((∏P∈U,P.val).absNorm:ℝ)+Real.logb Z (4*(fixedFactor:ℝ)) by
      obtain ⟨τ,he,ht,hN⟩:=show ∃τ : Character, (∀n:O,elementCoeff τ n=rowTwist (HeckeRowClosure.elementHom (childCharacter η χ)) fixedBadMask 1 (CenteredMomentSecondSixthReduction.reducedNumerator C D U) n) ∧ (∀I:Ideal O,Supported I → ∀t:ℝ,heightCoeff τ t I=heightCoeff η t I* idealRowHom (CenteredMomentSecondSixthReduction.reducedNumerator C D U) I* rayCharacter χ (primaryGenerator I)) ∧ ∀(hD : Supported D),CompletedGauss.primeSupport C=CompletedGauss.primeSupport D → ∀w:O,OAI.SevenEighths.CenteredMomentSupport.idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0 → τ.modulus.absNorm≤η.modulus.absNorm*fixedFactor* (∏P∈U,P.val).absNorm*(Ideal.span {nonunitFrequencyGenerator C D U}).absNorm by
          obtain ⟨τ,hN,he,ht⟩ := show ∃τ : Character, τ.modulus.absNorm≤(childCharacter η χ).modulus.absNorm* (Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm* (∏P∈OAI.SevenEighths.CenteredMomentSecondMovingSupport.fixedActiveSet C D U,P.val).absNorm ∧ (∀n:O,elementCoeff τ n=rowTwist (OAI.SevenEighths.HeckeRowClosure.elementHom (childCharacter η χ)) fixedBadMask 1 (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) n) ∧ ∀I:Ideal O,Supported I → ∀t:ℝ, heightCoeff τ t I=heightCoeff η t I*idealRowHom (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) I* rayCharacter χ (primaryGenerator I) by
              obtain ⟨τ,hM,hN,hτ⟩ := OAI.SevenEighths.CenteredMomentRadicalFamily.exists_radical_row_presentation (childCharacter η χ) fixedBadMask
                fixedBadMask_ne_zero (dvd_mul_right _ _) (dvd_mul_left _ _)
                (OAI.SevenEighths.CenteredMomentSecondSixthSource.activePrime C D U) (fun P=>commonPrime_supported C D hC P.val)
                (OAI.SevenEighths.CenteredMomentSecondSixthSource.activeExponent C D U) (fun P => Nat.pos_of_ne_zero (fun h=>((Finset.mem_filter.mp P.property).2) (Nat.dvd_of_mod_eq_zero h)))
              have he (n:O) : elementCoeff τ n=rowTwist (OAI.SevenEighths.HeckeRowClosure.elementHom (childCharacter η χ))
                  fixedBadMask 1 (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) n := by
                rw [OAI.SevenEighths.CenteredMomentSecondSixthSource.reducedNumerator_active_product]
                exact hτ n
              refine ⟨τ,?_,he,?_⟩
              · rwa [←map_prod, show ∏ P : OAI.SevenEighths.CenteredMomentSecondSixthSource.ActiveIndex C D U,Ideal.span {OAI.SevenEighths.CenteredMomentSecondSixthSource.activePrime C D U P} = ∏ P∈OAI.SevenEighths.CenteredMomentSecondMovingSupport.fixedActiveSet C D U,P.val by
                  simp only [OAI.SevenEighths.CenteredMomentSecondSixthSource.activePrime,commonPrime_span C D hC]
                  exact Finset.prod_coe_sort _ (fun P : CommonIndex C D=>P.val)] at hN
              · intro I hI t
                change idealCoeff τ I* Ideal.absNorm I ^(Complex.I*t)=_
                rw [OAI.SevenEighths.HeckeRowClosure.idealCoeff_eq_row (childCharacter η χ) τ fixedBadMask 1
                      (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) he I,OAI.SevenEighths.CenteredMomentSecondChildProfile.child_ideal_primary η χ I hI,idealRowHom_argument_mul]
                simp only [one_pow,mul_one]
                rw [heightCoeff_eq_fixed_rowWeight η t I hI]
                simp only [OAI.SevenEighths.CenteredMomentHeckeExpansion.rowWeight,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
                ring_nf
          refine ⟨τ,he,ht,?_⟩
          intro hD hCD w hne
          apply hN.trans
          calc
            _≤_ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (child_modulus_bound η χ))) (show (∏P∈OAI.SevenEighths.CenteredMomentSecondMovingSupport.fixedActiveSet C D U,P.val).absNorm≤ (∏P∈U,P.val).absNorm*(Ideal.span {nonunitFrequencyGenerator C D U}).absNorm by
                  have hp (S : Finset (CommonIndex C D)) : ∏P∈S,P.val ≠0 :=
                    Finset.prod_ne_zero_iff.mpr (fun P _=>(commonPrime_supported_ideal C D hC P).1)
                  simpa  using Nat.le_of_dvd
                    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero (hp U) (by
                        rw [OAI.SevenEighths.CenteredMomentSecondCanonicalLedger.nonunitFrequencyGenerator_span]
                        simpa only [OAI.SevenEighths.CenteredMomentPartitionNorm.unitIdeal,commonPrime_span C D hC] using hp _))))
                    (map_dvd Ideal.absNorm (show ∏P∈OAI.SevenEighths.CenteredMomentSecondMovingSupport.fixedActiveSet C D U,P.val ∣ (∏P∈U,P.val)*Ideal.span {nonunitFrequencyGenerator C D U} by
                        have hd := Finset.prod_dvd_prod_of_subset (OAI.SevenEighths.CenteredMomentSecondMovingSupport.fixedActiveSet C D U)
                          (U∪nonunitPartitionSet C D U) (fun P:CommonIndex C D=>P.val)
                          (by
                              intro P hP
                              have ha := (Finset.mem_filter.mp hP).2
                              by_contra hn
                              have hV : P∉nonunitPartitionSet C D U := by grind
                              have heq : ¬(leftExponent C D P=rightExponent C D P ∧ ¬6∣leftExponent C D P) := by
                                intro he
                                exact hV (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,by grind⟩)
                              rw [OAI.SevenEighths.CenteredMomentSecondMovingSupport.fixedExponent,ite_eq_right hV,add_zero] at ha
                              grind [OAI.SevenEighths.CenteredMomentSecondMovingSupport.actual_unequal_min_six])
                        have hdis : Disjoint U (nonunitPartitionSet C D U) := by
                          apply Finset.disjoint_left.mpr
                          intro P hP hV
                          exact (Finset.mem_sdiff.mp hV).2 hP
                        rw [Finset.prod_union hdis] at hd
                        rw [OAI.SevenEighths.CenteredMomentSecondCanonicalLedger.nonunitFrequencyGenerator_span]
                        simpa only [OAI.SevenEighths.CenteredMomentPartitionNorm.unitIdeal,commonPrime_span C D hC] using hd)))
            _=_ := by unfold fixedFactor;ring
      refine ⟨τ,he,ht,?_⟩
      intro hD hCD w hw
      have hb:=hN hD hCD w hw
      refine ⟨hb,?_⟩
      intro Z R hZ z hz
      have hU : ∏P∈U,P.val ≠0:=Finset.prod_ne_zero_iff.mpr
        (fun P _=>(commonPrime_supported_ideal C D hC P).1)
      obtain ⟨hR,_,_,hne,h1,hrow,_⟩:=retained_geometry R _ _ z hz
      exact ⟨hR,hne,h1,hrow,retained_log_budget η τ _ _ z _ hU hb R Z hZ hz,
        retained_row_log_budget η τ _ _ z _ hU hb R Z hZ hz⟩
  refine ⟨τ,he,?_,?_⟩
  · intro χ I hI hi t
    rw [ht χ I hI t]
    rcases hi with hi|hi
    · rw [show idealRowHom (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) I= idealRowHom (reducedNumerator C D U) I by
        rw [fixed_sixth_coefficient C D U I hI,ite_eq_left
          (hi.symm.of_isCoprime_of_dvd_right (by
              conv_rhs => rw [←left_ideal_product C D hC hCD]
              simp only [sixthFactor,span_finset_product,←Ideal.span_singleton_pow]
              apply Finset.prod_dvd_prod_of_dvd
              intro P hP
              apply pow_dvd_pow
              have hc := leftExponent_pos C D P
              have hm : min (leftExponent C D P) (rightExponent C D P)≤leftExponent C D P := min_le_left _ _
              unfold OAI.SevenEighths.CenteredMomentSecondMovingSupport.fixedExponent
              grind)),mul_one]]
    · rw [show idealRowHom (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) I= idealRowHom (reducedNumerator C D U) I by
        rw [fixed_sixth_coefficient C D U I hI,ite_eq_left
          (hi.symm.of_isCoprime_of_dvd_right (by
              conv_rhs => rw [←right_ideal_product C D hC hD hCD]
              simp only [sixthFactor,span_finset_product,←Ideal.span_singleton_pow]
              apply Finset.prod_dvd_prod_of_dvd
              intro P hP
              apply pow_dvd_pow
              have hd := rightExponent_pos C D P
              have hm : min (leftExponent C D P) (rightExponent C D P)≤rightExponent C D P := min_le_right _ _
              unfold OAI.SevenEighths.CenteredMomentSecondMovingSupport.fixedExponent
              grind)),mul_one]]
  · intro t S β R rows W K hK n hne χ
    obtain ⟨w,_,hwc⟩:=show ∃z∈ liveRows C D U R rows,OAI.SevenEighths.CenteredMomentSupport.idealCorrelation C D hC hD (commonFrequencyGenerator C D*(nonunitFrequencyGenerator C D U*z))≠0 by
        have hne : physicalBlock η t S β C D hC hD U R (liveRows C D U R rows) W K n≠0 := (by rwa [←physicalBlock_live_rows η t S β C D hC hD U R rows W K n])
        rw [physicalBlock_eq η t S β C D hC hD U R (liveRows C D U R rows) (fun z hz=>(liveRows_geometry C D U R rows z hz).2.1) W K hK n] at hne
        by_contra hn
        push Not at hn
        apply right_ne_zero_of_mul hne
        have hz : ∀z∈ liveRows C D U R rows,OAI.SevenEighths.CenteredMomentSupport.idealCorrelation C D hC hD (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *z)=0 := (fun z hz=>by simpa only [mul_assoc] using hn z hz)
        unfold normalizedBlock
        apply Finset.sum_eq_zero
        intro z hzr
        let F:O→Ideal O→Ideal O→ℂ:=fun _ I J=>
          OAI.SevenEighths.CenteredMomentSmooth.wholeKernel W (fun _=>OAI.SevenEighths.CenteredMomentLogDyadic.logAnnulus)
            (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
            (Real.log (OAI.SevenEighths.CenteredMomentSecondWholeKernel.secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K/
              dyadicScale (n 0))) (Real.log (normValue z/dyadicScale (n 1)))
            (Real.log ((Ideal.absNorm I:ℝ)/dyadicScale (n 2)))
            (Real.log ((Ideal.absNorm J:ℝ)/dyadicScale (n 3)))
        have he:=OAI.SevenEighths.CenteredMomentSecondSectorFrequency.sectorFrequency_zero_of_common η t S β C D hC hD hCD F
          (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *z) (hz z hzr)
        simpa only [OAI.SevenEighths.CenteredMomentSecondSectorFrequency.sectorFrequency,F,mul_zero] using congrArg (fun x=>OAI.SevenEighths.CenteredMomentSecondCanonicalScalar.retainedScalar C D U R z*x) he
    obtain ⟨hN,hwidth⟩:=hrest χ hD hCD _ hwc
    refine ⟨hN,?_⟩
    intro Z hZ z hz
    exact (hwidth Z R hZ z (liveRows_weight C D U R rows z hz)).2.2.2.2.2

namespace Family

variable {η:Character} {C D:Ideal O} {hC:Supported C} {hD:Supported D}
  {U:Finset (CommonIndex C D)} {τ:RayCharacter→Character}

variable (h : Family η C D hC hD U τ)
include h

section
variable (χ : RayCharacter) (Q : Ideal O) (m z : O) (hm : m≠0)
include hm

theorem nonexceptional_iff (hml:ConcretePrimeRowBridge.goodLambda∣m) (hm2: 2 ∣m) :
    nonexceptional η χ Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z ↔
      z≠0 ∧ ¬FixedInducingRow (τ χ) Q fixedBadMask 1 z :=
  by
      have hτ := (h.element_eq χ)
      unfold nonexceptional
      grind [actual_reduced_inducing_iff]

theorem inducing_iff (hz:z≠0)
    (hml:ConcretePrimeRowBridge.goodLambda∣m) (hm2: 2 ∣m) :
    FixedInducingRow (childCharacter η χ) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z ↔
      FixedInducingRow (τ χ) Q fixedBadMask 1 z :=
  actual_reduced_inducing_iff η (τ χ) χ C D hC U (h.element_eq χ) Q m z hm hz hml hm2

end

theorem physical_conductor_bounds
    (hCD:primeSupport C=primeSupport D)
    (t)(S:Finset (Ideal O))(β:Ideal O→ℂ)(R)(rows:Finset O)
    (W)(K)(hK:0<K)(n)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)(χ) :
    (τ χ).modulus.absNorm≤η.modulus.absNorm*fixedFactor*C.absNorm ∧
    (τ χ).modulus.absNorm≤η.modulus.absNorm*fixedFactor*D.absNorm := by
  have hN := (h.physical_budget t S β R rows W K hK n hne χ).1
  obtain ⟨h₁,h₂⟩ := show (∏P∈U,P.val).absNorm*(Ideal.span {nonunitFrequencyGenerator C D U}).absNorm≤C.absNorm ∧ (∏P∈U,P.val).absNorm*(Ideal.span {nonunitFrequencyGenerator C D U}).absNorm≤D.absNorm by
      obtain ⟨h₁,h₂⟩ := show (∏P∈U,P.val)*Ideal.span {nonunitFrequencyGenerator C D U}∣C ∧ (∏P∈U,P.val)*Ideal.span {nonunitFrequencyGenerator C D U}∣D by grind [selected_nonunit_product, common_subproduct_dvd_left, common_subproduct_dvd_right]
      constructor
      · simpa  using Nat.le_of_dvd
          (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC.1)) (map_dvd Ideal.absNorm h₁)
      · simpa  using Nat.le_of_dvd
          (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD.1)) (map_dvd Ideal.absNorm h₂)
  constructor
  · exact hN.trans <| by
      simpa only [mul_assoc] using Nat.mul_le_mul_left (η.modulus.absNorm*fixedFactor) h₁
  · exact hN.trans <| by
      simpa only [mul_assoc] using Nat.mul_le_mul_left (η.modulus.absNorm*fixedFactor) h₂

end Family

def expandedConductor (τ:Character)(R C:Ideal O)(z:O) :=
  τ.modulus.absNorm*(Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm*
    (R.absNorm*C.absNorm)*(Ideal.span {z}).absNorm

def expandedFactor (η:Character) :=
  1296*η.modulus.absNorm*fixedFactor*(Ideal.span {fixedBadMask}).absNorm*
    (Ideal.span {(72:O)}).absNorm

theorem live_norm_le_four_radius (C D)(U)
    (radius)(rows)(z)(hz:z∈liveRows C D U radius rows) :
    normValue z≤4*radius := by
  obtain ⟨hr,hg,hv,_,_,hn,_⟩ := retained_geometry radius
    (commonFrequencyGenerator C D) (nonunitFrequencyGenerator C D U) z
    (liveRows_weight C D U radius rows z hz)
  have hG := normValue_ge_one _ hg
  have hV := normValue_ge_one _ hv
  exact hn.trans (div_le_self (by positivity) (by nlinarith))

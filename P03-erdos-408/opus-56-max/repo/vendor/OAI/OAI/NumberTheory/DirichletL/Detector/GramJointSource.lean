module

public import OAI.NumberTheory.DirichletL.Detector.GramJoint

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open ProbePhysical CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss RayFourExpansion CenteredMomentSupportedCorrelation

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {ι : Type*} [Fintype ι]

variable (S : Finset Id) (hS : ∀P∈S,P.IsMaximal)

theorem jointExtension_source (σ)
    (C k : O) (hC : Supported (Ideal.span {C}))
    (u) (a b) (r : O) (hr : Supported (Ideal.span {r}))
    (hpr : λ₀^2∣r-1) (hk : k=u.val*λ₀^a*(2:O)^b*r)
    (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,λ₀∉P i) (c)
    (hc : ∀i,1≤c i) (hcop : Pairwise (Function.onFun IsCoprime P))
    (he : Ideal.span {C}=∏i,P i^c i)
    [Fintype (O⧸∏i,P i^c i)] [∀i,Fintype (O⧸P i^c i)]
    (n₁ n₂ : O) (h₁ : Supported (Ideal.span {n₁})) (h₂ : Supported (Ideal.span {n₂}))
    (hp₁ : λ₀^2∣n₁-1) (hp₂ : λ₀^2∣n₂-1) (hn : IsCoprime n₁ n₂) :
    jointExtension S hS σ C k u a b r hr P hg c n₁ n₂=
      primaryCoefficient S hS σ (C*n₁)*star (primaryCoefficient S hS σ (C*n₂))*
        actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁)
          (supported_mul_elements C n₂ hC h₂) (C*k) := by
  rw [show actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁) (supported_mul_elements C n₂ hC h₂) (C*k)= idealRowHom k (Ideal.span {n₁})*star (idealRowHom (-k) (Ideal.span {n₂}))* sexticReciprocityPhase n₁ n₂*actualCommon C hC n₁ n₂ k by
      obtain ⟨a,b,hab⟩ := hn
      rw [show actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁) (supported_mul_elements C n₂ hC h₂) (C*k)= idealRowHom (b*k) (Ideal.span {n₁})*star (idealRowHom (-a*k) (Ideal.span {n₂})) * actualCommon C hC n₁ n₂ k by
          have hc := supported_element_ne_zero C hC
          have h₁n := supported_element_ne_zero n₁ h₁
          let := OAI.ConcreteTraceCRT.finite_quotient_span hc
          let := OAI.ConcreteTraceCRT.finite_quotient_span (mul_ne_zero hc h₁n)
          let := OAI.ConcreteTraceCRT.finite_quotient_span (mul_ne_zero hc (supported_element_ne_zero n₂ h₂))
          let : Fintype (ResidueQ C) := Fintype.ofFinite _
          let : Fintype (ResidueQ (C*n₁)) := Fintype.ofFinite _
          let : Fintype (ResidueQ (C*n₂)) := Fintype.ofFinite _
          change OAI.SevenEighths.CenteredMomentCorrelation.fullModulusCorrelation (C*n₁) (C*n₂) _ _ (C*k)=_
          rw [fullModulusCorrelation_parameter C n₁ n₂ a b k hc h₁n hab,
            actualCommon_parameter C hC n₁ n₂ a b k hab,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
          rw [leftParam_mk,rightParam_mk,supportedModulusCharacter_mul C n₁ hC h₁,
            supportedModulusCharacter_mul C n₂ hC h₂]
          simp only [←map_mul,←map_add]
          simp only [supportedModulusCharacter_mk,show idealRowHom (b*k+n₁*t) (Ideal.span {n₁})=idealRowHom (b*k) (Ideal.span {n₁}) by
              apply idealRowHom_congr_mod
              exact Ideal.mem_span_singleton.mpr ⟨t,by ring⟩,show idealRowHom (-a*k+n₂*t) (Ideal.span {n₂})=idealRowHom (-a*k) (Ideal.span {n₂}) by
              apply idealRowHom_congr_mod
              exact Ideal.mem_span_singleton.mpr ⟨t,by ring⟩,star_mul]
          ring]
      have h₁b := supported_bezout_inverse n₁ n₂ a b h₁ hab
      rw [idealRowHom_argument_mul,show idealRowHom (-a*k) (Ideal.span {n₂})= idealRowHom a (Ideal.span {n₂})*idealRowHom (-k) (Ideal.span {n₂}) by rw [show -a*k=a* -k by ring,idealRowHom_argument_mul],h₁b,supported_bezout_inverse n₂ n₁ b a h₂ (by simpa only [add_comm] using hab),star_mul,star_star]
      let := OAI.ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero n₁ h₁)
      let : Fintype (ResidueQ n₁) := Fintype.ofFinite _
      have hphase := supported_opposite_phase n₁ n₂ h₁ h₂ hp₁ hp₂ ⟨a,b,hab⟩
      grind,
    show actualCommon C hC n₁ n₂ k=globalExtension P hg c n₁ n₂ k by
        let := OAI.ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero C hC)
        let : Fintype (O⧸Ideal.span {C}) := Fintype.ofFinite _
        let e := Ideal.quotEquivOfEq he
        rw [actualCommon,show supportedModulusCharacter C hC = fun x=>OAI.SevenEighths.CenteredMomentCanonical.canonicalCRTCharacter P hg c hc hcop (e x) by
            funext x
            obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
            rw [show e _=Ideal.Quotient.mk _ x from Ideal.quotEquivOfEq_mk he x,
              OAI.SevenEighths.CenteredMomentCanonical.canonicalCRTCharacter_mk,supportedModulusCharacter_mk,he],OAI.SevenEighths.CenteredMomentCorrelation.fullCorrelation_ringEquiv e]
        exact show OAI.SevenEighths.CenteredMomentCorrelation.fullCorrelation (fun x : O⧸∏i,P i^c i=>Ideal.Quotient.mk _ n₂*x) (fun y : O⧸∏i,P i^c i=>Ideal.Quotient.mk _ n₁*y) (OAI.SevenEighths.CenteredMomentCanonical.canonicalCRTCharacter P hg c hc hcop) (OAI.SevenEighths.CenteredMomentCanonical.canonicalCRTCharacter P hg c hc hcop) (Ideal.Quotient.mk _ k)=globalExtension P hg c n₁ n₂ k by
            rw [show OAI.SevenEighths.CenteredMomentCorrelation.fullCorrelation (fun x=>Ideal.Quotient.mk _ n₂*x) (fun y=>Ideal.Quotient.mk _ n₁*y) (OAI.SevenEighths.CenteredMomentCanonical.canonicalCRTCharacter P hg c hc hcop) (OAI.SevenEighths.CenteredMomentCanonical.canonicalCRTCharacter P hg c hc hcop) (Ideal.Quotient.mk _ k) = ∏i,OAI.SevenEighths.CenteredMomentCorrelation.fullCorrelation (fun x=>Ideal.Quotient.mk _ n₂*x) (fun y=>Ideal.Quotient.mk _ n₁*y) (OAI.SevenEighths.CenteredMomentCanonical.primePowerRow (P i) (hg i) (hc i)) (OAI.SevenEighths.CenteredMomentCanonical.primePowerRow (P i) (hg i) (hc i)) (Ideal.Quotient.mk _ k) by
                simpa  using OAI.SevenEighths.CenteredMomentCanonical.canonicalCRTCorrelation P hg c hc hcop
                        (Ideal.Quotient.mk _ n₁) (Ideal.Quotient.mk _ n₂) (Ideal.Quotient.mk _ k)]
            apply Finset.prod_congr rfl
            intro i hi
            apply primePower_common_extension
            by_contra h
            push Not at h
            obtain ⟨a,b,hab⟩ := hn
            exact (Ideal.IsMaximal.ne_top (I:=P i) inferInstance) ((Ideal.eq_top_iff_one (P i)).mpr (by
                rw [←hab]
                exact (P i).add_mem ((P i).mul_mem_left a h.1) ((P i).mul_mem_left b h.2))),
    ←numeratorExtension_primary u a b r k n₁ hr hpr hk h₁ hp₁,
    ← show numeratorExtension (-u) a b r hr n₂=idealRowHom (-k) (Ideal.span {n₂}) by
        apply numeratorExtension_primary _ _ _ _ _ _ hr hpr _ h₂ hp₂
        simp only [Units.val_neg,hk]
        ring]
  simp only [jointExtension,jointFixed,numeratorExtension,MonoidHom.mul_apply,
    movingNumeratorRow,MonoidHom.coe_mk,OneHom.coe_mk,star_mul]
  ring

lemma lowGramCoefficient_eq_primary
    (hbad : fixedBadPrimes⊆S) (σ) (s) :
    lowGramCoefficient (calibrationForSet S hS) σ s=
      primaryCoefficient S hS σ (primaryGenerator s.val) := by
  rw [primaryCoefficient,ite_eq_left (show λ₀^2∣primaryGenerator s.val-1 from (primaryGenerator_spec s.val
        (supported_primaryGenerator_ne_zero s.val s.property)).2)]
  unfold lowGramCoefficient gramCoefficientExtension
  change (if physicalRay (primaryGenerator s.val)=σ then _ else 0)=_
  rw [show lowArithmeticCoefficient (calibrationForSet S hS) s= (calibrationForSet S hS).tau⁻¹* gramPeriodicMonoid (calibrationForSet S hS) (calibrationForSet S hS).generator (calibrationLowData S hS) (primaryGenerator s.val) by
      let C := calibrationForSet S hS
      have hn := supported_primaryGenerator_ne_zero s.val s.property
      have he := (primaryGenerator_spec s.val hn).1
      have hb := calibration_generator_bad S hS hbad
      by_cases hc : IsCoprime C.generator (primaryGenerator s.val)
      · rw [lowArithmeticCoefficient,ite_eq_left (by
            rw [show C.excluded=S from calibrationForSet_excluded S hS,←he]
            exact (calibration_coprime_iff_excluded_span S hS _).mp hc),
          show gramPeriodicMonoid C C.generator (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS) (OAI.CompletedGauss.primaryGenerator ↑s)=(C.residueMonoid (OAI.CompletedGauss.primaryGenerator ↑s))⁻¹*OAI.CanonicalRowCompletion.idealRowHom C.generator (Ideal.span { OAI.CompletedGauss.primaryGenerator ↑s }) by
              have he := OAI.CanonicalRowCompletion.rowTwist_eq_actualPeriodicRow_primary 1 C.generator 1 C.generator hb.1 hb.2
                (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorUnit (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorLambda (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorTwo (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorGood (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorSupported
                (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorPrimary (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorFactor (OAI.CompletedGauss.primaryGenerator ↑s) ((primaryGenerator_spec s.val hn).2)
              rw [OAI.CanonicalRowCompletion.rowTwist_extract_sixth_mask _ _ _ _ _ ((supported_span_primaryGenerator_iff s.val).mpr s.property)] at he
              simp only [MonoidHom.one_apply,show OAI.CanonicalRowCompletion.coprimalityMask C.generator (OAI.CompletedGauss.primaryGenerator ↑s)=1 by
                  change (if IsCoprime C.generator (OAI.CompletedGauss.primaryGenerator ↑s) then 1 else 0)=1
                  grind,one_mul,one_pow] at he
              change star (C.residueMonoid (OAI.CompletedGauss.primaryGenerator ↑s))*_=_
              rw [←he]
              congr 1
              let := OAI.ConcreteTraceCRT.finite_quotient_span C.generator_ne_zero
              let : Fintype (O⧸Ideal.span {C.generator}) := Fintype.ofFinite _
              change star (C.residue (Ideal.Quotient.mk _ (OAI.CompletedGauss.primaryGenerator ↑s)))=(C.residue (Ideal.Quotient.mk _ (OAI.CompletedGauss.primaryGenerator ↑s)))⁻¹
              rw [MulChar.star_apply',MulChar.inv_apply_eq_inv'],he]
        ring
      · rw [lowArithmeticCoefficient,ite_eq_right (by
            rw [show C.excluded=S from calibrationForSet_excluded S hS,←he]
            exact fun h=>hc ((calibration_coprime_iff_excluded_span S hS _).mpr h)),gramPeriodicMonoid_zero C C.generator _ _ hc,mul_zero]]

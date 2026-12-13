module

public import OAI.NumberTheory.DirichletL.Detector.LowSeparated
public import OAI.NumberTheory.DirichletL.Detector.LowColumnBounds

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical ContDiff

def lowNumeratorWeight (C : CalibrationData) (Ω : ℝ→ℂ) (X Y : ℝ) (m : Eis) (v : ℝ) : ℂ :=
  Ω (elementNorm m/lowPhysicalScale C X Y)*C.residueMonoid m*
    ((elementNorm m/lowPhysicalScale C X Y:ℝ):ℂ)^(-((v:ℂ)*Complex.I))

lemma lowOuterCutoff_norm (a b x : ℝ) : ‖lowOuterCutoff a b x‖≤1 := by
  rw [lowOuterCutoff,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg <| Real.smoothTransition.nonneg _,abs_of_nonneg <| Real.smoothTransition.nonneg _]
  exact mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) |>.trans <| Real.smoothTransition.le_one _

lemma lowNumeratorWeight_norm (C : CalibrationData) (Ω : ℝ→ℂ)
    (hΩ : ∀x,‖Ω x‖≤1) (hΩ0 : Ω 0=0) (X Y : ℝ) (hX : 0<X) (hY : 0<Y) (m : Eis) (v : ℝ) :
    ‖lowNumeratorWeight C Ω X Y m v‖≤1 := by
  by_cases hm : m=0
  · simp [lowNumeratorWeight,hm,elementNorm,hΩ0]
  have hmpos : 0<elementNorm m := by
    unfold elementNorm
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hm
  rw [lowNumeratorWeight,norm_mul,norm_mul,show -((v:ℂ)*Complex.I)=((-v:ℝ):ℂ)*Complex.I by simp,
    low_mellin_phase_norm _ (-v) <| div_pos hmpos <| lowPhysicalScale_pos C X Y hX hY,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (hΩ _) |>.trans <| C.residueMonoid_norm_le_one m

open CompletedGauss CanonicalQuadraticSieve RayFourExpansion CenteredMomentGaussEnergy

variable (a b : ℝ)

section
variable (ha : 0<a) (hb : 0<b) (Q : ℝ) (hQ : 0<Q)

def lowNumeratorRows : Finset Eis :=
  elementWindow_finite_support (lowOuterCutoff a b) (lowOuterCutoff_compact a b ha hb) Q hQ |>.toFinset

lemma lowNumeratorRows_mem (m : Eis) :
    m∈lowNumeratorRows a b ha hb Q hQ ↔ lowOuterCutoff a b (elementNorm m/Q)≠0 := by
  simp only [lowNumeratorRows,Set.Finite.mem_toFinset,Function.mem_support]

end

def lowGaussMajorant (ha : 0<a) (hb : 0<b) : 𝒮ℂ :=
  lowOuterCutoff_compact (a/2) (2*b) (by positivity) (by positivity) |>.toSchwartzMap
    <| lowOuterCutoff_smooth (a/2) <| 2*b

variable (ha : 0<a) (hb : 0<b)

lemma lowGaussMajorant_nonneg (x : ℝ) :
    0≤(lowGaussMajorant a b ha hb x).re := by
  change 0≤(lowOuterCutoff (a/2) (2*b) x).re
  simp only [lowOuterCutoff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (Real.smoothTransition.nonneg _) <| Real.smoothTransition.nonneg _

lemma lowGaussMajorant_on_rows (Q : ℝ) (hQ : 0<Q)
    (m : Eis) (hm : m∈lowNumeratorRows a b ha hb Q hQ) :
    lowGaussMajorant a b ha hb (‖ConcreteTraceCRT.eisEmbedding m‖^2/Q)=1 := by
  have hh := lowOuterCutoff_support a b ha hb <| lowNumeratorRows_mem a b ha hb Q hQ m |>.mp hm
  rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
  exact lowOuterCutoff_one _ _ (by positivity) (by positivity) _ hh.1 hh.2

variable (C : CalibrationData)

theorem lowRayAmplitude_actual_energy (W1 : ℝ→ℂ) (hW1 : HasCompactSupport W1)
    (Y : ℝ) (hY : 0<Y) (σ : RayRing) (v Q : ℝ) (hQ : 0<Q) :
    (∑m∈lowNumeratorRows a b ha hb Q hQ,‖lowRayAmplitude C W1 Y σ m v‖^2)≤
      (gaussEnergy (lowGaussColumns W1 hW1 Y hY) (fun s=>primaryGenerator s.val)
        (fun s=>supported_span_primaryGenerator_iff s.val |>.mpr s.property)
        (lowGaussColumn C W1 Y σ v) (lowGaussMajorant a b ha hb) Q).re := by
  simp_rw [lowRayAmplitude_source_columns C W1 hW1 Y hY σ v]
  exact CenteredMomentReflectedChild.finite_reflected_energy_le_gaussEnergy _ _ _ _ _ Q hQ _
    (fun _=>lowGaussMajorant_nonneg a b ha hb _)
    fun m hm=>by rw [lowGaussMajorant_on_rows a b ha hb Q hQ m hm];norm_num

variable (W0 W1 : ℝ→ℂ) (hW1 : HasCompactSupport W1) (X Y : ℝ) (hX : 0<X) (hY : 0<Y)
  (B : RayRing→Eis→ℂ) (v : ℝ)

lemma lowSeparatedIntegrand_source_cauchy :
    ‖lowSeparatedIntegrand C W0 W1 (lowOuterCutoff a b) X Y B v‖≤
      ‖mellin W0 <| (v:ℂ)*Complex.I‖*
        ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a b ha hb (lowPhysicalScale C X Y) <| lowPhysicalScale_pos C X Y hX hY,
          ‖lowRayAmplitude C W1 Y σ m v‖^2)*
          Real.sqrt (∑m∈lowNumeratorRows a b ha hb (lowPhysicalScale C X Y) <| lowPhysicalScale_pos C X Y hX hY,‖B σ m‖^2) := by
  let R := lowNumeratorRows a b ha hb (lowPhysicalScale C X Y) <| lowPhysicalScale_pos C X Y hX hY
  have hR (m : Eis) (hm : m∉R) : lowNumeratorWeight C (lowOuterCutoff a b) X Y m v=0 := by
    simp [lowNumeratorWeight,show lowOuterCutoff a b (elementNorm m/lowPhysicalScale C X Y)=0 by
      simpa only [R,lowNumeratorRows_mem,not_not] using hm]
  have he : lowSeparatedIntegrand C W0 W1 (lowOuterCutoff a b) X Y B v=
      mellin W0 ((v:ℂ)*Complex.I)*
        ∑σ : RayRing,∑m∈R,lowNumeratorWeight C (lowOuterCutoff a b) X Y m v*lowRayAmplitude C W1 Y σ m v*B σ m := by
    unfold lowSeparatedIntegrand
    change mellin W0 ((v:ℂ)*Complex.I)*
      (∑'m : Eis,lowNumeratorWeight C (lowOuterCutoff a b) X Y m v*∑σ : RayRing,lowRayAmplitude C W1 Y σ m v*B σ m)=_
    rw [tsum_eq_sum (s:=R) fun m hm=>by rw [hR m hm,zero_mul]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ <| norm_nonneg _
  exact le_trans (norm_sum_le _ _)
    (Finset.sum_le_sum (fun σ _=>CenteredMomentCauchy.bounded_row_cauchy R
      (lowNumeratorWeight C (lowOuterCutoff a b) X Y · v) (lowRayAmplitude C W1 Y σ · v) (B σ)
      fun m _=>lowNumeratorWeight_norm C _ (lowOuterCutoff_norm a b)
        (lowOuterCutoff_small a b ha 0 <| by positivity) X Y hX hY m v))

theorem lowSeparatedIntegrand_actual_energies :
    ‖lowSeparatedIntegrand C W0 W1 (lowOuterCutoff a b) X Y B v‖≤
      ‖mellin W0 <| (v:ℂ)*Complex.I‖*
        ∑σ : RayRing,Real.sqrt ((gaussEnergy (lowGaussColumns W1 hW1 Y hY)
          (fun s=>primaryGenerator s.val) (fun s=>(supported_span_primaryGenerator_iff s.val).mpr s.property)
          (lowGaussColumn C W1 Y σ v) (lowGaussMajorant a b ha hb) (lowPhysicalScale C X Y)).re)*
          Real.sqrt (∑m∈lowNumeratorRows a b ha hb (lowPhysicalScale C X Y) <| lowPhysicalScale_pos C X Y hX hY,‖B σ m‖^2) := by
  apply (lowSeparatedIntegrand_source_cauchy a b ha hb C W0 W1 X Y hX hY B v).trans
  apply mul_le_mul_of_nonneg_left _ <| norm_nonneg _
  apply Finset.sum_le_sum
  intro σ hσ
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt <| lowRayAmplitude_actual_energy a b ha hb C W1 hW1 Y hY σ v
    (lowPhysicalScale C X Y) <| lowPhysicalScale_pos C X Y hX hY) <| Real.sqrt_nonneg _

end

section
open scoped Classical
open CanonicalQuadraticSieve RayFourExpansion

def lowGramCoefficient (C : CalibrationData) (σ : RayRing)
    (s : {I : EisIdeal // Supported I}) : ℂ :=
  if physicalIdealRay s=σ then lowArithmeticCoefficient C s else 0

def lowGramProfile (W1 : ℝ→ℂ) (v r : ℝ) : ℂ :=
  W1 r*(r:ℂ)^(-1+(v:ℂ)*Complex.I)

def lowGramScale (Y : ℝ) : ℂ := (Y:ℂ)⁻¹*(Real.sqrt Y:ℂ)⁻¹

lemma lowGramProfile_norm (W1 : ℝ→ℂ) (v r : ℝ) (hr : 0<r) :
    ‖lowGramProfile W1 v r‖=‖W1 r‖/r := by
  rw [lowGramProfile,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp only [Complex.add_re,Complex.neg_re,Complex.one_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,
    Real.rpow_neg_one,div_eq_mul_inv]

lemma lowGramScale_mul_star (Y : ℝ) (hY : 0<Y) :
    lowGramScale Y*star (lowGramScale Y)=((Y^3:ℝ):ℂ)⁻¹ := by
  have hy := Complex.ofReal_ne_zero.mpr hY.ne'
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hY).ne'
  have hsquare : (Real.sqrt Y:ℂ)^2=(Y:ℂ) := by exact_mod_cast Real.sq_sqrt hY.le
  simp only [lowGramScale,map_mul,map_inv₀,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
  field_simp
  ring_nf
  rw [hsquare]

theorem lowGaussColumn_unnormalized (C : CalibrationData) (W1 : ℝ→ℂ)
    (Y : ℝ) (hY : 0<Y) (σ : RayRing) (v : ℝ) (s : {I : EisIdeal // Supported I}) :
    lowGaussColumn C W1 Y σ v s/(Real.sqrt 𝒩 s.val:ℂ)=
      lowGramScale Y*(lowGramCoefficient C σ s*
        lowGramProfile W1 v (𝒩 s.val/Y)) := by
  have hq : (0:ℝ)<Ideal.absNorm s.val := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr s.property.1
  have hr := div_pos hq hY
  have hrc := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsqrt : Real.sqrt 𝒩 s.val=
      Real.sqrt Y*Real.sqrt (𝒩 s.val/Y) := by
    rw [←Real.sqrt_mul hY.le,mul_div_cancel₀ _ hY.ne']
  have hp : ((𝒩 s.val/Y:ℝ):ℂ)^(-(1/2:ℂ)+(v:ℂ)*Complex.I)*
      (Real.sqrt <| 𝒩 s.val/Y:ℂ)⁻¹=
        ((𝒩 s.val/Y:ℝ):ℂ)^(-1+(v:ℂ)*Complex.I) := by
    rw [←ProbeEuler.cpow_half_eq_sqrt _ hr.le,←Complex.cpow_neg,←Complex.cpow_add _ _ hrc]
    congr 1
    ring
  unfold lowGaussColumn lowGramCoefficient
  split_ifs
  · rw [hsqrt,Complex.ofReal_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    trans (Y:ℂ)⁻¹*(Real.sqrt Y:ℂ)⁻¹*(lowArithmeticCoefficient C s*W1 (𝒩 s.val/Y))*
        (((𝒩 s.val/Y:ℝ):ℂ)^(-(1/2:ℂ)+(v:ℂ)*Complex.I)*
          (Real.sqrt <| 𝒩 s.val/Y:ℂ)⁻¹)
    · ring_nf
    · rw [hp];unfold lowGramScale lowGramProfile;ring_nf
  · simp

end

section
open scoped Classical
open ConcreteTraceCRT CanonicalRowCompletion CanonicalQuadraticSieve CompletedGauss
open InitialMeanSquare CanonicalCoefficientClass

section
variable (C : CalibrationData) (B : Eis) (D : GoodMaskRowData B 1 C.generator)

def gramPeriodicMonoid : Eis→*ℂ :=
  conjugateMonoid C.residueMonoid*actualPeriodicRow 1 B D.numeratorUnit D.numeratorLambda D.numeratorTwo
    D.numeratorGood D.numeratorSupported

lemma gramPeriodicMonoid_norm (n : Eis) : ‖gramPeriodicMonoid C B D n‖≤1 := by
  rw [gramPeriodicMonoid,MonoidHom.mul_apply,norm_mul]
  change ‖star <| C.residueMonoid n‖*_≤1
  rw [norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (C.residueMonoid_norm_le_one n) |>.trans <| actualPeriodicRow_norm 1 (fun _=>by simp) B D.numeratorUnit D.numeratorLambda D.numeratorTwo
      D.numeratorGood D.numeratorSupported n

lemma gramPeriodicMonoid_periodic :
    FactorsModulo (⟮C.generator⟯*calibrationRowModulus C B D) <| gramPeriodicMonoid C B D := by
  have hp := actualPeriodicRow_periodic (1:Eis→*ℂ) 1 (fun _ _ _=>rfl)
    B D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported
  intro x y hxy
  change star (C.residueMonoid x)*_=star (C.residueMonoid y)*_
  congr 1
  · apply congrArg star
    apply congrArg C.residue
    exact Ideal.Quotient.eq.mpr <| Ideal.mul_le_left hxy
  · exact hp x y <| Ideal.mul_le_right hxy

lemma gramPeriodicMonoid_zero (n : Eis) (hn : ¬IsCoprime B n) :
    gramPeriodicMonoid C B D n=0 := by
  have hm : coprimalityMask B n=(0:ℂ) := by change (if IsCoprime B n then (1:ℂ) else 0)=0;rw [ite_eq_right hn]
  change star (C.residueMonoid n)*
    ((1:Eis→*ℂ) n*coprimalityMask B n*
      numeratorBadTwist D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported n*
      movingNumeratorRow D.numeratorGood D.numeratorSupported n)=0
  rw [hm]
  simp

lemma gramPeriodicMonoid_primary (hBL : λ₀∣B) (hB2 : (2:Eis)∣B)
    (n : Eis) (hn : Supported ⟮n⟯) (hpn : λ₀^2∣n-1) (hc : IsCoprime B n) :
    gramPeriodicMonoid C B D n=(C.residueMonoid n)⁻¹*idealRowHom C.generator ⟮n⟯ := by
  have he := rowTwist_eq_actualPeriodicRow_primary (1:Eis→*ℂ) B 1 C.generator hBL hB2
    D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported
    D.numeratorPrimary D.numeratorFactor n hpn
  rw [rowTwist_extract_sixth_mask _ _ _ _ _ hn] at he
  simp only [MonoidHom.one_apply,show coprimalityMask B n=(1:ℂ) by change (if IsCoprime B n then (1:ℂ) else 0)=1;rw [ite_eq_left hc],one_mul,one_pow] at he
  change star (C.residueMonoid n)*_=_
  rw [←he]
  congr 1
  let := finite_quotient_span C.generator_ne_zero
  change star (C.residue <| Ideal.Quotient.mk _ n)=(C.residue <| Ideal.Quotient.mk _ n)⁻¹
  rw [MulChar.star_apply',MulChar.inv_apply_eq_inv']

end

theorem lowArithmeticCoefficient_periodic (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (s : {I : EisIdeal // Supported I}) :
    lowArithmeticCoefficient (calibrationForSet S hS) s=
      (calibrationForSet S hS).tau⁻¹*
        gramPeriodicMonoid (calibrationForSet S hS) (calibrationForSet S hS).generator
          (calibrationLowData S hS) (primaryGenerator s.val) := by
  let C := calibrationForSet S hS
  have hn := supported_primaryGenerator_ne_zero s.val s.property
  have he := primaryGenerator_spec s.val hn |>.1
  have hp := primaryGenerator_spec s.val hn |>.2
  have hsupp := supported_span_primaryGenerator_iff s.val |>.mpr s.property
  have hb := calibration_generator_bad S hS hbad
  by_cases hc : IsCoprime C.generator (primaryGenerator s.val)
  · rw [lowArithmeticCoefficient,ite_eq_left <| by
        rw [show C.excluded=S from calibrationForSet_excluded S hS,←he]
        exact calibration_coprime_iff_excluded_span S hS _ |>.mp hc,
      gramPeriodicMonoid_primary C C.generator (calibrationLowData S hS) hb.1 hb.2 _ hsupp hp hc,he]
    ring
  · rw [lowArithmeticCoefficient,ite_eq_right <| by
        rw [show C.excluded=S from calibrationForSet_excluded S hS,←he]
        exact fun h=>hc <| calibration_coprime_iff_excluded_span S hS _ |>.mpr h,gramPeriodicMonoid_zero C C.generator (calibrationLowData S hS) _ hc,mul_zero]

end
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss RayFourExpansion

variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

def gramFixedModulus : EisIdeal :=
  ⟮(calibrationForSet S hS).generator⟯*
    calibrationRowModulus (calibrationForSet S hS) (calibrationForSet S hS).generator (calibrationLowData S hS)*
      ⟮(4:Eis)⟯

lemma gramFixedModulus_nonzero : gramFixedModulus S hS≠0 := by
  unfold gramFixedModulus
  apply mul_ne_zero
  · exact mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr (calibrationForSet S hS).generator_ne_zero)
      <| calibrationRowModulus_ne_zero _ _ (calibrationForSet S hS).generator_ne_zero _
  simp

section
variable (σ : RayRing) (n : Eis)

def gramCoefficientExtension : ℂ :=
  if physicalRay n=σ then (calibrationForSet S hS).tau⁻¹*
    gramPeriodicMonoid (calibrationForSet S hS) (calibrationForSet S hS).generator (calibrationLowData S hS) n
  else 0

lemma gramCoefficientExtension_norm :
    ‖gramCoefficientExtension S hS σ n‖≤1 := by
  unfold gramCoefficientExtension
  split_ifs
  · rw [norm_mul,norm_inv,calibrationForSet_tau_norm,inv_one,one_mul]
    apply gramPeriodicMonoid_norm
  · simp

lemma gramCoefficientExtension_zero
    (hn : ¬IsCoprime (calibrationForSet S hS).generator n) : gramCoefficientExtension S hS σ n=0 := by
  unfold gramCoefficientExtension
  split_ifs
  · rw [gramPeriodicMonoid_zero _ _ _ _ hn,mul_zero]
  · rfl

end

theorem lowGramCoefficient_eq_extension
    (hbad : fixedBadPrimes⊆S) (σ : RayRing) (s : {I : EisIdeal // Supported I}) :
    lowGramCoefficient (calibrationForSet S hS) σ s=
      gramCoefficientExtension S hS σ (primaryGenerator s.val) := by
  unfold lowGramCoefficient gramCoefficientExtension
  change (if physicalRay (primaryGenerator s.val)=σ then _ else 0)=_
  rw [lowArithmeticCoefficient_periodic S hS hbad s]

theorem gramCoefficientExtension_periodic
    (σ : RayRing) (x y : Eis) (hxy : x-y∈gramFixedModulus S hS) :
    gramCoefficientExtension S hS σ x=gramCoefficientExtension S hS σ y := by
  have hr : physicalRay x=physicalRay y := Ideal.Quotient.eq.mpr <| Ideal.mul_le_right hxy
  have hm := gramPeriodicMonoid_periodic (calibrationForSet S hS) (calibrationForSet S hS).generator
    (calibrationLowData S hS) x y <| Ideal.mul_le_left hxy
  simp only [gramCoefficientExtension,hr,hm]

end OAI.SevenEighths.ProbePhysical

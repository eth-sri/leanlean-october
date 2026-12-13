module

public import OAI.NumberTheory.DirichletL.Detector.LowPeriod
public import OAI.NumberTheory.DirichletL.Detector.CalibrationSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical
open ProbeRow CanonicalRowCompletion CanonicalQuadraticSieve RayFourExpansion SecondPassArithmetic
open ActualEisensteinCubic

section
variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

lemma calibration_generator_dvd
    (a : Eis) (ha : ⟮a⟯∈S) : a∣(calibrationForSet S hS).generator := by
  apply Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp
  rw [calibrationForSet_span]
  apply Finset.dvd_prod_of_mem <;> assumption

lemma calibration_generator_bad (hbad : fixedBadPrimes⊆S) :
    λ₀∣(calibrationForSet S hS).generator ∧ (2:Eis)∣(calibrationForSet S hS).generator := by
  constructor
  · apply calibration_generator_dvd S hS
    apply hbad
    simp only [fixedBadPrimes,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inl rfl
  · apply calibration_generator_dvd S hS
    apply hbad
    simp only [fixedBadPrimes,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inr trivial

end

lemma supported_of_coprime_bad (B n : Eis) (hBL : λ₀∣B) (hB2 : (2:Eis)∣B)
    (hc : IsCoprime B n) : Supported ⟮n⟯ := by
  apply supported_span_iff n |>.mpr
  constructor
  · exact PrimaryIdealUnitReindex.lambda_prime_actual.irreducible.coprime_iff_not_dvd.mp
      <| hc.of_isCoprime_of_dvd_left hBL
  · have hn := negative_two_prime.irreducible.coprime_iff_not_dvd.mp (hc.of_isCoprime_of_dvd_left hB2).neg_left
    simpa using hn

section
variable (η : HeckeFamily.Character) (C : CalibrationData) (B : Eis)
  (D : GoodMaskRowData B 1 C.generator) (hBL : λ₀∣B) (hB2 : (2:Eis)∣B) (s : Eis)
  (hs : Supported ⟮s⟯) (χ : RayCharacter)

lemma lowPeriodicBase_zero_of_not_coprime (n : Eis) (hc : ¬IsCoprime B n) : lowPeriodicBase η C B D s hs χ n=0 := by
  have hm : coprimalityMask B n=(0:ℂ) := by change (if IsCoprime B n then (1:ℂ) else 0)=0;rw [ite_eq_right hc]
  change rayMonoid χ n*targetMonoid η n*star (C.residueMonoid n*
      ((1:Eis→*ℂ) n*coprimalityMask B n*
        numeratorBadTwist D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported n*
        movingNumeratorRow D.numeratorGood D.numeratorSupported n))*sexticReciprocityPhase s n=0
  rw [hm]
  simp

include hBL hB2 in
lemma lowPeriodicRow_eq_primary (z n : Eis) (hpn : λ₀^2∣n-1) :
    rowTwist (lowPeriodicBase η C B D s hs χ) B 1 z n=
      (coprimalityMask B*(rayMonoid χ*rowCoefficient η C.Xi s hs z)) n := by
  by_cases hc : IsCoprime B n
  · have hn := supported_of_coprime_bad B n hBL hB2 hc
    have hm : coprimalityMask B n=(1:ℂ) := by change (if IsCoprime B n then (1:ℂ) else 0)=1;rw [ite_eq_left hc]
    rw [rowTwist_extract_sixth_mask _ _ _ _ _ hn,lowPeriodicBase_eq_primary η C B D hBL hB2 s hs χ n hn hpn hc]
    simp only [MonoidHom.mul_apply,hm,mul_one,one_pow,one_mul]
    change rayMonoid χ n*(targetMonoid η n*star (C.Xi n)*sexticReciprocityPhase s n)*
      idealRowHom z ⟮n⟯=rayMonoid χ n*
        (targetMonoid η n*star (C.Xi n)*sexticReciprocityPhase s n*idealRowHom z ⟮n⟯)
    ring
  · have hm : coprimalityMask B n=(0:ℂ) := by change (if IsCoprime B n then (1:ℂ) else 0)=0;rw [ite_eq_right hc]
    change lowPeriodicBase η C B D s hs χ n*idealRowHom (B^6*1^4*z) ⟮n⟯=
      coprimalityMask B n*(rayMonoid χ n*rowCoefficient η C.Xi s hs z n)
    rw [lowPeriodicBase_zero_of_not_coprime η C B D s hs χ n hc,hm,zero_mul,zero_mul]

end

lemma calibration_coprime_iff_excluded_span (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (a : Eis) :
    IsCoprime (calibrationForSet S hS).generator a ↔ ∀P∈S,¬P∣⟮a⟯ := by
  rw [calibrationForSet_coprime_iff]
  constructor
  · simp
  simp

end
open scoped Classical
open ProbeRow ProbeCompleted CanonicalRowCompletion CanonicalQuadraticSieve CompletedGauss
open RayFourExpansion ActualEisensteinCubic

lemma summand_zero_completedIndex (Ψ : Eis→*ℂ) (W : ℝ→ℂ) (X : ℝ) (I J : EisIdeal)
    (h : completedIndex I J=0) : summand Ψ W X I J=0 := by
  rcases mul_eq_zero.mp h with hI|hJ
  · simp only [summand,columnWeight,squarefreeGaussCoefficient,hI,ne_eq,not_true_eq_false,
      and_false,dite_false,zero_mul,zero_div]
  · have hc : cubeWeight Ψ J=0 := by
      change star (FiniteGaussPhase.angularFactor <| primaryGenerator J)^3*
        Ψ (primaryGenerator J)^3/(Ideal.absNorm J:ℂ)=0
      simp only [pow_eq_zero_iff (by decide : 3≠0) |>.mp hJ,FiniteGaussPhase.angularFactor,map_zero,norm_zero,Complex.ofReal_zero,
        div_zero,star_zero,zero_pow (by decide : (3:ℕ)≠0),zero_mul,zero_div]
    simp only [summand,hc,mul_zero,zero_mul]

section
variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (D : EisIdeal) (Ψ : Eis→*ℂ) (W : ℝ→ℂ)

lemma markedSummand_eq_punctured (X : ℝ) (I J : EisIdeal) :
    markedSummand S D Ψ W X I J=
      summand (coprimalityMask (calibrationForSet S hS).generator*Ψ) W X I J*
        (if D∣I*J^3 then (1:ℂ) else 0) := by
  rw [summand_mul_fixed_twist]
  change completedMask S D I J*summand Ψ W X I J=
    coprimalityMask (calibrationForSet S hS).generator (completedIndex I J)*summand Ψ W X I J*
      (if D∣I*J^3 then (1:ℂ) else 0)
  by_cases hA : completedIndex I J=0
  · rw [summand_zero_completedIndex Ψ W X I J hA]
    ring
  · have he := calibration_coprime_iff_excluded_span S hS <| completedIndex I J
    rw [completedIndex_eq_primaryGenerator] at he hA
    rw [primaryGenerator_spec (I*J^3) hA |>.1] at he
    change _=(if IsCoprime (calibrationForSet S hS).generator <| completedIndex I J then (1:ℂ) else 0)*_ * _
    rw [completedIndex_eq_primaryGenerator,he]
    unfold completedMask
    grind

lemma markedCompletedT_eq_punctured (hW : HasCompactSupport W) (X : ℝ) (hX : 0<X) :
    ProbeCompleted.markedCompletedT S D Ψ W X=
      InverseMoment.markedCompletedT (coprimalityMask (calibrationForSet S hS).generator*Ψ) W X
        (if D∣· then (1:ℂ) else 0) := by
  rw [InverseMoment.markedCompletedT_eq_tsum _ W hW X hX]
  unfold ProbeCompleted.markedCompletedT
  apply tsum_congr
  intro p
  apply markedSummand_eq_punctured

end

lemma inverseMarkedCompletedT_congr_primary (Ψ Φ : Eis→*ℂ)
    (h : ∀n : Eis,ConcretePrimeRowBridge.goodLambda^2∣n-1→Ψ n=Φ n)
    (W : ℝ→ℂ) (X : ℝ) (d : EisIdeal→ℂ) :
    InverseMoment.markedCompletedT Ψ W X d=InverseMoment.markedCompletedT Φ W X d := by
  unfold InverseMoment.markedCompletedT
  apply tsum_congr
  intro I
  apply tsum_congr
  intro J
  rw [summand,summand,columnWeight_congr_primary Ψ Φ h,cubeWeight_congr_primary Ψ Φ h]

variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

def calibrationLowData :
    GoodMaskRowData (calibrationForSet S hS).generator 1 (calibrationForSet S hS).generator :=
  goodMaskRowData _ 1 _ (calibrationForSet S hS).generator_ne_zero one_ne_zero
    (calibrationForSet S hS).generator_ne_zero

theorem correctedPhysicalRow_eq_periodic_inverse (hbad : fixedBadPrimes⊆S)
    (s : Eis) (hs : Supported ⟮s⟯) (z : Eis) (D : EisIdeal)
    (W : ℝ→ℂ) (hW : HasCompactSupport W) (X : ℝ) (hX : 0<X)
    (E : GoodMaskRowData (calibrationForSet S hS).generator 1 (calibrationForSet S hS).generator) :
    correctedCompletedT S D (rowCoefficient η (calibrationForSet S hS).Xi s hs z) W X=
      ∑χ : RayCharacter,correctionCoeff χ*InverseMoment.markedCompletedT
        (rowTwist (lowPeriodicBase η (calibrationForSet S hS) (calibrationForSet S hS).generator E s hs χ)
          (calibrationForSet S hS).generator 1 z) W X (if D∣· then (1:ℂ) else 0) := by
  rw [correctedCompletedT_ray_expansion S D _ W hW X hX]
  apply Finset.sum_congr rfl
  intro χ _
  rw [markedCompletedT_eq_punctured S hS D _ W hW X hX]
  congr 1
  apply inverseMarkedCompletedT_congr_primary
  intro n hn
  exact lowPeriodicRow_eq_primary η (calibrationForSet S hS) (calibrationForSet S hS).generator E
    (calibration_generator_bad S hS hbad).1 (calibration_generator_bad S hS hbad).2 s hs χ z n hn |>.symm

end OAI.SevenEighths.ProbePhysical

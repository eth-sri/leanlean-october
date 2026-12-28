module

public import OAI.NumberTheory.DirichletL.Detector.LowPeriodFilter
public import OAI.NumberTheory.DirichletL.Reflection.PunctureAbsorption

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CanonicalRowCompletion CanonicalQuadraticSieve RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀P∈S,P.IsMaximal)

def lowTruePeriodGenerator : O := ConcretePrimeRowBridge.idealGenerator (lowPeriodIdeal η S hS)

lemma lowTruePeriodGenerator_span : Ideal.span {lowTruePeriodGenerator η S hS}=lowPeriodIdeal η S hS :=
  ConcretePrimeRowBridge.span_idealGenerator _

def lowReflectionPeriod  :=
  lowBaseModulus η (calibrationForSet S hS) (calibrationForSet S hS).generator (calibrationLowData S hS)

lemma lowReflectionPeriod_actual (σ) (χ) :
    CanonicalCoefficientClass.FactorsModulo (lowReflectionPeriod η S hS) (physicalRayPeriodicBase η S hS σ χ) ∧
      ∀n,‖physicalRayPeriodicBase η S hS σ χ n‖≤1 := ⟨by
          intro x y hxy
          have h4 := Ideal.mem_span_singleton.mp (Ideal.mul_le_right hxy)
          change OAI.SecondPassArithmetic.rayMonoid χ x*OAI.SevenEighths.ProbeRow.targetMonoid η x *star (periodicCalibrationXi (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) ((OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).generator) (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS) x) *
              sexticReciprocityPhase (↑(OAI.SevenEighths.ProbePhysical.physicalRayRepresentative σ)) x=
            OAI.SecondPassArithmetic.rayMonoid χ y*OAI.SevenEighths.ProbeRow.targetMonoid η y *star (periodicCalibrationXi (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) ((OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).generator) (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS) y) *sexticReciprocityPhase (↑(OAI.SevenEighths.ProbePhysical.physicalRayRepresentative σ)) y
          rw [show OAI.SevenEighths.ProbeRow.targetMonoid η x=OAI.SevenEighths.ProbeRow.targetMonoid η y by
              apply congrArg η.residue
              exact Ideal.Quotient.eq.mpr (Ideal.mul_le_left (Ideal.mul_le_left hxy)),periodicCalibrationXi_periodic (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) ((OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).generator) (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS) x y (Ideal.mul_le_right (Ideal.mul_le_left hxy)),sexticReciprocityPhase_congr_right (↑(OAI.SevenEighths.ProbePhysical.physicalRayRepresentative σ)) x y h4]
          have hr : OAI.SecondPassArithmetic.rayMonoid χ x=OAI.SecondPassArithmetic.rayMonoid χ y := rayCharacter_eq_of_mod_four χ x y h4
          grind,by
          intro a
          change ‖ OAI.SecondPassArithmetic.rayMonoid χ a*OAI.SevenEighths.ProbeRow.targetMonoid η a *star (periodicCalibrationXi (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) ((OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).generator) (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS) a) *sexticReciprocityPhase (↑(OAI.SevenEighths.ProbePhysical.physicalRayRepresentative σ)) a‖≤1
          simp only [norm_mul,norm_star]
          exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (FiniteRayExpansion.norm_char_le_one χ _)).trans (OAI.SevenEighths.ProbeRow.targetMonoid_norm_le_one η a))).trans (by
              rw [periodicCalibrationXi,MonoidHom.mul_apply,norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _) ((OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).residueMonoid_norm_le_one a)).trans (actualPeriodicRow_norm 1 (fun _=>by simp) ((OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).generator) (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorUnit (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorLambda (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorTwo
                  (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorGood (OAI.SevenEighths.ProbePhysical.calibrationLowData S hS).numeratorSupported a)))).trans (sexticReciprocityPhase_norm (↑(OAI.SevenEighths.ProbePhysical.physicalRayRepresentative σ)) a)⟩

def lowReflectionMask  :=
  (calibrationForSet S hS).generator*lowTruePeriodGenerator η S hS

variable (hbad : fixedBadPrimes⊆S)
include hbad

lemma lowReflectionMask_bad :
    ConcretePrimeRowBridge.goodLambda∣lowReflectionMask η S hS ∧ 2 ∣lowReflectionMask η S hS := ⟨dvd_mul_of_dvd_left (calibration_generator_bad S hS hbad).1 _,
    dvd_mul_of_dvd_left (calibration_generator_bad S hS hbad).2 _⟩

lemma physical_markedCompletedT_absorb_true_period (σ) (χ)
    (f z) (W) (X) (mark) :
    InverseMoment.markedCompletedT
      (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS) f z) W X mark=
    InverseMoment.markedCompletedT
      (rowTwist (physicalRayPeriodicBase η S hS σ χ) (calibrationForSet S hS).generator f z) W X mark := by
  rw [lowReflectionMask, fun f z => InverseReflectedPhase.rowTwist_absorb_puncture _ _ _ f z
      (calibration_generator_bad S hS hbad).1 (calibration_generator_bad S hS hbad).2
      (by
          intro n hn
          by_contra hh
          apply hn
          apply (Ideal.isCoprime_span_singleton_iff _ _).mp
          rw [lowTruePeriodGenerator_span]
          exact (show IsCoprime (Ideal.span {n}) (lowPeriodIdeal η S hS) by
              let C := calibrationForSet S hS
              let D := calibrationLowData S hS
              have ha := left_ne_zero_of_mul hh
              exact lowBaseModulus_coprime η C D (calibration_generator_bad S hS hbad).1
                (calibration_generator_bad S hS hbad).2 n (by
                    apply (Ideal.isCoprime_span_singleton_iff _ _).mp
                    exact ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp
                      (C.residue.apply_ne_zero_iff.mp (left_ne_zero_of_mul (star_ne_zero.mp (right_ne_zero_of_mul ha))))).symm) (right_ne_zero_of_mul (left_ne_zero_of_mul ha))).symm)]

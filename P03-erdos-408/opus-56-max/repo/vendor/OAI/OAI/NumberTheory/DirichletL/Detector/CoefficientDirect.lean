module

public import OAI.NumberTheory.DirichletL.Detector.SourceCoefficient
public import OAI.NumberTheory.DirichletL.Detector.FrequencySupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve ProbeRow ProbePhase

local notation "O" => ActualEisensteinCubic.O

def calibratedHighCoefficient (C) (η)
    (I : Ideal O) (hI : primaryGenerator I≠0) (A s : O) (hA : A≠0) (H)  :=
  actualCongruenceCoefficient C A s hA H * idealRowHom C.generator (Ideal.span {s}) /
    (Real.sqrt (elementNorm C.generator) *C.tau*C.residueMonoid s) *
    gaussTwo I hI * star (FiniteGaussPhase.angularFactor A * ProbePhase.G A) *
    targetMonoid η A * (C.Xi A)⁻¹ * reciprocitySign A s

theorem calibratedHighCoefficient_eq_bare (S) (hS : ∀P∈S,P.IsMaximal)
    (η) (I : Ideal O) (hI : primaryGenerator I≠0)
    (A s : O) (hA : Supported (Ideal.span {A})) (hs : Supported (Ideal.span {s}))
    (hcop : IsCoprime (calibrationForSet S hS).generator (A*s)) (H) :
    calibratedHighCoefficient (calibrationForSet S hS) η I hI A s (supportedElement_ne_zero A hA) H=
      star ((calibrationForSet S hS).residueMonoid H)*
        bareSourceCoefficient η I hI A s (supportedElement_ne_zero A hA) H := by
  let C := calibrationForSet S hS
  by_cases hH : IsCoprime C.generator H
  · have hn : star (C.residueMonoid H)≠0 := by
      apply star_ne_zero.mpr
      exact C.residue.apply_ne_zero_iff.mpr ((CubicEisenstein.isUnit_quotient_span_iff C.generator H).mpr hH)
    have he := show sourceHighCoefficient (calibrationForSet S hS) η I hI A s (supportedElement_ne_zero A hA) H 1 = bareSourceCoefficient η I hI A s (supportedElement_ne_zero A hA) (H*1^6) by
        have hH : IsCoprime (calibrationForSet S hS).generator (H*1^6) := (by simpa using hH)
        let C := calibrationForSet S hS
        have hval : C.residueMonoid (H*1^6)=C.residueMonoid H := by
          rw [map_mul,map_pow,calibrationForSet_residue_sixth S hS 1 (hH.of_isCoprime_of_dvd_right (by refine ⟨H*1^5,?_⟩; ring)),mul_one]
        have he := calibration_coefficient_cancel S hS A s hA hs hcop (H*1^6) hH
        dsimp only at he
        dsimp only [C] at hval
        rw [hval] at he
        unfold sourceHighCoefficient bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
        simp only [star_mul]
        grind
    simp only [one_pow,mul_one] at he
    rw [←he]
    unfold sourceHighCoefficient calibratedHighCoefficient
    simp only [one_pow,mul_one]
    grind
  · have hξ : C.residueMonoid H=0 := by
      change C.residue (Ideal.Quotient.mk _ H)=0
      apply MulChar.map_nonunit
      exact fun h=>hH ((CubicEisenstein.isUnit_quotient_span_iff _ _).mp h)
    dsimp only [C] at hξ
    simp only [calibratedHighCoefficient,actualCongruenceCoefficient_zero_off_calibration S hS A s
            (supportedElement_ne_zero A hA) (supportedElement_ne_zero s hs) hcop H hH,zero_mul,zero_div,hξ,star_zero]

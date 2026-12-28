module

public import OAI.NumberTheory.DirichletL.Detector.LowRow
public import OAI.NumberTheory.DirichletL.Detector.PhysicalAnalytic

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ProbeRow CanonicalRowCompletion CanonicalQuadraticSieve RayFourExpansion InitialMeanSquare SecondPassArithmetic CanonicalCoefficientClass

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (C : CalibrationData) (B : O)

section
variable (D : GoodMaskRowData B 1 C.generator)

def calibrationRowModulus  :=
  1*Ideal.span {B}*Ideal.span { 72 }*Ideal.span {D.numeratorGood}

def periodicCalibrationXi  :=
  C.residueMonoid*actualPeriodicRow 1 B D.numeratorUnit D.numeratorLambda D.numeratorTwo
    D.numeratorGood D.numeratorSupported

end

lemma calibrationRowModulus_ne_zero (hB : B≠0)
    (D) : calibrationRowModulus C B D≠0 := by
  unfold calibrationRowModulus
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact mul_ne_zero one_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hB)
    simp
  · exact D.numeratorSupported.1

section
variable (D : GoodMaskRowData B 1 C.generator)

lemma periodicCalibrationXi_periodic :
    FactorsModulo (Ideal.span {C.generator}*calibrationRowModulus C B D) (periodicCalibrationXi C B D) := by
  intro x y hxy
  change C.residueMonoid x*_ = C.residueMonoid y*_
  congr 1
  · apply congrArg C.residue
    exact Ideal.Quotient.eq.mpr (Ideal.mul_le_left hxy)
  · exact (actualPeriodicRow_periodic 1 1 (fun _ _ _=>rfl)
        B D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported) x y (Ideal.mul_le_right hxy)

lemma periodicCalibrationXi_eq_primary (hBL : λ₀∣B) (hB2 : 2 ∣B)
    (n : O) (hn : Supported (Ideal.span {n})) (hpn : λ₀^2∣n-1) (hc : IsCoprime B n) :
    periodicCalibrationXi C B D n=C.Xi n := by
  have he := rowTwist_eq_actualPeriodicRow_primary 1 B 1 C.generator hBL hB2
    D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported
    D.numeratorPrimary D.numeratorFactor n hpn
  rw [rowTwist_extract_sixth_mask _ _ _ _ _ hn] at he
  simp only [MonoidHom.one_apply,show coprimalityMask B n=1 by
      change (if IsCoprime B n then 1 else 0)=1
      grind,one_mul,one_pow] at he
  change C.residueMonoid n*_ = C.residueMonoid n*idealRowHom C.generator (Ideal.span {n})
  grind

end

end

variable (η : HeckeFamily.Character) (C : CalibrationData) (B : O)

section
variable (D : GoodMaskRowData B 1 C.generator)

def lowPeriodicBase (s : O) (hs : Supported (Ideal.span {s}))
    (χ : RayCharacter) : O→*ℂ :=
  rayMonoid χ*targetMonoid η*conjugateMonoid (periodicCalibrationXi C B D)*reciprocityPhaseMonoid s hs

def lowBaseModulus : Id :=
  η.modulus*(Ideal.span {C.generator}*calibrationRowModulus C B D)*Ideal.span {(4:O)}

end

lemma lowBaseModulus_ne_zero (hB : B≠0)
    (D) : lowBaseModulus η C B D≠0 := by
  unfold lowBaseModulus
  apply mul_ne_zero
  · exact mul_ne_zero η.modulus_ne_bot (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero)
      (calibrationRowModulus_ne_zero C B hB D))
  simp

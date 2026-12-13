module

public import OAI.NumberTheory.DirichletL.Detector.LowRow
public import OAI.NumberTheory.DirichletL.Detector.PhysicalAnalytic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ProbeRow CanonicalRowCompletion CanonicalQuadraticSieve RayFourExpansion InitialMeanSquare
open SecondPassArithmetic CanonicalCoefficientClass

section
variable (C : CalibrationData) (B : Eis)

section
variable (D : GoodMaskRowData B 1 C.generator)

def calibrationRowModulus : EisIdeal :=
  1*⟮B⟯*⟮(72:Eis)⟯*⟮D.numeratorGood⟯

def periodicCalibrationXi : Eis→*ℂ :=
  C.residueMonoid*actualPeriodicRow 1 B D.numeratorUnit D.numeratorLambda D.numeratorTwo
    D.numeratorGood D.numeratorSupported

end

lemma calibrationRowModulus_ne_zero (hB : B≠0)
    (D : GoodMaskRowData B 1 C.generator) : calibrationRowModulus C B D≠0 := by
  unfold calibrationRowModulus
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact mul_ne_zero one_ne_zero <| Ideal.span_singleton_eq_bot.not.mpr hB
    · apply Ideal.span_singleton_eq_bot.not.mpr
      norm_num
  · exact D.numeratorSupported.1

variable (D : GoodMaskRowData B 1 C.generator)

lemma periodicCalibrationXi_norm (a : Eis) : ‖periodicCalibrationXi C B D a‖≤1 := by
  rw [periodicCalibrationXi,MonoidHom.mul_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (C.residueMonoid_norm_le_one a) |>.trans <| actualPeriodicRow_norm 1 (fun _=>by simp) B D.numeratorUnit D.numeratorLambda D.numeratorTwo
      D.numeratorGood D.numeratorSupported a

lemma periodicCalibrationXi_periodic :
    FactorsModulo (⟮C.generator⟯*calibrationRowModulus C B D) <| periodicCalibrationXi C B D := by
  have hp := actualPeriodicRow_periodic (1:Eis→*ℂ) 1 (fun _ _ _=>rfl)
    B D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported
  intro x y hxy
  change C.residueMonoid x*_ = C.residueMonoid y*_
  congr 1
  · apply congrArg C.residue
    exact Ideal.Quotient.eq.mpr <| Ideal.mul_le_left hxy
  · exact hp x y <| Ideal.mul_le_right hxy

lemma periodicCalibrationXi_eq_primary (hBL : λ₀∣B) (hB2 : (2:Eis)∣B)
    (n : Eis) (hn : Supported ⟮n⟯) (hpn : λ₀^2∣n-1) (hc : IsCoprime B n) :
    periodicCalibrationXi C B D n=C.Xi n := by
  have he := rowTwist_eq_actualPeriodicRow_primary (1:Eis→*ℂ) B 1 C.generator hBL hB2
    D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported
    D.numeratorPrimary D.numeratorFactor n hpn
  rw [rowTwist_extract_sixth_mask _ _ _ _ _ hn] at he
  simp only [MonoidHom.one_apply,show coprimalityMask B n=(1:ℂ) by
    change (if IsCoprime B n then (1:ℂ) else 0)=1
    rw [ite_eq_left hc],one_mul,one_pow] at he
  change C.residueMonoid n*_ = C.residueMonoid n*idealRowHom C.generator ⟮n⟯
  rw [←he]

end

variable (η : HeckeFamily.Character) (C : CalibrationData) (B : Eis)

section
variable (D : GoodMaskRowData B 1 C.generator)

def lowPeriodicBase (s : Eis) (hs : Supported ⟮s⟯)
    (χ : RayCharacter) : Eis→*ℂ :=
  rayMonoid χ*targetMonoid η*conjugateMonoid (periodicCalibrationXi C B D)*reciprocityPhaseMonoid s hs

def lowBaseModulus : EisIdeal :=
  η.modulus*(⟮C.generator⟯*calibrationRowModulus C B D)*⟮(4:Eis)⟯

end

lemma lowBaseModulus_ne_zero (hB : B≠0)
    (D : GoodMaskRowData B 1 C.generator) : lowBaseModulus η C B D≠0 := by
  unfold lowBaseModulus
  apply mul_ne_zero
  · exact mul_ne_zero η.modulus_ne_bot <| mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero)
      <| calibrationRowModulus_ne_zero C B hB D
  · apply Ideal.span_singleton_eq_bot.not.mpr
    norm_num

variable (D : GoodMaskRowData B 1 C.generator)

section
variable (s : Eis) (hs : Supported ⟮s⟯) (χ : RayCharacter)

lemma lowPeriodicBase_periodic :
    FactorsModulo (lowBaseModulus η C B D) <| lowPeriodicBase η C B D s hs χ := by
  intro x y hxy
  have h4 := Ideal.mem_span_singleton.mp <| Ideal.mul_le_right hxy
  have hη : targetMonoid η x=targetMonoid η y := by
    apply congrArg η.residue
    exact Ideal.Quotient.eq.mpr <| Ideal.mul_le_left <| Ideal.mul_le_left hxy
  have hc := periodicCalibrationXi_periodic C B D x y <| Ideal.mul_le_right <| Ideal.mul_le_left hxy
  change rayMonoid χ x*targetMonoid η x*star (periodicCalibrationXi C B D x)*
      sexticReciprocityPhase s x=
    rayMonoid χ y*targetMonoid η y*star (periodicCalibrationXi C B D y)*sexticReciprocityPhase s y
  rw [hη,hc,sexticReciprocityPhase_congr_right s x y h4]
  have hr : rayMonoid χ x=rayMonoid χ y := rayCharacter_eq_of_mod_four χ x y h4
  rw [hr]

lemma lowPeriodicBase_norm (a : Eis) : ‖lowPeriodicBase η C B D s hs χ a‖≤1 := by
  change ‖rayMonoid χ a*targetMonoid η a*star (periodicCalibrationXi C B D a)*sexticReciprocityPhase s a‖≤1
  simp only [norm_mul,norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_of_le_one_left (norm_nonneg _) (mul_le_of_le_one_left (norm_nonneg _) (FiniteRayExpansion.norm_char_le_one χ _) |>.trans <| targetMonoid_norm_le_one η a) |>.trans <| periodicCalibrationXi_norm C B D a) |>.trans <| sexticReciprocityPhase_norm s a

end

lemma lowPeriodicBase_eq_primary (hBL : λ₀∣B) (hB2 : (2:Eis)∣B)
    (s : Eis) (hs : Supported ⟮s⟯) (χ : RayCharacter)
    (n : Eis) (hn : Supported ⟮n⟯) (hpn : λ₀^2∣n-1) (hc : IsCoprime B n) :
    lowPeriodicBase η C B D s hs χ n=(rayMonoid χ*physicalRowBase η C.Xi s hs) n := by
  change rayMonoid χ n*targetMonoid η n*star (periodicCalibrationXi C B D n)*sexticReciprocityPhase s n=
    rayMonoid χ n*(targetMonoid η n*star (C.Xi n)*sexticReciprocityPhase s n)
  rw [periodicCalibrationXi_eq_primary C B D hBL hB2 n hn hpn hc]
  ring

end OAI.SevenEighths.ProbePhysical

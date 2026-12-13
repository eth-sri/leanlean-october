module

public import OAI.NumberTheory.DirichletL.Detector.SourceCoefficient

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve ProbeRow
open ProbePhase

def calibratedHighCoefficient (C : CalibrationData) (η : HeckeFamily.Character)
    (I : EisIdeal) (hI : primaryGenerator I≠0) (A s : Eis) (hA : A≠0) (H : Eis) : ℂ :=
  actualCongruenceCoefficient C A s hA H * idealRowHom C.generator ⟮s⟯ /
    ((Real.sqrt <| elementNorm C.generator:ℂ)*C.tau*C.residueMonoid s) *
    gaussTwo I hI * star (FiniteGaussPhase.angularFactor A * ProbePhase.G A) *
    targetMonoid η A * (C.Xi A)⁻¹ * reciprocitySign A s

lemma div_mul_frequency_cancel (a b c m : ℂ) (hc : c≠0) :
    c*(a/(b*c)*m)=a/b*m := by
  field_simp

theorem calibratedHighCoefficient_eq_bare (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    (η : HeckeFamily.Character) (I : EisIdeal) (hI : primaryGenerator I≠0)
    (A s : Eis) (hA : Supported ⟮A⟯) (hs : Supported ⟮s⟯)
    (hcop : IsCoprime (calibrationForSet S hS).generator <| A*s) (H : Eis) :
    calibratedHighCoefficient (calibrationForSet S hS) η I hI A s (supportedElement_ne_zero A hA) H=
      star (calibrationForSet S hS |>.residueMonoid H)*
        bareSourceCoefficient η I hI A s (supportedElement_ne_zero A hA) H := by
  let C := calibrationForSet S hS
  by_cases hH : IsCoprime C.generator H
  · have hn : star (C.residueMonoid H)≠0 := by
      apply star_ne_zero.mpr
      exact C.residue.apply_ne_zero_iff.mpr <| CubicEisenstein.isUnit_quotient_span_iff C.generator H |>.mpr hH
    have he := sourceHighCoefficient_eq_bare S hS η I hI A s hA hs hcop H 1 <| by simpa using hH
    simp only [one_pow,mul_one] at he
    rw [←he]
    unfold sourceHighCoefficient calibratedHighCoefficient
    simp only [one_pow,mul_one]
    grind
  · have hz := actualCongruenceCoefficient_zero_off_calibration S hS A s
      (supportedElement_ne_zero A hA) (supportedElement_ne_zero s hs) hcop H hH
    have hξ : C.residueMonoid H=0 := by
      change C.residue (Ideal.Quotient.mk _ H)=0
      apply MulChar.map_nonunit
      exact fun h=>hH <| CubicEisenstein.isUnit_quotient_span_iff _ _ |>.mp h
    dsimp only [C] at hξ
    simp only [calibratedHighCoefficient,hz,zero_mul,zero_div,hξ,star_zero]

open ProbeCompleted CubicEisenstein

lemma rayMask_supported (a : Eis) (ha : Supported ⟮a⟯) : RayFourExpansion.rayMask a=1 := by
  let : ⟮(2:Eis)⟯.IsMaximal := by
    simpa only [cubicTwoIdeal,Ideal.span_singleton_neg] using cubicTwoIdeal_isMaximal
  let : Field <| Eis⧸⟮(2:Eis)⟯ := Ideal.Quotient.field _
  have h2 : IsCoprime (2:Eis) a := by
    apply isUnit_quotient_span_iff _ _ |>.mp
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact supported_span_iff a |>.mp ha |>.2
      <| Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq_zero_iff_mem.mp hz
  have h4 : IsCoprime (4:Eis) a := by
    simpa only [show (2:Eis)^2=4 by norm_num] using (h2.pow_left : IsCoprime ((2:Eis)^2) a)
  exact ite_eq_left <| isUnit_quotient_span_iff (4:Eis) a |>.mpr h4

lemma completedCorrection_supported (I J : EisIdeal) (hI : Supported I) (hJ : Supported J) :
    completedCorrection I J=star (G <| completedIndex I J) := by
  rw [completedCorrection_eq_phase,rayMask_supported]
  · exact one_mul _
  · exact supported_completed _ _ (supported_span_primaryGenerator_iff I |>.mpr hI)
      <| supported_span_primaryGenerator_iff J |>.mpr hJ

variable (S : EisIdeals) (D I J : EisIdeal) (η : HeckeFamily.Character)
  (C : CalibrationData) (s : Eis) (hs : Supported ⟮s⟯)

lemma baseRowCoefficient_unit_apply (A : Eis) (hA : Supported ⟮A⟯)
    (hcop : IsCoprime C.generator A) :
    baseRowCoefficient η C.Xi s hs A=targetMonoid η A*(C.Xi A)⁻¹*reciprocitySign A s := by
  change targetMonoid η A*star (C.Xi A)*sexticReciprocityPhase s A=_
  have hc : star (C.Xi A)=(C.Xi A)⁻¹ := Complex.inv_eq_conj (C.Xi_norm_one A hA hcop) |>.symm
  rw [hc]
  congr 1
  exact congrArg (fun n : ℤ=>(n:ℂ)) <| QuadraticAllOddCRT.quadraticRaySign_symm _ _

theorem spectralSummand_source_coefficient
    (hI : Supported I) (hJ : Supported J) (hsf : Squarefree I)
    (hcop : IsCoprime C.generator <| completedIndex I J) (t : ℂ) :
    spectralSummand S D (baseRowCoefficient η C.Xi s hs) t I J=
      completedMask S D I J *
        (gaussTwo I (supported_primaryGenerator_ne_zero I hI)*
          star (FiniteGaussPhase.angularFactor (completedIndex I J)*G (completedIndex I J))*
          targetMonoid η (completedIndex I J)*(C.Xi <| completedIndex I J)⁻¹*
          reciprocitySign (completedIndex I J) s) /
        ((Real.sqrt <| Ideal.absNorm I:ℂ)*(Ideal.absNorm J:ℂ)) *
        (fullIdealWeight t I*fullIdealWeight (3*t) J) := by
  have hb := baseRowCoefficient_unit_apply η C s hs (completedIndex I J) (supported_completed _ _ (supported_span_primaryGenerator_iff I |>.mpr hI)
    <| supported_span_primaryGenerator_iff J |>.mpr hJ) hcop
  have hangle : FiniteGaussPhase.angularFactor (completedIndex I J)=
      FiniteGaussPhase.angularFactor (primaryGenerator I)*FiniteGaussPhase.angularFactor (primaryGenerator J)^3 := by
    rw [completedIndex,angularFactor_mul,show primaryGenerator J^3=primaryGenerator J*primaryGenerator J*primaryGenerator J by ring,
      angularFactor_mul,angularFactor_mul]
    ring
  have hm : baseRowCoefficient η C.Xi s hs (primaryGenerator I)*
      baseRowCoefficient η C.Xi s hs (primaryGenerator J)^3=
        targetMonoid η (completedIndex I J)*(C.Xi <| completedIndex I J)⁻¹*reciprocitySign (completedIndex I J) s := by
    rw [←map_pow,←map_mul]
    exact hb
  unfold spectralSummand CompletedGauss.columnWeight
  rw [completedCorrection_supported I J hI hJ,squarefreeGaussCoefficient_eq I hsf
    <| supported_primaryGenerator_ne_zero I hI]
  change _*(star (FiniteGaussPhase.angularFactor <| primaryGenerator J)^3*
      baseRowCoefficient η C.Xi s hs (primaryGenerator J)^3/(Ideal.absNorm J:ℂ))*_=_
  rw [hangle]
  simp only [star_mul,star_pow]
  grind

end OAI.SevenEighths.ProbePhysical

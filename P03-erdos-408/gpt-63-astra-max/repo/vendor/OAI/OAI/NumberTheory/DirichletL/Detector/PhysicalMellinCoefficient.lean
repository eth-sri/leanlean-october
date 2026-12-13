module

public import OAI.NumberTheory.DirichletL.Detector.SpectralCoefficient
public import OAI.NumberTheory.DirichletL.Detector.MellinPowers
public import OAI.NumberTheory.DirichletL.Detector.RadialIdentity

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve
open ProbeCompleted ProbeRow CubicEisenstein

theorem physical_spectral_coefficient_scale (S : EisIdeals) (D I J : EisIdeal)
    (η : HeckeFamily.Character) (C : CalibrationData) (s : Eis) (hs : Supported ⟮s⟯)
    (hI : Supported I) (hJ : Supported J) (hsf : Squarefree I)
    (hcop : IsCoprime C.generator <| completedIndex I J) (X : ℝ) (hX : 0<X) (t : ℂ) (H : Eis) :
    let A := completedIndex I J
    let hA := supportedElement_ne_zero A <| supported_completed _ _
      (supported_span_primaryGenerator_iff I |>.mpr hI) <| supported_span_primaryGenerator_iff J |>.mpr hJ
    let K := elementNorm C.generator*elementNorm s*X
    idealRowHom C.generator ⟮s⟯ /
      (C.tau*C.residueMonoid s*(Real.sqrt K:ℂ)) * (Real.sqrt <| elementNorm s:ℂ)⁻¹ *
      spectralSummand S D (baseRowCoefficient η C.Xi s hs) t I J *
      ((K/elementNorm (C.generator*A):ℝ):ℂ)*actualCongruenceCoefficient C A s hA H =
    (Real.sqrt X:ℂ) * completedMask S D I J *
      calibratedHighCoefficient C η I (supported_primaryGenerator_ne_zero I hI) A s hA H /
      ((elementNorm A:ℂ)*(Real.sqrt <| Ideal.absNorm I:ℂ)*(Ideal.absNorm J:ℂ)) *
      (fullIdealWeight t I*fullIdealWeight (3*t) J) := by
  dsimp only
  have hA := supportedElement_ne_zero (completedIndex I J) <| supported_completed _ _
    (supported_span_primaryGenerator_iff I |>.mpr hI) <| supported_span_primaryGenerator_iff J |>.mpr hJ
  have he := physical_poisson_prefactor (elementNorm C.generator) (elementNorm <| completedIndex I J)
    (elementNorm s) X (elementNorm_pos _ C.generator_ne_zero) (elementNorm_pos _ hA)
    (elementNorm_pos _ <| supportedElement_ne_zero s hs) hX
  rw [spectralSummand_source_coefficient S D I J η C s hs hI hJ hsf hcop t]
  simp only [elementNorm_mul,Complex.ofReal_div,Complex.ofReal_mul] at he ⊢
  unfold calibratedHighCoefficient
  have hh := congrArg (fun v =>v*
    (idealRowHom C.generator ⟮s⟯/(C.tau*C.residueMonoid s))*
    (completedMask S D I J *
      (gaussTwo I (supported_primaryGenerator_ne_zero I hI)*
        star (FiniteGaussPhase.angularFactor (completedIndex I J)*ProbePhase.G (completedIndex I J))*
        targetMonoid η (completedIndex I J)*(C.Xi <| completedIndex I J)⁻¹*
        ProbePhase.reciprocitySign (completedIndex I J) s)/
      ((Real.sqrt <| Ideal.absNorm I:ℂ)*(Ideal.absNorm J:ℂ)))*
    (fullIdealWeight t I*fullIdealWeight (3*t) J)*
    actualCongruenceCoefficient C (completedIndex I J) s hA H) he
  convert hh using 1 <;> ring

lemma completedIndex_norm (I J : EisIdeal) (hI : Supported I) (hJ : Supported J) :
    elementNorm (completedIndex I J)=𝒩 I*𝒩 J^3 := by
  rw [completedIndex, elementNorm_mul, elementNorm_pow]
  unfold elementNorm
  rw [primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hI) |>.1,
    primaryGenerator_spec J (supported_primaryGenerator_ne_zero J hJ) |>.1]

theorem physical_mellin_coefficient (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    (D I J : EisIdeal) (η : HeckeFamily.Character) (s : Eis) (hs : Supported ⟮s⟯)
    (hI : Supported I) (hJ : Supported J) (hsf : Squarefree I)
    (hcop : IsCoprime (calibrationForSet S hS).generator <| completedIndex I J*s)
    (X : ℝ) (hX : 0<X) (H : Eis) (hH : H≠0) (t z : ℂ) :
    let C := calibrationForSet S hS
    let A := completedIndex I J
    let hA := supportedElement_ne_zero A <| supported_completed _ _
      (supported_span_primaryGenerator_iff I |>.mpr hI) <| supported_span_primaryGenerator_iff J |>.mpr hJ
    let K := elementNorm C.generator*elementNorm s*X
    idealRowHom C.generator ⟮s⟯ /
      (C.tau*C.residueMonoid s*(Real.sqrt K:ℂ)) * (Real.sqrt <| elementNorm s:ℂ)⁻¹ *
      spectralSummand S D (baseRowCoefficient η C.Xi s hs) t I J *
      ((K/elementNorm (C.generator*A):ℝ):ℂ)*actualCongruenceCoefficient C A s hA H *
      ((K*elementNorm H/elementNorm (C.generator*A*s)):ℂ)^(-z) =
    (X:ℂ)^(1/2-z)*(elementNorm H:ℂ)^(-z)*completedMask S D I J*star (C.residueMonoid H)*
      bareSourceCoefficient η I (supported_primaryGenerator_ne_zero I hI) A s hA H *
      (fullIdealWeight (t+1-z+1/2) I*fullIdealWeight (1+3*(t+1-z)) J) := by
  dsimp only
  have hA := supported_completed _ _ (supported_span_primaryGenerator_iff I |>.mpr hI)
    <| supported_span_primaryGenerator_iff J |>.mpr hJ
  rw [physical_spectral_coefficient_scale S D I J η (calibrationForSet S hS) s hs hI hJ hsf
    hcop.of_mul_right_left X hX t H,
    calibratedHighCoefficient_eq_bare S hS η I (supported_primaryGenerator_ne_zero I hI)
    (completedIndex I J) s hA hs hcop H]
  have hr := congrArg (fun r : ℝ => (r : ℂ)) <| physical_radial_argument
    (calibrationForSet S hS).generator (completedIndex I J) s H X
    (elementNorm_pos _ (calibrationForSet S hS).generator_ne_zero).ne'
    (elementNorm_pos _ <| supportedElement_ne_zero s hs).ne'
  simp only [Complex.ofReal_div, Complex.ofReal_mul] at hr
  simp only [Complex.ofReal_mul]
  rw [hr, completedIndex_norm I J hI hJ]
  have hi : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI.1
  have hn := sourceNormPower_identity (Ideal.absNorm I) (Ideal.absNorm J) (elementNorm H) X
    hi (by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hJ.1) (elementNorm_pos H hH) hX t z
  rw [show -(t+1-z)-1/2= -(t+1-z+1/2) by ring] at hn
  simp only [fullIdealWeight,hI.1,hJ.1,ite_false,Complex.ofReal_natCast,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow] at hn ⊢
  grind

end OAI.SevenEighths.ProbePhysical

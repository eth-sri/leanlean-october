module

public import OAI.NumberTheory.DirichletL.Detector.SpectralCoefficient
public import OAI.NumberTheory.DirichletL.Detector.PhysicalNorms
public import OAI.NumberTheory.DirichletL.Detector.RadialIdentity

public section

namespace OAI.SevenEighths.ProbePhysical

open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve ProbeCompleted ProbeRow CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

theorem physical_spectral_coefficient_scale (S) (D I J : Ideal O)
    (η) (C) (s : O) (hs : Supported (Ideal.span {s}))
    (hI : Supported I) (hJ : Supported J) (hsf : Squarefree I)
    (hcop : IsCoprime C.generator (completedIndex I J)) (X) (hX : 0<X) (t) (H) :
    let A := completedIndex I J
    let hA := supportedElement_ne_zero A (supported_completed _ _
      ((supported_span_primaryGenerator_iff I).mpr hI) ((supported_span_primaryGenerator_iff J).mpr hJ))
    let K := elementNorm C.generator*elementNorm s*X
    idealRowHom C.generator (Ideal.span {s}) /
      (C.tau*C.residueMonoid s* Real.sqrt K) * (Real.sqrt (elementNorm s):ℂ)⁻¹ *
      spectralSummand S D (baseRowCoefficient η C.Xi s hs) t I J *
      (K/elementNorm (C.generator*A):ℝ) *actualCongruenceCoefficient C A s hA H =
    Real.sqrt X * completedMask S D I J *
      calibratedHighCoefficient C η I (supported_primaryGenerator_ne_zero I hI) A s hA H /
      (elementNorm A * Real.sqrt (Ideal.absNorm I) * Ideal.absNorm J) *
      (fullIdealWeight t I*fullIdealWeight (3*t) J) := by
  dsimp only
  have hA := supportedElement_ne_zero (completedIndex I J) (supported_completed _ _
    ((supported_span_primaryGenerator_iff I).mpr hI) ((supported_span_primaryGenerator_iff J).mpr hJ))
  have he := physical_poisson_prefactor (elementNorm C.generator) (elementNorm (completedIndex I J))
    (elementNorm s) X (elementNorm_pos _ C.generator_ne_zero) (elementNorm_pos _ hA)
    (elementNorm_pos _ (supportedElement_ne_zero s hs)) hX
  rw [show spectralSummand S D (baseRowCoefficient η C.Xi s hs) t I J= completedMask S D I J * (gaussTwo I (supported_primaryGenerator_ne_zero I hI)* star (FiniteGaussPhase.angularFactor (completedIndex I J)*OAI.SevenEighths.ProbePhase.G (completedIndex I J))* targetMonoid η (completedIndex I J)*(C.Xi (completedIndex I J))⁻¹* OAI.SevenEighths.ProbePhase.reciprocitySign (completedIndex I J) s) / ((Real.sqrt (Ideal.absNorm I):ℂ)*(Ideal.absNorm J:ℂ)) * (fullIdealWeight t I*fullIdealWeight (3*t) J) by
      have hm : baseRowCoefficient η C.Xi s hs (primaryGenerator I)*
          baseRowCoefficient η C.Xi s hs (primaryGenerator J)^3=
            targetMonoid η (completedIndex I J)*(C.Xi (completedIndex I J))⁻¹*OAI.SevenEighths.ProbePhase.reciprocitySign (completedIndex I J) s := by
        rw [←map_pow,←map_mul]
        change targetMonoid η (OAI.CompletedGauss.primaryGenerator I * OAI.CompletedGauss.primaryGenerator J ^ 3)*star (C.Xi (OAI.CompletedGauss.primaryGenerator I * OAI.CompletedGauss.primaryGenerator J ^ 3))*sexticReciprocityPhase s (OAI.CompletedGauss.primaryGenerator I * OAI.CompletedGauss.primaryGenerator J ^ 3)=_
        rw [show star (C.Xi (OAI.CompletedGauss.primaryGenerator I * OAI.CompletedGauss.primaryGenerator J ^ 3))=(C.Xi (OAI.CompletedGauss.primaryGenerator I * OAI.CompletedGauss.primaryGenerator J ^ 3))⁻¹ from (Complex.inv_eq_conj (C.Xi_norm_one (OAI.CompletedGauss.primaryGenerator I * OAI.CompletedGauss.primaryGenerator J ^ 3) (supported_completed _ _ ((supported_span_primaryGenerator_iff I).mpr hI) ((supported_span_primaryGenerator_iff J).mpr hJ)) hcop)).symm]
        congr 1
        exact congrArg (fun n : ℤ=>(n:ℂ)) (QuadraticAllOddCRT.quadraticRaySign_symm _ _)
      unfold spectralSummand CompletedGauss.columnWeight
      rw [show completedCorrection I J=star (OAI.SevenEighths.ProbePhase.G (completedIndex I J)) by
          rw [completedCorrection_eq_phase,rayMask_supported]
          · exact one_mul _
          · exact supported_completed _ _ ((supported_span_primaryGenerator_iff I).mpr hI)
              ((supported_span_primaryGenerator_iff J).mpr hJ),squarefreeGaussCoefficient_eq I hsf
        (supported_primaryGenerator_ne_zero I hI)]
      change _*(star (FiniteGaussPhase.angularFactor (primaryGenerator J))^3*
          baseRowCoefficient η C.Xi s hs (primaryGenerator J)^3/ Ideal.absNorm J)*_=_
      rw [show FiniteGaussPhase.angularFactor (completedIndex I J)= FiniteGaussPhase.angularFactor (primaryGenerator I)*FiniteGaussPhase.angularFactor (primaryGenerator J)^3 by
          rw [completedIndex,angularFactor_mul,show primaryGenerator J^3= primaryGenerator J*primaryGenerator J *primaryGenerator J by ring,
            angularFactor_mul,angularFactor_mul]
          ring]
      simp only [star_mul,star_pow]
      grind]
  simp only [elementNorm_mul,Complex.ofReal_div,Complex.ofReal_mul] at he ⊢
  unfold calibratedHighCoefficient
  convert congrArg (fun v=>v*
        (idealRowHom C.generator (Ideal.span {s})/(C.tau*C.residueMonoid s))*
        (completedMask S D I J *
          (gaussTwo I (supported_primaryGenerator_ne_zero I hI)*
            star (FiniteGaussPhase.angularFactor (completedIndex I J)*ProbePhase.G (completedIndex I J))*
            targetMonoid η (completedIndex I J)*(C.Xi (completedIndex I J))⁻¹*
            ProbePhase.reciprocitySign (completedIndex I J) s)/
          (Real.sqrt (Ideal.absNorm I) * Ideal.absNorm J))*
        (fullIdealWeight t I*fullIdealWeight (3*t) J)*
        actualCongruenceCoefficient C (completedIndex I J) s hA H) he using 1 <;> ring

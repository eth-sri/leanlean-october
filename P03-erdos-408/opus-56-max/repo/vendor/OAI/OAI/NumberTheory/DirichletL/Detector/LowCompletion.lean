module

public import OAI.NumberTheory.DirichletL.Detector.LowPuncture

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ProbeRow ProbeCompleted CanonicalRowCompletion CanonicalQuadraticSieve CompletedGauss RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma summand_zero_completedIndex (Ψ : O→*ℂ) (W) (X) (I J)
    (h : completedIndex I J=0) : summand Ψ W X I J=0 := by
  rcases mul_eq_zero.mp h with hI|hJ
  · simp only [summand,columnWeight,squarefreeGaussCoefficient,hI,ne_eq,not_true_eq_false,
      and_false,dite_false,zero_mul,zero_div]
  · simp only [summand,show cubeWeight Ψ J=0 by
        change star (FiniteGaussPhase.angularFactor (primaryGenerator J))^3*
          Ψ _^3/ Ideal.absNorm J =0
        simp only [show primaryGenerator J=0 from (pow_eq_zero_iff (by decide)).mp hJ,FiniteGaussPhase.angularFactor,map_zero,norm_zero,Complex.ofReal_zero,
          div_zero,star_zero,zero_pow (by decide : 3≠0),zero_mul,zero_div],mul_zero,zero_mul]

lemma markedSummand_eq_punctured (S) (hS : ∀P∈S,P.IsMaximal)
    (D) (Ψ) (W) (X) (I J) :
    markedSummand S D Ψ W X I J=
      summand (coprimalityMask (calibrationForSet S hS).generator*Ψ) W X I J*
        if D∣I*J^3 then 1 else 0 := by
  rw [summand_mul_fixed_twist]
  change completedMask S D I J*summand Ψ W X I J=
    coprimalityMask (calibrationForSet S hS).generator (completedIndex I J)*summand Ψ W X I J*
      if D∣I*J^3 then 1 else 0
  by_cases hA : completedIndex I J=0
  · grind [summand_zero_completedIndex]
  · have he := calibration_coprime_iff_excluded_span S hS (completedIndex I J)
    rw [completedIndex_eq_primaryGenerator] at he hA
    rw [(primaryGenerator_spec (I*J^3) hA).1] at he
    change _=(if IsCoprime (calibrationForSet S hS).generator (completedIndex I J) then 1 else 0)*_ * _
    rw [completedIndex_eq_primaryGenerator,he]
    unfold completedMask
    grind

lemma inverseMarkedCompletedT_congr_primary (Ψ Φ)
    (h : ∀n : O,ConcretePrimeRowBridge.goodLambda^2∣n-1→Ψ n=Φ n)
    (W) (X) (d) :
    InverseMoment.markedCompletedT Ψ W X d=InverseMoment.markedCompletedT Φ W X d := by
  unfold InverseMoment.markedCompletedT
  apply tsum_congr
  intro I
  apply tsum_congr
  intro J
  rw [summand,summand,columnWeight_congr_primary Ψ Φ h,cubeWeight_congr_primary Ψ Φ h]

def calibrationLowData (S : Finset Id) (hS : ∀P∈S,P.IsMaximal)  :=
  goodMaskRowData _ 1 _ (calibrationForSet S hS).generator_ne_zero one_ne_zero
    (calibrationForSet S hS).generator_ne_zero

theorem correctedPhysicalRow_eq_periodic_inverse (η)
    (S : Finset Id) (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    (s : O) (hs : Supported (Ideal.span {s})) (z) (D)
    (W) (hW : HasCompactSupport W) (X) (hX : 0<X)
    (E) :
    correctedCompletedT S D (rowCoefficient η (calibrationForSet S hS).Xi s hs z) W X=
      ∑χ : RayCharacter,correctionCoeff χ*InverseMoment.markedCompletedT
        (rowTwist (lowPeriodicBase η (calibrationForSet S hS) (calibrationForSet S hS).generator E s hs χ)
          (calibrationForSet S hS).generator 1 z) W X (fun A=>if D∣A then 1 else 0) := by
  rw [show correctedCompletedT S D (OAI.SevenEighths.ProbeRow.rowCoefficient η (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).Xi s hs z) W X = ∑ χ : RayCharacter, correctionCoeff χ * markedCompletedT S D (OAI.SecondPassArithmetic.rayMonoid χ * OAI.SevenEighths.ProbeRow.rowCoefficient η (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).Xi s hs z) W X by
      unfold correctedCompletedT
      simp_rw [correctedSummand_ray_expansion]
      rw [Summable.tsum_finsetSum (fun χ _ =>
        (show Summable (fun p : Ideal O × Ideal O => markedSummand S D (OAI.SecondPassArithmetic.rayMonoid χ * OAI.SevenEighths.ProbeRow.rowCoefficient η (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).Xi s hs z) W X p.1 p.2) by
            apply summable_of_hasFiniteSupport
            apply (completedT_finite_support (OAI.SecondPassArithmetic.rayMonoid χ * OAI.SevenEighths.ProbeRow.rowCoefficient η (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).Xi s hs z) W hW X hX).subset
            intro p hp
            exact fun hz => hp (by simp only [markedSummand, hz, mul_zero])).mul_left (correctionCoeff χ))]
      simp only [tsum_mul_left, markedCompletedT]]
  apply Finset.sum_congr rfl
  intro χ _
  rw [show ProbeCompleted.markedCompletedT S D (OAI.SecondPassArithmetic.rayMonoid χ * OAI.SevenEighths.ProbeRow.rowCoefficient η (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).Xi s hs z) W X= InverseMoment.markedCompletedT (coprimalityMask (calibrationForSet S hS).generator*(OAI.SecondPassArithmetic.rayMonoid χ * OAI.SevenEighths.ProbeRow.rowCoefficient η (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS).Xi s hs z)) W X (fun A=>if D∣A then (1:ℂ) else 0) by
      rw [InverseMoment.markedCompletedT_eq_tsum _ W hW X hX]
      unfold ProbeCompleted.markedCompletedT
      grind [markedSummand_eq_punctured]]
  congr 1
  apply inverseMarkedCompletedT_congr_primary
  intro n hn
  exact (lowPeriodicRow_eq_primary η (calibrationForSet S hS) (calibrationForSet S hS).generator E
    (calibration_generator_bad S hS hbad).1 (calibration_generator_bad S hS hbad).2 s hs χ z n hn).symm

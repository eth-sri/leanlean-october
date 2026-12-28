module

public import OAI.NumberTheory.DirichletL.Detector.GramNumerator

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open ProbePhysical CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (S : Finset Id) (hS : ∀P∈S,P.IsMaximal)

section
variable (σ : RayRing) (n : O)

def primaryCoefficient  :=
  if λ₀^2∣n-1 then gramCoefficientExtension S hS σ n else 0

lemma primaryCoefficient_norm :
    ‖primaryCoefficient S hS σ n‖≤1 := by
  unfold primaryCoefficient
  split_ifs
  · unfold gramCoefficientExtension
    split_ifs
    · rw [norm_mul,norm_inv,calibrationForSet_tau_norm,inv_one,one_mul]
      exact gramPeriodicMonoid_norm _ _ _ _
    · simp
  · simp

end

def jointFixedModulus  :=
  gramFixedModulus S hS*Ideal.span {λ₀^2}*Ideal.span { 72 }

lemma jointFixedModulus_nonzero : jointFixedModulus S hS≠0 := by
  apply mul_ne_zero
  · apply mul_ne_zero (by
      unfold gramFixedModulus
      apply mul_ne_zero
      · exact mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr (calibrationForSet S hS).generator_ne_zero)
          (calibrationRowModulus_ne_zero _ _ (calibrationForSet S hS).generator_ne_zero _)
      simp)
    exact Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero _ ConcretePrimeRowBridge.goodLambda_prime.ne_zero)
  simp

variable (σ : RayRing)

lemma primaryCoefficient_periodic (x y) (hxy : x-y∈jointFixedModulus S hS) :
    primaryCoefficient S hS σ x=primaryCoefficient S hS σ y := by
  have hp := Ideal.mem_span_singleton.mp (Ideal.mul_le_right (Ideal.mul_le_left hxy))
  simp only [primaryCoefficient,show λ₀^2∣x-1 ↔ λ₀^2∣y-1 by
      constructor
      · intro h
        convert dvd_sub h hp using 1 ; ring
      · intro h
        convert dvd_add hp h using 1 ; ring, show gramCoefficientExtension S hS σ x=gramCoefficientExtension S hS σ y by
            have hxy := (Ideal.mul_le_left (Ideal.mul_le_left hxy))
            simp only [gramCoefficientExtension,show physicalRay x=physicalRay y from Ideal.Quotient.eq.mpr (Ideal.mul_le_right hxy),gramPeriodicMonoid_periodic (calibrationForSet S hS) (calibrationForSet S hS).generator
                  (calibrationLowData S hS) x y (Ideal.mul_le_left hxy)]]

variable (C : O) (u : Oˣ) (a b : ℕ) (r : O) (hr : Supported (Ideal.span {r})) (n₁ n₂ : O)

def jointFixed  :=
  primaryCoefficient S hS σ (C*n₁)*star (primaryCoefficient S hS σ (C*n₂))*
    numeratorBadTwist u a b r hr n₁*star (numeratorBadTwist (-u) a b r hr n₂)*
      sexticReciprocityPhase n₁ n₂

lemma jointFixed_periodic (m₁ m₂)
    (h₁ : n₁-m₁∈jointFixedModulus S hS) (h₂ : n₂-m₂∈jointFixedModulus S hS) :
    jointFixed S hS σ C u a b r hr n₁ n₂=jointFixed S hS σ C u a b r hr m₁ m₂ := by
  have hc₁ := primaryCoefficient_periodic S hS σ (C*n₁) (C*m₁)
    (by rw [←mul_sub];exact (jointFixedModulus S hS).mul_mem_left C h₁)
  have hc₂ := primaryCoefficient_periodic S hS σ (C*n₂) (C*m₂)
    (by rw [←mul_sub];exact (jointFixedModulus S hS).mul_mem_left C h₂)
  have hb₁ := numeratorBadTwist_periodic u a b r hr n₁ m₁ (Ideal.mul_le_right h₁)
  have hfour (x y : O) (h : x-y∈jointFixedModulus S hS) : 4∣x-y :=
    (show (4:O)∣72 from ⟨18,by norm_num⟩).trans (Ideal.mem_span_singleton.mp (Ideal.mul_le_right h))
  simp only [jointFixed,hc₁,hc₂,hb₁,numeratorBadTwist_periodic (-u) a b r hr n₂ m₂ (Ideal.mul_le_right h₂),show sexticReciprocityPhase n₁ n₂=sexticReciprocityPhase m₁ m₂ by
      unfold sexticReciprocityPhase
      rw [QuadraticGaussRay.residue_eq_of_four_dvd_sub n₁ m₁ (hfour _ _ h₁),
        QuadraticGaussRay.residue_eq_of_four_dvd_sub n₂ m₂ (hfour _ _ h₂)]]

module

public import OAI.NumberTheory.DirichletL.Detector.LowCompensation

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

open scoped Classical ContDiff

namespace SevenEighths.ProbePhysical

open RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {α : Type*} (F : Finset α) (c : α→ℂ)

lemma lowSeparatedIntegral_finite_sum
    (C) (W0 W1 Ω)
    (a0 b0) (ha0 : 0<a0) (hW0 : Function.support W0⊆Set.Icc a0 b0)
    (hWs : ContDiff ℝ ∞ W0) (hW1 : HasCompactSupport W1)
    (hΩ : HasCompactSupport Ω) (hΩ0 : Ω 0=0)
    (X Y) (hX : 0<X) (hY : 0<Y) (B : α→RayRing→O→ℂ) :
    ∑k∈F,c k*∫v : ℝ,lowSeparatedIntegrand C W0 W1 Ω X Y (B k) v =
      ∫v : ℝ,lowSeparatedIntegrand C W0 W1 Ω X Y (fun σ m=>∑k∈F,c k*B k σ m) v := by
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum F (fun k _=>(show Integrable (lowSeparatedIntegrand C W0 W1 Ω X Y (B k)) by
      simpa only [lowSeparatedIntegrand_eq C W0 W1 Ω hW1 hΩ X Y hX hY (B k)] using show Integrable (fun v : ℝ=>∑'r : PhysicalRowIndex,lowRowMellinIntegrand C W0 W1 Ω X Y r v*(fun r=>(B k) (physicalIdealRay r.1) r.2) r) by
          obtain ⟨R,hR⟩ := lowRowMellinIntegrand_common_support C W0 W1 Ω hW1 hΩ X Y hX hY
          have he (v : ℝ) : ∑'r : PhysicalRowIndex,lowRowMellinIntegrand C W0 W1 Ω X Y r v*(fun r=>(B k) (physicalIdealRay r.1) r.2) r =
              ∑r∈R,lowRowMellinIntegrand C W0 W1 Ω X Y r v*(fun r=>(B k) (physicalIdealRay r.1) r.2) r := by
            apply tsum_eq_sum
            grind
          simp_rw [he]
          exact integrable_finsetSum R (fun r _=>(lowRowMellinIntegrand_integrable C W0 W1 Ω a0 b0 ha0 hW0 hWs hΩ0 X Y hX hY r).mul_const _)).const_mul (c k))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (by
      intro v
      simp_rw [←lowSeparatedIntegrand_eq C W0 W1 Ω hW1 hΩ X Y hX hY]
      simp_rw [←tsum_mul_left]
      rw [←Summable.tsum_finsetSum (fun k _=>
        (lowRowMellinIntegrand_mul_summable C W0 W1 Ω hW1 hΩ X Y hX hY v
          (fun r=>B k _ r.2)).mul_left (c k))]
      apply tsum_congr
      intro r
      rw [Finset.mul_sum]
      grind)

variable (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀P∈S,P.IsMaximal) (D : α→Id) (T t : ℝ) (σ : RayRing) (m : O)

def lowSelectedInverseRow  :=
  ∑k∈F,c k*lowMarkedInverseRow η S hS (D k) T t σ m

lemma lowSelectedInverseRow_correction :
    lowSelectedInverseRow F c η S hS D T t σ m=
      ∑χ : RayCharacter,ProbeCompleted.correctionCoeff χ*
        ∑k∈F,c k*InverseMoment.markedCompletedT
          (CanonicalRowCompletion.rowTwist (physicalRayPeriodicBase η S hS σ χ)
            (calibrationForSet S hS).generator 1 m)
          (CompletedHeight.normTwistedSource gaussianFixedWindow t) T
          (fun A=>if D k∣A then 1 else 0) := by
  unfold lowSelectedInverseRow lowMarkedInverseRow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  grind

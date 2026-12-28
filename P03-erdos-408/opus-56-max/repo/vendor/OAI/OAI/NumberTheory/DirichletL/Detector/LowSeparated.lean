module

public import OAI.NumberTheory.DirichletL.Detector.LowMellinFubini
public import OAI.NumberTheory.DirichletL.Detector.LowRayAmplitude

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

variable (C : CalibrationData) (W0 W1 Ω : ℝ→ℂ)

def lowSeparatedIntegrand
    (X Y) (B : RayRing→O→ℂ) (v : ℝ)  :=
  mellin W0 (v *Complex.I)*
    ∑'m : O,Ω (elementNorm m/lowPhysicalScale C X Y)*C.residueMonoid m*
      (elementNorm m/lowPhysicalScale C X Y:ℝ) ^(-(v *Complex.I))*
        ∑σ : RayRing,lowRayAmplitude C W1 Y σ m v*B σ m

lemma lowSeparatedIntegrand_eq
    (hW1 : HasCompactSupport W1) (hΩ : HasCompactSupport Ω)
    (X Y) (hX : 0<X) (hY : 0<Y) (B) (v) :
    ∑'r : PhysicalRowIndex,lowRowMellinIntegrand C W0 W1 Ω X Y r v*B (physicalIdealRay r.1) r.2 =
      lowSeparatedIntegrand C W0 W1 Ω X Y B v := by
  have hs := lowRowMellinIntegrand_mul_summable C W0 W1 Ω hW1 hΩ X Y hX hY v
    (fun r=>B (physicalIdealRay r.1) r.2)
  rw [hs.tsum_prod,←hs.tsum_comm]
  unfold lowSeparatedIntegrand
  rw [←tsum_mul_left]
  apply tsum_congr
  intro m
  rw [←lowRayAmplitude_group C W1 hW1 Y hY m v (fun σ=>B σ m)]
  repeat rw [←tsum_mul_left]
  apply tsum_congr
  intro s
  unfold lowRowMellinIntegrand
  ring

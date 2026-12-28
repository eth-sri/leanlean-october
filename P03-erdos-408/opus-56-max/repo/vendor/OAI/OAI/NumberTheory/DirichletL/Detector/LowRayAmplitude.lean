module

public import OAI.NumberTheory.DirichletL.Detector.LowRowMellin

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (C : CalibrationData) (W1 : ℝ→ℂ)

def lowRayAmplitude (Y)
    (σ) (m) (v)  :=
  ∑'s : {I : Id // Supported I},if physicalIdealRay s=σ then lowAdditiveCoefficient C W1 Y s m v else 0

lemma lowRayAmplitude_group
    (hW1 : HasCompactSupport W1) (Y) (hY : 0<Y) (m) (v)
    (B : RayRing→ℂ) :
    ∑'s : {I : Id // Supported I},lowAdditiveCoefficient C W1 Y s m v*B (physicalIdealRay s) =
      ∑σ : RayRing,lowRayAmplitude C W1 Y σ m v*B σ := by
  obtain ⟨F,hF⟩ := show ∃F : Finset {I : Id // Supported I},∀m : O,∀v : ℝ,∀s∉F, lowAdditiveCoefficient C W1 Y s m v=0 by
      refine ⟨((idealWindow_finite_support W1 hW1 Y hY).preimage
            (f:=fun s : {I : Id // Supported I}=>s.val) Subtype.val_injective.injOn).toFinset,?_⟩
      intro m v s hs
      apply lowAdditiveCoefficient_outer_zero
      simpa  using hs
  have hr (σ : RayRing) : lowRayAmplitude C W1 Y σ m v=
      ∑s∈F,if physicalIdealRay s=σ then lowAdditiveCoefficient C W1 Y s m v else 0 := by
    apply tsum_eq_sum
    grind
  rw [show ∑'s : {I : Id // Supported I},lowAdditiveCoefficient C W1 Y s m v*B _ = ∑s∈F,lowAdditiveCoefficient C W1 Y s m v*B _ by
      apply tsum_eq_sum
      grind]
  simp_rw [hr,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

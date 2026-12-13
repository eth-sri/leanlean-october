module

public import OAI.NumberTheory.DirichletL.Detector.LowRowMellin

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open CanonicalQuadraticSieve RayFourExpansion

variable (C : CalibrationData) (W1 : ℝ→ℂ)

def lowRayAmplitude (Y : ℝ)
    (σ : RayRing) (m : Eis) (v : ℝ) : ℂ :=
  ∑'s : {I : EisIdeal // Supported I},if physicalIdealRay s=σ then lowAdditiveCoefficient C W1 Y s m v else 0

variable (hW1 : HasCompactSupport W1) (Y : ℝ) (hY : 0<Y)
include hW1 hY

lemma lowAdditiveCoefficient_common_support :
    ∃F : Finset {I : EisIdeal // Supported I},∀m : Eis,∀v : ℝ,∀s∉F,
      lowAdditiveCoefficient C W1 Y s m v=0 := by
  refine ⟨idealWindow_finite_support W1 hW1 Y hY |>.preimage
    (f:=fun s : {I : EisIdeal // Supported I}=>s.val) Subtype.val_injective.injOn |>.toFinset,?_⟩
  intro m v s hs
  apply lowAdditiveCoefficient_outer_zero
  simpa using hs

lemma lowRayAmplitude_group (m : Eis) (v : ℝ)
    (B : RayRing→ℂ) :
    (∑'s : {I : EisIdeal // Supported I},lowAdditiveCoefficient C W1 Y s m v*B (physicalIdealRay s))=
      ∑σ : RayRing,lowRayAmplitude C W1 Y σ m v*B σ := by
  obtain ⟨F,hF⟩ := lowAdditiveCoefficient_common_support C W1 hW1 Y hY
  have hleft : (∑'s : {I : EisIdeal // Supported I},lowAdditiveCoefficient C W1 Y s m v*B (physicalIdealRay s))=
      ∑s∈F,lowAdditiveCoefficient C W1 Y s m v*B (physicalIdealRay s) := by
    apply tsum_eq_sum
    intro s hs
    rw [hF m v s hs,zero_mul]
  have hr (σ : RayRing) : lowRayAmplitude C W1 Y σ m v=
      ∑s∈F,if physicalIdealRay s=σ then lowAdditiveCoefficient C W1 Y s m v else 0 := by
    apply tsum_eq_sum
    intro s hs
    simp only [hF m v s hs,ite_self]
  rw [hleft]
  simp_rw [hr,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  simp

end OAI.SevenEighths.ProbePhysical

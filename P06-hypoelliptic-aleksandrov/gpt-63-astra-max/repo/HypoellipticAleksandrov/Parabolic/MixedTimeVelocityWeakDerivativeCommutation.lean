module

public import HypoellipticAleksandrov.Parabolic.WeakEquation
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Gluing ambient C² representatives

Local ambient C² representatives belonging to one restricted-volume almost
everywhere class glue to a globally defined C² function on their carrier.
-/

@[expose] public noncomputable section

/-!
# Raw algebra for parabolic weak derivatives

This module records coefficient-free algebraic closure properties of the raw
time and velocity weak-derivative predicates.
-/

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory
open scoped ENNReal Topology

section
variable {d : ℕ}

theorem integrable_restrict_mul_of_locallyIntegrableOn {U} {f g : TimeVelocity d → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hg : Continuous g)
    (hgCompact : HasCompactSupport g) (hgSub : tsupport g ⊆ U) :
    Integrable (fun z => f z * g z) (timeVelocityVolumeOn U) := by
  exact (integrableOn_iff_integrable_of_support_subset (fun z hz => tsupport_mul_subset_right (subset_closure hz))).mp
    ((hf.integrableOn_compact_subset hgSub hgCompact.isCompact).smul_continuousOn hg.continuousOn hgCompact.isCompact) |>.restrict

section
variable {f : TimeVelocity d → ℝ}

theorem timeDerivative_continuous_of_smooth
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (timeDerivative f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem timeDerivative_compact
    (hf : HasCompactSupport f) : HasCompactSupport (timeDerivative f) := hf.fderiv_apply (𝕜 := ℝ) (1, 0)

end

theorem timeDerivative_tsupport (f : TimeVelocity d → ℝ) :
    tsupport (timeDerivative f) ⊆ tsupport f := by
  unfold timeDerivative
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  intro z hz
  rw [Function.mem_support] at hz ⊢
  intro hzero
  apply hz
  simp [hzero]

theorem velocityGradient_continuous_of_smooth {f} {i : Fin d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (fun z => velocityGradient f z i) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem velocityGradient_tsupport {i} (f : TimeVelocity d → ℝ) :
    tsupport (fun z => velocityGradient f z i) ⊆ tsupport f := by
  unfold velocityGradient
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  intro z hz
  rw [Function.mem_support] at hz ⊢
  intro hzero
  apply hz
  simp [hzero]

end

namespace HasWeakVelocityPartialDerivOn

section
variable {d : ℕ} {U : Set (TimeVelocity d)} {i : Fin d}

variable {u du v dv : TimeVelocity d → ℝ} (hu : HasWeakVelocityPartialDerivOn U i u du)
  (hv : HasWeakVelocityPartialDerivOn U i v dv) (huLoc : LocallyIntegrableOn u U volume)
  (hduLoc : LocallyIntegrableOn du U volume) (hvLoc : LocallyIntegrableOn v U volume)
  (hdvLoc : LocallyIntegrableOn dv U volume)
include hu hv huLoc hduLoc hvLoc hdvLoc

/-- Raw weak velocity derivatives are additive when all representatives are
locally integrable. -/
theorem add :
    HasWeakVelocityPartialDerivOn U i (fun z => u z + v z) (fun z => du z + dv z) := by
  intro φ hφ hφCompact hφSub
  let μU := timeVelocityVolumeOn U
  let dφ := fun z => velocityGradient φ z i
  have hφCont := hφ.continuous
  have hdφCont : Continuous dφ := velocityGradient_continuous_of_smooth hφ
  have hdφCompact : HasCompactSupport dφ := HypoellipticAleksandrov.Parabolic.ParabolicW12Function.velocityGradient_hasCompactSupport hφCompact
  have hdφSub : tsupport dφ ⊆ U := velocityGradient_tsupport φ |>.trans hφSub
  calc
    (∫ z, (u z + v z) * dφ z ∂μU) =
        (∫ z, u z * dφ z ∂μU) + ∫ z, v z * dφ z ∂μU := by
      rw [← integral_add (integrable_restrict_mul_of_locallyIntegrableOn huLoc hdφCont hdφCompact hdφSub)
        (integrable_restrict_mul_of_locallyIntegrableOn hvLoc hdφCont hdφCompact hdφSub)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by ring
    _ = -∫ z, du z * φ z ∂μU + -∫ z, dv z * φ z ∂μU := by
      rw [show (∫ z, u z * dφ z ∂μU) = -∫ z, du z * φ z ∂μU by
        exact hu φ hφ hφCompact hφSub,
        show (∫ z, v z * dφ z ∂μU) = -∫ z, dv z * φ z ∂μU by
        exact hv φ hφ hφCompact hφSub]
    _ = -(∫ z, du z * φ z ∂μU + ∫ z, dv z * φ z ∂μU) := by ring
    _ = -∫ z, (du z + dv z) * φ z ∂μU := by
      rw [← integral_add (integrable_restrict_mul_of_locallyIntegrableOn hduLoc hφCont hφCompact hφSub)
        (integrable_restrict_mul_of_locallyIntegrableOn hdvLoc hφCont hφCompact hφSub)]
      apply congrArg Neg.neg
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by ring

end

end HasWeakVelocityPartialDerivOn

end HypoellipticAleksandrov.Parabolic


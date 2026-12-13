/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GaussianFields.WhiteNoise.Isonormal
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Order.Interval.Set.Disjoint

@[expose] public noncomputable section

namespace GaussianFields

open MeasureTheory ProbabilityTheory
open scoped Convolution ENNReal InnerProductSpace NNReal Topology

/-!
# GaussianFields ABK scale-space white noise

Port of the corresponding GaussianFields source module.
-/

/-! ## Scale-space white noise -/

/-- The scale-space `R^{1+d}` used by the ABK construction. -/
abbrev ScaleSpace (d : Nat) := Vec (d + 1)

/-- The product-coordinate split `R^{1+d} ≃ R × R^d`, with coordinate `0` as scale. -/
def scaleSpaceMeasurableEquiv (d : Nat) :
    ScaleSpace d ≃ᵐ ℝ × Vec d :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0

/-- The split into scale and spatial coordinates preserves Lebesgue volume. -/
theorem scaleSpaceMeasurePreserving (d : Nat) :
    MeasurePreserving (scaleSpaceMeasurableEquiv d) := by
  simpa [ScaleSpace, scaleSpaceMeasurableEquiv] using
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)

/-- The deterministic Hilbert space for ABK scale-space white noise. -/
abbrev ScaleSpaceWhiteNoiseHilbert (d : Nat) :=
  ScalarWhiteNoiseHilbert (d + 1)

/-- The concrete sample space for ABK scale-space white noise. -/
abbrev ScaleSpaceWhiteNoiseSpace (d : Nat) :=
  ScalarWhiteNoiseSpace (d + 1)

/-- The concrete probability measure for ABK scale-space white noise. -/
def scaleSpaceWhiteNoiseMeasure (d : Nat) :
    Measure (ScaleSpaceWhiteNoiseSpace d) :=
  scalarWhiteNoiseMeasure (d + 1)

instance instIsProbabilityMeasure_scaleSpaceWhiteNoiseMeasure (d : Nat) :
    IsProbabilityMeasure (scaleSpaceWhiteNoiseMeasure d) := by
  rw [scaleSpaceWhiteNoiseMeasure]
  infer_instance

/-- White noise on `R^{1+d}`, reused from the concrete scalar white-noise construction. -/
def scaleSpaceWhiteNoiseL2 (d : Nat) :
    ScaleSpaceWhiteNoiseHilbert d →ₗᵢ[ℝ] Lp ℝ 2 (scaleSpaceWhiteNoiseMeasure d) :=
  scalarWhiteNoiseL2 (d + 1)

theorem covariance_scaleSpaceWhiteNoiseL2 {d : Nat}
    (f g : ScaleSpaceWhiteNoiseHilbert d) :
    cov[scaleSpaceWhiteNoiseL2 d f, scaleSpaceWhiteNoiseL2 d g;
        scaleSpaceWhiteNoiseMeasure d] =
      ⟪f, g⟫_ℝ := covariance_scalarWhiteNoiseL2 f g

/-! ## Deterministic ABK test data -/

/-- Mean-zero compact test functions used in the ABK log-correlated field construction. -/
structure MeanZeroTestFunction (d : Nat) where
  /-- The underlying scalar function. -/
  toFun : Vec d → ℝ
  /-- The test function is continuous. -/
  continuous : Continuous toFun
  /-- The test function has compact support. -/
  hasCompactSupport : HasCompactSupport toFun
  /-- The test function is integrable. -/
  integrable : Integrable toFun (volume : Measure (Vec d))
  /-- The test function is square-integrable. -/
  memLp_two : MemLp toFun 2 (volume : Measure (Vec d))
  /-- The test function has mean zero. -/
  integral_eq_zero : ∫ x, toFun x ∂(volume : Measure (Vec d)) = 0

namespace MeanZeroTestFunction

instance {d : Nat} : CoeFun (MeanZeroTestFunction d) (fun _ => Vec d → ℝ) where
  coe ψ := ψ.toFun

@[ext]
theorem ext {d : Nat} {ψ φ : MeanZeroTestFunction d} (h : ∀ x, ψ x = φ x) : ψ = φ := by
  cases ψ
  cases φ
  grind

end MeanZeroTestFunction

/-- A deterministic ABK cutoff.  The analytic estimates below use the compact support,
boundedness, radiality, and Lipschitz control encoded here. -/
structure ABKCutoff (d : Nat) where
  /-- The underlying cutoff function. -/
  toFun : Vec d → ℝ
  /-- The cutoff is continuous. -/
  continuous : Continuous toFun
  /-- The cutoff has compact support. -/
  hasCompactSupport : HasCompactSupport toFun
  /-- The cutoff is square-integrable. -/
  memLp_two : MemLp toFun 2 (volume : Measure (Vec d))
  /-- The support is contained in the Euclidean unit ball. -/
  support_subset_unitBall : Function.support toFun ⊆ {x | euclideanNorm x ≤ 1}
  /-- The cutoff is identically one on the Euclidean ball of radius `1 / 2`. -/
  eq_one_of_norm_le_half : ∀ x, euclideanNorm x ≤ (1 / 2 : ℝ) → toFun x = 1
  /-- The cutoff is bounded between zero and one. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- The cutoff is bounded above by one. -/
  le_one : ∀ x, toFun x ≤ 1
  /-- The cutoff is radial. -/
  radial : ∀ x y, euclideanNorm x = euclideanNorm y → toFun x = toFun y
  /-- A global Lipschitz bound, enough for the large-scale mean-zero estimate. -/
  lipschitz : ∃ L, 0 ≤ L ∧
    ∀ x y, |toFun x - toFun y| ≤ L * euclideanNorm (x - y)

namespace ABKCutoff

instance {d : Nat} : CoeFun (ABKCutoff d) (fun _ => Vec d → ℝ) where
  coe ζ := ζ.toFun

end ABKCutoff

end GaussianFields

section

/-!
# GaussianFields ABK test functions and convolution

Port of the corresponding GaussianFields source module.
-/

open MeasureTheory ProbabilityTheory
open scoped Convolution ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace GaussianFields

/-! ## ABK kernels -/

/-- The scaled cutoff `ζ_r(x) = ζ(x / r)`, written using scalar multiplication. -/
def abkScaledCutoff {d : Nat} (ζ : ABKCutoff d) (r : ℝ)
    (x : Vec d) : ℝ :=
  ζ (r⁻¹ • x)

/-- The scaled ABK cutoff is continuous. -/
theorem continuous_abkScaledCutoff {d : Nat} (ζ : ABKCutoff d) (r : ℝ) :
    Continuous (abkScaledCutoff ζ r) := by
  exact ζ.continuous.comp (continuous_const_smul _)

/-- At nonzero scale, the scaled ABK cutoff has compact support. -/
theorem hasCompactSupport_abkScaledCutoff {d : Nat} (ζ : ABKCutoff d) {r : ℝ}
    (hr : r ≠ 0) :
    HasCompactSupport (abkScaledCutoff ζ r) := by
  exact ζ.hasCompactSupport.comp_smul (inv_ne_zero hr)

/-- Compact support of `ψ` gives integrability of the first radial moment `|x| |ψ x|`. -/
theorem integrable_euclideanNorm_mul_abs_meanZeroTestFunction {d : Nat}
    (ψ : MeanZeroTestFunction d) :
    Integrable (fun x => euclideanNorm x * |ψ x|)
      volume := by
  exact ((continuous_euclideanNorm).mul ψ.continuous.abs).integrable_of_hasCompactSupport ψ.hasCompactSupport.abs.mul_left

/-- A compactly supported mean-zero test function is supported in some local Euclidean ball. -/
theorem exists_support_subset_euclideanClosedBall_meanZeroTestFunction {d : Nat}
    (ψ : MeanZeroTestFunction d) :
    ∃ R, 0 ≤ R ∧ Function.support ψ ⊆ {x : Vec d | euclideanNorm x ≤ R} := by
  rcases ψ.hasCompactSupport.exists_pos_le_norm with ⟨R, hR_pos, hvanish⟩
  refine ⟨d * R, mul_nonneg (Nat.cast_nonneg d) hR_pos.le, ?_⟩
  intro x hx
  exact le_trans (euclideanNorm_le_card_mul_norm x) (mul_le_mul_of_nonneg_left (by
    by_contra hnot
    exact hx (hvanish x (le_of_not_ge hnot))) (Nat.cast_nonneg d))

/-- Compactly supported continuous test functions are uniformly bounded. -/
theorem exists_abs_meanZeroTestFunction_le {d : Nat} (ψ : MeanZeroTestFunction d) :
    ∃ M, 0 ≤ M ∧ ∀ x : Vec d, |ψ x| ≤ M := by
  rcases ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro x
  trans C
  · exact hC x
  exact le_max_left C 0

/-- Scaling the ABK cutoff divides its Lipschitz constant by `|r|`. -/
theorem abkScaledCutoff_lipschitz_bound {d : Nat} (ζ : ABKCutoff d) :
    ∃ L, 0 ≤ L ∧
      ∀ r x y,
        |abkScaledCutoff ζ r x - abkScaledCutoff ζ r y| ≤
          L * |r|⁻¹ * euclideanNorm (x - y) := by
  rcases ζ.lipschitz with ⟨L, hL_nonneg, hL⟩
  refine ⟨L, hL_nonneg, ?_⟩
  intro r x y
  refine le_of_eq_of_le rfl ?_
  refine le_of_le_of_eq (hL _ _) ?_
  conv_lhs => arg 2; arg 1; equals r⁻¹ • (x - y) =>
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [euclideanNorm_smul, abs_inv]
  ring

/-- If the scaled cutoff is nonzero at positive scale `r`, then the original point lies in the
Euclidean ball of radius `r`. -/
theorem euclideanNorm_le_of_abkScaledCutoff_ne_zero {d : Nat} (ζ : ABKCutoff d)
    {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : abkScaledCutoff ζ r x ≠ 0) :
    euclideanNorm x ≤ r := by
  have hsupp := hx
  have hscaled : euclideanNorm (r⁻¹ • x) = r⁻¹ * euclideanNorm x := by
    rw [euclideanNorm_smul, abs_of_pos (inv_pos.mpr hr)]
  refine le_of_le_of_eq (b := r * 1) ?_ ?_
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (by simpa [hscaled] using ζ.support_subset_unitBall hsupp) hr.le)
    field_simp
  ring

/-- The ABK spatial convolution `(ζ_r * ψ)(y)`. -/
def abkSpatialConvolution {d : Nat} (ζ : ABKCutoff d)
    (ψ : MeanZeroTestFunction d) (r : ℝ) (y : Vec d) : ℝ :=
  ∫ x : Vec d, abkScaledCutoff ζ r (y - x) * ψ x

/-- The hand-written ABK spatial convolution is Mathlib convolution with the same kernel. -/
theorem abkSpatialConvolution_eq_convolution {d : Nat} (ζ : ABKCutoff d)
    (ψ : MeanZeroTestFunction d) (r : ℝ) (y : Vec d) :
    abkSpatialConvolution ζ ψ r y =
      (ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        abkScaledCutoff ζ r) y := by
  rw [abkSpatialConvolution, convolution_def]
  ac_rfl

/-- At nonzero scale, the ABK spatial convolution is continuous in the spatial variable. -/
theorem continuous_abkSpatialConvolution {d : Nat} (ζ : ABKCutoff d)
    (ψ : MeanZeroTestFunction d) {r : ℝ} (hr : r ≠ 0) :
    Continuous (abkSpatialConvolution ζ ψ r) := by
  refine ((hasCompactSupport_abkScaledCutoff ζ hr).continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) ψ.integrable.locallyIntegrable
    (continuous_abkScaledCutoff ζ r)).congr ?_
  intro y
  exact (abkSpatialConvolution_eq_convolution ζ ψ r y).symm

/-- The integrand defining `(ζ_r * ψ)(y)` is integrable. -/
theorem integrable_abkSpatialConvolution_integrand {d : Nat} (ζ : ABKCutoff d)
    (ψ : MeanZeroTestFunction d) (r : ℝ) (y : Vec d) :
    Integrable (fun x => abkScaledCutoff ζ r (y - x) * ψ x)
      volume := by
  refine Integrable.mono' ψ.integrable.norm ?_ ?_
  · have hcont :
        Continuous (fun x => abkScaledCutoff ζ r (y - x) * ψ x) := (ζ.continuous.comp (by fun_prop)).mul ψ.continuous
    exact hcont.aestronglyMeasurable
  · filter_upwards with x
    have hz_nonneg : 0 ≤ ζ (r⁻¹ • (y - x)) := ζ.nonneg _
    have hz_le_one : ζ (r⁻¹ • (y - x)) ≤ 1 := ζ.le_one _
    refine le_of_eq_of_le (b := |ζ (r⁻¹ • (y - x))| * |ψ x|) ?_ ?_
    · exact abs_mul _ _
    rw [abs_of_nonneg hz_nonneg]
    refine le_of_le_of_eq (b := 1 * |ψ x|) ?_ ?_
    · gcongr
    trans |ψ x|
    · ring
    rfl

/-- The cancellation-form integrand is integrable. -/
theorem integrable_abkSpatialConvolution_cancellation_integrand {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) (r : ℝ) (y : Vec d) :
    Integrable
      (fun x =>
        (abkScaledCutoff ζ r (y - x) - abkScaledCutoff ζ r y) * ψ x)
      (volume : Measure (Vec d)) := by
  let A : Vec d → ℝ := fun x => abkScaledCutoff ζ r (y - x) * ψ x
  let B : Vec d → ℝ := fun x => abkScaledCutoff ζ r y * ψ x
  have hA :=
    integrable_abkSpatialConvolution_integrand ζ ψ r y
  have hB :=
    ψ.integrable.const_mul (abkScaledCutoff ζ r y)
  conv_lhs => ext x; ring
  fun_prop

/-- Mean-zero cancellation and Lipschitz regularity give a uniform large-scale pointwise bound. -/
theorem abs_abkSpatialConvolution_le_scaled_moment {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    ∃ L, 0 ≤ L ∧ ∀ r y,
      |abkSpatialConvolution ζ ψ r y| ≤
        L * |r|⁻¹ *
          ∫ x : Vec d, euclideanNorm x * |ψ x| := by
  rcases abkScaledCutoff_lipschitz_bound ζ with ⟨L, hL_nonneg, hL⟩
  refine ⟨L, hL_nonneg, ?_⟩
  intro r y
  let F : Vec d → ℝ :=
    fun x => (abkScaledCutoff ζ r (y - x) - abkScaledCutoff ζ r y) * ψ x
  have hpoint :
      ∀ x : Vec d,
        ‖F x‖ ≤ L * |r|⁻¹ * (euclideanNorm x * |ψ x|) := by
    intro x
    have hζ := hL r (y - x) y
    calc
      ‖F x‖
          = |(abkScaledCutoff ζ r (y - x) - abkScaledCutoff ζ r y) * ψ x| := by
            rfl
      _ = |abkScaledCutoff ζ r (y - x) - abkScaledCutoff ζ r y| * |ψ x| := by
            simp
      _ ≤ (L * |r|⁻¹ * euclideanNorm ((y - x) - y)) * |ψ x| := by
            gcongr
      _ = L * |r|⁻¹ * (euclideanNorm x * |ψ x|) := by
            conv_lhs => lhs; rhs; rhs; equals -x =>
              ext i
              simp only [Pi.sub_apply, Pi.neg_apply]
              ring
            rw [euclideanNorm_neg]
            ring
  calc
    |abkSpatialConvolution ζ ψ r y|
        = ‖abkSpatialConvolution ζ ψ r y‖ := by rfl
    _ = ‖∫ x : Vec d, F x ∂volume‖ := by
          /- Mean-zero cancellation form of the ABK convolution.  This is the identity used for the
large-scale estimate. -/
          have abkSpatialConvolution_eq_integral_sub_scaledCutoff :
              abkSpatialConvolution ζ ψ r y =
                ∫ x : Vec d,
                  (abkScaledCutoff ζ r (y - x) - abkScaledCutoff ζ r y) * ψ x := by
            let A : Vec d → ℝ := fun x => abkScaledCutoff ζ r (y - x) * ψ x
            let B : Vec d → ℝ := (abkScaledCutoff ζ r y * ψ ·)
            calc
              abkSpatialConvolution ζ ψ r y = ∫ x : Vec d, A x := rfl
              _ = ∫ x : Vec d, A x - B x := by
                    rw [integral_sub (integrable_abkSpatialConvolution_integrand ζ ψ r y) (ψ.integrable.const_mul _), integral_const_mul, ψ.integral_eq_zero, mul_zero, sub_zero]
              _ = ∫ x : Vec d,
                  (abkScaledCutoff ζ r (y - x) - abkScaledCutoff ζ r y) * ψ x := by
                    conv_rhs => arg 2; equals fun x => A x - B x =>
                      funext x
                      simp [A, B]
                      ring
          rw [abkSpatialConvolution_eq_integral_sub_scaledCutoff]
    _ ≤ ∫ x : Vec d, ‖F x‖ ∂volume :=
          norm_integral_le_integral_norm F
    _ ≤ ∫ x : Vec d, L * |r|⁻¹ * (euclideanNorm x * |ψ x|)
          ∂volume := integral_mono (integrable_abkSpatialConvolution_cancellation_integrand ζ ψ r y).norm ((integrable_euclideanNorm_mul_abs_meanZeroTestFunction ψ).const_mul _) hpoint
  rw [integral_const_mul]

/-- If `ψ` is supported in a Euclidean ball of radius `R`, then at positive scale the ABK
convolution vanishes outside a controlled ball.  The harmless factor `d` comes from comparing the
local Euclidean norm with Mathlib's product sup norm. -/
theorem abkSpatialConvolution_eq_zero_of_euclideanNorm_gt {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) {R r : ℝ}
    (hψ_support : Function.support ψ ⊆ {x : Vec d | euclideanNorm x ≤ R})
    (hr : 0 < r) {y : Vec d}
    (hy : d * (R + r) < euclideanNorm y) :
    abkSpatialConvolution ζ ψ r y = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards with x
  by_cases hψx : ψ x = 0
  · simp [hψx]
  · have hcut_zero : abkScaledCutoff ζ r (y - x) = 0 := by
      by_contra hcut
      have hx_norm := hψ_support hψx
      refine (not_lt_of_ge ?_) hy
      trans d * ‖x + (y - x)‖
      · refine le_of_eq_of_le ?_ (euclideanNorm_le_card_mul_norm _)
        simp
      refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le x _)
        (Nat.cast_nonneg d)) ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
      exact add_le_add ((norm_le_euclideanNorm x).trans hx_norm)
        ((norm_le_euclideanNorm (y - x)).trans (euclideanNorm_le_of_abkScaledCutoff_ne_zero ζ hr hcut))
    simp [hcut_zero]

/-- Support form of `abkSpatialConvolution_eq_zero_of_euclideanNorm_gt`. -/
theorem support_abkSpatialConvolution_subset_euclideanClosedBall {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) {R r : ℝ}
    (hψ_support : Function.support ψ ⊆ {x : Vec d | euclideanNorm x ≤ R})
    (hr : 0 < r) :
    Function.support (abkSpatialConvolution ζ ψ r) ⊆
      {y : Vec d | euclideanNorm y ≤ d * (R + r)} := by
  intro y hy
  by_contra hnot
  exact hy (abkSpatialConvolution_eq_zero_of_euclideanNorm_gt ζ ψ hψ_support hr
    (lt_of_not_ge hnot))

/-- The local Euclidean ball is contained in the product closed ball, giving a concrete volume
upper bound. -/
theorem volume_euclideanClosedBall_le {d : Nat} {A : ℝ} (hA_nonneg : 0 ≤ A) :
    volume {y : Vec d | euclideanNorm y ≤ A} ≤
      ENNReal.ofReal ((2 * A) ^ d) := by
  refine le_of_le_of_eq (b := volume (Metric.closedBall (0 : Vec d) A)) ?_ ?_
  · exact measure_mono (by
      intro y hy
      simpa [Metric.mem_closedBall, dist_eq_norm] using (norm_le_euclideanNorm y).trans hy)
  rw [Real.volume_pi_closedBall 0 hA_nonneg, Fintype.card_fin]

/-- Local Euclidean closed balls are measurable. -/
theorem measurableSet_euclideanClosedBall {d : Nat} (A : ℝ) :
    MeasurableSet {y : Vec d | euclideanNorm y ≤ A} :=
  (isClosed_le continuous_euclideanNorm continuous_const).measurableSet

/-- Local Euclidean closed balls are compact. -/
theorem isCompact_euclideanClosedBall {d : Nat} (A : ℝ) :
    IsCompact {y : Vec d | euclideanNorm y ≤ A} := (isCompact_closedBall 0 A).of_isClosed_subset (isClosed_le continuous_euclideanNorm continuous_const) (by
    intro y hy
    simpa [Metric.mem_closedBall, dist_eq_norm] using (norm_le_euclideanNorm y).trans hy)

/-- At positive scale, the ABK spatial convolution has compact support. -/
theorem hasCompactSupport_abkSpatialConvolution {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (abkSpatialConvolution ζ ψ r) := by
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction ψ with
    ⟨R, _hR_nonneg, hψ_support⟩
  let A := d * (R + r)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_euclideanClosedBall A) ?_
  simpa [A] using
    support_abkSpatialConvolution_subset_euclideanClosedBall ζ ψ hψ_support hr

/-- At positive scale, the square of the ABK spatial convolution is integrable. -/
theorem integrable_sq_abkSpatialConvolution {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => abkSpatialConvolution ζ ψ r y ^ 2)
      volume := by
  exact ((continuous_abkSpatialConvolution ζ ψ hr.ne').pow 2).integrable_of_hasCompactSupport (by
    simpa [pow_two] using (hasCompactSupport_abkSpatialConvolution ζ ψ hr).mul_left)

end GaussianFields

end

namespace GaussianFields

open MeasureTheory ProbabilityTheory
open scoped Convolution ENNReal InnerProductSpace NNReal Topology

/-!
# GaussianFields ABK convolution bounds

Port of the corresponding GaussianFields source module.
-/

/-- A uniformly bounded square-integrable function supported in a finite Euclidean ball has its
`L²` mass bounded by `M^2` times the volume of that ball. -/
theorem integral_norm_sq_le_measure_mul_of_abs_le_of_support_subset {d : Nat}
    {f : Vec d → ℝ} {M A : ℝ}
    (hf_int : Integrable (fun y => f y ^ 2)
      volume)
    (hM_nonneg : 0 ≤ M) (hA_nonneg : 0 ≤ A)
    (hpoint : ∀ y : Vec d, |f y| ≤ M)
    (hsupport : Function.support f ⊆ {y : Vec d | euclideanNorm y ≤ A}) :
    ∫ y : Vec d, ‖f y ^ 2‖ ∂volume ≤
      (volume {y : Vec d | euclideanNorm y ≤ A}).toReal * M ^ 2 := by
  let S : Set (Vec d) := {y : Vec d | euclideanNorm y ≤ A}
  have hS_meas : MeasurableSet S := measurableSet_euclideanClosedBall A
  have hS_finite : volume S ≠ ∞ := ((volume_euclideanClosedBall_le hA_nonneg).trans_lt ENNReal.ofReal_lt_top).ne
  refine le_of_le_of_eq (integral_mono_ae hf_int.norm ((integrableOn_const (C := M ^ 2) (μ := volume) hS_finite).integrable_indicator
    hS_meas) ?_) ?_
  · filter_upwards with y
    by_cases hyS : y ∈ S
    · have hsq_nonneg := sq_nonneg (f y)
      rw [Set.indicator_of_mem hyS, Real.norm_eq_abs, abs_of_nonneg hsq_nonneg]
      exact sq_le_sq.2 (by simpa [abs_of_nonneg hM_nonneg] using hpoint y)
    · rw [Set.indicator_of_notMem hyS, show f y = 0 by
        by_contra hne
        exact hyS (hsupport hne)]
      simp
  rw [integral_indicator_const, MeasureTheory.measureReal_def, smul_eq_mul]
  exact hS_meas

/-- A uniformly bounded integrable function supported in a measurable finite set has integral
bounded by `M` times the set volume. -/
theorem abs_integral_le_measure_mul_of_abs_le_of_support_subset {d : Nat}
    {f : Vec d → ℝ} {M : ℝ} {S : Set (Vec d)}
    (hf_int : Integrable f volume)
    (hS_meas : MeasurableSet S)
    (hS_finite : volume S ≠ ∞)
    (hpoint : ∀ y : Vec d, |f y| ≤ M)
    (hsupport : Function.support f ⊆ S) :
    |∫ y : Vec d, f y ∂volume| ≤
      (volume S).toReal * M := by
  refine le_trans (norm_integral_le_integral_norm f) ?_
  refine le_of_le_of_eq (integral_mono_ae hf_int.norm ((integrableOn_const hS_finite).integrable_indicator hS_meas) (by
    filter_upwards with y
    by_cases hyS : y ∈ S
    · rw [Set.indicator_of_mem hyS, Real.norm_eq_abs]
      exact hpoint y
    · rw [Set.indicator_of_notMem hyS, show f y = 0 by
        by_contra hne
        exact hyS (hsupport hne)]
      simp)) ?_
  rw [integral_indicator_const, MeasureTheory.measureReal_def, smul_eq_mul]
  exact hS_meas

/-- Small-scale pointwise bound: compact support and boundedness of `ψ`, together with the cutoff
support, give `|ζ_r * ψ| = O(r^d)`. -/
theorem abs_abkSpatialConvolution_le_small {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    ∃ C, 0 ≤ C ∧ ∀ r y, 0 < r →
      |abkSpatialConvolution ζ ψ r y| ≤ C * r ^ d := by
  rcases exists_abs_meanZeroTestFunction_le ψ with ⟨B, hB_nonneg, hB⟩
  refine ⟨B * 2 ^ d, mul_nonneg hB_nonneg (pow_nonneg zero_le_two d), ?_⟩
  intro r y hr
  let S := Metric.closedBall y r
  have hS_finite : volume S ≠ ∞ := by
    rw [Real.volume_pi_closedBall y hr.le, Fintype.card_fin]
    exact ENNReal.ofReal_ne_top
  let F : Vec d → ℝ := fun x => abkScaledCutoff ζ r (y - x) * ψ x
  have hpoint : ∀ x : Vec d, |F x| ≤ B := by
    intro x
    have hz_nonneg : 0 ≤ abkScaledCutoff ζ r (y - x) := ζ.nonneg _
    refine le_of_eq_of_le rfl ?_
    rw [abs_mul, abs_of_nonneg hz_nonneg]
    refine le_of_le_of_eq (mul_le_mul (ζ.le_one _) (hB x) (abs_nonneg _) zero_le_one) ?_
    ring
  have hsupport : Function.support F ⊆ S := by
    intro x hx
    have hdist : dist x y ≤ r := by
      refine le_trans (norm_le_euclideanNorm (x - y)) ?_
      refine le_of_eq_of_le (euclideanNorm_sub_comm x y) (euclideanNorm_le_of_abkScaledCutoff_ne_zero ζ hr ?_)
      intro hzero
      exact hx (by simp [F, hzero])
    simpa [S, Metric.mem_closedBall] using hdist
  refine le_of_eq_of_le rfl ?_
  refine le_of_le_of_eq (abs_integral_le_measure_mul_of_abs_le_of_support_subset
   
    (integrable_abkSpatialConvolution_integrand ζ ψ r y)
    measurableSet_closedBall hS_finite hpoint hsupport) ?_
  conv_lhs => arg 1; equals (2 * r) ^ d =>
    rw [Real.volume_pi_closedBall y hr.le, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal]
    exact pow_nonneg (mul_nonneg zero_le_two hr.le) d
  ring

/-- Small-scale spatial square estimate: `‖ζ_r * ψ‖₂² = O(r^{2d})`.  After multiplying by the
ABK prefactor `r^{-(d+1)}`, this becomes the small-scale `O(r^{d-1})` integrand. -/
theorem integral_norm_sq_abkSpatialConvolution_le_small {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      Integrable (fun y => abkSpatialConvolution ζ ψ r y ^ 2)
        volume →
      (∫ y : Vec d, ‖abkSpatialConvolution ζ ψ r y ^ 2‖
        ∂volume) ≤ C * r ^ (2 * d) := by
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction ψ with
    ⟨R, hR_nonneg, hψ_support⟩
  rcases abs_abkSpatialConvolution_le_small ζ ψ with ⟨M, hM_nonneg, hpoint⟩
  let A : ℝ := d * (R + 1)
  let V : ℝ := (2 * A) ^ d
  refine ⟨V * M ^ (2 : Nat), mul_nonneg ?_ (sq_nonneg M), ?_⟩
  · positivity
  intro r hr_pos hr_le_one hsection_int
  have hA_nonneg :=
    mul_nonneg (Nat.cast_nonneg d) (add_nonneg hR_nonneg zero_le_one)
  have hsupport :
      Function.support (abkSpatialConvolution ζ ψ r) ⊆
        {y : Vec d | euclideanNorm y ≤ A} := by
    have hsupport_r :=
      support_abkSpatialConvolution_subset_euclideanClosedBall ζ ψ hψ_support hr_pos
    intro y hy
    have hy_r := hsupport_r hy
    have hrad_le : d * (R + r) ≤ A := by
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
    exact hy_r.trans hrad_le
  have hbasic :=
    integral_norm_sq_le_measure_mul_of_abs_le_of_support_subset
      (f := abkSpatialConvolution ζ ψ r)
     
      hsection_int
      (mul_nonneg hM_nonneg (pow_nonneg hr_pos.le d))
      hA_nonneg
      (hpoint r · hr_pos)
      hsupport
  have hvol_real_le :
      (volume {y : Vec d | euclideanNorm y ≤ A}).toReal ≤ V := by
    have hvol_le :
        volume {y : Vec d | euclideanNorm y ≤ A} ≤
          ENNReal.ofReal V := volume_euclideanClosedBall_le hA_nonneg
    have hV_nonneg : 0 ≤ V := by
      positivity
    simpa [ENNReal.toReal_ofReal hV_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  have hmass_le :
      (volume {y : Vec d | euclideanNorm y ≤ A}).toReal *
          (M * r ^ d) ^ 2 ≤
        V * (M * r ^ d) ^ 2 := by
    gcongr
  refine le_trans hbasic ?_
  refine le_of_le_of_eq hmass_le ?_
  ring

/-- The large-scale ABK spatial square estimate following from mean-zero cancellation.  The bound
has the form `O(r^d |r|^{-2})`; after the kernel prefactor `r^{-(d+1)}` this is the ABK `O(r^-3)`
scale integrand. -/
theorem integral_norm_sq_abkSpatialConvolution_le_large {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      Integrable (fun y => abkSpatialConvolution ζ ψ r y ^ 2)
        volume →
      (∫ y : Vec d, ‖abkSpatialConvolution ζ ψ r y ^ 2‖
        ∂volume) ≤ C * r ^ d * |r|⁻¹ ^ 2 := by
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction ψ with
    ⟨R, hR_nonneg, hψ_support⟩
  rcases abs_abkSpatialConvolution_le_scaled_moment ζ ψ with ⟨L, hL_nonneg, hpoint⟩
  let J : ℝ := ∫ x : Vec d, euclideanNorm x * |ψ x|
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun x => mul_nonneg (euclideanNorm_nonneg x) (abs_nonneg _)
  let Cvol : ℝ := (2 * d * (R + 1)) ^ d
  let C : ℝ := Cvol * (L * J) ^ 2
  have hCvol_nonneg : 0 ≤ Cvol := by
    positivity
  refine ⟨C, ?_, ?_⟩
  · positivity
  intro r hr hsection_int
  have hr_nonneg := le_trans zero_le_one hr
  have hr_pos := lt_of_lt_of_le zero_lt_one hr
  let A : ℝ := d * (R + r)
  have hsupport := support_abkSpatialConvolution_subset_euclideanClosedBall ζ ψ
    hψ_support hr_pos
  have hbasic :=
    integral_norm_sq_le_measure_mul_of_abs_le_of_support_subset
      (f := abkSpatialConvolution ζ ψ r)
     
      hsection_int (mul_nonneg (mul_nonneg hL_nonneg (inv_nonneg.mpr (abs_nonneg r))) hJ_nonneg) (mul_nonneg (Nat.cast_nonneg d) (add_nonneg hR_nonneg hr_nonneg)) (hpoint r) hsupport
  have hvol_real_le :
      (volume {y : Vec d | euclideanNorm y ≤ A}).toReal ≤
        Cvol * r ^ d := by
    /- For large positive scales, the support ball from the ABK convolution has volume `O(r^d)`. -/
    have volume_abkSupportBall_le_large :
        volume {y : Vec d | euclideanNorm y ≤ d * (R + r)} ≤
          ENNReal.ofReal (((2 * d * (R + 1)) ^ d) * r ^ d) := by
      have hA_nonneg :=
        mul_nonneg (Nat.cast_nonneg d) (add_nonneg hR_nonneg (le_trans zero_le_one hr))
      have hRr : R + r ≤ (R + 1) * r := by
        nlinarith
      have hbase_le :
          2 * (d * (R + r)) ≤ (2 * d * (R + 1)) * r := by
        nlinarith
      refine le_trans (volume_euclideanClosedBall_le hA_nonneg) ?_
      refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg zero_le_two hA_nonneg) hbase_le d)) ?_
      rw [mul_pow]
    have hfinite : ENNReal.ofReal (Cvol * r ^ d) ≠ ∞ := ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal (mul_nonneg hCvol_nonneg (pow_nonneg hr_nonneg d))] using ENNReal.toReal_mono hfinite (volume_abkSupportBall_le_large)
  have hmass_le :
      (volume {y : Vec d | euclideanNorm y ≤ A}).toReal *
          (L * |r|⁻¹ * J) ^ 2 ≤
        (Cvol * r ^ d) * (L * |r|⁻¹ * J) ^ 2 := by
    gcongr
  bound

/-- The large-scale ABK power count:
`r^{-(d+1)} r^d r^{-2} = r^{-3}`. -/
theorem abk_largeScale_power_identity {d : Nat} {r : ℝ} (hr : 0 < r) :
    (r ^ (-(((d : ℝ) + 1) / 2))) ^ 2 * r ^ d * (|r|⁻¹) ^ (2 : Nat) =
      r ^ (-3 : ℝ) := by
  have hr_nonneg := hr.le
  let a := -(((d : ℝ) + 1) / 2)
  conv_lhs => lhs; lhs; equals r ^ (-((d : ℝ) + 1)) =>
    refine Eq.trans (Real.rpow_mul_natCast hr_nonneg a 2).symm ?_
    congr 1
    ring
  conv_lhs => arg 2; equals r ^ (-2 : ℝ) =>
    rw [abs_of_pos hr]
    rw [← Real.rpow_neg_one r]
    refine Eq.trans (Real.rpow_mul_natCast hr_nonneg _ 2).symm ?_
    ring
  rw [show r ^ d = r ^ (d : ℝ) by
    simp]
  rw [← Real.rpow_add hr, ← Real.rpow_add hr]
  congr 1
  ring

/-- The small-scale ABK power count:
`r^{-(d+1)} r^{2d} = r^{d-1}`. -/
theorem abk_smallScale_power_identity {d : Nat} {r : ℝ} (hr : 0 < r) :
    (r ^ (-(((d : ℝ) + 1) / 2))) ^ (2 : Nat) * r ^ (2 * d) =
      r ^ ((d : ℝ) - 1) := by
  let a := -(((d : ℝ) + 1) / 2)
  conv_lhs => arg 1; equals r ^ (-((d : ℝ) + 1)) =>
    refine Eq.trans (Real.rpow_mul_natCast hr.le a 2).symm ?_
    congr 1
    ring
  conv_lhs => rhs; equals r ^ (((2 * d : Nat) : ℝ)) => rw [Real.rpow_natCast]
  rw [← Real.rpow_add hr]
  congr 1
  norm_num [Nat.cast_mul]
  ring

/-!
# GaussianFields ABK scale kernel

Port of the corresponding GaussianFields source module.
-/

/-- The ABK deterministic product-coordinate kernel before composing with the scale-space split. -/
def abkLogKernelProd {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) : ℝ × Vec d → ℝ :=
  fun p =>
    if 0 < p.1 then
      normalization *
        p.1 ^ (-(((d : ℝ) + 1) / 2)) *
          abkSpatialConvolution ζ ψ p.1 p.2
    else
      0

/-- Every spatial section of the squared ABK product kernel is integrable. -/
theorem integrable_sq_abkLogKernelProd_section {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) (r : ℝ) :
    Integrable
      (fun y => abkLogKernelProd normalization ζ ψ (r, y) ^ 2)
      volume := by
  by_cases hr : 0 < r
  · let a := normalization * r ^ (-(((d : ℝ) + 1) / 2))
    have hspatial :=
      integrable_sq_abkSpatialConvolution ζ ψ hr
    conv_lhs => equals fun y =>
      a ^ 2 * abkSpatialConvolution ζ ψ r y ^ 2 =>
      funext y
      simp [abkLogKernelProd, hr, a, mul_pow]
    fun_prop
  · conv_lhs => ext y; simp [abkLogKernelProd, hr]
    fun_prop

/-- The ABK product-coordinate kernel is a.e.-strongly measurable for any ambient measure. -/
theorem aestronglyMeasurable_abkLogKernelProd {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) (μ : Measure (ℝ × Vec d)) :
    AEStronglyMeasurable (abkLogKernelProd normalization ζ ψ) μ := by
  let S : Set (ℝ × Vec d) := {p | 0 < p.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  let a : ℝ := -((d + 1) / 2)
  let F : ℝ × Vec d → ℝ := fun p =>
    normalization * p.1 ^ a * abkSpatialConvolution ζ ψ p.1 p.2
  /- The ABK spatial convolution is jointly strongly measurable in scale and space. -/
  have hconv :
      StronglyMeasurable
        (fun p : ℝ × Vec d => abkSpatialConvolution ζ ψ p.1 p.2) := by
    have stronglyMeasurable_abkSpatialConvolution_integrand_prod :
        StronglyMeasurable
          (fun q : (ℝ × Vec d) × Vec d =>
            abkScaledCutoff ζ q.1.1 (q.1.2 - q.2) * ψ q.2) := by
      exact (ζ.continuous.measurable.comp (by fun_prop)).stronglyMeasurable.mul
        (ψ.continuous.measurable.comp (by fun_prop)).stronglyMeasurable
    simpa [abkSpatialConvolution] using
      (stronglyMeasurable_abkSpatialConvolution_integrand_prod).integral_prod_right'
  have hF : AEStronglyMeasurable F (μ.restrict S) := by
    fun_prop
  have hzero :
      AEStronglyMeasurable (fun _ => (0 : ℝ)) (μ.restrict Sᶜ) :=
    aestronglyMeasurable_const
  have hpiece :=
    AEStronglyMeasurable.piecewise hS hF hzero
  assumption

/-- The square of the ABK product-coordinate kernel is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_sq_abkLogKernelProd {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) (μ : Measure (ℝ × Vec d)) :
    AEStronglyMeasurable
      (fun p => abkLogKernelProd normalization ζ ψ p ^ 2) μ := (aestronglyMeasurable_abkLogKernelProd normalization ζ ψ μ).pow 2 |>.congr
    (ae_of_all _ fun _ => rfl)

theorem abkLogKernelProd_mul {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) (p : ℝ × Vec d) :
    abkLogKernelProd normalization ζ ψ p *
        abkLogKernelProd normalization ζ φ p =
      if 0 < p.1 then
        normalization ^ 2 * p.1 ^ (-((d : ℝ) + 1)) *
          (abkSpatialConvolution ζ ψ p.1 p.2 *
            abkSpatialConvolution ζ φ p.1 p.2)
      else
        0 := by
  by_cases hr : 0 < p.1
  · have hpref :
        (p.1 ^ (-(((d : ℝ) + 1) / 2))) ^ (2 : Nat) =
          p.1 ^ (-((d : ℝ) + 1)) := by
      refine Eq.trans (Real.rpow_mul_natCast hr.le (-(((d : ℝ) + 1) / 2)) 2).symm ?_
      congr 1
      ring
    simp only [abkLogKernelProd, ite_eq_left hr, ← hpref]
    ring
  · simp [abkLogKernelProd, hr]

/-- At a positive scale, the product-kernel square integral is the spatial convolution square
integral multiplied by the deterministic prefactor squared. -/
theorem integral_norm_sq_abkLogKernelProd_section_eq {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) {r : ℝ} (hr : 0 < r) :
    (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
      ∂volume) =
      (normalization * r ^ (-(((d : ℝ) + 1) / 2))) ^ 2 *
        ∫ y : Vec d, ‖abkSpatialConvolution ζ ψ r y ^ 2‖
          ∂volume := by
  let b := normalization * r ^ (-(((d : ℝ) + 1) / 2))
  conv_lhs => arg 2; equals fun y => b ^ 2 *
    ‖abkSpatialConvolution ζ ψ r y ^ 2‖ =>
    funext y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [abkLogKernelProd, ite_eq_left hr]
    rw [mul_pow, abs_mul, abs_of_nonneg (sq_nonneg b)]
  rw [integral_const_mul]

/-- Small-scale product-kernel bound, obtained from the compact-support spatial estimate and the
ABK prefactor power count. -/
theorem integral_norm_sq_abkLogKernelProd_le_small {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      Integrable (fun y => abkSpatialConvolution ζ ψ r y ^ 2)
        volume →
      (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
        ∂(volume : Measure (Vec d))) ≤ C * r ^ ((d : ℝ) - 1) := by
  rcases integral_norm_sq_abkSpatialConvolution_le_small ζ ψ with ⟨Csp, hCsp_nonneg, hsp⟩
  refine ⟨normalization ^ (2 : Nat) * Csp,
    mul_nonneg (sq_nonneg normalization) hCsp_nonneg, ?_⟩
  intro r hr_pos hr_le_one hsection_int
  let a := -(((d : ℝ) + 1) / 2)
  have hcoef_nonneg :=
    sq_nonneg (normalization * r ^ a)
  have hspatial := hsp r hr_pos hr_le_one hsection_int
  refine le_of_eq_of_le (b := (normalization * r ^ a) ^ 2 *
    ∫ y : Vec d, ‖abkSpatialConvolution ζ ψ r y ^ 2‖
      ∂volume) ?_ ?_
  · simpa [a] using integral_norm_sq_abkLogKernelProd_section_eq
      normalization ζ ψ hr_pos
  refine le_of_le_of_eq (b := (normalization * r ^ a) ^ 2 *
    (Csp * r ^ (2 * d))) ?_ ?_
  · gcongr
  calc
    (normalization * r ^ a) ^ 2 * (Csp * r ^ (2 * d))
        = (normalization ^ 2 * Csp) *
            ((r ^ a) ^ 2 * r ^ (2 * d)) := by
          ring
    _ = (normalization ^ 2 * Csp) * r ^ ((d : ℝ) - 1) := by
          rw [abk_smallScale_power_identity (d := d) hr_pos]

/-- Large-scale product-kernel bound, obtained from the mean-zero spatial estimate and the ABK
prefactor power count. -/
theorem integral_norm_sq_abkLogKernelProd_le_large {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      Integrable (fun y => abkSpatialConvolution ζ ψ r y ^ 2)
        volume →
      (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
        ∂(volume : Measure (Vec d))) ≤ C * r ^ (-3 : ℝ) := by
  rcases integral_norm_sq_abkSpatialConvolution_le_large ζ ψ with ⟨Csp, hCsp_nonneg, hsp⟩
  refine ⟨normalization ^ (2 : Nat) * Csp,
    mul_nonneg (sq_nonneg normalization) hCsp_nonneg, ?_⟩
  intro r hr hsection_int
  have hr_pos := lt_of_lt_of_le zero_lt_one hr
  let a := -(((d : ℝ) + 1) / 2)
  have hcoef_nonneg :=
    sq_nonneg (normalization * r ^ a)
  have hspatial := hsp r hr hsection_int
  calc
    (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
        ∂volume)
        = (normalization * r ^ a) ^ 2 *
            ∫ y : Vec d, ‖abkSpatialConvolution ζ ψ r y ^ 2‖
              ∂volume := by
          simpa [a] using integral_norm_sq_abkLogKernelProd_section_eq
            normalization ζ ψ hr_pos
    _ ≤ (normalization * r ^ a) ^ 2 *
          (Csp * r ^ d * |r|⁻¹ ^ 2) := by
          gcongr
    _ = (normalization ^ 2 * Csp) * r ^ (-3 : ℝ) := by
          trans (normalization ^ 2 * Csp) *
            ((r ^ a) ^ 2 * r ^ d * |r|⁻¹ ^ 2)
          · ring
          rw [abk_largeScale_power_identity (d := d) hr_pos]

/-!
# GaussianFields ABK canonical field and covariance

Port of the corresponding GaussianFields source module.
-/

/-- The ABK deterministic kernel as a function on the concrete scale-space `R^{1+d}`. -/
def abkLogKernel {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) : ScaleSpace d → ℝ :=
  abkLogKernelProd normalization ζ ψ ∘ scaleSpaceMeasurableEquiv d

/-- Product-coordinate `L²` membership implies concrete scale-space `L²` membership. -/
theorem memLp_abkLogKernel_of_prod {d : Nat} {normalization : ℝ}
    {ζ : ABKCutoff d} {ψ : MeanZeroTestFunction d}
    (hprod :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        volume) :
    MemLp (abkLogKernel normalization ζ ψ) 2
      volume := by
  simpa [abkLogKernel] using
    hprod.comp_measurePreserving (scaleSpaceMeasurePreserving d)

/-- Square-integrability of the concrete ABK product kernel is exactly the `L²` input needed by
white noise. -/
theorem memLp_abkLogKernelProd_of_integrable_sq {d : Nat} {normalization : ℝ}
    {ζ : ABKCutoff d} {ψ : MeanZeroTestFunction d}
    (hmeas :
      AEStronglyMeasurable (abkLogKernelProd normalization ζ ψ)
        volume)
    (hint :
      Integrable (fun p =>
        abkLogKernelProd normalization ζ ψ p ^ 2)
        volume) :
    MemLp (abkLogKernelProd normalization ζ ψ) 2
      volume := by
  rw [memLp_two_iff_integrable_sq hmeas]
  exact hint

/-- The ABK scale majorant obtained from the squared small- and large-scale estimates:
`r^(d-1)` on `(0,1]` and `r^-3` on `(1,∞)`. -/
def abkScaleMajorant (d : Nat) (C0 Cinf : ℝ) : ℝ → ℝ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ => C0 * r ^ ((d : ℝ) - 1)) +
    (Set.Ioi (1 : ℝ)).indicator (fun r : ℝ => Cinf * r ^ (-3 : ℝ))

/-- The scale majorant dictated by the ABK small/large estimates is integrable for positive
spatial dimension. -/
theorem integrable_abkScaleMajorant {d : Nat} (hd : 0 < d) (C0 Cinf : ℝ) :
    Integrable (abkScaleMajorant d C0 Cinf) volume := by
  have hd_exp : (-1 : ℝ) < d - 1 := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hsmall :
      IntegrableOn (C0 * · ^ ((d : ℝ) - 1)) (Set.Ioc 0 1)
        volume := by
    exact (((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2 hd_exp).congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul C0
  have hlargePow :
      IntegrableOn (· ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ))
        volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num)
      (by norm_num)
  have hlarge :
      IntegrableOn (Cinf * · ^ (-3 : ℝ)) (Set.Ioi 1)
        volume := by
    exact hlargePow.const_mul Cinf
  exact (hsmall.integrable_indicator measurableSet_Ioc).add
    (hlarge.integrable_indicator measurableSet_Ioi)

/-- The ABK weighted small/large spatial square bounds imply square-integrability of the full
product kernel.  The two bounds correspond to
`r^{-(d+1)} ‖ζ_r * ψ‖_2^2 = O(r^{d-1})` as `r ↓ 0` and `O(r^-3)` as `r → ∞`. -/
theorem integrable_sq_abkLogKernelProd_of_weighted_spatial_bounds {d : Nat}
    {normalization : ℝ} {ζ : ABKCutoff d} {ψ : MeanZeroTestFunction d}
    (hd : 0 < d)
    (hmeas :
      AEStronglyMeasurable
        (fun p => abkLogKernelProd normalization ζ ψ p ^ 2)
        (volume.prod volume))
    (hsections :
      ∀ᵐ r ∂volume,
        Integrable
          (fun y => abkLogKernelProd normalization ζ ψ (r, y) ^ 2)
          volume)
    (hscaleMeas :
      AEStronglyMeasurable
        (fun r =>
          ∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
            ∂volume)
        volume)
    (C0 Cinf : ℝ)
    (hsmall :
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
          ∂volume) ≤ C0 * r ^ ((d : ℝ) - 1))
    (hlarge :
      ∀ r : ℝ, 1 < r →
        (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
          ∂volume) ≤ Cinf * r ^ (-3 : ℝ)) :
    Integrable
      (fun p => abkLogKernelProd normalization ζ ψ p ^ 2)
      (volume.prod volume) := by
  /- Square-integrability of the ABK product kernel follows from sectionwise square-integrability
and an integrable scale majorant for the spatial square masses. -/
  have integrable_sq_abkLogKernelProd_of_scale_majorant (g : ℝ → ℝ) (hg : Integrable g volume)
      (hscaleMeas :
        AEStronglyMeasurable
          (fun r =>
            ∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
              ∂volume)
          volume)
      (hbound :
        ∀ᵐ r ∂volume,
          (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
            ∂volume) ≤ g r) :
      Integrable
        (fun p => abkLogKernelProd normalization ζ ψ p ^ 2)
        (volume.prod volume) := by
    rw [integrable_prod_iff hmeas]
    exact ⟨hsections, Integrable.mono' hg hscaleMeas (by
      filter_upwards [hbound] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      exact hr)⟩
  refine integrable_sq_abkLogKernelProd_of_scale_majorant _
    (integrable_abkScaleMajorant hd C0 Cinf) hscaleMeas ?_
  filter_upwards with r
  by_cases hrpos : 0 < r
  · by_cases hrle : r ≤ 1
    · have hsmallMem : r ∈ Set.Ioc 0 1 := ⟨hrpos, hrle⟩
      simpa [abkScaleMajorant, hsmallMem, not_lt.mpr hrle] using hsmall r hrpos hrle
    · have hrlarge := lt_of_not_ge hrle
      have hsmallNot : r ∉ Set.Ioc 0 1 := (hrle ·.2)
      have hlargeMem := hrlarge
      simpa [abkScaleMajorant, hsmallNot, hlargeMem] using hlarge r hrlarge
  · have hsmallNot : r ∉ Set.Ioc 0 1 := (hrpos ·.1)
    conv_lhs => rhs; ext y; simp [abkLogKernelProd, hrpos]
    rw [integral_zero]
    simp [abkScaleMajorant, hsmallNot, not_lt.mpr (le_trans (le_of_not_gt hrpos) (by norm_num : (0 : ℝ) ≤ 1))]

/-- The proved ABK small- and large-scale estimates put the deterministic product-coordinate
kernel in `L²`. -/
theorem memLp_abkLogKernelProd_of_abk_estimates {d : Nat}
    {normalization : ℝ} {ζ : ABKCutoff d} {ψ : MeanZeroTestFunction d}
    (hd : 0 < d) :
    MemLp (abkLogKernelProd normalization ζ ψ) 2
      volume := by
  /- The ABK weighted spatial square bounds give the `L²` product-kernel proof needed by the
isonormal white-noise construction. -/
  have memLp_abkLogKernelProd_of_weighted_spatial_bounds
      (hkernelMeas :
        AEStronglyMeasurable (abkLogKernelProd normalization ζ ψ)
          volume)
      (hsqMeas :
        AEStronglyMeasurable
          (fun p => abkLogKernelProd normalization ζ ψ p ^ 2)
          (volume.prod volume))
      (hsections :
        ∀ᵐ r ∂volume,
          Integrable
            (fun y => abkLogKernelProd normalization ζ ψ (r, y) ^ 2)
            volume)
      (hscaleMeas :
        AEStronglyMeasurable
          (fun r =>
            ∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
              ∂volume)
          volume) (C0 Cinf : ℝ)
      (hsmall :
        ∀ r : ℝ, 0 < r → r ≤ 1 →
          (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
            ∂volume) ≤ C0 * r ^ ((d : ℝ) - 1))
      (hlarge :
        ∀ r : ℝ, 1 < r →
          (∫ y : Vec d, ‖abkLogKernelProd normalization ζ ψ (r, y) ^ 2‖
            ∂volume) ≤ Cinf * r ^ (-3 : ℝ)) : MemLp (abkLogKernelProd normalization ζ ψ) 2
        volume := by
    refine memLp_abkLogKernelProd_of_integrable_sq hkernelMeas ?_
    have hint :=
      integrable_sq_abkLogKernelProd_of_weighted_spatial_bounds
       
        hd hsqMeas hsections hscaleMeas C0 Cinf hsmall hlarge
    assumption
  rcases integral_norm_sq_abkLogKernelProd_le_small normalization ζ ψ with
    ⟨C0, _hC0_nonneg, hsmall⟩
  rcases integral_norm_sq_abkLogKernelProd_le_large normalization ζ ψ with
    ⟨Cinf, _hCinf_nonneg, hlarge⟩
  refine memLp_abkLogKernelProd_of_weighted_spatial_bounds (aestronglyMeasurable_abkLogKernelProd normalization ζ ψ (volume : Measure (ℝ × Vec d))) (aestronglyMeasurable_sq_abkLogKernelProd normalization ζ ψ
      ((volume : Measure ℝ).prod (volume : Measure (Vec d)))) (Filter.Eventually.of_forall fun r =>
      integrable_sq_abkLogKernelProd_section normalization ζ ψ r) (by
          exact (aestronglyMeasurable_sq_abkLogKernelProd normalization ζ ψ
            _).norm.integral_prod_right') C0 Cinf ?_ ?_
  · intro r hrpos hrle
    exact hsmall r hrpos hrle (integrable_sq_abkSpatialConvolution ζ ψ hrpos)
  · intro r hrlarge
    exact hlarge r (le_of_lt hrlarge)
      (integrable_sq_abkSpatialConvolution ζ ψ (lt_trans zero_lt_one hrlarge))

/-- The deterministic `L²(R^{1+d})` vector sent into white noise by ABK's formula. -/
def abkLogKernelLp {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d)
    (hprod :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        (volume : Measure (ℝ × Vec d))) :
    ScaleSpaceWhiteNoiseHilbert d :=
  (memLp_abkLogKernel_of_prod (normalization := normalization) (ζ := ζ) (ψ := ψ) hprod).toLp
    (abkLogKernel normalization ζ ψ)

/-- The ABK log-correlated Gaussian field evaluated at a mean-zero test function. -/
def abkLogCorrelatedFieldL2 {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d)
    (hprod :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        (volume : Measure (ℝ × Vec d))) :
    Lp ℝ 2 (scaleSpaceWhiteNoiseMeasure d) :=
  scaleSpaceWhiteNoiseL2 d (abkLogKernelLp normalization ζ ψ hprod)

/-- Covariance of ABK field evaluations is the deterministic `L²` inner product of their
scale-space kernels. -/
theorem covariance_abkLogCorrelatedFieldL2 {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d)
    (hψ :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        volume)
    (hφ :
      MemLp (abkLogKernelProd normalization ζ φ) 2
        volume) :
    cov[abkLogCorrelatedFieldL2 normalization ζ ψ hψ,
        abkLogCorrelatedFieldL2 normalization ζ φ hφ;
        scaleSpaceWhiteNoiseMeasure d] =
      ⟪abkLogKernelLp normalization ζ ψ hψ,
        abkLogKernelLp normalization ζ φ hφ⟫_ℝ := covariance_scaleSpaceWhiteNoiseL2
    _
    _

/-- The deterministic kernel inner product is represented by the integral of the product of
concrete kernels. -/
theorem inner_abkLogKernelLp_eq_integral {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d)
    (hψ :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        volume)
    (hφ :
      MemLp (abkLogKernelProd normalization ζ φ) 2
        volume) :
    ⟪abkLogKernelLp normalization ζ ψ hψ,
        abkLogKernelLp normalization ζ φ hφ⟫_ℝ =
      ∫ z : ScaleSpace d,
        abkLogKernel normalization ζ ψ z *
          abkLogKernel normalization ζ φ z := inner_toLp_real
    _
    _

/-- Product-coordinate form of the deterministic kernel inner product. -/
theorem inner_abkLogKernelLp_eq_prod_integral {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d)
    (hψ :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        volume)
    (hφ :
      MemLp (abkLogKernelProd normalization ζ φ) 2
        volume) :
    ⟪abkLogKernelLp normalization ζ ψ hψ,
        abkLogKernelLp normalization ζ φ hφ⟫_ℝ =
      ∫ p : ℝ × Vec d,
        abkLogKernelProd normalization ζ ψ p *
          abkLogKernelProd normalization ζ φ p := by
  rw [inner_abkLogKernelLp_eq_integral]
  exact (scaleSpaceMeasurePreserving d).integral_comp'
    (f := scaleSpaceMeasurableEquiv d)
    (g := fun p =>
      abkLogKernelProd normalization ζ ψ p *
        abkLogKernelProd normalization ζ φ p)

/-- Product-coordinate covariance formula for the ABK log-correlated field. -/
theorem covariance_abkLogCorrelatedFieldL2_eq_prod_integral {d : Nat}
    (normalization : ℝ) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d)
    (hψ :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        volume)
    (hφ :
      MemLp (abkLogKernelProd normalization ζ φ) 2
        volume) :
    cov[abkLogCorrelatedFieldL2 normalization ζ ψ hψ,
        abkLogCorrelatedFieldL2 normalization ζ φ hφ;
        scaleSpaceWhiteNoiseMeasure d] =
      ∫ p : ℝ × Vec d,
        abkLogKernelProd normalization ζ ψ p *
          abkLogKernelProd normalization ζ φ p := by
  rw [covariance_abkLogCorrelatedFieldL2,
    inner_abkLogKernelLp_eq_prod_integral]

end GaussianFields

namespace GaussianFields

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

/-!
# GaussianFields.LogCorrelated/ABK/Constants

Port of the corresponding GaussianFields source module.
-/

/-- ABK-local positivity helper for the project Euclidean norm. -/
theorem abkEuclideanNorm_pos_of_ne_zero {d : Nat} {x : Vec d} (hx : x ≠ 0) :
    0 < euclideanNorm x := by
  refine lt_of_le_of_ne (euclideanNorm_nonneg x) ?_
  intro hzero
  apply hx
  ext i
  exact abs_eq_zero.mp (le_antisymm (by simpa [hzero] using abs_apply_le_euclideanNorm x i) (abs_nonneg _))

/-- A canonical radial representative: first coordinate `s`, all other coordinates zero. -/
def abkRadialPoint (d : Nat) (s : ℝ) : Vec d :=
  fun i => if (i : Nat) = 0 then s else 0

/-- The Euclidean open ball of radius `r` centered at the origin. -/
def abkBall (d : Nat) (r : ℝ) : Set (Vec d) :=
  {x | euclideanNorm x < r}

/-- The Euclidean unit ball used in the ABK constants. -/
def abkUnitBall (d : Nat) : Set (Vec d) :=
  abkBall d 1

/-- The Lebesgue volume `|B_1|` of the project Euclidean unit ball. -/
def abkUnitBallVolume (d : Nat) : ℝ :=
  ((volume : Measure (Vec d)) (abkUnitBall d)).toReal

/-- The unscaled self-convolution `(ζ * ζ)(x)`. -/
def abkCutoffSelfConvolution {d : Nat} (ζ : ABKCutoff d)
    (x : Vec d) : ℝ :=
  ∫ y : Vec d, ζ y * ζ (x - y)

/-- The ABK constant `M_0 = ∫ |ζ|^2`.  Since `ζ` is nonnegative, this is `∫ ζ^2`. -/
def abkM0 {d : Nat} (ζ : ABKCutoff d) : ℝ :=
  ∫ x : Vec d, (ζ x) ^ (2 : Nat)

/-- The reciprocal constant `M_α^{-1}` in the ABK power decomposition. -/
def abkMAlphaInv {d : Nat} (ζ : ABKCutoff d) (α : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ),
    r ^ (-(1 + α)) * abkCutoffSelfConvolution ζ (abkRadialPoint d r⁻¹)

/-- The radicand in the canonical ABK normalization. -/
def abkNormalizationRadicand {d : Nat} (ζ : ABKCutoff d) : ℝ :=
  (d : ℝ) * abkUnitBallVolume d / (abkM0 ζ * (2 * Real.pi) ^ d)

/-- The canonical ABK normalization
`(d |B_1| / (M_0 (2π)^d))^{1/2}`. -/
def abkNormalization {d : Nat} (ζ : ABKCutoff d) : ℝ :=
  Real.sqrt (abkNormalizationRadicand ζ)

/-- The covariance prefactor `d |B_1| / (2π)^d`. -/
def abkLGFCovarianceConstant (d : Nat) : ℝ :=
  (d : ℝ) * abkUnitBallVolume d / (2 * Real.pi) ^ d

/-- At the origin, the cutoff self-convolution is `M_0`. -/
theorem abkCutoffSelfConvolution_zero {d : Nat} (ζ : ABKCutoff d) :
    abkCutoffSelfConvolution ζ 0 = abkM0 ζ := by
  refine integral_congr_ae ?_
  filter_upwards with y
  simp [zero_sub, ζ.radial _ _ (euclideanNorm_neg y)]
  ring

/-- The cutoff square mass `M_0` is strictly positive. -/
theorem abkM0_pos {d : Nat} (ζ : ABKCutoff d) : 0 < abkM0 ζ := by
  unfold abkM0
  let f : Vec d → ℝ := fun x => ζ x ^ 2
  exact integral_pos_of_integrable_nonneg_nonzero (ζ.continuous.pow 2) ζ.memLp_two.integrable_sq (by
    intro x
    exact sq_nonneg _) (by
      dsimp [f]
      rw [ζ.eq_one_of_norm_le_half 0 (by simp [euclideanNorm, euclideanNormSq, euclideanDot])]
      norm_num)

/-- Multiplying the canonical normalization radicand by `M_0` leaves the ABK covariance
prefactor. -/
theorem abkNormalizationRadicand_mul_abkM0 {d : Nat} (ζ : ABKCutoff d) :
    abkNormalizationRadicand ζ * abkM0 ζ = abkLGFCovarianceConstant d := by
  /- The cutoff square mass `M_0` is nonzero. -/
  have hM0 := (abkM0_pos ζ).ne'
  unfold abkNormalizationRadicand abkLGFCovarianceConstant
  field_simp

end GaussianFields

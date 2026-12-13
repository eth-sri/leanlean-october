/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.GMC.Assembly.AdmissibleGMC

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-!
# Orthogonal radial projection of circle cutoffs

The radial part of an off-center circle cutoff is its circle average of the radial
path. Subtracting the radial value only at the center would leave a nonzero covariance
with the radial path at finite cutoff. The Bochner construction here keeps the exact
average in the original Gaussian Hilbert space.
-/

/-- Every continuous Banach-valued function is integrable against a fixed circle. -/
theorem integrable_continuous_circleMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℂ) (r : ℝ) (F : ℂ → E) (hF : Continuous F) :
    Integrable F (circleMeasure x r) := by
  unfold circleMeasure
  refine Integrable.smul_measure ?_ (by simp)
  rw [integrable_map_measure hF.aestronglyMeasurable
    (measurable_circleMap x _).aemeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    ((hF.comp (continuous_circleMap x _)).intervalIntegrable 0 _)

/-- Clamp logarithmic radius below a positive distance from the origin. On a circle which
stays above that distance this is exactly the ordinary logarithmic radius. -/
def clampedLogRadius (ρ : ℝ) (z : ℂ) : ℝ :=
  -Real.log (max ρ ‖z‖)

/-- The clamped radius is continuous on the whole plane. -/
theorem continuous_clampedLogRadius (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (clampedLogRadius ρ) := ((continuous_const.max continuous_norm).log
    (fun z => (hρ.trans_le (le_max_left ρ ‖z‖)).ne')).neg

/-- Above the clamping radius, the coordinate is the genuine logarithmic radius. -/
theorem clampedLogRadius_eq (ρ : ℝ) (z : ℂ) (hz : ρ ≤ ‖z‖) :
    clampedLogRadius ρ z = -Real.log ‖z‖ := by
  rw [clampedLogRadius, max_eq_right hz]

/-- Circle radii bounded away from the origin also bound every point of the circle away
from the origin. This bound is valid without any angular coordinate choice. -/
theorem circle_norm_lower_ae (x : ℂ) (r ρ : ℝ) (hρ : ρ ≤ ‖x‖ - Real.exp (-r)) :
    ∀ᵐ z ∂circleMeasure x r, ρ ≤ ‖z‖ := by
  filter_upwards [ae_norm_sub_center_circleMeasure x r] with z hz
  have h := norm_sub_norm_le x z
  rw [norm_sub_rev, hz] at h
  linarith

/-- The radial coordinate map is continuous in the original Gaussian L² carrier. -/
theorem continuous_clampedRadialCircleL2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z : ℂ => circleAverageL2 hc (0, clampedLogRadius ρ z)) := (continuous_circleAverageL2 P X Xc hX hc).comp
    (continuous_const.prodMk (continuous_clampedLogRadius ρ hρ))

/-- The actual circle average of radial variables in L². The clamp is inactive whenever
the circle lies outside its radius. -/
def originCircleRadialL2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x : ℂ) (r : ℝ) : Lp ℝ 2 P :=
  ∫ z : ℂ, circleAverageL2 hc (0, clampedLogRadius ρ z) ∂circleMeasure x r

/-- Integrability is proved in the Hilbert carrier before choosing scalar representatives. -/
theorem integrable_clampedRadialCircleL2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    Integrable (fun z : ℂ => circleAverageL2 hc (0, clampedLogRadius ρ z))
      (circleMeasure x r) :=
  integrable_continuous_circleMeasure x r _
    (continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ)

/-- Averaging the centered radial variables keeps zero mean. -/
theorem originCircleRadialL2_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    (∫ ω, originCircleRadialL2 hc ρ x r ω ∂P) = 0 := by
  let _ := hX.1
  rw [originCircleRadialL2, integral_mean_L2_integral _ _
    (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r)]
  simp_rw [circleAverageL2_integral_eq_zero P X Xc hX hc]
  simp

/-- Covariance of the circle radial average is the average of the radial covariances. -/
theorem originCircleRadialL2_covariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) (V : Lp ℝ 2 P) :
    covariance (originCircleRadialL2 hc ρ x r) V P =
      ∫ z : ℂ, covariance (circleAverageL2 hc (0, clampedLogRadius ρ z)) V P
        ∂circleMeasure x r := by
  let _ := hX.1
  exact covariance_L2_integral_left _ _
    (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r) V
    (fun z => circleAverageL2_integral_eq_zero P X Xc hX hc _)

/-- The Hilbert average agrees with the literal jointly measurable radial circle integral. -/
theorem originCircleRadialL2_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    (⇑(originCircleRadialL2 hc ρ x r)) =ᵐ[P]
      fun ω => ∫ z : ℂ, Xc ω 0 (clampedLogRadius ρ z) ∂circleMeasure x r := by
  let _ := hX.1
  let _ := circleMeasure_isProbability x r
  apply L2_integral_ae_eq_integral _ _
    (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r)
  · exact (hm.comp (measurable_snd.prodMk (measurable_const.prodMk
      ((continuous_clampedLogRadius ρ hρ).measurable.comp measurable_fst)))).aestronglyMeasurable
  · intro z
    exact circleAverageL2_ae_eq hc _

/-- The exact orthogonal lateral part of a circle cutoff, in the Gaussian Hilbert carrier. -/
def originCircleLateralL2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x : ℂ) (r : ℝ) : Lp ℝ 2 P :=
  circleAverageL2 hc (x, r) - originCircleRadialL2 hc ρ x r

/-- Subtracting the radial average keeps the cutoff inside the same Gaussian linear space. -/
theorem originCircleLateralL2_mem_gaussianHilbertSpan
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    originCircleLateralL2 hc ρ x r ∈ gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) := by
  /- The circle radial average belongs to the same closed Gaussian space as the field. -/
  have originCircleRadialL2_mem_gaussianHilbertSpan :
      originCircleRadialL2 hc ρ x r ∈ gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) := by
    let _ := hX.1
    let _ := circleMeasure_isProbability x r
    exact integral_mem_gaussianHilbertSpan _ _ _
      (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r)
      (ae_of_all _ fun z => mem_gaussianHilbertSpan _ (Sum.inl (0, clampedLogRadius ρ z)))
  let _ := hX.1
  exact Submodule.sub_mem _ (mem_gaussianHilbertSpan _ (Sum.inl (x, r)))
    (originCircleRadialL2_mem_gaussianHilbertSpan)

/-- The orthogonal cutoff is centered. -/
theorem originCircleLateralL2_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    (∫ ω, originCircleLateralL2 hc ρ x r ω ∂P) = 0 := by
  let _ := hX.1
  rw [originCircleLateralL2, integral_congr_ae (Lp.coeFn_sub _ _)]
  erw [integral_sub ((Lp.memLp _).integrable (by norm_num))
      ((Lp.memLp _).integrable (by norm_num)),
    circleAverageL2_integral_eq_zero P X Xc hX hc,
    originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ x r, sub_self]

/-- Orthogonal circle cutoffs have zero covariance with every radial time. -/
theorem originCircleLateralL2_origin_covariance_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r s : ℝ)
    (hbound : ρ ≤ ‖x‖ - Real.exp (-r)) :
    covariance (originCircleLateralL2 hc ρ x r) (circleAverageL2 hc (0, s)) P = 0 := by
  let _ := hX.1
  rw [originCircleLateralL2, covariance_congr_ae (Lp.coeFn_sub _ _)
    (EventuallyEq.rfl : (⇑(circleAverageL2 hc (0, s))) =ᵐ[P] _),
    covariance_sub_left (Lp.memLp _) (Lp.memLp _) (Lp.memLp _),
    covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _)]
  conv_lhs => lhs; equals ∫ z : ℂ, originRadialCovariance s z ∂circleMeasure x r =>
    rw [circleAverage_covariance_integral P X Xc hX hc]
    apply integral_congr_ae
    filter_upwards [circle_norm_lower_ae x r ρ hbound] with z hz
    exact origin_circleKernelPotential_eq s z (norm_pos_iff.mp (hρ.trans_le hz))
  conv_lhs => rhs; equals ∫ z : ℂ, originRadialCovariance s z ∂circleMeasure x r =>
    rw [originCircleRadialL2_covariance P X Xc hX hc ρ hρ x r]
    apply integral_congr_ae
    filter_upwards [circle_norm_lower_ae x r ρ hbound] with z hz
    rw [clampedLogRadius_eq ρ z hz, covariance_comm,
      covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _)]
    exact origin_circle_radial_covariance X Xc hX hc s z
  rw [sub_self]

/-- A circle cutoff with a positive lower radius for its distance to the origin. -/
abbrev OriginCircleCutoff := {p : ℝ × (ℂ × ℝ) //
  0 < p.1 ∧ p.1 ≤ ‖p.2.1‖ - Real.exp (-p.2.2)}

/-- Pack the full radial family and every orthogonal circle cutoff into one L² family. -/
def originRadialLateralCircleL2Family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) : ℝ ⊕ OriginCircleCutoff → Lp ℝ 2 P :=
  Sum.elim (fun s => circleAverageL2 hc (0, s))
    (fun p => originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)

/-- The complete radial/circle-cutoff family is jointly Gaussian. -/
theorem originRadialLateralCircleL2Family_isGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsGaussianProcess (fun j => ⇑(originRadialLateralCircleL2Family hc j)) P := by
  /- Every member of the packed family lies in the original closed Gaussian space. -/
  have originRadialLateralCircleL2Family_mem_gaussianHilbertSpan (j : ℝ ⊕ OriginCircleCutoff) :
      originRadialLateralCircleL2Family hc j ∈
        gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) := by
    let _ := hX.1
    cases j with
    | inl s => exact mem_gaussianHilbertSpan _ (Sum.inl (0, s))
    | inr p =>
      exact originCircleLateralL2_mem_gaussianHilbertSpan
        P X Xc hX hc _ p.property.1 _ _
  let _ := hX.1
  exact isGaussianProcess_of_mem_gaussianHilbertSpan
    (gffStructureL2Family_isGaussianProcess X Xc hX hc) _
    (originRadialLateralCircleL2Family_mem_gaussianHilbertSpan)

/-- Orthogonal circle cutoffs form a centered Gaussian family at every finite collection. -/
theorem originCircleLateralL2_centeredJointlyGaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (n : ℕ) (p : Fin n → OriginCircleCutoff) :
    IsCenteredJointlyGaussian P
      (fun ω i => originCircleLateralL2 hc (p i).val.1 (p i).val.2.1 (p i).val.2.2 ω) := by
  exact centeredJointlyGaussian_of_isGaussianProcess P _ ((originRadialLateralCircleL2Family_isGaussianProcess P X Xc hX hc).comp_right
    (fun i : Fin n => Sum.inr (p i)))
    (fun i => originCircleLateralL2_integral_eq_zero P X Xc hX hc
      (p i).val.1 (p i).property.1 (p i).val.2.1 (p i).val.2.2)

/-- Scalar representatives of the cutoff have the exact samplewise subtraction formula. -/
theorem originCircleLateralL2_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ)
    (hbound : ρ ≤ ‖x‖ - Real.exp (-r)) :
    (⇑(originCircleLateralL2 hc ρ x r)) =ᵐ[P]
      fun ω => Xc ω x r - ∫ z : ℂ, Xc ω 0 (-Real.log ‖z‖) ∂circleMeasure x r := by
  /- The clamp does not change the literal integral on any circle above its radius. -/
  have originCircleRadialL2_ae_eq_unclamped :
      (⇑(originCircleRadialL2 hc ρ x r)) =ᵐ[P]
        fun ω => ∫ z : ℂ, Xc ω 0 (-Real.log ‖z‖) ∂circleMeasure x r := by
    filter_upwards [originCircleRadialL2_ae_eq P X Xc hX hc hm ρ hρ x r] with ω hω
    rw [hω]
    apply integral_congr_ae
    filter_upwards [circle_norm_lower_ae x r ρ hbound] with z hz
    rw [clampedLogRadius_eq ρ z hz]
  filter_upwards [Lp.coeFn_sub (circleAverageL2 hc (x, r)) _,
    circleAverageL2_ae_eq hc (x, r),
    originCircleRadialL2_ae_eq_unclamped]
    with ω hsub hcircle hrad
  rw [originCircleLateralL2, hsub]
  simp [hcircle, hrad]

/-- Orthogonality to all radial times extends to every averaged radial circle. -/
theorem originCircleLateralL2_radialCircle_covariance_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (x y : ℂ) (r t : ℝ)
    (hx : ρ ≤ ‖x‖ - Real.exp (-r)) :
    covariance (originCircleLateralL2 hc ρ x r) (originCircleRadialL2 hc σ y t) P = 0 := by
  rw [covariance_comm, originCircleRadialL2_covariance P X Xc hX hc σ hσ y t]
  conv_lhs => arg 2; equals fun _ => (0 : ℝ) =>
    funext z
    rw [covariance_comm,
      originCircleLateralL2_origin_covariance_zero P X Xc hX hc ρ hρ x r _ hx]
  rw [integral_zero]

/-- Subtracting the exact radial projection removes its mixed covariance from two circle
cutoffs. This identity is valid before taking any regularization limit. -/
theorem originCircleLateralL2_covariance_expansion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (x y : ℂ) (r t : ℝ)
    (hx : ρ ≤ ‖x‖ - Real.exp (-r)) (hy : σ ≤ ‖y‖ - Real.exp (-t)) :
    covariance (originCircleLateralL2 hc ρ x r) (originCircleLateralL2 hc σ y t) P =
      covariance (circleAverageL2 hc (x, r)) (circleAverageL2 hc (y, t)) P -
        covariance (originCircleRadialL2 hc ρ x r) (originCircleRadialL2 hc σ y t) P := by
  let _ := hX.1
  let Cx := circleAverageL2 hc (x, r)
  let Cy := circleAverageL2 hc (y, t)
  let Rx := originCircleRadialL2 hc ρ x r
  let Ry := originCircleRadialL2 hc σ y t
  have h1 := originCircleLateralL2_radialCircle_covariance_zero
    P X Xc hX hc ρ σ hρ hσ x y r t hx
  have h2 := originCircleLateralL2_radialCircle_covariance_zero
    P X Xc hX hc σ ρ hσ hρ y x t r hy
  change covariance (⇑(Cx - Rx)) Ry P = 0 at h1
  change covariance (⇑(Cy - Ry)) Rx P = 0 at h2
  rw [covariance_congr_ae (Lp.coeFn_sub Cx Rx) EventuallyEq.rfl,
    covariance_sub_left (Lp.memLp Cx) (Lp.memLp Rx) (Lp.memLp Ry)] at h1
  rw [covariance_congr_ae (Lp.coeFn_sub Cy Ry) (EventuallyEq.rfl : (⇑Rx) =ᵐ[P] _),
    covariance_sub_left (Lp.memLp Cy) (Lp.memLp Ry) (Lp.memLp Rx),
    covariance_comm Ry Rx, covariance_comm Cy Rx] at h2
  change covariance (⇑(Cx - Rx)) (⇑(Cy - Ry)) P = _
  rw [covariance_congr_ae (Lp.coeFn_sub Cx Rx) (Lp.coeFn_sub Cy Ry),
    covariance_sub_sub (Lp.memLp Cx) (Lp.memLp Rx) (Lp.memLp Cy) (Lp.memLp Ry)]
  linarith

/-- The Wick exponential of a circle cutoff factors into its independent lateral and
radial Wick exponentials. There is no covariance error at finite cutoff. -/
theorem originCircleLateralL2_wick_factorization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r γ : ℝ)
    (hx : ρ ≤ ‖x‖ - Real.exp (-r)) :
    ∀ᵐ ω ∂P,
      Real.exp (γ * circleAverageL2 hc (x, r) ω -
        γ ^ 2 / 2 * gaussianVariance P (circleAverageL2 hc (x, r))) =
      Real.exp (γ * originCircleLateralL2 hc ρ x r ω -
        γ ^ 2 / 2 * gaussianVariance P (originCircleLateralL2 hc ρ x r)) *
      Real.exp (γ * originCircleRadialL2 hc ρ x r ω -
        γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r)) := by
  filter_upwards [Lp.coeFn_sub (circleAverageL2 hc (x, r))
    _] with ω hω
  have hsub : originCircleLateralL2 hc ρ x r ω =
      circleAverageL2 hc (x, r) ω - originCircleRadialL2 hc ρ x r ω := hω
  rw [← Real.exp_add, hsub]
  conv_lhs => rhs; rhs; rhs; equals gaussianVariance P (originCircleLateralL2 hc ρ x r) +
    gaussianVariance P (originCircleRadialL2 hc ρ x r) =>
    have h := originCircleLateralL2_covariance_expansion
      P X Xc hX hc ρ ρ hρ hρ x x r r hx hx
    simp only [ProbabilityTheory.covariance,
      circleAverageL2_integral_eq_zero P X Xc hX hc,
      originCircleLateralL2_integral_eq_zero P X Xc hX hc ρ hρ x r,
      originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ x r,
      sub_zero] at h
    unfold gaussianVariance gaussianCovariance
    linarith
  congr 1
  ring

/-- The literal orthogonal cutoff on the raw probability space, indexed by circles which
avoid the origin. Its definition uses the actual radial circle integral. -/
def originCircleLateralCutoff
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (p : OriginCircleCutoff) (ω : Ω) : ℝ :=
  Xc ω p.val.2.1 p.val.2.2 -
    ∫ z : ℂ, Xc ω 0 (-Real.log ‖z‖) ∂circleMeasure p.val.2.1 p.val.2.2

/-- The scalar cutoff is an almost-everywhere representative of its Hilbert projection. -/
theorem originCircleLateralCutoff_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (p : OriginCircleCutoff) :
    (⇑(originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)) =ᵐ[P]
      originCircleLateralCutoff Xc p :=
  originCircleLateralL2_ae_eq P X Xc hX hc hm p.val.1 p.property.1
    p.val.2.1 p.val.2.2 p.property.2

/-- The same independence holds with the actual continuous two-sided radial path as the
left carrier, using its evaluation-generated Borel sigma algebra. -/
theorem originRadialPath_circleLateralCutoff_indepFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    IndepFun (originRadialPath Xc)
      (fun ω => (originCircleLateralCutoff Xc · ω)) P := by
  have hcoords : IndepFun (fun ω => fun s => originRadialPath Xc ω s)
      (fun ω => (originCircleLateralCutoff Xc · ω)) P := by
    /- The literal cutoff family is independent of the entire raw radial family. No common
null event over uncountably many Hilbert representatives is asserted. -/
    have originCircleLateralCutoff_radial_indepFun :
        IndepFun (fun ω => Xc ω 0)
          (fun ω => (originCircleLateralCutoff Xc · ω)) P := by
      have originRadialLateralCutoff_isGaussianProcess :
          IsGaussianProcess (Sum.elim (fun s ω => Xc ω 0 s)
            (originCircleLateralCutoff Xc)) P := by
        apply (originRadialLateralCircleL2Family_isGaussianProcess P X Xc hX hc).congr
        intro j
        cases j with
        | inl s => exact circleAverageL2_ae_eq hc _
        | inr p => exact originCircleLateralCutoff_ae_eq P X Xc hX hc hm p
      apply (originRadialLateralCutoff_isGaussianProcess).indepFun_of_covariance_eq_zero
      · fun_prop
      · intro p
        exact (Lp.memLp _).aemeasurable.congr
          (originCircleLateralCutoff_ae_eq P X Xc hX hc hm p)
      · intro s p
        rw [← covariance_congr_ae (circleAverageL2_ae_eq hc (0, s))
          (originCircleLateralCutoff_ae_eq P X Xc hX hc hm p), covariance_comm]
        exact originCircleLateralL2_origin_covariance_zero P X Xc hX hc
          _ p.property.1 _ _ s p.property.2
    apply (originCircleLateralCutoff_radial_indepFun).congr
      _ EventuallyEq.rfl
    filter_upwards [originRadialPath_eval_ae hcont] with ω hω
    exact funext (fun s => (hω s).symm)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let _ := hDc.to_subtype
  let E : TwoSidedPath → (D → ℝ) := fun p t => p t.1
  have hmE : Measurable E := Measurable.of_eval (ContinuousMap.measurable_eval ·.1)
  have hinj : Function.Injective E := by
    intro p q hpq
    apply ContinuousMap.ext
    exact congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq)
  have hEmb := hmE.measurableEmbedding hinj
  let restrict : (ℝ → ℝ) → (D → ℝ) := fun p t => p t.1
  have hrestrict : Measurable restrict := Measurable.of_eval (measurable_pi_apply ·.1)
  have hi := hcoords.comp hrestrict measurable_id
  change IndepFun (E ∘ originRadialPath Xc)
    (fun ω => (originCircleLateralCutoff Xc · ω)) P at hi
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp, hEmb.comap_eq] at hi
  exact (IndepFun_iff_Indep _ _ P).2 hi

/-- The clamped radial circle integral is defined at every center and cutoff parameter,
including circles outside a particular punctured-plane chart. -/
def clampedCircleRadialSample
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) (x : ℂ) (r : ℝ) : ℝ :=
  ∫ z : ℂ, Xc ω 0 (clampedLogRadius ρ z) ∂circleMeasure x r

/-- Subtract the clamped radial projection on the whole plane. On charts where the circles
avoid the clamping disk, this is the actual lateral cutoff. -/
def clampedCircleLateralSample
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) (x : ℂ) (r : ℝ) : ℝ :=
  Xc ω x r - clampedCircleRadialSample Xc ρ ω x r

/-- The globally defined scalar regularizer represents its exact L² projection. -/
theorem clampedCircleLateralSample_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    (⇑(originCircleLateralL2 hc ρ x r)) =ᵐ[P]
      fun ω => clampedCircleLateralSample Xc ρ ω x r := by
  filter_upwards [Lp.coeFn_sub (circleAverageL2 hc (x, r)) _,
    circleAverageL2_ae_eq hc (x, r),
    originCircleRadialL2_ae_eq P X Xc hX hc hm ρ hρ x r]
    with ω hsub hcircle hrad
  rw [originCircleLateralL2, hsub]
  change circleAverageL2 hc (x, r) ω - originCircleRadialL2 hc ρ x r ω = _
  rw [hcircle, hrad]
  rfl

/-- Joint measurability of the radial circle integral follows by using the same angular
measure for all centers and radii. -/
theorem measurable_clampedCircleRadialSample
    {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    Measurable (fun p : Ω × (ℂ × ℝ) => clampedCircleRadialSample Xc ρ p.1 p.2.1 p.2.2) := by
  let f : (Ω × (ℂ × ℝ)) × ℝ → ℝ := fun q =>
    Xc q.1.1 0 (clampedLogRadius ρ (circleMap q.1.2.1 (Real.exp (-q.1.2.2)) q.2))
  have hf : Measurable f := by
    change Measurable ((fun p => Xc p.1 p.2.1 p.2.2) ∘
      fun q : (Ω × (ℂ × ℝ)) × ℝ =>
        (q.1.1, (0, clampedLogRadius ρ (circleMap q.1.2.1 (Real.exp (-q.1.2.2)) q.2))))
    apply hm.comp
    apply Measurable.prodMk (measurable_fst.comp measurable_fst)
    apply Measurable.prodMk measurable_const
    apply (continuous_clampedLogRadius ρ hρ).measurable.comp
    fun_prop [circleMap]
  have hFi := hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * Real.pi))) |>.measurable
  conv => rhs; equals fun p => (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), f (p, θ) =>
    funext p
    rw [clampedCircleRadialSample, integral_circleMeasure_eq_circleAverage]
    · rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      rfl
    · exact hm.comp (measurable_const.prodMk (measurable_const.prodMk
        (continuous_clampedLogRadius ρ hρ).measurable))
  fun_prop

/-- The globally defined lateral regularizer is jointly measurable in sample, center and
logarithmic radius, as required by the admissible-GMC construction. -/
theorem measurable_clampedCircleLateralSample
    {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    Measurable (fun p : Ω × (ℂ × ℝ) => clampedCircleLateralSample Xc ρ p.1 p.2.1 p.2.2) :=
  hm.sub (measurable_clampedCircleRadialSample Xc hm ρ hρ)

/-- A continuous scalar function has a continuous circle integral jointly in center and
logarithmic radius. The fixed angular integral supplies the common compact parameter domain. -/
theorem continuous_circleIntegral_of_continuous (F : ℂ → ℝ) (hF : Continuous F) :
    Continuous (fun p : ℂ × ℝ => ∫ z, F z ∂circleMeasure p.1 p.2) := by
  have hi : Continuous (fun p : ℂ × ℝ =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap p.1 (Real.exp (-p.2)) θ)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply hF.comp
    fun_prop [circleMap]
  conv => rhs; equals fun p => (2 * Real.pi)⁻¹ *
    ∫ θ in 0..(2 * Real.pi), F (circleMap p.1 (Real.exp (-p.2)) θ) =>
    funext p
    rw [integral_circleMeasure_eq_circleAverage _ _ F hF.measurable,
      Real.circleAverage_def]
    rfl
  fun_prop

/-- Shrinking circles recover a continuous Banach-valued function uniformly on a compact
set of centers. This is the uniform estimate needed for the local covariance limits. -/
theorem integral_circleMeasure_uniform_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℂ → E) (hF : Continuous F) (K : Set ℂ) (hK : IsCompact K)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, Real.exp (-r) ≤ δ → ∀ x ∈ K,
      ‖(∫ z, F z ∂circleMeasure x r) - F x‖ < η := by
  obtain ⟨S, hS⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let R := max S 0 + 1
  have hUC := (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
    hF.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hUC (η / 2) (half_pos hη)
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one, ?_⟩
  intro r hr x hx
  let _ := circleMeasure_isProbability x r
  have hxS : ‖x‖ ≤ max S 0 := (hS (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hb : ∀ᵐ z ∂circleMeasure x r, ‖F z - F x‖ ≤ η / 2 := by
    filter_upwards [ae_norm_sub_center_circleMeasure x r] with z hz
    rw [← dist_eq_norm]
    apply (hclose z (by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine le_trans ?_ (add_le_add hxS (hr.trans (min_le_right _ _)))
      rw [← add_comm, ← hz]
      refine le_of_eq_of_le ?_ (norm_add_le _ _)
      ring) x (by
      simpa using hxS.trans (le_add_of_nonneg_right zero_le_one)) ?_).le
    rw [dist_eq_norm, hz]
    exact (hr.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hnorm := norm_integral_le_of_norm_le_const hb
  rw [probReal_univ, mul_one] at hnorm
  have heq : (∫ z, F z ∂circleMeasure x r) - F x =
      ∫ z, F z - F x ∂circleMeasure x r := by
    simp [integral_sub (integrable_continuous_circleMeasure x r F hF) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.InnerProductSpace _root_.NNReal RealInnerProductSpace

/-!
# Local orthogonal circle regularization

A fixed clamping disk gives a global Gaussian regularizer. On the open chart outside
twice that disk, every allowed cutoff is the literal orthogonal lateral circle. The
radial correction is bounded on compact subsets uniformly in cutoff; subtracting it
therefore preserves the logarithmic covariance and both coarse estimates.
-/

/-- Local punctured-plane chart on which every circle of radius at most `ρ` avoids the
clamping disk of radius `ρ`. These charts exhaust the punctured plane as `ρ` decreases. -/
def originLateralChart (ρ : ℝ) : Set ℂ := {x | 2 * ρ < ‖x‖}

/-- The actual orthogonal circle regularizer, parameterized by Euclidean cutoff radius. -/
def originLateralCircleRegularization
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) : Ω → ℝ → ℂ → ℝ :=
  fun ω ε x => clampedCircleLateralSample Xc ρ ω x (Real.log (1 / ε))

/-- The local chart is open. -/
theorem isOpen_originLateralChart (ρ : ℝ) : IsOpen (originLateralChart ρ) :=
  isOpen_lt continuous_const continuous_norm

/-- The chart contains no origin when the clamp is positive. -/
theorem originLateralChart_ne_zero (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ)
    (hx : x ∈ originLateralChart ρ) : x ≠ 0 := by
  intro hzero
  rw [hzero, originLateralChart, mem_ofPred_eq, norm_zero] at hx
  exact (mul_pos (by norm_num) hρ).not_gt hx

/-- Every allowed local cutoff stays outside the clamping disk. -/
theorem originLateralChart_cutoff_lower (ρ ε : ℝ) (x : ℂ)
    (hx : x ∈ originLateralChart ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ρ ≤ ‖x‖ - Real.exp (-Real.log (1 / ε)) := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  change 2 * ρ < _ at hx
  linarith

/-- The global regularizer is jointly measurable at every cutoff radius, including
radii outside the range used by the local admissibility statement. -/
theorem originLateralCircleRegularization_measurableAtScale
    {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) :
    Measurable (fun p : Ω × ℂ => originLateralCircleRegularization Xc ρ p.1 ε p.2) :=
  (measurable_clampedCircleLateralSample Xc hm ρ hρ).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- The exact finite Gaussian requirement holds for all centers and all cutoff radii;
it does not require restricting the Gaussian family to the local chart. -/
theorem originLateralCircleRegularization_gaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (q : Fin n → ℝ × ℂ) :
    IsCenteredJointlyGaussian P
      (fun ω i => originLateralCircleRegularization Xc ρ ω (q i).1 (q i).2) :=
  by
  /- The global scalar regularizer is a centered jointly Gaussian family at arbitrary
  finitely many centers and cutoffs, including centers outside the eventual local chart. -/
  let p := fun i => ((q i).2, Real.log (1 / (q i).1))
  let _ := hX.1
  have hL :=
    isGaussianProcess_of_mem_gaussianHilbertSpan
      (gffStructureL2Family_isGaussianProcess X Xc hX hc) (fun i => originCircleLateralL2 hc ρ (p i).1 (p i).2)
      (fun i => originCircleLateralL2_mem_gaussianHilbertSpan P X Xc hX hc ρ hρ
        (p i).1 (p i).2)
  apply centeredJointlyGaussian_of_isGaussianProcess P _ (hL.congr (fun i => clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ _ _))
  intro i
  rw [← integral_congr_ae (clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ
    (p i).1 (p i).2)]
  exact originCircleLateralL2_integral_eq_zero P X Xc hX hc ρ hρ _ _

/-- On each compact set, all clamped radial circle averages with radius at most `ρ`
have one deterministic Hilbert norm bound. -/
theorem originCircleRadialL2_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ε, 0 < ε → ε ≤ ρ → ∀ x ∈ K,
      ‖originCircleRadialL2 hc ρ x (Real.log (1 / ε))‖ ≤ L := by
  /- A uniform bound on the clamped radial Hilbert map bounds its circle average. -/
  have norm_originCircleRadialL2_le (ρ R L : ℝ) (x : ℂ) (r : ℝ) (hR : ‖x‖ + Real.exp (-r) ≤ R)
      (hL : ∀ z : ℂ, ‖z‖ ≤ R → ‖circleAverageL2 hc (0, clampedLogRadius ρ z)‖ ≤ L) :
      ‖originCircleRadialL2 hc ρ x r‖ ≤ L := by
    let _ := circleMeasure_isProbability x r
    have hb : ∀ᵐ z ∂circleMeasure x r,
        ‖circleAverageL2 hc (0, clampedLogRadius ρ z)‖ ≤ L := by
      filter_upwards [ae_norm_sub_center_circleMeasure x r] with z hz
      apply hL z
      refine le_trans ?_ hR
      rw [← add_comm, ← hz]
      refine le_of_eq_of_le ?_ (norm_add_le _ _)
      ring
    have h := norm_integral_le_of_norm_le_const hb
    rw [probReal_univ, mul_one] at h
    exact h
  obtain ⟨S, hS⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let R := max S 0 + ρ
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image (continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ).norm.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun ε hε hερ x hx => ?_⟩
  apply norm_originCircleRadialL2_le ρ R _ x _
  · rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
    have hxS := hS (mem_image_of_mem _ hx)
    bound
  · intro z hz
    apply (hL (mem_image_of_mem _ ?_)).trans (le_max_left _ _)
    simpa using hz

/-- Radial mixed covariances inherit the uniform Hilbert norm bound. -/
theorem abs_originCircleRadialL2_covariance_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (L : ℝ) (hL : 0 ≤ L)
    (x y : ℂ) (r t : ℝ)
    (hx : ‖originCircleRadialL2 hc ρ x r‖ ≤ L)
    (hy : ‖originCircleRadialL2 hc ρ y t‖ ≤ L) :
    |covariance (originCircleRadialL2 hc ρ x r) (originCircleRadialL2 hc ρ y t) P| ≤ L ^ 2 := by
  let _ := hX.1
  rw [covariance_L2_eq, originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ x r,
    zero_mul, sub_zero, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul hx hy (norm_nonneg _) hL).trans_eq (pow_two L).symm)

/-- The second moment of the scalar regularizer is the covariance of its actual
centered L² representatives. -/
theorem originLateralCircleRegularization_gaussianCovariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (ε δ : ℝ) (x y : ℂ) :
    gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
      (fun ω => originLateralCircleRegularization Xc ρ ω δ y) =
      covariance (originCircleLateralL2 hc ρ x (Real.log (1 / ε)))
        (originCircleLateralL2 hc ρ y (Real.log (1 / δ))) P := by
  unfold gaussianCovariance
  have hi : (∫ ω, originLateralCircleRegularization Xc ρ ω ε x *
      originLateralCircleRegularization Xc ρ ω δ y ∂P) =
      ∫ ω, originCircleLateralL2 hc ρ x (Real.log (1 / ε)) ω *
        originCircleLateralL2 hc ρ y (Real.log (1 / δ)) ω ∂P := by
    apply integral_congr_ae
    filter_upwards [clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ x (Real.log (1 / ε)),
      clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ y (Real.log (1 / δ))]
      with ω hx hy
    unfold originLateralCircleRegularization
    rw [← hx, ← hy]
  simp [hi, ProbabilityTheory.covariance,
    originCircleLateralL2_integral_eq_zero P X Xc hX hc ρ hρ, sub_zero]

/-- The full circle second moment likewise agrees with its centered Hilbert covariance. -/
theorem gaussianCovariance_circleL2_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x y : ℂ) (r t : ℝ) :
    gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω y t) =
      covariance (circleAverageL2 hc (x, r)) (circleAverageL2 hc (y, t)) P := by
  unfold gaussianCovariance
  have hi : (∫ ω, Xc ω x r * Xc ω y t ∂P) =
      ∫ ω, circleAverageL2 hc (x, r) ω * circleAverageL2 hc (y, t) ω ∂P := by
    apply integral_congr_ae
    filter_upwards [circleAverageL2_ae_eq hc (x, r), circleAverageL2_ae_eq hc (y, t)]
      with ω hx hy
    rw [hx, hy]
  simp [hi, ProbabilityTheory.covariance, circleAverageL2_integral_eq_zero P X Xc hX hc,
    sub_zero]

/-- The actual orthogonal regularizer satisfies the literal mixed logarithmic covariance
bound uniformly on every compact subset of its chart. -/
theorem originLateralCircleRegularization_covarianceBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ originLateralChart ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε δ, 0 < ε → ε ≤ min ρ 1 → 0 < δ → δ ≤ min ρ 1 →
      ∀ x ∈ K, ∀ y ∈ K,
        |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
          (fun ω => originLateralCircleRegularization Xc ρ ω δ y) -
            Real.log (1 / max ‖x - y‖ (max ε δ))| ≤ C := by
  obtain ⟨C, hC, hcov⟩ := (isCircleAverage_admissible P X hX Xc hc
    _ (isOpen_originLateralChart ρ)).covarianceBound K hK hKU
  obtain ⟨L, hL, hbound⟩ := originCircleRadialL2_uniform_bound P X Xc hX hc ρ hρ K hK
  refine ⟨C + L ^ 2, add_nonneg hC (sq_nonneg _), ?_⟩
  intro ε δ hε hερ hδ hδρ x hx y hy
  rw [originLateralCircleRegularization_gaussianCovariance P X Xc hX hc hm ρ hρ,
    originCircleLateralL2_covariance_expansion P X Xc hX hc ρ ρ hρ hρ x y _ _
      (originLateralChart_cutoff_lower ρ ε x (hKU hx) hε (hερ.trans (min_le_left _ _)))
      (originLateralChart_cutoff_lower ρ δ y (hKU hy) hδ (hδρ.trans (min_le_left _ _))),
    ← gaussianCovariance_circleL2_eq P X Xc hX hc]
  have halg : ∀ a b c : ℝ, a - b - c = (a - c) - b := by intros; ring
  rw [halg]
  exact (abs_sub _ _).trans (add_le_add (hcov ε δ hε (hερ.trans (min_le_right _ _)) hδ
    (hδρ.trans (min_le_right _ _)) x hx y hy) (abs_originCircleRadialL2_covariance_le P X Xc hX hc ρ hρ L hL x y
    (Real.log (1 / ε)) (Real.log (1 / δ))
    (hbound ε hε (hερ.trans (min_le_left _ _)) x hx)
    (hbound δ hδ (hδρ.trans (min_le_left _ _)) y hy)))

/-- The same-center coarse mixed estimate is a direct specialization of the mixed logarithmic
covariance bound `originLateralCircleRegularization_covarianceBound`, keeping the coarse barrier
scale exactly `exp(-k)`. -/
theorem originLateralCircleRegularization_coarseMixedBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ originLateralChart ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ min ρ 1 →
      ∀ ε, 0 < ε → ε ≤ Real.exp (-(k : ℝ)) → ∀ x ∈ K,
        |gaussianCovariance P
            (fun ω => originLateralCircleRegularization Xc ρ ω (Real.exp (-(k : ℝ))) x)
            (fun ω => originLateralCircleRegularization Xc ρ ω ε x) - (k : ℝ)| ≤ C := by
  obtain ⟨C, hC, hcov⟩ := originLateralCircleRegularization_covarianceBound
    P X Xc hX hc hm ρ hρ K hK hKU
  refine ⟨C, hC, ?_⟩
  intro k hk ε hε hεk x hx
  simpa only [sub_self, norm_zero, max_eq_left hεk,
    max_eq_right (Real.exp_pos _).le, one_div, Real.log_inv, Real.log_exp, neg_neg] using hcov _ ε (Real.exp_pos _) hk hε (hεk.trans hk) x hx x hx

/-- The variance coarse estimate follows from the same-center mixed bound with the two
cutoff radii equal. -/
theorem originLateralCircleRegularization_coarseVarianceBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ originLateralChart ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ min ρ 1 → ∀ x ∈ K,
      |gaussianVariance P
          (fun ω => originLateralCircleRegularization Xc ρ ω (Real.exp (-(k : ℝ))) x) -
          (k : ℝ)| ≤ C := by
  obtain ⟨C, hC, hcov⟩ := originLateralCircleRegularization_coarseMixedBound
    P X Xc hX hc hm ρ hρ K hK hKU
  exact ⟨C, hC, fun k hk => hcov k hk _ (Real.exp_pos _) le_rfl⟩

/-- Reference density of the plane lateral chaos before logarithmic-radius pushforward. -/
def originLateralPlaneDensity (x : ℂ) : ℝ := ‖x‖ ^ (-2 : ℝ)

/-- The lateral reference density is strictly positive on every punctured-plane chart. -/
theorem originLateralPlaneDensity_pos (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ)
    (hx : x ∈ originLateralChart ρ) : 0 < originLateralPlaneDensity x :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (originLateralChart_ne_zero ρ hρ x hx)) _

/-- Index every allowed cutoff on one local chart. -/
abbrev OriginLateralChartCutoff (ρ : ℝ) := {p : ℝ × ℂ //
  0 < p.1 ∧ p.1 ≤ min ρ 1 ∧ p.2 ∈ originLateralChart ρ}

/-- A local chart cutoff is an actual circle outside the clamping disk. -/
def originCircleCutoffOfChart (ρ : ℝ) (hρ : 0 < ρ)
    (p : OriginLateralChartCutoff ρ) : OriginCircleCutoff :=
  ⟨(ρ, (p.val.2, Real.log (1 / p.val.1))), hρ,
    originLateralChart_cutoff_lower ρ p.val.1 p.val.2 p.property.2.2 p.property.1
      (p.property.2.1.trans (min_le_left _ _))⟩

/-- On a local chart the clamped sample equals the literal orthogonal cutoff at every
sample, since the integration measure is supported where the clamp is inactive. -/
theorem originLateralCircleRegularization_eq_cutoff
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (p : OriginLateralChartCutoff ρ) (ω : Ω) :
    originLateralCircleRegularization Xc ρ ω p.val.1 p.val.2 =
      originCircleLateralCutoff Xc (originCircleCutoffOfChart ρ hρ p) ω := by
  unfold originLateralCircleRegularization clampedCircleLateralSample
    clampedCircleRadialSample originCircleLateralCutoff originCircleCutoffOfChart
  congr 1
  apply integral_congr_ae
  filter_upwards [circle_norm_lower_ae _ _ ρ
    (originLateralChart_cutoff_lower ρ _ _ p.property.2.2 p.property.1
      (p.property.2.1.trans (min_le_left _ _)))] with z hz
  rw [clampedLogRadius_eq ρ z hz]

/-- Enlarging the excluded disk shrinks the corresponding chart. -/
theorem originLateralChart_antitone {ρ σ : ℝ} (h : ρ ≤ σ) :
    originLateralChart σ ⊆ originLateralChart ρ := by
  intro x hx
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_lt hx

/-- At the exponential cutoff the Euclidean-radius family agrees with the actual
logarithmic-radius projection without a reparameterization error. -/
theorem originLateralCircleRegularization_exp_neg
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ r : ℝ) (ω : Ω) (x : ℂ) :
    originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x =
      clampedCircleLateralSample Xc ρ ω x r := by
  rw [originLateralCircleRegularization, one_div, Real.log_inv, Real.log_exp, neg_neg]

/-! ## Uniform covariance limits and admissible chaos construction -/

/-- The covariance kernel of the clamped radial point variables. -/
def clampedRadialPointCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x y : ℂ) : ℝ :=
  covariance (circleAverageL2 hc (0, clampedLogRadius ρ x))
    (circleAverageL2 hc (0, clampedLogRadius ρ y)) P

/-- Pairing a radial cutoff error with any L² variable is controlled by its Hilbert norm.
The radial variables are centered, so no error in their means remains. -/
theorem originCircleRadialL2_covariance_error_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) (V : Lp ℝ 2 P) :
    |covariance (originCircleRadialL2 hc ρ x r) V P -
      covariance (circleAverageL2 hc (0, clampedLogRadius ρ x)) V P| ≤
      ‖originCircleRadialL2 hc ρ x r - circleAverageL2 hc (0, clampedLogRadius ρ x)‖ * ‖V‖ := by
  let _ := hX.1
  rw [covariance_L2_eq, covariance_L2_eq,
    originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ x r,
    circleAverageL2_integral_eq_zero P X Xc hX hc, zero_mul, sub_zero, sub_zero,
    ← inner_sub_left, ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

/-- Point radial variables and radial circle averages share one positive bound on a
compact set, uniformly in all circle radii at most `ρ`. -/
theorem originCircleRadialL2_point_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧
      (∀ x ∈ K, ‖circleAverageL2 hc (0, clampedLogRadius ρ x)‖ ≤ L) ∧
      ∀ ε, 0 < ε → ε ≤ ρ → ∀ x ∈ K,
        ‖originCircleRadialL2 hc ρ x (Real.log (1 / ε))‖ ≤ L := by
  obtain ⟨R, hR, hb⟩ := originCircleRadialL2_uniform_bound P X Xc hX hc ρ hρ K hK
  obtain ⟨S, hS⟩ := hK.bddAbove_image
    (continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ).norm.continuousOn
  refine ⟨max R S + 1, ?_, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (hR.trans (le_max_left _ _)) zero_lt_one
  · intro x hx
    exact (hS (mem_image_of_mem _ hx)).trans
      ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  · intro ε hε hερ x hx
    grind

/-- The radial covariance converges uniformly when one cutoff goes to zero, against
every variable in a fixed bounded L² ball. This includes every fixed coarse circle. -/
theorem originCircleRadialL2_uniform_covariance_approx
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (L : ℝ) (hL : 0 < L) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ x ∈ K,
      ∀ V : Lp ℝ 2 P, ‖V‖ ≤ L →
        |covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε))) V P -
          covariance (circleAverageL2 hc (0, clampedLogRadius ρ x)) V P| < η := by
  /- The radial projection converges in L² uniformly on compact sets of centers. The
limit retains the fixed clamp, so this estimate also holds outside the local chart. -/
  have originCircleRadialL2_uniform_approx :
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ x ∈ K,
        ‖originCircleRadialL2 hc ρ x (Real.log (1 / ε)) -
          circleAverageL2 hc (0, clampedLogRadius ρ x)‖ < (η / L) := by
    obtain ⟨δ, hδ, happrox⟩ := integral_circleMeasure_uniform_approx
      _
      (continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ) K hK (η / L) (div_pos hη hL)
    refine ⟨δ, hδ, fun ε hε hεδ x hx => ?_⟩
    apply happrox _ _ x hx
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
    exact hεδ
  obtain ⟨δ, hδ, happrox⟩ := originCircleRadialL2_uniform_approx
  refine ⟨δ, hδ, fun ε hε hεδ x hx V hV => ?_⟩
  have hmul := mul_lt_mul_of_pos_right (happrox ε hε hεδ x hx) hL
  rw [div_mul_cancel₀ _ hL.ne'] at hmul
  exact ((originCircleRadialL2_covariance_error_le P X Xc hX hc ρ hρ x
    _ V).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))).trans_lt hmul

/-- Both radial cutoff covariances converge to the continuous point kernel uniformly on
compact sets, without requiring the two cutoff radii to be equal. -/
theorem originCircleRadialL2_uniform_mixed_covariance_approx
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε', 0 < ε → ε ≤ min δ ρ → 0 < ε' → ε' ≤ min δ ρ →
      ∀ x ∈ K, ∀ y ∈ K,
        |covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε)))
            (originCircleRadialL2 hc ρ y (Real.log (1 / ε'))) P -
          clampedRadialPointCovariance hc ρ x y| < η := by
  obtain ⟨L, hL, hpoint, hcircle⟩ := originCircleRadialL2_point_uniform_bound P X Xc hX hc ρ hρ K hK
  obtain ⟨δ, hδ, happrox⟩ := originCircleRadialL2_uniform_covariance_approx
    P X Xc hX hc ρ hρ K hK L hL (η / 2) (half_pos hη)
  refine ⟨δ, hδ, ?_⟩
  intro ε ε' hε hεδ hε' hε'δ x hx y hy
  have h2 := happrox ε' hε' (hε'δ.trans (min_le_left _ _)) y hy
    _ (hpoint x hx)
  rw [covariance_comm,
    covariance_comm (circleAverageL2 hc (0, clampedLogRadius ρ y))] at h2
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (happrox ε hε (hεδ.trans (min_le_left _ _)) x hx
    _
    (hcircle ε' hε' (hε'δ.trans (min_le_right _ _)) y hy)) h2).trans_eq (add_halves η))

/-- The separated off-diagonal covariance limit for the actual orthogonal regularizer
subtracts the continuous radial point kernel from the equator field's regular part. -/
theorem originLateralCircleRegularization_offDiagonalLimit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ H : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry H)
      (originLateralChart ρ ×ˢ originLateralChart ρ) ∧
      ∀ K, IsCompact K → K ⊆ originLateralChart ρ → ∀ s : ℝ, 0 < s → ∀ η : ℝ, 0 < η →
        ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε', 0 < ε → ε ≤ min δ (min ρ 1) →
          0 < ε' → ε' ≤ min δ (min ρ 1) → ∀ x ∈ K, ∀ y ∈ K, s ≤ ‖x - y‖ →
            |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
                (fun ω => originLateralCircleRegularization Xc ρ ω ε' y) -
              (Real.log (1 / ‖x - y‖) + H x y)| < η := by
  /- The point covariance is globally continuous after clamping. -/
  have continuous_clampedRadialPointCovariance :
      Continuous (Function.uncurry (clampedRadialPointCovariance hc ρ)) := by
    let _ := hX.1
    conv => rhs; ext p; rw [Function.uncurry, clampedRadialPointCovariance, covariance_L2_eq,
      circleAverageL2_integral_eq_zero P X Xc hX hc, zero_mul, sub_zero]
    have hF := continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ
    exact (hF.comp continuous_fst).inner (hF.comp continuous_snd)
  obtain ⟨H, hH, hlim⟩ := (isCircleAverage_admissible P X hX Xc hc
    _ (isOpen_originLateralChart ρ)).offDiagonalLimit
  refine ⟨fun x y => H x y - clampedRadialPointCovariance hc ρ x y,
    hH.sub (continuous_clampedRadialPointCovariance).continuousOn, ?_⟩
  intro K hK hKU s hs η hη
  obtain ⟨δC, hδC, hC⟩ := hlim K hK hKU s hs (η / 2) (half_pos hη)
  obtain ⟨δR, hδR, hR⟩ := originCircleRadialL2_uniform_mixed_covariance_approx
    P X Xc hX hc ρ hρ K hK (η / 2) (half_pos hη)
  refine ⟨min δC δR, lt_min hδC hδR, ?_⟩
  intro ε ε' hε hεδ hε' hε'δ x hx y hy hxy
  have hεR := le_min
    (hεδ.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hεδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε'R := le_min
    (hε'δ.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hε'δ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h1 := hC ε ε' hε (le_min
    (hεδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hεδ.trans ((min_le_right _ _).trans (min_le_right _ _)))) hε' (le_min
    (hε'δ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hε'δ.trans ((min_le_right _ _).trans (min_le_right _ _)))) x hx y hy hxy
  rw [originLateralCircleRegularization_gaussianCovariance P X Xc hX hc hm ρ hρ,
    originCircleLateralL2_covariance_expansion P X Xc hX hc ρ ρ hρ hρ x y _ _
      (originLateralChart_cutoff_lower ρ ε x (hKU hx) hε (hεR.trans (min_le_right _ _)))
      (originLateralChart_cutoff_lower ρ ε' y (hKU hy) hε' (hε'R.trans (min_le_right _ _))),
    ← gaussianCovariance_circleL2_eq P X Xc hX hc]
  have halg : ∀ a b c d e : ℝ, (a - b) - (c + (d - e)) = (a - (c + d)) - (b - e) :=
    by intros; ring
  rw [halg]
  exact (abs_sub _ _).trans_lt ((add_lt_add h1 (hR ε ε' hε hεR hε' hε'R x hx y hy)).trans_eq (add_halves η))

/-- The mixed fixed-coarse covariance limit of the lateral regularizer subtracts the
radial point/coarse covariance from the equator field's fixed-coarse kernel. -/
theorem originLateralCircleRegularization_fixedCoarseLimit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ coarseKernel : ℕ → ℂ → ℂ → ℝ,
      ∀ K, IsCompact K → K ⊆ originLateralChart ρ → ∀ k : ℕ,
        Real.exp (-k) ≤ min ρ 1 → ∀ η : ℝ, 0 < η →
          ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ min δ (min ρ 1) →
            ∀ x ∈ K, ∀ y ∈ K,
              |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
                  (fun ω => originLateralCircleRegularization Xc ρ ω (Real.exp (-(k : ℝ))) y) -
                coarseKernel k x y| < η := by
  obtain ⟨C, hlim⟩ := (isCircleAverage_admissible P X hX Xc hc
    _ (isOpen_originLateralChart ρ)).fixedCoarseLimit
  refine ⟨fun k x y => C k x y -
    covariance (circleAverageL2 hc (0, clampedLogRadius ρ x)) (originCircleRadialL2 hc ρ y k) P, ?_⟩
  intro K hK hKU k hk η hη
  obtain ⟨δC, hδC, hC⟩ := hlim K hK hKU k (hk.trans (min_le_right _ _))
    (η / 2) (half_pos hη)
  obtain ⟨L, hL, _, hcircle⟩ := originCircleRadialL2_point_uniform_bound P X Xc hX hc ρ hρ K hK
  obtain ⟨δR, hδR, hR⟩ := originCircleRadialL2_uniform_covariance_approx
    P X Xc hX hc ρ hρ K hK L hL (η / 2) (half_pos hη)
  refine ⟨min δC δR, lt_min hδC hδR, ?_⟩
  intro ε hε hεδ x hx y hy
  have h1 := hC ε hε (le_min
    (hεδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hεδ.trans ((min_le_right _ _).trans (min_le_right _ _)))) x hx y hy
  have h2 := hR ε hε (hεδ.trans ((min_le_left _ _).trans (min_le_right _ _))) x hx _ (by
    simpa only [one_div, Real.log_inv, Real.log_exp, neg_neg] using hcircle _ (Real.exp_pos _)
      (hk.trans (min_le_left _ _)) y hy)
  rw [originLateralCircleRegularization_gaussianCovariance P X Xc hX hc hm ρ hρ,
    originCircleLateralL2_covariance_expansion P X Xc hX hc ρ ρ hρ hρ x y _ _
      (originLateralChart_cutoff_lower ρ ε x (hKU hx) hε (hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))))
      (originLateralChart_cutoff_lower ρ (Real.exp (-(k : ℝ))) y (hKU hy)
        (Real.exp_pos _) (hk.trans (min_le_left _ _))),
    ← gaussianCovariance_circleL2_eq P X Xc hX hc]
  simp only [one_div, Real.log_inv, Real.log_exp, neg_neg] at h1 h2 ⊢
  have halg : ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) := by intros; ring
  rw [halg]
  exact (abs_sub _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves η))

/-- The actual clamped orthogonal circle regularizer is admissible on each local chart,
with the flat cylinder reference density in plane coordinates. -/
theorem originLateralCircleRegularization_admissible
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    IsAdmissibleLogRegularization P (originLateralChart ρ) originLateralPlaneDensity
      (min ρ 1) (originLateralCircleRegularization Xc ρ) := {
    measurableAtScale := originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ
    openChart := isOpen_originLateralChart ρ
    densityContinuous := (continuous_norm.continuousOn.rpow_const
      (fun x hx => Or.inl (norm_ne_zero_iff.mpr (originLateralChart_ne_zero ρ hρ x hx))))
    densityPositive := originLateralPlaneDensity_pos ρ hρ
    cutoffPositive := (lt_min hρ zero_lt_one)
    gaussian := fun n q _ => originLateralCircleRegularization_gaussian P X Xc hX hc hm ρ hρ n q
    covarianceBound := originLateralCircleRegularization_covarianceBound P X Xc hX hc hm ρ hρ
    coarseVarianceBound := originLateralCircleRegularization_coarseVarianceBound P X Xc hX hc hm ρ hρ
    coarseMixedBound := originLateralCircleRegularization_coarseMixedBound P X Xc hX hc hm ρ hρ
    offDiagonalLimit := originLateralCircleRegularization_offDiagonalLimit P X Xc hX hc hm ρ hρ
    fixedCoarseLimit := originLateralCircleRegularization_fixedCoarseLimit P X Xc hX hc hm ρ hρ }

/-- The clamped point kernel agrees with the actual radial covariance on the local chart,
and its diagonal is the Brownian radial variance `|log |x||`. -/
theorem clampedRadialPointCovariance_self
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (x : ℂ) (hx : ρ ≤ ‖x‖) :
    clampedRadialPointCovariance hc ρ x x = |Real.log ‖x‖| := by
  rw [clampedRadialPointCovariance, clampedLogRadius_eq ρ x hx,
    covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
    origin_circle_radial_covariance X Xc hX hc, originRadialCovariance, min_self, neg_neg]
  grind

/-- The radial cutoff variance converges uniformly on the local chart to the literal
Brownian variance. This is the deterministic correction in the polar Wick limit. -/
theorem originCircleRadialL2_uniform_variance_approx
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ originLateralChart ρ) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ min δ ρ → ∀ x ∈ K,
      |gaussianVariance P (originCircleRadialL2 hc ρ x (Real.log (1 / ε))) -
        (|Real.log ‖x‖|)| < η := by
  obtain ⟨δ, hδ, happrox⟩ := originCircleRadialL2_uniform_mixed_covariance_approx
    P X Xc hX hc ρ hρ K hK η hη
  refine ⟨δ, hδ, fun ε hε hεδ x hx => ?_⟩
  have h := happrox ε ε hε hεδ hε hεδ x hx x hx
  rw [clampedRadialPointCovariance_self P X Xc hX hc ρ x (by
    have hxU : 2 * ρ < ‖x‖ := hKU hx
    linarith only [hxU, hρ])] at h
  simpa only [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance,
    originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ, sub_zero] using h

/-- Start the local path at a scale whose Euclidean circle radius is below both the
clamping radius and one. -/
def originLateralCutoffBaseTime (ρ : ℝ) : ℝ := |Real.log ρ| + 1

/-- The base cutoff and every subsequent cutoff are in the allowed chart range. -/
theorem originLateralCutoffBaseTime_radius_le (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ≥0) :
    Real.exp (-(originLateralCutoffBaseTime ρ + t)) ≤ min ρ 1 := by
  apply le_min
  · refine le_of_le_of_eq ?_ (Real.exp_log hρ)
    apply Real.exp_le_exp.mpr
    have h := neg_abs_le (Real.log ρ)
    dsimp [originLateralCutoffBaseTime]
    linarith
  · apply Real.exp_le_one_iff.mpr
    dsimp [originLateralCutoffBaseTime]
    linarith only [abs_nonneg (Real.log ρ), t.coe_nonneg]

/-- The local cutoff path uses every chart center and all subsequent nonnegative times. -/
abbrev OriginLateralCutoffDomain (ρ : ℝ) := originLateralChart ρ × ℝ≥0

instance originLateralChart_locallyCompactSpace (ρ : ℝ) :
    LocallyCompactSpace (originLateralChart ρ) :=
  (isOpen_originLateralChart ρ).locallyCompactSpace

/-- Pack the whole local cutoff field as a continuous function on its locally compact
domain. On the common continuity event this agrees at every coordinate. -/
def originLateralCutoffPath
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) :
    C(OriginLateralCutoffDomain ρ, ℝ) :=
  ContinuousMap.mkD (fun p => clampedCircleLateralSample Xc ρ ω p.1.val
    (originLateralCutoffBaseTime ρ + (p.2 : ℝ))) 0

/-- One probability-one event identifies every coordinate of the packed cutoff path. -/
theorem originLateralCutoffPath_eval_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, ∀ p : OriginLateralCutoffDomain ρ,
      originLateralCutoffPath Xc ρ ω p = clampedCircleLateralSample Xc ρ ω p.1.val
        (originLateralCutoffBaseTime ρ + p.2) := by
  filter_upwards [hcont] with ω hω p
  apply ContinuousMap.mkD_apply_of_continuous
  exact (hω.sub (continuous_circleIntegral_of_continuous _
    (hω.comp (continuous_const.prodMk (continuous_clampedLogRadius ρ hρ))))).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.add (NNReal.continuous_coe.comp continuous_snd)))

/-- Dense coordinate evaluations give almost-everywhere measurability of the full local
cutoff path as a continuous-function-valued random variable. -/
theorem originLateralCutoffPath_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ) : AEMeasurable (originLateralCutoffPath Xc ρ) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (OriginLateralCutoffDomain ρ)
  let _ := hDc.to_subtype
  let E : C(OriginLateralCutoffDomain ρ, ℝ) → (D → ℝ) := fun f p => f p.val
  have hmE : Measurable E := Measurable.of_eval (ContinuousMap.measurable_eval ·.val)
  apply (hmE.measurableEmbedding (by
    intro f g hfg
    apply ContinuousMap.ext
    exact congrFun (hDd.denseRange_val.equalizer f.continuous g.continuous hfg))).aemeasurable_comp_iff.mp
  apply AEMeasurable.of_eval
  intro p
  have hEval : Measurable (fun ω => clampedCircleLateralSample Xc ρ ω p.val.1.val
      (originLateralCutoffBaseTime ρ + (p.val.2 : ℝ))) := by
    change Measurable ((fun q => clampedCircleLateralSample Xc ρ q.1 q.2.1 q.2.2) ∘
      fun ω => (ω, (p.val.1.val, originLateralCutoffBaseTime ρ + p.val.2)))
    exact (measurable_clampedCircleLateralSample Xc hm ρ hρ).comp
      (measurable_id.prodMk measurable_const)
  exact hEval.aemeasurable.congr ((originLateralCutoffPath_eval_ae P Xc hcont ρ hρ).mono
    (fun ω hω => (hω p.val).symm))

/-- Every path coordinate is a valid local chart cutoff. -/
def originLateralChartCutoffOfDomain (ρ : ℝ) (hρ : 0 < ρ)
    (p : OriginLateralCutoffDomain ρ) : OriginLateralChartCutoff ρ :=
  ⟨(Real.exp (-(originLateralCutoffBaseTime ρ + (p.2 : ℝ))), p.1.val),
    Real.exp_pos _, originLateralCutoffBaseTime_radius_le ρ hρ p.2, p.1.property⟩

/-- The entire continuous cutoff path is independent of the full radial Brownian path.
This makes continuous spatial integrals measurable functionals of independent carriers. -/
theorem originRadialPath_lateralCutoffPath_indepFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    IndepFun (originRadialPath Xc) (originLateralCutoffPath Xc ρ) P := by
  /- The entire local chart cutoff family is independent of the full continuous radial
path. All spatial points and allowed radii occur in the right-hand coordinate family. -/
  have originRadialPath_lateralChartCutoffs_indepFun :
      IndepFun (originRadialPath Xc)
        (fun ω => fun p : OriginLateralChartCutoff ρ =>
          originLateralCircleRegularization Xc ρ ω p.val.1 p.val.2) P := by
    apply ((originRadialPath_circleLateralCutoff_indepFun P X Xc hX hc hm hcont).comp
      measurable_id (Measurable.of_eval (fun p => measurable_pi_apply (originCircleCutoffOfChart ρ hρ p)))).congr EventuallyEq.rfl
    exact ae_of_all P fun ω => funext fun p =>
      (originLateralCircleRegularization_eq_cutoff Xc ρ hρ p ω).symm
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (OriginLateralCutoffDomain ρ)
  let _ := hDc.to_subtype
  let E : C(OriginLateralCutoffDomain ρ, ℝ) → (D → ℝ) := fun f p => f p.val
  have hmE : Measurable E := Measurable.of_eval (ContinuousMap.measurable_eval ·.val)
  let restrict : (OriginLateralChartCutoff ρ → ℝ) → (D → ℝ) :=
    fun f p => f (originLateralChartCutoffOfDomain ρ hρ p.val)
  have heq : (fun ω => restrict (fun p =>
      originLateralCircleRegularization Xc ρ ω p.val.1 p.val.2)) =ᵐ[P]
      E ∘ originLateralCutoffPath Xc ρ := by
    filter_upwards [originLateralCutoffPath_eval_ae P Xc hcont ρ hρ] with ω hω
    funext p
    change originLateralCircleRegularization Xc ρ ω
      (Real.exp (-(originLateralCutoffBaseTime ρ + p.val.2))) p.val.1.val =
        originLateralCutoffPath Xc ρ ω p.val
    exact hω p.val ▸ originLateralCircleRegularization_exp_neg Xc ρ _ ω _
  have hi' := ((originRadialPath_lateralChartCutoffs_indepFun).comp
    measurable_id (Measurable.of_eval (fun p => measurable_pi_apply _))).congr EventuallyEq.rfl heq
  dsimp [Function.comp] at hi'
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp, (hmE.measurableEmbedding (by
    intro f g hfg
    apply ContinuousMap.ext
    exact congrFun (hDd.denseRange_val.equalizer f.continuous g.continuous hfg))).comap_eq] at hi'
  exact (IndepFun_iff_Indep _ _ P).2 hi'

end DOZZ.Proofs

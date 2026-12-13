/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import BergmanWeakType.Definitions
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Action

/-! # Disk area, integration and tests of weak type -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Metric Filter
open scoped Topology ENNReal
namespace BergmanWeakType

/-- Apply the one-variable chain and arithmetic rules and leave a scalar identity. -/
macro "differentiate" hs:(ppSpace colGt ident)* : tactic => `(tactic|
  (apply HasDerivAt.congr_deriv
   · repeat' first
       | assumption
       | apply_assumption only [hasDerivAt_const,hasDerivAt_id',hasDerivAt_sin,hasDerivAt_cos,
          HasDerivAt.fun_pow,HasDerivAt.sqrt,HasDerivAt.rpow_const,HasDerivAt.div_const,HasDerivAt.fun_div,
          HasDerivAt.fun_sub,HasDerivAt.fun_mul,HasDerivAt.fun_add, $[$hs:ident],*]
       | left; assumption | positivity))

@[simp] theorem mem_disk_iff {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk]

theorem ae_disk : ∀ᵐ z ∂diskArea, z ∈ disk := ae_restrict_mem measurableSet_ball

theorem ae_weight α : ∀ᵐ z ∂weightedArea α, z ∈ disk :=
  (withDensity_absolutelyContinuous diskArea _).ae_le ae_disk

@[simp] theorem weight_zero : weightedArea 0 = diskArea := by simp [weightedArea]

/-- Normalized angular measure. -/
def angle : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioo (-π) π)

theorem angular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) r :
    ∫ θ, f (circleMap 0 r θ) ∂angle = circleAverage f 0 r := by
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap 0 r θ)),
    zero_add, show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    integral_Ioc_eq_integral_Ioo, angle, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

instance : IsProbabilityMeasure angle where
  measure_univ := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    simpa [Measure.real, circleAverage_const] using angular (fun _ ↦ (1:ℝ)) 1

abbrev U := Ioo (0 : ℝ) 1
abbrev V := Ico (0 : ℝ) 1

theorem subV : U ⊆ V := Ioo_subset_Ico_self

/-- Exterior mass as a function of radius, and its inverse. -/
def tail (α r : ℝ) := (1 - r ^ 2) ^ (α + 1)
def radius (α y : ℝ) := √(1 - y ^ (α + 1)⁻¹)

variable {α x y r : ℝ}

theorem unit_sq (hr : r ∈ V) : 0 < 1 - r ^ 2 := by simp; grind

theorem radius_tail (hα : -1 < α) (hr : r ∈ V) : radius α (tail α r) = r := by
  rw [radius, tail, rpow_rpow_inv (unit_sq hr).le (by linarith), sub_sub_cancel, sqrt_sq hr.1]

theorem radius_mem α (hy : 0 < y) : radius α y ∈ V :=
  by simp [V, radius, sqrt_lt' one_pos]; positivity

theorem radius_spec (hα : -1 < α) (hy : y ∈ U) :
    radius α y ∈ U ∧ tail α (radius α y) = y := by
  have h : 0 < 1 - y ^ (α + 1)⁻¹ := sub_pos.mpr (rpow_lt_one hy.1.le hy.2 (inv_pos.mpr (by linarith)))
  exact ⟨⟨sqrt_pos.mpr h, (radius_mem α hy.1).2⟩,
    by simp [radius, tail, sq_sqrt h.le, rpow_inv_rpow hy.1.le (show α+1 ≠ 0 by linarith)]⟩

theorem radius_anti (hα : -1 < α) (hx : 0 < x) (hxy : x ≤ y) :
    radius α y ≤ radius α x := by
  unfold radius; gcongr; simp; grind

def polar α (p : ℝ × ℝ) := circleMap 0 (radius α p.1) p.2

@[fun_prop] theorem polar_meas α : Measurable (polar α) := by
  unfold polar radius; fun_prop

def outer R := {w : ℂ | ‖w‖ ∈ Ico R 1}

theorem meas_outer R : MeasurableSet (outer R) := measurable_norm measurableSet_Ico

/-- One polar change of variables, including exterior annuli for testing sharpness. -/
theorem annulus (hα : -1 < α) {R} (hR : R ∈ V) : (weightedArea α).restrict (outer R) =
    ((volume.restrict (Ioo 0 (tail α R))).prod angle).map (polar α) := by
  have hs : StrictAntiOn (tail α) (Icc R 1) := by
    intro x hx y hy h
    unfold tail; gcongr <;> nlinarith [hR.1, hx.1, hy.2]
  have him : tail α '' Ico R 1 = Ioc 0 (tail α R) := by
    rw [ContinuousOn.image_Ico_of_strictAntiOn hR.2.le _ hs]
    · simp [tail, zero_rpow (show α+1 ≠ 0 by linarith)]
    unfold tail; fun_prop (disch := grind)
  have hd (x) (hx : x ∈ Ico R 1) : HasDerivWithinAt (tail α)
      (-(2 * x * ((α + 1) * (1 - x ^ 2) ^ α))) (Ico R 1) x := by
    have := (unit_sq ⟨hR.1.trans hx.1,hx.2⟩).ne'
    apply HasDerivAt.hasDerivWithinAt
    unfold tail; differentiate; ring_nf
  have h := meas_outer R
  apply Measure.ext_of_lintegral
  intro f hf
  rw [weightedArea, restrict_withDensity h, diskArea,
    Measure.restrict_restrict_of_subset (show outer R ⊆ disk from fun _ hz ↦ mem_disk_iff.mpr hz.2),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    area, Measure.restrict_smul, lintegral_smul_measure, ← lintegral_indicator h,
    ← Complex.lintegral_comp_polarCoord_symm, lintegral_map hf (polar_meas α),
    Measure.volume_eq_prod, lintegral_prod _ (by fun_prop),
    polarCoord_target, setLIntegral_prod _ (by
      simp only [Complex.polarCoord_symm_apply]; fun_prop)]
  conv_rhs => rw [restrict_Ioo_eq_restrict_Ioc, ← him,
    lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ico hd
      (hs.antitoneOn.mono Ico_subset_Icc_self)]
  rw [smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    restrict_Ioi_eq_restrict_Ici,
    ← inter_eq_left.mpr (show Ico R 1 ⊆ Ici 0 from fun _ hx ↦ hR.1.trans hx.1),
    ← setLIntegral_indicator measurableSet_Ico]
  apply setLIntegral_congr_fun measurableSet_Ici
  intro x hx
  change 0 ≤ x at hx
  have hn (t) : ‖Complex.polarCoord.symm (x,t)‖ = x := by simp_all
  simp only [Set.indicator, outer, mem_ofPred_eq, hn, Pi.mul_apply]
  split_ifs with h
  · rw [angle, lintegral_smul_measure]
    simp only [smul_eq_mul, polar, radius_tail hα ⟨hx,h.2⟩]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, zero_add,
      Complex.ofReal_cos, Complex.ofReal_sin, ← mul_assoc]
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul']
    congr 2
    ring
  · simp

theorem polar_measure (hα : -1 < α) : weightedArea α =
    ((volume.restrict U).prod angle).map (polar α) := by
  simpa [tail, show outer 0 = disk by ext; simp [outer],
    Measure.restrict_eq_self_of_ae_mem (ae_weight α)] using annulus hα (show 0 ∈ V by simp)

theorem probability (hα : -1 < α) : IsProbabilityMeasure (weightedArea α) := by
  constructor
  simp [polar_measure hα, Measure.map_apply (polar_meas α), Measure.prod_apply]

instance : IsProbabilityMeasure diskArea := weight_zero ▸ probability (α := 0) (by simp)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

theorem integral_polar (hα : -1 < α) (hf : Integrable f (weightedArea α)) :
    ∫ z, f z ∂weightedArea α = ∫ y in U, circleAverage f 0 (radius α y) := by
  rw [polar_measure hα] at hf ⊢
  erw [integral_map (polar_meas α).aemeasurable hf.aestronglyMeasurable,
    integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable (polar_meas α).aemeasurable).mp hf)]
  simp [polar, angular]

/-- At zero weight the squared radius itself is uniform. -/
theorem integral_disk (g : ℝ → E) (hf : Integrable f diskArea)
    (h : ∀ r ∈ U, circleAverage f 0 r = g (r^2)) :
    ∫ z, f z ∂diskArea = ∫ s in (0:ℝ)..1, g s := by
  rw [← weight_zero] at hf ⊢
  rw [integral_polar (by simp) hf, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  convert intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1) 1 using 1
  swap; · simp
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro y hy
  simpa [radius,sq_sqrt (sub_nonneg.mpr hy.2.le)] using h (radius 0 y) (radius_spec (by simp) hy).1

end

/-! ## Integration with a compact set of sources -/

section Compact
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [TopologicalSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
  {K : Set X} {S : Set Y} {F G : Y × X → ℝ} (hK : IsCompact K) (hμ : ∀ᵐ w ∂μ, w ∈ K)

include hK hμ

theorem slice_int {E : Type*} [NormedAddCommGroup E] {F : Y × X → E}
    (hc : ContinuousOn F (S ×ˢ K)) {y} (hy : y ∈ S) :
    Integrable (fun w ↦ F (y,w)) μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact ContinuousOn.integrableOn_compact hK (hc.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hw ↦ ⟨hy,hw⟩)

theorem cont_int [LocallyCompactSpace Y] [FirstCountableTopology Y]
    (hS : IsLocallyClosed S) (hc : ContinuousOn F (S ×ˢ K)) :
    ContinuousOn (fun y ↦ ∫ w, F (y,w) ∂μ) S := by
  have := hS.locallyCompactSpace
  have := isCompact_iff_compactSpace.mp hK
  rw [continuousOn_iff_continuous_domRestrict,← Measure.restrict_eq_self_of_ae_mem hμ]
  conv => arg 1; ext; dsimp; rw [← integral_subtype_comap hK.isClosed.measurableSet, ← setIntegral_univ]
  apply continuous_parametric_integral_of_continuous _ isCompact_univ
  apply hc.comp_continuous
  · fun_prop
  simp

/-- Differentiate a mixture along a continuous path, locally in the path parameter. -/
theorem diff_int {x : ℝ} {γ : ℝ → Y} (hγ : Continuous γ) (hx : S ∈ 𝓝 (γ x))
    ⦃F G : Y × X → ℝ⦄ (hf : ContinuousOn F (S ×ˢ K)) (hg : ContinuousOn G (S ×ˢ K))
    (hd : ∀ u, γ u ∈ S → ∀ w ∈ K, HasDerivAt (fun t ↦ F (γ t,w)) (G (γ u,w)) u) :
    HasDerivAt (fun t ↦ ∫ w, F (γ t,w) ∂μ) (∫ w, G (γ x,w) ∂μ) x := by
  obtain ⟨L, hn, hs, hl⟩ := local_compact_nhds (hγ.continuousAt.preimage_mem_nhds hx)
  obtain ⟨M, hm⟩ := ((hl.image hγ).prod hK).exists_bound_of_continuousOn
    (hg.mono (prod_mono (image_subset_iff.mpr hs) Subset.rfl))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (mem_of_superset hn fun u hu ↦ (slice_int hK hμ hf (hs hu)).1)
    (slice_int hK hμ hf (mem_of_mem_nhds hx)) (slice_int hK hμ hg (mem_of_mem_nhds hx)).1
    (hμ.mono fun w hw u hu ↦ hm _ ⟨mem_image_of_mem _ hu,hw⟩)
    (integrable_const M) (hμ.mono fun w hw u hu ↦ hd u (hs hu) w hw)).2

end Compact

/-! ## Lower bounds from indicators and concentration at any point of the closed disk -/

variable {t : ℝ} {μ : Measure ℂ} {T : (ℂ → ℂ) → ℂ → ℝ≥0∞} {E : Set ℂ}

/-- Test on indicators; the test set may depend on how close we are to the limiting level. -/
theorem indicator_test [IsFiniteMeasure μ] (ht : 0 < t)
    (h : ∀ s ∈ Ioo 0 t, ∃ A : Set ℂ, MeasurableSet A ∧ 0 < μ A ∧
      ∀ z ∈ E, ENNReal.ofReal (s * μ.real A) < T (A.indicator 1) z) :
    ENNReal.ofReal t * μ E ≤ weakTypeConstant μ T := by
  apply le_of_tendsto ((ENNReal.continuous_mul_const (measure_ne_top μ E)).comp
    ENNReal.continuous_ofReal |>.continuousWithinAt (s := Iio t))
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  obtain ⟨A, hA, hpos, hsub⟩ := h s hs
  apply le_sInf
  intro C hC
  have hi := hC (A.indicator 1) ((integrable_const _).indicator hA) _
    (mul_pos hs.1 (ENNReal.toReal_pos hpos.ne' (measure_ne_top μ A)))
  have hle := (mul_le_mul_right (measure_mono (show E ⊆ _ from hsub)) _).trans hi
  simpa [enorm_indicator_eq_indicator_enorm, hA, ENNReal.ofReal_mul hs.1.le,
    mul_right_comm _ (μ A), ENNReal.mul_le_mul_iff_left hpos.ne'
      (measure_ne_top μ A)] using hle

instance : area.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume (by positivity) ENNReal.ofReal_ne_top

theorem denom_slit {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ closedBall 0 1) :
    1 - z * star w ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg, norm_mul, norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hw)).trans_lt (mem_disk_iff.mp hz)

@[simp] theorem norm_weightedKernel α z w :
    ‖weightedKernel α z w‖ = ‖1 - z * star w‖ ^ (-(α + 2)) := by
  simpa [weightedKernel] using Complex.norm_cpow_real (1 - z * star w) (-(α + 2))

/-- Use compact subsets of the level set, so that the source itself can be on the
boundary. This covers both the constant column at zero and boundary concentration. -/
theorem column_test (hα : -1 < α) {a : ℂ} (ha : a ∈ closedBall 0 1) (ht : 0 < t)
    (hE : IsOpen E) (hd : E ⊆ disk) (hK : ∀ z ∈ E, t ≤ ‖weightedKernel α z a‖) :
    ENNReal.ofReal t * weightedArea α E ≤
      weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) := by
  let := probability hα
  rw [hE.measure_eq_iSup_isCompact]
  simp [ENNReal.mul_iSup]
  intro K hsub hcomp
  apply indicator_test ht
  intro s hs
  have hc : ContinuousOn (fun p : ℂ × ℂ ↦ weightedKernel α p.1 p.2) (K ×ˢ closedBall 0 1) :=
    ContinuousOn.cpow_const (by fun_prop) fun _ hp ↦ denom_slit (hd (hsub hp.1)) hp.2
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((hcomp.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous hc)
    _ (half_pos (sub_pos.mpr hs.2))
  let A := ball a δ ∩ disk
  have hm : MeasurableSet A := measurableSet_ball.inter measurableSet_ball
  have hp : 0 < weightedArea α A := by
    rw [weightedArea, withDensity_apply _ hm, setLIntegral_pos_iff (by fun_prop), inter_eq_right.mpr ?_,
      diskArea, Measure.restrict_eq_self _ (inter_subset_right : A ⊆ disk)]
    · rw [← closure_ball _ one_ne_zero] at ha
      exact (isOpen_ball.inter isOpen_ball).measure_pos area
        (_root_.mem_closure_iff.mp ha _ isOpen_ball (mem_ball_self hδ))
    intro w hw
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by linarith)
      (Real.rpow_pos_of_pos (unit_sq ⟨norm_nonneg w, mem_disk_iff.mp hw.2⟩) _))).ne'
  refine ⟨A, hm, hp, fun z hz ↦ ?_⟩
  have hm' := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  let g := weightedKernel α z
  have hi := slice_int (isCompact_closedBall ..)
    ((ae_restrict_mem (μ := weightedArea α) hm).mono fun _ h ↦ ball_subset_closedBall h.2) hc hz
  have h := (convex_closedBall (g a) ((t-s)/2)).set_average_mem isClosed_closedBall
    hp.ne' (measure_ne_top _ _) ((ae_restrict_mem hm).mono fun w hw ↦
      (hu (z,w) ⟨hz,ball_subset_closedBall hw.2⟩ (z,a) ⟨hz,ha⟩
        (by rw [dist_prod_same_left]; exact hw.1)).le) hi
  simp [weightedProjection, ← ofReal_norm, ← indicator_mul_right,
    integral_indicator hm]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_pos hs.1 hm').le).mpr
  rw [← measure_smul_setAverage g (measure_ne_top _ _), norm_smul, Measure.real, Real.norm_of_nonneg hm'.le,
    mul_comm s, mul_lt_mul_iff_right₀ hm']
  linarith [hK z (hsub hz), hs.2, (norm_sub_norm_le _ _).trans (mem_closedBall_iff_norm'.mp h)]

theorem one_le_weightedProjection_constant (α : ℝ) (hα : -1 < α) :
    1 ≤ weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) := by
  let := probability hα
  have hD := (mem_ae_iff_prob_eq_one measurableSet_ball).mp (ae_weight α)
  simpa [hD] using column_test hα (a := 0) (by simp) one_pos isOpen_ball Subset.rfl (by simp)

/-! ## Dilation of area -/

variable (a : ℂ) {R : ℝ} (hR : 0 < R)

def affine := (Homeomorph.smulOfNeZero (-R) (neg_ne_zero.mpr hR.ne')).trans (Homeomorph.addLeft a)

theorem affine_bij : BijOn (affine a hR) disk (ball a R) := by
  convert (affine a hR).toEquiv.bijOn_image using 1
  erw [image_comp (a + ·) ((-R) • ·), smul_image_ball (neg_ne_zero.mpr hR.ne')]
  simp [abs_of_pos hR]

theorem affine_area : area.restrict (ball a R) = ENNReal.ofReal (R ^ 2) • diskArea.map (affine a hR) := by
  ext s hs
  rw [Measure.restrict_apply hs, ← (affine_bij a hR).image_eq, ← image_preimage_inter, Measure.smul_apply,
    Measure.map_apply (affine a hR).measurable hs, diskArea,
    Measure.restrict_apply ((affine a hR).measurable hs)]
  erw [image_comp (a + ·) ((-R) • ·), image_smul]
  simp

end BergmanWeakType

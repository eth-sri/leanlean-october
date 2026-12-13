/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import BergmanWeakType.Definitions
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Weighted and unweighted Bergman weak type constants on the unit disk -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric Real
open scoped Topology ENNReal

namespace BergmanWeakType

/-! ### Measure normalization, kernel bounds, and polar coordinates -/

private theorem ofReal_inv_pi_mul_pi (x : ℝ≥0∞) :
    ENNReal.ofReal π⁻¹ * (x * ↑NNReal.pi) = x := by
  rw [ENNReal.ofReal_inv_of_pos pi_pos, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal,
    mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero) ENNReal.coe_ne_top, mul_one]

private theorem area_ball (c : ℂ) (r : ℝ) : area (ball c r) = ENNReal.ofReal r ^ 2 := by
  rw [area, Measure.smul_apply, smul_eq_mul, Complex.volume_ball, ofReal_inv_pi_mul_pi]

theorem measurableSet_disk : MeasurableSet disk := isOpen_ball.measurableSet

instance diskArea_isProbabilityMeasure : IsProbabilityMeasure diskArea where
  measure_univ := by simpa [diskArea, disk] using area_ball 0 1

theorem ae_mem_disk : ∀ᵐ z ∂diskArea, z ∈ disk := ae_restrict_mem measurableSet_disk

private theorem ae_mem_disk_weightedArea (α : ℝ) : ∀ᵐ z ∂weightedArea α, z ∈ disk :=
  (withDensity_absolutelyContinuous diskArea _).ae_le ae_mem_disk

private theorem weightedArea_Ioi_norm {α r : ℝ} (hα : -1 < α) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    weightedArea α {z : ℂ | r < ‖z‖} = ENNReal.ofReal ((1 - r ^ 2) ^ (α + 1)) := by
  have hmap : diskArea.map (fun z : ℂ ↦ ‖z‖ ^ 2) = volume.restrict (Icc (0 : ℝ) 1) := by
    have hda : diskArea = area.restrict (closedBall 0 1) :=
      Measure.restrict_congr_set <| by
        simp [ae_eq_set, disk, sdiff_eq_empty.mpr ball_subset_closedBall, area, Measure.addHaar_sphere]
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    rw [Measure.map_apply (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2) measurableSet_Iic,
      Measure.restrict_apply measurableSet_Iic]
    by_cases ht : 0 ≤ t
    · rw [hda, Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)),
        show (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Iic t ∩ closedBall 0 1 = closedBall 0 (√(min t 1)) from ext fun z ↦ by
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_closedBall, dist_zero_right,
            le_sqrt (norm_nonneg z) (le_min ht zero_le_one), le_min_iff,
            sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg z)],
        area, Measure.smul_apply, smul_eq_mul, Complex.volume_closedBall, ofReal_inv_pi_mul_pi,
        ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (le_min ht zero_le_one),
        show Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min t 1) from ext fun _ ↦ by
          simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto, volume_Icc, sub_zero]
    · rw [show (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Iic t = ∅ from ext fun z ↦ by simp; linarith [sq_nonneg ‖z‖],
        show Iic t ∩ Icc (0 : ℝ) 1 = ∅ from ext fun _ ↦ by simp; intro h1 h2; linarith, measure_empty, measure_empty]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  rw [show {z : ℂ | r < ‖z‖} = (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Ioi (r ^ 2) from
        ext fun z ↦ (sq_lt_sq₀ hr (norm_nonneg z)).symm,
    weightedArea, withDensity_apply _ (measurableSet_Ioi.preimage (by fun_prop)),
    ← setLIntegral_map (f := fun u : ℝ ↦ ENNReal.ofReal ((α + 1) * (1 - u) ^ α))
      measurableSet_Ioi (by fun_prop) (by fun_prop),
    hmap, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi (r ^ 2) ∩ Icc (0 : ℝ) 1 = Ioc (r ^ 2) 1 from ext fun _ ↦
      ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (sq_nonneg r).trans h1.le, h2⟩⟩]
  have hf : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ α) volume (r ^ 2) 1 := by
    convert! ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - r ^ 2) hα).comp_sub_left 1).symm using 1 <;> ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.const_mul (α + 1)).1
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦
        mul_nonneg (by linarith) (rpow_nonneg (sub_nonneg.mpr hu.2) _)),
    ← intervalIntegral.integral_of_le hr2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ α) 1, sub_self,
    integral_rpow (.inl hα), zero_rpow (by linarith : α + 1 ≠ 0), sub_zero,
    mul_div_cancel₀ _ (by linarith : α + 1 ≠ 0)]

private theorem weightedArea_isProbabilityMeasure (α : ℝ) (hα : -1 < α) :
    IsProbabilityMeasure (weightedArea α) := ⟨by
  have h0 : weightedArea α ({0} : Set ℂ) = 0 :=
    withDensity_absolutelyContinuous diskArea _ (Measure.restrict_le_self.absolutelyContinuous (by simp [area]))
  have heq : weightedArea α {z : ℂ | (0 : ℝ) < ‖z‖} = weightedArea α univ :=
    measure_congr (ae_eq_univ.mpr (by simpa [show {z : ℂ | (0 : ℝ) < ‖z‖}ᶜ = {0} by ext; simp] using h0))
  simpa using heq.symm.trans (weightedArea_Ioi_norm hα le_rfl zero_le_one)⟩

@[simp] theorem mem_disk_iff (z : ℂ) : z ∈ disk ↔ ‖z‖ < 1 := by
  simp [disk, mem_ball, dist_zero_right]

theorem kernel_denominator_norm_lower (z : ℂ) {w : ℂ} (hw : w ∈ disk) :
    1 - ‖z‖ ≤ ‖1 - z * star w‖ := by
  have hmul : ‖z * star w‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg z) ((mem_disk_iff w).mp hw).le
  have := norm_sub_norm_le (1 : ℂ) (z * star w); rw [norm_one] at this; linarith

@[simp] private theorem norm_weightedKernel (α : ℝ) (z w : ℂ) :
    ‖weightedKernel α z w‖ = ‖1 - z * star w‖ ^ (-(α + 2)) := by
  simpa [weightedKernel] using Complex.norm_cpow_real (1 - z * star w) (-(α + 2))

@[simp] theorem weightedKernel_zero (z w : ℂ) : weightedKernel 0 z w = kernel z w := by
  simp [weightedKernel, kernel, Complex.cpow_neg, ← inv_pow]

@[simp] theorem weightedArea_zero : weightedArea 0 = diskArea := by simp [weightedArea]

@[simp] theorem weightedProjection_zero : weightedProjection 0 = projection :=
  funext fun _ ↦ funext fun _ ↦ by simp [weightedProjection, projection]

@[simp] theorem weightedPositiveProjection_zero : weightedPositiveProjection 0 = positiveProjection :=
  funext fun _ ↦ funext fun _ ↦ by simp [weightedPositiveProjection, positiveProjection]

@[simp] private theorem gammaConstant_zero : gammaConstant 0 = 1 := by simp [gammaConstant]

private theorem gammaConstant_pos {α : ℝ} (hα : -1 < α) : 0 < gammaConstant α :=
  div_pos (Gamma_pos_of_pos (by linarith)) (sq_pos_of_pos (Gamma_pos_of_pos (by linarith)))

theorem continuousOn_weightedKernel (α : ℝ) {z : ℂ} (hz : z ∈ disk) :
    ContinuousOn (weightedKernel α z) disk :=
  (continuous_const.sub (continuous_const.mul continuous_star)).continuousOn.cpow_const fun w hw ↦
    Complex.mem_slitPlane_iff.mpr <| .inl <| by
      have hmul : ‖z * star w‖ < 1 := by
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_right (norm_nonneg z) ((mem_disk_iff w).mp hw).le).trans_lt ((mem_disk_iff z).mp hz)
      change 0 < (1 - z * star w).re
      simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr ((Complex.re_le_norm _).trans_lt hmul)

theorem integrable_weightedKernel_mul {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : Integrable f (weightedArea α)) {z : ℂ} (hz : z ∈ disk) :
    Integrable (fun w ↦ weightedKernel α z w * f w) (weightedArea α) :=
  hf.bdd_mul
    (((continuousOn_weightedKernel α hz).aestronglyMeasurable (μ := area) measurableSet_disk).mono_ac
      (withDensity_absolutelyContinuous diskArea _))
    ((ae_mem_disk_weightedArea α).mono fun _ hw ↦ by
      rw [norm_weightedKernel]
      exact rpow_le_rpow_of_nonpos (sub_pos.mpr ((mem_disk_iff z).mp hz))
        (kernel_denominator_norm_lower z hw) (by linarith))

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_diskArea_eq_circleAverage [CompleteSpace E] {f : ℂ → E}
    (hf : Integrable f diskArea) :
    ∫ z, f z ∂diskArea = ∫ r in Ioo (0 : ℝ) 1, (2 * r) • circleAverage f 0 r := by
  have hreal : Integrable ((disk.indicator f) ∘ Complex.measurableEquivRealProd.symm) :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable <|
      (integrable_indicator_iff measurableSet_disk).mpr <| by
        simpa only [IntegrableOn, diskArea, area, Measure.restrict_smul,
          integrable_smul_measure (by positivity : ENNReal.ofReal π⁻¹ ≠ 0) ENNReal.ofReal_ne_top] using hf
  have hpolar : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • disk.indicator f (Complex.polarCoord.symm p))
      polarCoord.target := by
    have hs := hreal.integrableOn (s := polarCoord.source)
    rw [← polarCoord.symm_image_target_eq_source] at hs
    refine ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      polarCoord.open_target.measurableSet (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn _).mp hs).congr ?_
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    simp only [det_fderivPolarCoordSymm, Function.comp_apply,
      Complex.measurableEquivRealProd_symm_polarCoord_symm_apply, abs_of_pos (show 0 < p.1 from hp.1)]
  have hdisk : ∫ z in disk, f z =
      ∫ r in Ioo (0 : ℝ) 1, r • ∫ θ in Ioo (-π) π, f (Complex.polarCoord.symm (r, θ)) := by
    rw [← integral_indicator measurableSet_disk, ← Complex.integral_comp_polarCoord_symm]
    change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • disk.indicator f (Complex.polarCoord.symm p)) = _
    rw [Measure.volume_eq_prod, setIntegral_prod _ hpolar,
      show Ioo (0 : ℝ) 1 = Ioi 0 ∩ Iio 1 by ext; simp, ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_
    by_cases hr1 : r ∈ Iio (1 : ℝ)
    · rw [indicator_of_mem hr1, ← integral_smul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [indicator_of_mem (by simpa [disk, abs_of_pos hr0] using hr1)]
    · rw [indicator_of_notMem hr1]
      exact integral_eq_zero_of_ae <| .of_forall fun _ ↦ by
        simp [disk, abs_of_pos hr0, show ¬r < 1 from hr1]
  have hang (r : ℝ) : (∫ θ in Ioo (-π) π, f (Complex.polarCoord.symm (r, θ))) =
      (2 * π) • circleAverage f 0 r := by
    rw [circleAverage_eq_integral_add (-π),
      intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap 0 r θ)) (-π), zero_add,
      show 2 * π + -π = π by ring, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
      intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
    congr 1; funext θ; congr 1; simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  rw [diskArea, area, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π⁻¹), hdisk, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by rw [hang, smul_smul, smul_smul]; congr 1; field_simp

private theorem weightedDensity_nonneg_ae {α : ℝ} (hα : -1 < α) :
    ∀ᵐ z ∂diskArea, 0 ≤ (α + 1) * (1 - ‖z‖ ^ 2) ^ α :=
  ae_mem_disk.mono fun z hz ↦ mul_nonneg (by linarith) <|
    rpow_nonneg (by have : ‖z‖ < 1 := (mem_disk_iff z).mp hz; nlinarith [norm_nonneg z]) _

private theorem integral_weightedArea_eq_diskArea [CompleteSpace E] {α : ℝ} (hα : -1 < α) (f : ℂ → E) :
    ∫ z, f z ∂weightedArea α = ∫ z, ((α + 1) * (1 - ‖z‖ ^ 2) ^ α) • f z ∂diskArea := by
  rw [weightedArea, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae <| (weightedDensity_nonneg_ae hα).mono fun _ hz ↦ by simp only [ENNReal.toReal_ofReal hz]

end Polar

/-! ### Beta and sine-power integrals -/

private theorem integral_sin_rpow {α : ℝ} (hα : -1 < α) :
    (∫ x in (0 : ℝ)..π, sin x ^ α) = π / 2 ^ α * gammaConstant α := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := π) (f := fun x ↦ (1 - cos x) / 2) (f' := fun x ↦ sin x / 2)
    (g := fun t ↦ (t * (1 - t)) ^ ((α - 1) / 2)) (by fun_prop)
    (fun x _ ↦ by convert (((hasDerivAt_cos x).const_sub 1).div_const 2) using 1; ring)
    (fun x hx ↦ by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le] at hx
      exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) two_pos.le)
  simp only [cos_zero, sub_self, zero_div, cos_pi, sub_neg_eq_add, show (1 + 1 : ℝ) / 2 = 1 by norm_num,
    Function.comp_def] at hsub
  have heq : (∫ x in (0 : ℝ)..π, ((1 - cos x) / 2 * (1 - (1 - cos x) / 2)) ^ ((α - 1) / 2) * (sin x / 2)) =
      (2 ^ α)⁻¹ * ∫ x in (0 : ℝ)..π, sin x ^ α := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le pi_pos.le fun x hx ↦ ?_
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
    rw [show (1 - cos x) / 2 * (1 - (1 - cos x) / 2) = (sin x / 2) ^ 2 by nlinarith [sin_sq_add_cos_sq x],
      ← rpow_natCast_mul (div_nonneg hs.le two_pos.le) 2,
      show (2 : ℕ) * ((α - 1) / 2) = α - 1 by push_cast; ring,
      rpow_sub_one (div_pos hs two_pos).ne', div_mul_cancel₀ _ (div_pos hs two_pos).ne',
      div_rpow hs.le two_pos.le, div_eq_inv_mul]
  have hbeta : (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ ((α - 1) / 2)) =
      Gamma ((α + 1) / 2) ^ 2 / Gamma (α + 1) := by
    apply Complex.ofReal_injective; rw [← intervalIntegral.integral_ofReal]
    have hbi : (∫ t in (0 : ℝ)..1, (((t * (1 - t)) ^ ((α - 1) / 2) : ℝ) : ℂ)) =
        Complex.betaIntegral (((α + 1) / 2 : ℝ) : ℂ) (((α + 1) / 2 : ℝ) : ℂ) :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ by
        simp only [mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le), Complex.ofReal_mul,
          Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),
          Complex.ofReal_sub, Complex.ofReal_one,
          show (((α + 1) / 2 : ℝ) : ℂ) - 1 = (((α - 1) / 2 : ℝ) : ℂ) by push_cast; ring]
    rw [hbi, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith),
      ← Complex.ofReal_add, show (α + 1) / 2 + (α + 1) / 2 = α + 1 by ring]
    simp only [Complex.Gamma_ofReal]; push_cast; ring
  have h2 : (2 : ℝ) ^ α ≠ 0 := (rpow_pos_of_pos two_pos α).ne'
  have hGa : Gamma (α + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hGb : Gamma (1 + α / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hG := Gamma_mul_Gamma_add_half ((α + 1) / 2)
  rw [show (α + 1) / 2 + 1 / 2 = 1 + α / 2 by ring, show 2 * ((α + 1) / 2) = α + 1 by ring,
    show 1 - (α + 1) = -α by ring, rpow_neg zero_le_two] at hG
  rw [heq, hbeta, show Gamma ((α + 1) / 2) = Gamma (α + 1) * (2 ^ α)⁻¹ * √π / Gamma (1 + α / 2) from
    (eq_div_iff hGb).mpr hG] at hsub
  unfold gammaConstant; field_simp [h2, hGa, hGb] at hsub ⊢
  simpa only [sq_sqrt pi_pos.le] using hsub

/-! ### Compact parametric integrals and polar kernel -/

private theorem integrable_mul_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {K : Set X}
    (hK : IsCompact K) (hμ : ∀ᵐ w ∂μ, w ∈ K) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : ContinuousOn g K) : Integrable (fun w ↦ g w * f w) μ :=
  let ⟨M, hM⟩ := hK.bddAbove_image hg.norm
  hf.bdd_mul (by simpa [Measure.restrict_eq_self_of_ae_mem hμ] using
    hg.aestronglyMeasurable hK.isClosed.measurableSet (μ := μ))
    (hμ.mono fun _ hw ↦ hM ⟨_, hw, rfl⟩)

theorem continuousOn_integral_compact {Y E : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure ℂ} {K : Set ℂ} (hK : IsCompact K) (hμ : ∀ᵐ w ∂μ, w ∈ K)
    {S : Set Y} (hS : IsCompact S) {f : ℂ → ℝ} (hf : Integrable f μ)
    {F : Y → ℂ → E} (hF : ContinuousOn (fun p : Y × ℂ ↦ F p.1 p.2) (S ×ˢ K)) :
    ContinuousOn (fun y ↦ ∫ w, f w • F y w ∂μ) S := by
  obtain ⟨M, hM⟩ := (hS.prod hK).bddAbove_image hF.norm
  exact continuousOn_of_dominated (bound := fun w ↦ M * ‖f w‖)
    (fun y hy ↦ hf.aestronglyMeasurable.smul (by
      simpa only [Measure.restrict_eq_self_of_ae_mem hμ, Function.comp_def, id_eq] using
        (hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hw ↦ ⟨hy, hw⟩).aestronglyMeasurable
          (μ := μ) hK.isClosed.measurableSet))
    (fun y hy ↦ hμ.mono fun w hw ↦ by
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM ⟨(y, w), ⟨hy, hw⟩, rfl⟩) (norm_nonneg _))
    (hf.norm.const_mul M)
    (hμ.mono fun w hw ↦ continuousOn_const.smul
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨hy, hw⟩))

private theorem hasDerivAt_integral_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {K : Set X}
    (hK : IsCompact K) (hμ : ∀ᵐ w ∂μ, w ∈ K) {S : Set ℝ} (hS : IsCompact S) {x : ℝ} (hSx : S ∈ 𝓝 x)
    {f : X → ℝ} (hf : Integrable f μ) {F F' : ℝ → X → ℝ}
    (hF : ContinuousOn (fun p : ℝ × X ↦ F p.1 p.2) (S ×ˢ K))
    (hF' : ContinuousOn (fun p : ℝ × X ↦ F' p.1 p.2) (S ×ˢ K))
    (hderiv : ∀ w ∈ K, ∀ u ∈ S, HasDerivAt (fun v ↦ F v w) (F' u w) u) :
    HasDerivAt (fun u ↦ ∫ w, F u w * f w ∂μ) (∫ w, F' x w * f w ∂μ) x := by
  have hs {G : ℝ → X → ℝ} (hG : ContinuousOn (fun p : ℝ × X ↦ G p.1 p.2) (S ×ˢ K)) {u : ℝ} (hu : u ∈ S) :=
    integrable_mul_compact hK hμ hf
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hw ↦ ⟨hu, hw⟩)
  obtain ⟨M, hM⟩ := (hS.prod hK).bddAbove_image hF'.norm
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun u w ↦ F u w * f w)
    (F' := fun u w ↦ F' u w * f w) hSx (eventually_of_mem hSx fun _ hu ↦ (hs hF hu).1)
    (hs hF (mem_of_mem_nhds hSx)) (hs hF' (mem_of_mem_nhds hSx)).1 (bound := fun w ↦ M * ‖f w‖)
    (hμ.mono fun w hw u hu ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ⟨(u, w), ⟨hu, hw⟩, rfl⟩) (norm_nonneg _))
    (hf.norm.const_mul M) (hμ.mono fun w hw u hu ↦ (hderiv w hw u hu).mul_const (f w))).2

private def pU (w : ℂ) (θ : ℝ) : ℝ := w.re * cos θ + w.im * sin θ
private def pV (w : ℂ) (θ : ℝ) : ℝ := w.im * cos θ - w.re * sin θ
private def pD (w : ℂ) (r θ : ℝ) : ℝ := ‖w‖ ^ 2 * r ^ 2 - 2 * r * pU w θ + 1
private def pK (q : ℝ) (w : ℂ) (r θ : ℝ) : ℝ := pD w r θ ^ q
private def pKr (q : ℝ) (w : ℂ) (r θ : ℝ) : ℝ := 2 * q * (‖w‖ ^ 2 * r - pU w θ) * pK (q - 1) w r θ
private def pKrr (q : ℝ) (w : ℂ) (r θ : ℝ) : ℝ :=
  2 * q * ‖w‖ ^ 2 * pK (q - 1) w r θ + 4 * q * (q - 1) * (‖w‖ ^ 2 * r - pU w θ) ^ 2 * pK (q - 2) w r θ
private def pKt (q : ℝ) (w : ℂ) (r θ : ℝ) : ℝ := -2 * q * r * pV w θ * pK (q - 1) w r θ
private def pKtt (q : ℝ) (w : ℂ) (r θ : ℝ) : ℝ :=
  2 * q * r * pU w θ * pK (q - 1) w r θ + 4 * q * (q - 1) * r ^ 2 * pV w θ ^ 2 * pK (q - 2) w r θ
private def pOp (k r F Fr Frr Ftt : ℝ) : ℝ :=
  Frr + (1 / r - 2 * k * r / (1 - r ^ 2)) * Fr + Ftt / r ^ 2 - (k ^ 2 / (1 - r ^ 2)) * F
private def pDom : Set ((ℝ × ℝ) × ℂ) := {p | p.1.1 ^ 2 < 1 ∧ p.2 ∈ closedBall 0 1}
private abbrev pCont (H : ℂ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ H p.2 p.1.1 p.1.2) pDom
private abbrev dCont (H : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Ico 0 1 ×ˢ univ)
private def angMean (F : ℝ → ℝ → ℝ) (r : ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F r θ
private def jK (q : ℝ) : ℝ → ℝ := angMean (pK q 1)
private def jKr (q : ℝ) : ℝ → ℝ := angMean (pKr q 1)
private def jKrr (q : ℝ) : ℝ → ℝ := angMean (pKrr q 1)

private theorem pD_eq_norm_sq (w : ℂ) (r θ : ℝ) :
    pD w r θ = ‖1 - circleMap 0 r θ * star w‖ ^ 2 := by
  unfold pD pU
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, circleMap_zero_re, circleMap_zero_im]
  linear_combination (w.re * w.re + w.im * w.im) * r ^ 2 * (cos_sq_add_sin_sq θ).symm

private theorem pD_pos {w : ℂ} {r : ℝ} (hr : r ^ 2 < 1) (hw : w ∈ closedBall 0 1) (θ : ℝ) :
    0 < pD w r θ := by
  rw [pD_eq_norm_sq]
  have hm : ‖circleMap 0 r θ * star w‖ < 1 := by
    rw [norm_mul, norm_circleMap_zero, norm_star]
    exact (mul_le_of_le_one_right (abs_nonneg r) (by simpa using hw)).trans_lt
      ((sq_lt_one_iff_abs_lt_one r).mp hr)
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hm.ne (by rw [(sub_eq_zero.mp h).symm, norm_one]))

private theorem pK_hd_r (q : ℝ) (w : ℂ) (r θ : ℝ) (hd : 0 < pD w r θ) :
    HasDerivAt (fun u ↦ pK q w u θ) (pKr q w r θ) r := by
  convert ((((((hasDerivAt_id' r).pow 2).const_mul (‖w‖ ^ 2)).sub
    (((hasDerivAt_id' r).const_mul 2).mul_const (pU w θ))).add_const 1).rpow_const (p := q)
      (.inl hd.ne')) using 1
  · rfl
  · unfold pKr pK pD; dsimp; ring_nf

private theorem pKr_hd_r (q : ℝ) (w : ℂ) (r θ : ℝ) (hd : 0 < pD w r θ) :
    HasDerivAt (fun u ↦ pKr q w u θ) (pKrr q w r θ) r := by
  convert (((((hasDerivAt_id' r).const_mul (‖w‖ ^ 2)).sub_const (pU w θ)).const_mul (2 * q)).mul
    (pK_hd_r (q - 1) w r θ hd)) using 1
  · rfl
  · unfold pKr pKrr; rw [show q - 1 - 1 = q - 2 by ring]; ring

private theorem pK_hd_t (q : ℝ) (w : ℂ) (r θ : ℝ) (hd : 0 < pD w r θ) :
    HasDerivAt (pK q w r) (pKt q w r θ) θ := by
  convert (((((((hasDerivAt_cos θ).const_mul w.re).add ((hasDerivAt_sin θ).const_mul w.im)).const_mul
    (2 * r)).const_sub (‖w‖ ^ 2 * r ^ 2)).add_const 1).rpow_const (p := q) (.inl hd.ne')) using 1
  · rfl
  · unfold pKt pK pD pU pV; dsimp; ring_nf

private theorem pKt_hd_t (q : ℝ) (w : ℂ) (r θ : ℝ) (hd : 0 < pD w r θ) :
    HasDerivAt (pKt q w r) (pKtt q w r θ) θ := by
  convert (((((hasDerivAt_cos θ).const_mul w.im).sub ((hasDerivAt_sin θ).const_mul w.re)).const_mul
    (-2 * q * r)).mul (pK_hd_t (q - 1) w r θ hd)) using 1
  · rfl
  · unfold pKt pKtt pU pV; rw [show q - 1 - 1 = q - 2 by ring]; dsimp; ring

private theorem pK_eq_norm_weightedKernel (α r θ : ℝ) (w : ℂ) :
    pK (-(α + 2) / 2) w r θ = ‖weightedKernel α (circleMap 0 r θ) w‖ := by
  rw [pK, pD_eq_norm_sq, norm_weightedKernel, ← rpow_natCast_mul (norm_nonneg _) 2]; congr 1; ring

private theorem continuousOn_pK_all (q : ℝ) :
    pCont (pK q) ∧ pCont (pKr q) ∧ pCont (pKrr q) ∧ pCont (pKt q) ∧ pCont (pKtt q) := by
  have hK (s : ℝ) : pCont (pK s) :=
    (show pCont pD by unfold pCont pD pU; fun_prop).rpow_const fun p hp ↦ .inl (pD_pos hp.1 hp.2 p.1.2).ne'
  refine ⟨hK q, ?_, ?_, ?_, ?_⟩
  · unfold pCont pKr pU; have := hK (q - 1); fun_prop
  · unfold pCont pKrr pU; have := hK (q - 1); have := hK (q - 2); fun_prop
  · unfold pCont pKt pV; have := hK (q - 1); fun_prop
  · unfold pCont pKtt pU pV; have := hK (q - 1); have := hK (q - 2); fun_prop

private theorem continuousOn_pK_one {H : ℂ → ℝ → ℝ → ℝ} (hH : pCont H) : dCont (H 1) :=
  hH.comp (f := fun p : ℝ × ℝ ↦ (p, (1 : ℂ))) (by fun_prop) fun p hp ↦ ⟨by dsimp; nlinarith [hp.1.1, hp.1.2], by simp⟩

private theorem continuous_slice {G : ℝ → ℝ → ℝ} (hG : dCont G) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : Continuous (G r) :=
  continuousOn_univ.mp (hG.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hr, mem_univ _⟩)

private theorem continuousOn_angMean {H : ℝ → ℝ → ℝ} (hH : dCont H) : ContinuousOn (angMean H) (Ico 0 1) := by
  have hc : Continuous (fun p : Ico (0 : ℝ) 1 × ℝ ↦ H p.1 p.2) :=
    continuousOn_univ.mp (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun p _ ↦ ⟨p.1.2, mem_univ _⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * π)).const_mul _

private theorem continuousOn_j {H : ℂ → ℝ → ℝ → ℝ} (hH : pCont H) : ContinuousOn (angMean (H 1)) (Ico 0 1) :=
  continuousOn_angMean (continuousOn_pK_one hH)

private theorem hasDerivAt_angMean {H Hr : ℝ → ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hH : dCont H) (hHr : dCont Hr)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ, HasDerivAt (fun v ↦ H v θ) (Hr r θ) r) :
    HasDerivAt (angMean H) (angMean Hr u) u := by
  let S := Icc (u / 2) ((u + 1) / 2)
  have hS {v : ℝ} (hv : v ∈ S) : v ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [S] at hv; linarith [hv.1, hu.1], by dsimp [S] at hv; linarith [hv.2, hu.2]⟩
  have hsub : S ×ˢ Icc (0 : ℝ) (2 * π) ⊆ Ico 0 1 ×ˢ univ := fun _ hp ↦ ⟨⟨(hS hp.1).1.le, (hS hp.1).2⟩, mem_univ _⟩
  have hi := hasDerivAt_integral_compact (μ := volume.restrict (Icc (0 : ℝ) (2 * π)))
    isCompact_Icc (ae_restrict_mem measurableSet_Icc) (show IsCompact S from isCompact_Icc)
    (show S ∈ 𝓝 u from Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2])) (integrable_const 1)
    (hH.mono hsub) (hHr.mono hsub) fun θ _ v hv ↦ hd v (hS hv) θ
  unfold angMean
  simpa only [mul_one, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le two_pi_pos.le] using
    hi.const_mul (2 * π)⁻¹

private theorem pK_pde (k : ℝ) {w : ℂ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ closedBall 0 1) (θ : ℝ) :
    let q := -k / 2
    pOp k r (pK q w r θ) (pKr q w r θ) (pKrr q w r θ) (pKtt q w r θ) =
      -(k ^ 2 * (1 - ‖w‖ ^ 2)) / ((1 - r ^ 2) * pD w r θ) * pK q w r θ := by
  intro q
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hd := pD_pos hr2 hw θ
  have hp1 : pK (q - 1) w r θ = pK q w r θ / pD w r θ := rpow_sub_one hd.ne' _
  have hp2 : pK (q - 2) w r θ = pK q w r θ / pD w r θ ^ 2 := by
    rw [pK, pK, show q - 2 = (q - 1) - 1 by ring, rpow_sub_one hd.ne', rpow_sub_one hd.ne', div_div, sq]
  have hV : pV w θ ^ 2 = ‖w‖ ^ 2 - pU w θ ^ 2 := by
    have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply]; ring
    unfold pU pV; nlinarith [sin_sq_add_cos_sq θ]
  unfold pOp pKrr pKr pKtt; rw [hp1, hp2, hV]
  generalize pK q w r θ = K0
  dsimp only [q]; field_simp [hr.1.ne', (sub_pos.mpr hr2).ne', hd.ne']; unfold pD; ring

/-! ### Normalizer `jK`, Möbius identity, monotonicity, and endpoint limit -/

private theorem jK_zero (q : ℝ) : jK q 0 = 1 := by simp [jK, angMean, pK, pD]; field_simp [pi_pos.ne']

private theorem angMean_pK_hd (q : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jK q) (jKr q r) r :=
  hasDerivAt_angMean hr (continuousOn_pK_one (continuousOn_pK_all q).1)
    (continuousOn_pK_one (continuousOn_pK_all q).2.1)
    fun u hu θ ↦ pK_hd_r q 1 u θ (pD_pos (by nlinarith [hu.1, hu.2]) (by simp) θ)

private theorem angMean_pKr_hd (q : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jKr q) (jKrr q r) r :=
  hasDerivAt_angMean hr (continuousOn_pK_one (continuousOn_pK_all q).2.1)
    (continuousOn_pK_one (continuousOn_pK_all q).2.2.1)
    fun u hu θ ↦ pKr_hd_r q 1 u θ (pD_pos (by nlinarith [hu.1, hu.2]) (by simp) θ)

private theorem angMean_pK_ode (k : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    pOp k r (jK (-k / 2) r) (jKr (-k / 2) r) (jKrr (-k / 2) r) 0 = 0 := by
  let q := -k / 2
  obtain ⟨c0, c1, c2, _, c4⟩ := continuousOn_pK_all q
  have hsl {H : ℂ → ℝ → ℝ → ℝ} (hH : pCont H) : IntervalIntegrable (H 1 r) volume 0 (2 * π) :=
    (continuous_slice (continuousOn_pK_one hH) ⟨hr.1.le, hr.2⟩).intervalIntegrable 0 (2 * π)
  have h0 := hsl c0; have h1 := hsl c1; have h2 := hsl c2; have h4 := hsl c4
  have hz : (∫ θ in (0 : ℝ)..2 * π, pKtt q 1 r θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := pKt q 1 r)
      (fun θ _ ↦ pKt_hd_t q 1 r θ (pD_pos (by nlinarith [hr.1, hr.2]) (by simp) θ)) h4]
    simp [pKt, pK, pD, pU, pV, cos_two_pi, sin_two_pi]
  have hi : (∫ θ in (0 : ℝ)..2 * π, pOp k r (pK q 1 r θ) (pKr q 1 r θ) (pKrr q 1 r θ) (pKtt q 1 r θ)) = 0 := by
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans intervalIntegral.integral_zero
    simpa using pK_pde k (w := 1) hr (by simp) θ
  simp only [pOp] at hi
  rw [intervalIntegral.integral_sub ((h2.add (h1.const_mul _)).add (h4.div_const _)) (h0.const_mul _),
    intervalIntegral.integral_add (h2.add (h1.const_mul _)) (h4.div_const _),
    intervalIntegral.integral_add h2 (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, hz, zero_div, add_zero] at hi
  rw [pOp]; dsimp only [jK, jKr, jKrr, angMean]; linear_combination (2 * π)⁻¹ * hi

private theorem nonpos_of_flux_nonpos {k : ℝ} {h h' : ℝ → ℝ} (hc : ContinuousOn h (Ico 0 1))
    (hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' u) u)
    (hle : ∀ u ∈ Ioo (0 : ℝ) 1, h' u + (1 / u - 2 * k * u / (1 - u ^ 2)) * h u ≤ 0)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : h u ≤ 0 := by
  have hanti : AntitoneOn (fun v ↦ v * (1 - v ^ 2) ^ k * h v) (Ico 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 1)
      ((continuousOn_id.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
        fun _ hv ↦ .inl (by dsimp; nlinarith [hv.1, hv.2]))).mul hc)
      (f' := fun v ↦ v * (1 - v ^ 2) ^ k * (h' v + (1 / v - 2 * k * v / (1 - v ^ 2)) * h v))
      (fun v hv ↦ by
        rw [interior_Ico] at hv; have ht : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
        convert (((hasDerivAt_id' v).mul ((((hasDerivAt_id' v).pow 2).const_sub 1).rpow_const (p := k)
          (.inl ht.ne'))).mul (hd v hv)).hasDerivWithinAt using 1
        dsimp only [Pi.mul_apply, Pi.pow_apply]; rw [rpow_sub_one ht.ne']; field_simp [hv.1.ne', ht.ne']; norm_num; ring)
      fun v hv ↦ by
        rw [interior_Ico] at hv
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv.1.le (rpow_nonneg (by nlinarith [hv.1, hv.2]) _)) (hle v hv)
  have h0 := hanti (show (0 : ℝ) ∈ Ico 0 1 by norm_num) ⟨hu.1.le, hu.2⟩ hu.1.le
  simp only [zero_mul] at h0
  exact nonpos_of_mul_nonpos_right h0 (mul_pos hu.1 (rpow_pos_of_pos (by nlinarith [hu.1, hu.2]) k))

private theorem angMean_pK_one_mono (q : ℝ) : MonotoneOn (jK q) (Ico 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) (continuousOn_j (continuousOn_pK_all q).1) (f' := jKr q)
    (fun u hu ↦ (angMean_pK_hd q (by simpa [interior_Ico] using hu)).hasDerivWithinAt) fun u hu ↦ by
    rw [interior_Ico] at hu
    refine neg_nonpos.mp (nonpos_of_flux_nonpos (k := -2 * q) (h := -jKr q) (h' := -jKrr q)
      (continuousOn_j (continuousOn_pK_all q).2.1).neg (fun v hv ↦ (angMean_pKr_hd q hv).neg) (fun v hv ↦ ?_) hu)
    have hode := angMean_pK_ode (-2 * q) hv
    rw [show -(-2 * q) / 2 = q by ring] at hode
    simp only [pOp, zero_div, add_zero] at hode
    have hJnn : 0 ≤ jK q v := mul_nonneg (inv_nonneg.mpr two_pi_pos.le) <|
      intervalIntegral.integral_nonneg two_pi_pos.le fun θ _ ↦
        rpow_nonneg (pD_pos (by nlinarith [hv.1, hv.2]) (by simp) θ).le _
    have hv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    dsimp only [Pi.neg_apply]
    rw [show -jKrr q v + (1 / v - 2 * (-2 * q) * v / (1 - v ^ 2)) * -jKr q v = -((-2 * q) ^ 2 / (1 - v ^ 2) * jK q v) by
      linear_combination -hode]
    exact neg_nonpos.mpr (by positivity)

private theorem jK_pos (q : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 < jK q r :=
  one_pos.trans_le (jK_zero q ▸ angMean_pK_one_mono q (by norm_num) hr hr.1)

private theorem radialMass_mul_jK (α : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (1 - r ^ 2) ^ (α + 1) * jK (-(α + 2) / 2) r = jK (α / 2) r := by
  have hconst {f : ℝ → ℝ} (hc : ContinuousOn f (Ico 0 1)) (hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 u)
      {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : f u = f 0 := by
    rcases hu.1.eq_or_lt with rfl | hu0; · rfl
    obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope f 0 hu0 (hc.mono fun _ h ↦ ⟨h.1, h.2.trans_lt hu.2⟩)
      fun v hv ↦ hd v ⟨hv.1, hv.2.trans hu.2⟩
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hu0.ne'))
  let q1 := -(α + 2) / 2; let q2 := α / 2
  have hc1 := continuousOn_j (continuousOn_pK_all q1).1
  have hc2 := continuousOn_j (continuousOn_pK_all q2).1
  let W u := u * (1 - u ^ 2) * (jKr q1 u * jK q2 u - jK q1 u * jKr q2 u) - 2 * (α + 1) * u ^ 2 * jK q1 u * jK q2 u
  have hW {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : W u = 0 := by
    have := continuousOn_j (continuousOn_pK_all q1).2.1; have := continuousOn_j (continuousOn_pK_all q2).2.1
    simpa [W] using hconst (f := W) (by unfold W jK jKr; fun_prop) (fun v hv ↦ by
      have hv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      convert (((hasDerivAt_id' v).mul (((hasDerivAt_id' v).pow 2).const_sub 1)).mul
        (((angMean_pKr_hd q1 hv).mul (angMean_pK_hd q2 hv)).sub ((angMean_pK_hd q1 hv).mul (angMean_pKr_hd q2 hv)))).sub
        (((((hasDerivAt_id' v).pow 2).const_mul (2 * (α + 1))).mul (angMean_pK_hd q1 hv)).mul (angMean_pK_hd q2 hv)) using 1
      have h1 := angMean_pK_ode (α + 2) hv; have h2 := angMean_pK_ode (-α) hv
      simp only [pOp, zero_div, add_zero, neg_neg] at h1 h2
      dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, q1, q2]
      rw [neg_div] at h1 ⊢
      field_simp [hv.1.ne', hv2.ne'] at h1 h2
      linear_combination -jK (α / 2) v * h1 + jK (-((α + 2) / 2)) v * h2) hu
  let Q u := (1 - u ^ 2) ^ (α + 1) * jK q1 u / jK q2 u
  have hQ : Q r = Q 0 := hconst (f := Q)
    (((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun _ hu ↦
      .inl (by dsimp; nlinarith [hu.1, hu.2])).mul hc1 |>.div hc2 fun _ hu ↦ (jK_pos q2 hu).ne')
    (fun v hv ↦ by
      have hv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      have hL0 : jK q2 v ≠ 0 := (jK_pos q2 ⟨hv.1.le, hv.2⟩).ne'
      convert (((((hasDerivAt_id' v).pow 2).const_sub 1).rpow_const (p := α + 1) (.inl hv2.ne')).mul
        (angMean_pK_hd q1 hv)).div (angMean_pK_hd q2 hv) hL0 using 1
      have hw := hW ⟨hv.1.le, hv.2⟩; dsimp only [W, Pi.mul_apply, Pi.pow_apply] at hw ⊢
      rw [add_sub_cancel_right, show (1 - v ^ 2) ^ (α + 1) = (1 - v ^ 2) ^ α * (1 - v ^ 2) by rw [rpow_add hv2, rpow_one]]
      apply mul_left_cancel₀ hv.1.ne'; rw [mul_zero]; field_simp [hL0]
      linear_combination -(1 - v ^ 2) ^ α * hw) hr
  rw [show Q 0 = 1 by simp [Q, jK_zero], div_eq_one_iff_eq (jK_pos q2 hr).ne'] at hQ
  exact hQ

private theorem tendsto_jK_one {α : ℝ} (hα : -1 < α) :
    Tendsto (jK (α / 2)) (𝓝[<] 1) (𝓝 (gammaConstant α)) := by
  have hpD1 (θ : ℝ) : pD 1 1 θ = 4 * sin (θ / 2) ^ 2 := by
    unfold pD pU; simp only [Complex.one_re, Complex.one_im, norm_one]
    nth_rw 1 [show θ = 2 * (θ / 2) by ring]; rw [cos_two_mul']; nlinarith [sin_sq_add_cos_sq (θ / 2)]
  have hj1 : jK (α / 2) 1 = gammaConstant α := by
    have heq : (∫ θ in (0 : ℝ)..2 * π, pK (α / 2) 1 1 θ) = 2 ^ α * ∫ θ in (0 : ℝ)..2 * π, sin (θ / 2) ^ α := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_Ioo_of_le two_pi_pos.le fun θ hθ ↦ ?_
      have hs : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      rw [pK, hpD1, show 4 * sin (θ / 2) ^ 2 = (2 * sin (θ / 2)) ^ 2 by ring,
        ← rpow_natCast_mul (mul_nonneg zero_le_two hs) 2,
        show (2 : ℕ) * (α / 2) = α by push_cast; ring, mul_rpow zero_le_two hs]
    rw [jK, angMean, heq, intervalIntegral.integral_comp_div (fun θ ↦ sin θ ^ α) two_ne_zero,
      zero_div, show 2 * π / 2 = π by ring, integral_sin_rpow hα]
    simp only [smul_eq_mul]; field_simp [pi_pos.ne', (rpow_pos_of_pos two_pos α).ne']
  have hi : IntervalIntegrable (pK (α / 2) 1 1) volume 0 (2 * π) := by
    by_contra hn; exact (gammaConstant_pos hα).ne' (hj1 ▸ by simp [jK, angMean, intervalIntegral.integral_undef hn])
  have hb : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hd1 {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) : 0 < pD 1 1 θ := by
    rw [hpD1]; have : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]); positivity
  have hae : ∀ᵐ θ : ℝ, θ ≠ 2 * π := by rw [ae_iff]; simp
  have hlim : Tendsto (fun r ↦ ∫ θ in (0 : ℝ)..2 * π, pK (α / 2) 1 r θ)
      (𝓝[<] 1) (𝓝 (∫ θ in (0 : ℝ)..2 * π, pK (α / 2) 1 1 θ)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ ↦ 4 ^ (α / 2) + (1 / 2 : ℝ) ^ (α / 2) * pK (α / 2) 1 1 θ)
      (hb.mono fun r hr ↦ (continuous_slice (continuousOn_pK_one (continuousOn_pK_all (α / 2)).1)
        ⟨by linarith [hr.1], hr.2⟩).aestronglyMeasurable)
      (hb.mono fun r hr ↦ hae.mono fun θ hθ hθm ↦ by
        rw [uIoc_of_le two_pi_pos.le] at hθm
        have hd := hd1 ⟨hθm.1, lt_of_le_of_ne hθm.2 hθ⟩
        have hpr : 0 < pD 1 r θ := pD_pos (by nlinarith [hr.1, hr.2]) (by simp) θ
        dsimp only [pK]; rw [norm_eq_abs, abs_of_nonneg (rpow_nonneg hpr.le _)]
        by_cases hα0 : 0 ≤ α
        · have hle : pD 1 r θ ≤ 4 := by
            unfold pD pU; simp only [Complex.one_re, Complex.one_im, norm_one]; nlinarith [neg_one_le_cos θ, hr.1, hr.2]
          exact (rpow_le_rpow hpr.le hle (by linarith)).trans (le_add_of_nonneg_right (by positivity))
        · have he : (1 / 2 : ℝ) * pD 1 1 θ ≤ pD 1 r θ := by
            have := mul_nonneg (by linarith [hr.1] : 0 ≤ 2 * r - 1) (sub_nonneg.mpr (cos_le_one θ))
            unfold pD pU; simp only [Complex.one_re, Complex.one_im, norm_one]; nlinarith [sq_nonneg (1 - r)]
          refine le_add_of_nonneg_left (by positivity) |>.trans' ?_
          simpa only [mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hd.le] using
            rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hd) he (by linarith))
      (intervalIntegrable_const.add (hi.const_mul _))
      (hae.mono fun θ hθ hθm ↦ by
        rw [uIoc_of_le two_pi_pos.le] at hθm
        exact ((by unfold pD pU; fun_prop : ContinuousAt (fun r ↦ pD 1 r θ) 1).rpow_const
          (.inl (hd1 ⟨hθm.1, lt_of_le_of_ne hθm.2 hθ⟩).ne')).tendsto.mono_left nhdsWithin_le_nhds)
  exact hj1 ▸ hlim.const_mul (2 * π)⁻¹

private theorem circleAverage_weightedKernel_norm (α : ℝ) (z : ℂ) (r : ℝ) :
    circleAverage (fun w ↦ ‖weightedKernel α z w‖) 0 r = jK (-(α + 2) / 2) (r * ‖z‖) := by
  rw [circleAverage_eq_integral_add (-Complex.arg (star z)), jK, angMean, smul_eq_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [pK, pD_eq_norm_sq, norm_weightedKernel, ← rpow_natCast_mul (norm_nonneg _) 2,
    show (2 : ℕ) * (-(α + 2) / 2) = -(α + 2) by push_cast; ring]
  congr 1; rw [← norm_star (1 - z * star (circleMap 0 r (θ + -Complex.arg (star z))))]
  simp only [star_sub, star_one, star_mul, star_star, mul_one]
  congr 2; nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I (star z)]
  simp only [circleMap, zero_add, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
    add_mul, neg_mul, Complex.exp_add, Complex.exp_neg, norm_star]
  field_simp [Complex.exp_ne_zero]

/-! ### Weighted potentials and decreasing truncated circular means -/

private def weightedDiskPotential (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (∫ w, ‖weightedKernel α z w‖ * ‖f w‖ ∂weightedArea α) / jK (-(α + 2) / 2) ‖z‖

private theorem antitoneOn_circleAverage_min_weightedDiskPotential {α : ℝ}
    {f : ℂ → ℂ} (hf : Integrable f (weightedArea α)) (c : ℝ) :
    AntitoneOn (fun r ↦ circleAverage (fun z ↦ min (weightedDiskPotential α f z) c) 0 r)
      (Ico 0 1) := by
  let k := α + 2; let q := -k / 2; let μ := weightedArea α
  have hμ : ∀ᵐ w ∂μ, w ∈ closedBall (0 : ℂ) 1 :=
    (ae_mem_disk_weightedArea α).mono fun _ hw ↦ ball_subset_closedBall hw
  obtain ⟨c0, c1, c2, c3, c4⟩ := continuousOn_pK_all q
  let pInt (H : ℂ → ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ := ∫ w, H w r θ * ‖f w‖ ∂μ
  have hcont {H : ℂ → ℝ → ℝ → ℝ} (hH : pCont H) : dCont (pInt H) := fun p hp ↦ by
    let K : Set (ℝ × ℝ) := Icc (-(1 / 2)) ((p.1 + 1) / 2) ×ˢ Icc (p.2 - 1) (p.2 + 1)
    have h := continuousOn_integral_compact (isCompact_closedBall (0 : ℂ) 1) hμ
      (isCompact_Icc.prod isCompact_Icc) hf.norm (F := fun (q : ℝ × ℝ) w ↦ H w q.1 q.2)
      (hH.mono (t := K ×ˢ closedBall (0 : ℂ) 1) fun _ h ↦
        ⟨by dsimp [K] at h; nlinarith [h.1.1.1, h.1.1.2, hp.1.1, hp.1.2], h.2⟩)
    have hc := h.continuousAt (x := p) (prod_mem_nhds (Icc_mem_nhds (by linarith [hp.1.1]) (by linarith [hp.1.2]))
      (Icc_mem_nhds (by linarith) (by linarith)))
    simpa only [pInt, smul_eq_mul, mul_comm (‖f _‖)] using hc.continuousWithinAt
  have hdr {H Hr : ℂ → ℝ → ℝ → ℝ} (hH : pCont H) (hHr : pCont Hr)
      (hd : ∀ w r θ, 0 < pD w r θ → HasDerivAt (fun u ↦ H w u θ) (Hr w r θ) r)
      {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : HasDerivAt (fun v ↦ pInt H v θ) (pInt Hr u θ) u := by
    let S := Icc (u / 2) ((u + 1) / 2)
    have hS {v : ℝ} (hv : v ∈ S) : v ^ 2 < 1 := by dsimp [S] at hv; nlinarith [hv.1, hv.2, hu.1, hu.2]
    exact hasDerivAt_integral_compact (isCompact_closedBall 0 1) hμ isCompact_Icc
      (Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2])) hf.norm
      (hH.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn fun _ hp ↦ ⟨hS hp.1, hp.2⟩)
      (hHr.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn fun _ hp ↦ ⟨hS hp.1, hp.2⟩)
      fun w hw v hv ↦ hd w v θ (pD_pos (hS hv) hw θ)
  have hdt {H Ht : ℂ → ℝ → ℝ → ℝ} (hH : pCont H) (hHt : pCont Ht)
      (hd : ∀ w r θ, 0 < pD w r θ → HasDerivAt (H w r) (Ht w r θ) θ)
      {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : HasDerivAt (pInt H u) (pInt Ht u θ) θ :=
    hasDerivAt_integral_compact (isCompact_closedBall 0 1) hμ isCompact_Icc
      (Icc_mem_nhds (by linarith : θ - 1 < θ) (by linarith : θ < θ + 1)) hf.norm
      (hH.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
        fun _ hp ↦ ⟨by dsimp; nlinarith [hu.1, hu.2], hp.2⟩)
      (hHt.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
        fun _ hp ↦ ⟨by dsimp; nlinarith [hu.1, hu.2], hp.2⟩)
      fun w hw v _ ↦ hd w u v (pD_pos (by nlinarith [hu.1, hu.2]) hw v)
  let F := pInt (pK q); let Fr := pInt (pKr q); let Frr := pInt (pKrr q)
  let Ft := pInt (pKt q); let Ftt := pInt (pKtt q)
  let J := jK q; let Jr := jKr q; let Jrr := jKrr q
  have hF := hcont c0; have hFr := hcont c1
  have hjc {H : ℂ → ℝ → ℝ → ℝ} (hH : pCont H) : dCont (fun r _ ↦ angMean (H 1) r) :=
    (continuousOn_j hH).comp continuous_fst.continuousOn fun _ h ↦ h.1
  have hJ' := hjc c0
  have hFd {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) := hdr c0 c1 (pK_hd_r q) hu
  have hFode {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : pOp k u (F u θ) (Fr u θ) (Frr u θ) (Ftt u θ) ≤ 0 := by
    have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have hi {H : ℂ → ℝ → ℝ → ℝ} (hH : pCont H) : Integrable (fun w ↦ H w u θ * ‖f w‖) μ :=
      integrable_mul_compact (isCompact_closedBall 0 1) hμ hf.norm
        (hH.comp ((continuous_const (y := (u, θ))).prodMk continuous_id).continuousOn fun _ hw ↦ ⟨hu2, hw⟩)
    have h0 := hi c0; have h1 := hi c1; have h2 := hi c2; have h4 := hi c4
    simp only [pOp, F, Fr, Frr, Ftt, pInt, ← integral_const_mul, ← integral_div]
    rw [← integral_add h2 (h1.const_mul _), ← integral_add (h2.fun_add (h1.const_mul _)) (h4.div_const _),
      ← integral_sub ((h2.fun_add (h1.const_mul _)).fun_add (h4.div_const _)) (h0.const_mul _)]
    refine integral_nonpos_of_ae (hμ.mono fun w hw ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [mul_div_right_comm (pKtt q w u θ), ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← sub_mul]
    change pOp k u (pK q w u θ) (pKr q w u θ) (pKrr q w u θ) (pKtt q w u θ) * ‖f w‖ ≤ 0
    rw [pK_pde k hu hw θ, neg_div, neg_mul, neg_mul]
    have : 0 ≤ 1 - ‖w‖ ^ 2 := by have : ‖w‖ ≤ 1 := (by simpa using hw); nlinarith [norm_nonneg w]
    have := pD_pos hu2 hw θ; have := sub_pos.mpr hu2
    exact neg_nonpos.mpr (by unfold pK; positivity)
  suffices hanti : AntitoneOn (angMean (fun r θ ↦ min (F r θ / J r) c)) (Ico 0 1) by
    have heq {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
        circleAverage (fun z ↦ min (weightedDiskPotential α f z) c) 0 u =
        angMean (fun r θ ↦ min (F r θ / J r) c) u := by
      simp only [circleAverage_def, angMean, weightedDiskPotential, norm_circleMap_zero,
        abs_of_nonneg hu.1, F, J, pInt, pK_eq_norm_weightedKernel, q, k, μ, smul_eq_mul]
    intro r hr s hs hrs; dsimp only; rw [heq hr, heq hs]; exact hanti hr hs hrs
  let U r θ := F r θ / J r
  let P r θ := Fr r θ * J r - F r θ * Jr r
  have hJn : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ), J p.1 ≠ 0 := fun _ hp ↦ (jK_pos q hp.1).ne'
  have hUc : dCont U := hF.div hJ' hJn
  have hPc : dCont P := (hFr.mul hJ').sub (hF.mul (hjc c1))
  intro r hr R hR hrR
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let s u := √((u - c) ^ 2 + ε ^ 2)
  have hs_pos (u : ℝ) : 0 < s u := sqrt_pos.mpr (by positivity)
  have hs_ge (u : ℝ) : |u - c| ≤ s u := by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith)
  have hs_d (u : ℝ) : HasDerivAt s ((u - c) / s u) u := by
    convert (((hasDerivAt_id' u).sub_const c).pow 2 |>.add_const (ε ^ 2)).sqrt
      (show (u - c) ^ 2 + ε ^ 2 ≠ 0 by positivity) using 1
    dsimp [s]; ring
  let φ u := (u + c - s u) / 2
  let φ' u := (1 - (u - c) / s u) / 2
  let φ'' u := -(ε ^ 2) / (2 * s u ^ 3)
  have hφ_le (u : ℝ) : min u c - ε / 2 ≤ φ u ∧ φ u ≤ min u c := by
    have h2 : s u ≤ |u - c| + ε := sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [sq_abs (u - c), mul_nonneg (abs_nonneg (u - c)) hε.le]⟩
    dsimp only [φ]; constructor <;> linarith [hs_ge u, max_sub_min_eq_abs' u c, min_add_max u c]
  have hφ_d (u : ℝ) : HasDerivAt φ (φ' u) u := by
    convert (((hasDerivAt_id' u).add_const c).sub (hs_d u)).div_const 2 using 1
  have hφ'_d (u : ℝ) : HasDerivAt φ' (φ'' u) u := by
    convert ((((hasDerivAt_id' u).sub_const c).div (hs_d u) (hs_pos u).ne').const_sub 1).div_const 2 using 1
    dsimp [φ'']; have : s u ^ 2 = (u - c) ^ 2 + ε ^ 2 := sq_sqrt (by positivity)
    field_simp [(hs_pos u).ne']; nlinarith
  have hφ'_nn (u : ℝ) : 0 ≤ φ' u :=
    div_nonneg (sub_nonneg.mpr ((div_le_one (hs_pos u)).mpr ((le_abs_self _).trans (hs_ge u)))) two_pos.le
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.mpr fun u ↦ (hφ'_d u).continuousAt
  have hφ''c : Continuous φ'' := Continuous.div continuous_const (by unfold s; fun_prop) fun u ↦ by
    have := hs_pos u; positivity
  let G r θ := φ (U r θ)
  let H r θ := φ' (U r θ) * P r θ
  let Gr r θ := H r θ / J r ^ 2
  let Hr r θ := φ'' (U r θ) * (P r θ ^ 2 / J r ^ 2) + φ' (U r θ) * (Frr r θ * J r - F r θ * Jrr r)
  let Htt r θ := φ'' (U r θ) * Ft r θ ^ 2 + φ' (U r θ) * (J r * Ftt r θ)
  have hGc : dCont G := (continuous_iff_continuousAt.mpr fun u ↦ (hφ_d u).continuousAt).comp_continuousOn hUc
  have hφ'U := hφ'c.comp_continuousOn hUc
  have hJ2n : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ), J p.1 ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hJn p hp)
  have hHc : dCont H := hφ'U.mul hPc
  have hHrc : dCont Hr :=
    ((hφ''c.comp_continuousOn hUc).mul ((hPc.pow 2).div (hJ'.pow 2) hJ2n)).add
      (hφ'U.mul (((hcont c2).mul hJ').sub (hF.mul (hjc c2))))
  have hUd {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : HasDerivAt (fun v ↦ U v θ) (P u θ / J u ^ 2) u :=
    (hFd hu θ).div (angMean_pK_hd q hu) (jK_pos q ⟨hu.1.le, hu.2⟩).ne'
  have hM_anti : AntitoneOn (angMean G) (Ico 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 1) (continuousOn_angMean hGc) (f' := angMean Gr)
      (fun u hu ↦ (hasDerivAt_angMean (by simpa [interior_Ico] using hu) hGc (hHc.div (hJ'.pow 2) hJ2n) fun v hv θ ↦ by
        rw [show Gr v θ = φ' (U v θ) * (P v θ / J v ^ 2) by dsimp [Gr, H]; ring]
        exact (hφ_d _).comp v (hUd hv θ)).hasDerivWithinAt) fun u hu ↦ by
      rw [interior_Ico] at hu
      have hH0 : angMean H u ≤ 0 := nonpos_of_flux_nonpos (k := k) (continuousOn_angMean hHc)
        (fun v hv ↦ hasDerivAt_angMean hv hHc hHrc fun w hw θ ↦ by
          convert (((hφ'_d _).comp w (hUd hw θ)).mul
            (((hdr c1 c2 (pKr_hd_r q) hw θ).mul (angMean_pK_hd q hw)).sub
              ((hFd hw θ).mul (angMean_pKr_hd q hw)))) using 1
          · rfl
          · dsimp [Hr, P, F, Fr, Frr, J, Jr, Jrr]; ring) (fun v hv ↦ by
          have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩; have hJ0 : 0 < J v := jK_pos q hv'
          have hHttc : Continuous (Htt v) := by
            unfold Htt; have := continuous_slice hUc hv'; have := continuous_slice (hcont c4) hv'
            have := continuous_slice (hcont c3) hv'; fun_prop
          have hII {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 (2 * π) := hg.intervalIntegrable _ _
          have h1 := hII (continuous_slice hHrc hv')
          have h2 := (hII (continuous_slice hHc hv')).const_mul (1 / v - 2 * k * v / (1 - v ^ 2))
          have h3 := (hII hHttc).div_const (v ^ 2)
          have hz : (∫ θ in (0 : ℝ)..2 * π, Htt v θ) = 0 := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ φ' (U v θ) * (J v * Ft v θ))
              (fun θ _ ↦ by
                convert (((hφ'_d _).comp θ ((hdt c0 c3 (pK_hd_t q) hv θ).div_const (J v))).mul
                  ((hdt c3 c4 (pKt_hd_t q) hv θ).const_mul (J v))) using 1
                · rfl
                · dsimp [Htt, U, F, Ft, Ftt]; field_simp [hJ0.ne']) (hII hHttc)]
            simp [U, F, Ft, pInt, pKt, pK, pD, pU, pV, cos_two_pi, sin_two_pi]
          have hi := intervalIntegral.integral_mono_on two_pi_pos.le ((h1.add h2).add h3)
            (intervalIntegrable_const (c := (0 : ℝ))) fun θ _ ↦ by
            rw [show Hr v θ + (1 / v - 2 * k * v / (1 - v ^ 2)) * H v θ + Htt v θ / v ^ 2 =
                  φ' (U v θ) * (J v * pOp k v (F v θ) (Fr v θ) (Frr v θ) (Ftt v θ) - F v θ * pOp k v (J v) (Jr v) (Jrr v) 0) +
                  φ'' (U v θ) * (P v θ ^ 2 / J v ^ 2 + Ft v θ ^ 2 / v ^ 2) by dsimp [Hr, H, Htt, P, pOp]; ring,
              angMean_pK_ode k hv, mul_zero, sub_zero]
            exact add_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (hφ'_nn (U v θ)) (mul_nonpos_of_nonneg_of_nonpos hJ0.le (hFode hv θ)))
              (mul_nonpos_of_nonpos_of_nonneg
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ε)) (by have := hs_pos (U v θ); positivity))
                (by positivity))
          rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_div, hz, zero_div, add_zero,
            intervalIntegral.integral_zero] at hi
          dsimp [angMean]; nlinarith [inv_nonneg.mpr two_pi_pos.le]) hu
      simpa only [angMean, Gr, intervalIntegral.integral_div, mul_div_assoc] using div_nonpos_of_nonpos_of_nonneg hH0 (sq_nonneg (J u))
  have hang_le {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B) (hAB : ∀ θ, A θ ≤ B θ) :
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, A θ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, B θ :=
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on two_pi_pos.le
      (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _) fun θ _ ↦ hAB θ) (inv_nonneg.mpr two_pi_pos.le)
  have h1 : angMean G r ≤ angMean (fun a b ↦ min (U a b) c) r :=
    hang_le (continuous_slice hGc hr) ((continuous_slice hUc hr).inf continuous_const) fun θ ↦ (hφ_le _).2
  have h2 : angMean (fun a b ↦ min (U a b) c) R - ε / 2 ≤ angMean G R := by
    have hmin : Continuous (fun θ ↦ min (U R θ) c) := (continuous_slice hUc hR).inf continuous_const
    have hi := hang_le (hmin.sub continuous_const) (continuous_slice hGc hR) fun θ ↦ (hφ_le _).1
    dsimp only [Pi.sub_def] at hi
    rwa [intervalIntegral.integral_sub (hmin.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ two_pi_pos.ne', one_mul] at hi
  linarith [hM_anti hr hR hrR]

/-! ### Interior and boundary lower bounds for the complex weighted projection -/

private theorem ofReal_mul_le_of_forall_lt {μ : Measure ℂ} [IsFiniteMeasure μ]
    {E : Set ℂ} {L : ℝ} {C : ℝ≥0∞} (hL : 0 < L)
    (h : ∀ ℓ ∈ Ioo (0 : ℝ) L, ENNReal.ofReal ℓ * μ E ≤ C) : ENNReal.ofReal L * μ E ≤ C :=
  le_of_tendsto (((ENNReal.continuous_mul_const (measure_ne_top _ _)).comp
    ENNReal.continuous_ofReal).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio L)))
    (Eventually.mono (Ioo_mem_nhdsLT hL) h)

private theorem weakBound_indicator {μ : Measure ℂ} [IsFiniteMeasure μ]
    {T : (ℂ → ℂ) → ℂ → ℝ≥0∞} {C : ℝ≥0∞} (hC : IsWeakTypeBound μ T C)
    {s E : Set ℂ} (hs : MeasurableSet s) (hs0 : 0 < μ s) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsub : μ E ≤ μ {z | ENNReal.ofReal (ℓ * μ.real s) < T (s.indicator (fun _ ↦ 1)) z}) :
    ENNReal.ofReal ℓ * μ E ≤ C := by
  have hsf : μ s ≠ ∞ := measure_ne_top _ _
  have hb : ENNReal.ofReal (ℓ * μ.real s) * μ E ≤ C * μ s :=
    (mul_le_mul_right hsub _).trans (by
      simpa [enorm_indicator_eq_indicator_enorm, hs] using
        hC (s.indicator (fun _ ↦ 1)) ((integrable_const (1 : ℂ)).indicator hs) (ℓ * μ.real s)
          (mul_pos hℓ (ENNReal.toReal_pos hs0.ne' hsf)))
  rw [ENNReal.ofReal_mul hℓ.le, measureReal_def, ENNReal.ofReal_toReal hsf, mul_assoc, mul_comm (μ s), ← mul_assoc] at hb
  exact (ENNReal.mul_le_mul_iff_left hs0.ne' hsf).mp hb

private theorem column_le_weakBound {α L : ℝ} {C : ℝ≥0∞} (hα : -1 < α)
    (hC : IsWeakTypeBound (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) C)
    {a : ℂ} (ha : a ∈ disk) {E : Set ℂ} (hE : E ⊆ disk)
    (hcol : ∀ z ∈ E, L ≤ ‖weightedKernel α z a‖) (hL : 0 < L) :
    ENNReal.ofReal L * weightedArea α E ≤ C := by
  let := weightedArea_isProbabilityMeasure α hα
  refine ofReal_mul_le_of_forall_lt hL fun ℓ ⟨hℓ, hℓL⟩ ↦ ?_
  let R := (1 + ‖a‖) / 2
  have ha' : ‖a‖ < 1 := (mem_disk_iff a).mp ha
  have haR : ‖a‖ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hcont : ContinuousOn (fun u : ℂ ↦ (1 - u) ^ (-(α + 2) : ℂ)) (closedBall 0 R) :=
    (continuous_const.sub continuous_id).continuousOn.cpow_const fun u hu ↦
      Complex.mem_slitPlane_iff.mpr <| .inl <| by
        have : ‖u‖ ≤ R := by simpa using hu
        change 0 < 1 - u.re; linarith [Complex.re_le_norm u]
  obtain ⟨δ, hδ, hclose⟩ := uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous hcont) ((L - ℓ) / 2) (by linarith)
  let r := min δ (R - ‖a‖); have hr : 0 < r := lt_min hδ (by linarith)
  let s := ball a r; let f : ℂ → ℂ := s.indicator (fun _ ↦ 1); let m := (weightedArea α).real s
  have hs : MeasurableSet s := isOpen_ball.measurableSet
  have hwR {w : ℂ} (hw : w ∈ s) : ‖w‖ ≤ R := by
    have : ‖w - a‖ < r := by simpa [s, dist_eq_norm] using hw
    linarith [norm_sub_norm_le w a, min_le_right δ (R - ‖a‖)]
  have hspos : 0 < weightedArea α s := pos_iff_ne_zero.mpr fun h ↦ by
    have hd := (withDensity_absolutelyContinuous' (μ := diskArea)
      (f := fun z ↦ ENNReal.ofReal ((α + 1) * (1 - ‖z‖ ^ 2) ^ α)) (by fun_prop) <|
      ae_mem_disk.mono fun z hz ↦ ne_of_gt <| ENNReal.ofReal_pos.mpr <| mul_pos (by linarith) <|
        rpow_pos_of_pos (by have : ‖z‖ < 1 := (mem_disk_iff z).mp hz; nlinarith [norm_nonneg z]) _) h
    rw [diskArea, Measure.restrict_eq_self _ fun w hw ↦ (mem_disk_iff w).mpr (by linarith [hwR hw]), area_ball] at hd
    exact (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal r ^ 2).ne' hd
  have hm : 0 < m := ENNReal.toReal_pos hspos.ne' (measure_ne_top _ _)
  refine weakBound_indicator hC hs hspos hℓ (measure_mono fun z hz ↦ ?_)
  have hz1 : ‖z‖ ≤ 1 := ((mem_disk_iff z).mp (hE hz)).le
  have hK : Integrable (weightedKernel α z) (weightedArea α) := by
    simpa only [mul_one] using integrable_weightedKernel_mul hα (integrable_const (1 : ℂ)) (hE hz)
  have herr : ‖weightedProjection α f z - (m : ℂ) * weightedKernel α z a‖ ≤ (L - ℓ) / 2 * m := by
    rw [show weightedProjection α f z - (m : ℂ) * weightedKernel α z a =
        ∫ w in s, weightedKernel α z w - weightedKernel α z a ∂weightedArea α by
      rw [integral_sub hK.integrableOn (integrable_const _), setIntegral_const, Complex.real_smul,
        weightedProjection, ← integral_indicator hs]
      congr 1; exact integral_congr_ae <| .of_forall fun w ↦ by by_cases hw : w ∈ s <;> simp [f, hw]]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun w hw ↦ ?_
    have hwa : ‖w - a‖ < r := by simpa [s, dist_eq_norm] using hw
    have hmem {u : ℂ} (hu : ‖u‖ ≤ R) : z * star u ∈ closedBall 0 R := by
      simp only [mem_closedBall, dist_zero_right, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg u) hz1).trans hu
    have hdist : dist (z * star w) (z * star a) < δ := by
      rw [dist_eq_norm, ← mul_sub, ← star_sub, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt (hwa.trans_le (min_le_left _ _))
    exact (by simpa only [weightedKernel, dist_eq_norm] using hclose _ (hmem (hwR hw)) _ (hmem haR.le) hdist : _ < _).le
  have hrev := norm_sub_norm_le ((m : ℂ) * weightedKernel α z a) (weightedProjection α f z)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, norm_of_nonneg hm.le] at hrev
  have hout : ℓ * m < ‖weightedProjection α f z‖ := by nlinarith [hcol z hz]
  simpa only [mem_ofPred_eq, ← ofReal_norm] using (ENNReal.ofReal_lt_ofReal_iff ((mul_pos hℓ hm).trans hout)).mpr hout

theorem one_le_weightedProjection_constant (α : ℝ) (hα : -1 < α) :
    1 ≤ weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) := by
  let := weightedArea_isProbabilityMeasure α hα
  refine le_sInf fun C hC ↦ ?_
  have hd : weightedArea α disk = 1 :=
    (measure_congr ((ae_mem_disk_weightedArea α).mono fun _ h ↦ by simp [h])).trans measure_univ
  simpa [hd] using column_le_weakBound hα hC (a := 0) (by simp) Subset.rfl
    (fun z _ ↦ by simp [weightedKernel]) one_pos

theorem boundaryConstant_le_weightedProjection_constant (α : ℝ) (hα : 0 ≤ α) :
    ENNReal.ofReal (boundaryConstant α) ≤
      weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) := by
  have hα' : -1 < α := by linarith
  let := weightedArea_isProbabilityMeasure α hα'
  let cap (R : ℝ) : Set ℂ := disk ∩ ball 1 R
  let capP (R : ℝ) (u : ℂ) : ℝ := if R * ‖u‖ ^ 2 < 2 * u.re then (2 * u.re - R * ‖u‖ ^ 2) ^ α else 0
  have hcap_m (R : ℝ) : AEStronglyMeasurable (capP R) diskArea :=
    ((by fun_prop : Measurable fun u : ℂ ↦ (2 * u.re - R * ‖u‖ ^ 2) ^ α).ite
      (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const).aestronglyMeasurable
  have hcap_le {R : ℝ} (hR : 0 ≤ R) : ∀ᵐ u ∂diskArea, ‖capP R u‖ ≤ 2 ^ α :=
    ae_mem_disk.mono fun u hu ↦ by
      dsimp only [capP]; split_ifs with h
      · rw [norm_of_nonneg (rpow_nonneg (by linarith) _)]
        exact rpow_le_rpow (by linarith)
          (by nlinarith [(mem_disk_iff u).mp hu, Complex.re_le_norm u, mul_nonneg hR (sq_nonneg ‖u‖)]) hα
      · simp; positivity
  have hnorm_aff (R : ℝ) (u : ℂ) : ‖1 - (R : ℂ) * u‖ ^ 2 = 1 - 2 * R * u.re + R ^ 2 * ‖u‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hhalf_int : (∫ u, capP 0 u ∂diskArea) = gammaConstant α / (α + 2) := by
    have hcirc {r : ℝ} (hr : 0 < r) : circleAverage (capP 0) 0 r = r ^ α * gammaConstant α / 2 := by
      rw [circleAverage_eq_integral_add (-(π / 2)), smul_eq_mul,
        intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
      have heq : (∫ θ in Ioo (0 : ℝ) (2 * π), capP 0 (circleMap 0 r (θ + -(π / 2)))) =
          ∫ θ in Ioo (0 : ℝ) (2 * π), (Ioo 0 π).indicator (fun θ ↦ (2 * r) ^ α * sin θ ^ α) θ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        dsimp only [capP]; rw [zero_mul, sub_zero, circleMap_zero_re, ← sub_eq_add_neg, cos_sub_pi_div_two]
        by_cases hπ : θ < π
        · have hs := sin_pos_of_pos_of_lt_pi hθ.1 hπ
          rw [indicator_of_mem (show θ ∈ Ioo 0 π from ⟨hθ.1, hπ⟩), ite_eq_left (by positivity),
            show 2 * (r * sin θ) = (2 * r) * sin θ by ring, mul_rpow (by positivity) hs.le]
        · have hs : sin θ ≤ 0 := by
            simpa using sin_nonpos_of_nonpos_of_neg_pi_le
              (show θ - 2 * π ≤ 0 by linarith [hθ.2]) (show -π ≤ θ - 2 * π by linarith)
          rw [indicator_of_notMem (by simp [hπ]), ite_eq_right (by nlinarith)]
      rw [heq, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right (by linarith [pi_pos])),
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le,
        integral_sin_rpow hα', mul_rpow (by norm_num) hr.le]
      field_simp [pi_pos.ne', (rpow_pos_of_pos two_pos α).ne']
    rw [integral_diskArea_eq_circleAverage ((integrable_const _).mono' (hcap_m 0) (hcap_le le_rfl)),
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [hcirc hr.1, smul_eq_mul, show 2 * r * (r ^ α * gammaConstant α / 2) = gammaConstant α * r ^ (α + 1) by
          rw [rpow_add hr.1, rpow_one]; ring],
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (.inl (by linarith)), one_rpow, zero_rpow (by linarith), sub_zero]
    ring
  have hlim_real : Tendsto (fun R ↦ R ^ (-(α + 2)) * (weightedArea α).real (cap R))
      (𝓝[>] (0 : ℝ)) (𝓝 (boundaryConstant α)) := by
    have hdom : Tendsto (fun R ↦ ∫ u, capP R u ∂diskArea) (𝓝[>] (0 : ℝ))
        (𝓝 (gammaConstant α / (α + 2))) := by
      rw [← hhalf_int]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ) ^ α) (.of_forall hcap_m)
        (Eventually.mono self_mem_nhdsWithin fun R (hR : 0 < R) ↦ hcap_le hR.le) (integrable_const _) (.of_forall fun u ↦ ?_)
      by_cases hu : 0 < u.re
      · have hbase : Tendsto (fun R : ℝ ↦ 2 * u.re - R * ‖u‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (2 * u.re)) := by
          simpa using ((by fun_prop : Continuous fun R : ℝ ↦ 2 * u.re - R * ‖u‖ ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [capP, hu] using (hbase.rpow_const (.inl (by positivity))).congr' <|
          (hbase.eventually (lt_mem_nhds (by positivity : 0 < 2 * u.re))).mono fun R hR ↦ by
            rw [ite_eq_left (by linarith)]
      · simpa [capP, hu] using tendsto_const_nhds.congr' <|
          Eventually.mono (self_mem_nhdsWithin (s := Ioi 0)) fun R (hR : 0 < R) ↦ by
            rw [ite_eq_right (by nlinarith [le_of_not_gt hu, mul_nonneg hR.le (sq_nonneg ‖u‖)])]
    have hlim := hdom.const_mul (α + 1)
    rw [show (α + 1) * (gammaConstant α / (α + 2)) = boundaryConstant α by unfold boundaryConstant; ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
    have hcap_mem (u : ℂ) : 1 - (R : ℂ) * u ∈ cap R ↔ u ∈ disk ∧ R * ‖u‖ ^ 2 < 2 * u.re := by
      have h1 : 1 - (R : ℂ) * u ∈ disk ↔ R * ‖u‖ ^ 2 < 2 * u.re := by
        rw [mem_disk_iff]; constructor <;> intro h <;> nlinarith [hnorm_aff R u, norm_nonneg (1 - (R : ℂ) * u)]
      have h2 : 1 - (R : ℂ) * u ∈ ball 1 R ↔ u ∈ disk := by
        simp [mem_ball, norm_of_nonneg hR.le, mul_lt_iff_lt_one_right hR]
      simp only [cap, mem_inter_iff, h1, h2, and_comm]
    let g := (cap R).indicator (fun z ↦ (1 - ‖z‖ ^ 2) ^ α)
    have haff : (∫ u, g (1 - (R : ℂ) * u) ∂area) = (R ^ 2)⁻¹ * ∫ z, g z ∂area := by
      have hc := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) (fun z : ℂ ↦ g (1 - z)) R (hR := hR.le)
      rw [Complex.finrank_real_complex, integral_sub_left_eq_self _ volume 1] at hc
      simp only [Complex.real_smul, smul_eq_mul] at hc
      simp only [area, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π⁻¹), smul_eq_mul]
      rw [hc]; ring
    have hind (u : ℂ) : g (1 - (R : ℂ) * u) = R ^ α * disk.indicator (capP R) u := by
      by_cases hu : u ∈ disk
      · by_cases hp : R * ‖u‖ ^ 2 < 2 * u.re
        · dsimp only [g, capP]
          rw [indicator_of_mem hu, indicator_of_mem ((hcap_mem u).mpr ⟨hu, hp⟩), ite_eq_left hp, hnorm_aff,
            show 1 - (1 - 2 * R * u.re + R ^ 2 * ‖u‖ ^ 2) = R * (2 * u.re - R * ‖u‖ ^ 2) by ring,
            mul_rpow hR.le (by linarith)]
        · simp [g, capP, hcap_mem, hu, hp]
      · simp [g, hcap_mem, hu]
    simp_rw [hind] at haff
    rw [integral_const_mul, integral_indicator measurableSet_disk] at haff
    have hmass : (weightedArea α).real (cap R) = (α + 1) * ∫ z, g z ∂area := by
      rw [← integral_indicator_one (measurableSet_disk.inter isOpen_ball.measurableSet),
        integral_weightedArea_eq_diskArea hα', diskArea, ← integral_indicator measurableSet_disk, ← integral_const_mul]
      exact integral_congr_ae <| .of_forall fun z ↦ by
        by_cases hzd : z ∈ disk <;> by_cases hzb : z ∈ ball (1 : ℂ) R <;> simp [g, cap, hzd, hzb]
    have hp : R ^ (-(α + 2)) * R ^ α * R ^ 2 = 1 := by
      rw [← rpow_add hR, ← rpow_natCast R 2, ← rpow_add hR,
        show -(α + 2) + α + (2 : ℕ) = (0 : ℝ) by push_cast; ring, rpow_zero]
    change R ^ α * ∫ u, capP R u ∂diskArea = _ at haff
    field_simp [hR.ne'] at haff; rw [hmass, ← haff]
    linear_combination -(α + 1) * (∫ u, capP R u ∂diskArea) * hp
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real) ?_
  filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
  dsimp only [Function.comp_def]
  rw [ENNReal.ofReal_mul (rpow_nonneg hR.le _), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine le_sInf fun C hC ↦ ?_
  have hp : Tendsto (fun t : ℝ ↦ (R + 1 - t) ^ (-(α + 2))) (𝓝[<] 1) (𝓝 (R ^ (-(α + 2)))) := by
    simpa using (((by fun_prop : Continuous fun t : ℝ ↦ R + 1 - t).tendsto 1).rpow_const
      (p := -(α + 2)) (.inl (by linarith))).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((ENNReal.continuous_mul_const (measure_ne_top (weightedArea α) (cap R))).continuousAt.tendsto.comp
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp)) ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ⟨ht, ht1⟩
  have ha : (t : ℂ) ∈ disk := by simp [mem_disk_iff, abs_of_nonneg ht.le, ht1]
  refine column_le_weakBound hα' hC ha inter_subset_left (fun z hz ↦ ?_) (rpow_pos_of_pos (by linarith) _)
  rw [norm_weightedKernel]
  refine rpow_le_rpow_of_nonpos ((sub_pos.mpr ((mem_disk_iff z).mp hz.1)).trans_le
    (kernel_denominator_norm_lower z ha)) ?_ (by linarith)
  have hzR : ‖1 - z‖ < R := by simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz.2
  have htr := norm_add_le (1 - z) ((1 - (t : ℂ)) * z)
  rw [show (1 - z) + (1 - (t : ℂ)) * z = 1 - z * star (t : ℂ) by simp; ring, norm_mul,
    show ‖1 - (t : ℂ)‖ = 1 - t by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, norm_of_nonneg (sub_nonneg.mpr ht1.le)]] at htr
  nlinarith [((mem_disk_iff z).mp hz.1).le]

/-! ### Sharp positive weighted constants and the complex weighted upper bound -/

private def massRadius (α y : ℝ) : ℝ := sqrt (1 - y ^ (α + 1)⁻¹)

private theorem massRadius_mem {α y : ℝ} (hα : -1 < α) (hy : y ∈ Ioo (0 : ℝ) 1) :
    massRadius α y ∈ Ioo (0 : ℝ) 1 :=
  ⟨sqrt_pos.mpr (sub_pos.mpr (rpow_lt_one hy.1.le hy.2 (inv_pos.mpr (by linarith)))),
    (sqrt_lt' one_pos).mpr (by simpa using sub_lt_self (1 : ℝ) (rpow_pos_of_pos hy.1 (α + 1)⁻¹))⟩

private theorem massRadius_sq {α y : ℝ} (hα : -1 < α) (hy : y ∈ Ioo (0 : ℝ) 1) :
    (1 - massRadius α y ^ 2) ^ (α + 1) = y := by
  have hp : 0 < α + 1 := by linarith
  dsimp [massRadius]
  rw [sq_sqrt (sub_nonneg.mpr (rpow_lt_one hy.1.le hy.2 (inv_pos.mpr hp)).le),
    sub_sub_cancel, rpow_inv_rpow hy.1.le hp.ne']

private theorem integral_weightedArea_eq_circleAverage_mass {α : ℝ} (hα : -1 < α) {f : ℂ → ℝ}
    (hf : Integrable f (weightedArea α)) :
    ∫ z, f z ∂weightedArea α = ∫ y in (0 : ℝ)..1, circleAverage f 0 (massRadius α y) := by
  have hp : 0 < α + 1 := by linarith
  let φ r : ℝ := (1 - r ^ 2) ^ (α + 1)
  have him : φ '' Ioo 0 1 = Ioo 0 1 := by
    ext y; constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _,
        rpow_lt_one (by nlinarith [hr.1, hr.2]) (by nlinarith [hr.1]) hp⟩
    · intro hy; exact ⟨massRadius α y, massRadius_mem hα hy, massRadius_sq hα hy⟩
  have hsub : (∫ y in Ioo (0 : ℝ) 1, circleAverage f 0 (massRadius α y)) =
      ∫ r in Ioo (0 : ℝ) 1, (2 * r * ((α + 1) * (1 - r ^ 2) ^ α)) • circleAverage f 0 r := by
    nth_rw 1 [← him]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (f' := fun r ↦ -(2 * r * ((α + 1) * (1 - r ^ 2) ^ α)))
      (fun r hr ↦ by
        have hr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        convert ((((hasDerivAt_id' r).pow 2).const_sub 1).rpow_const (p := α + 1) (.inl hr2.ne')).hasDerivWithinAt using 1
        rw [add_sub_cancel_right]; dsimp; ring)
      fun r hr s hs hrs ↦ by
        have h1 := (rpow_left_inj (by nlinarith [hr.1, hr.2]) (by nlinarith [hs.1, hs.2]) hp.ne').mp hrs
        nlinarith [hr.1, hs.1]]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      have hr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hr1 := hr.1
      rw [abs_neg, abs_of_pos (by positivity),
        show massRadius α (φ r) = r by
          dsimp [massRadius, φ]; rw [rpow_rpow_inv hr2.le hp.ne', sub_sub_cancel, sqrt_sq hr.1.le]]
  have hwf : Integrable (fun z ↦ ((α + 1) * (1 - ‖z‖ ^ 2) ^ α) • f z) diskArea :=
    ((integrable_withDensity_iff_integrable_smul'
      (by fun_prop : Measurable fun z : ℂ ↦ ENNReal.ofReal ((α + 1) * (1 - ‖z‖ ^ 2) ^ α))
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hf).congr
      ((weightedDensity_nonneg_ae hα).mono fun _ hz ↦ by simp only [ENNReal.toReal_ofReal hz])
  rw [integral_weightedArea_eq_diskArea hα, integral_diskArea_eq_circleAverage hwf,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hsub]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [mul_smul (2 * r)]; congr 1; rw [← circleAverage_fun_smul]
  exact circleAverage_congr_sphere fun z hz ↦ by
    rw [show ‖z‖ = r by simpa only [mem_sphere, dist_zero_right, abs_of_pos hr.1] using hz]

private theorem integral_le_of_finite_diff {A G : ℝ → ℝ} {M : ℝ}
    (hA : IntegrableOn A (Icc 0 1)) (hG : IntegrableOn G (Icc 0 1))
    (h0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ G y) (hM : ∀ y ∈ Ioc (0 : ℝ) 1, G y ≤ M)
    (hshift : ∀ y h : ℝ, 0 < y → 0 < h → y + h < 1 → h * A (y + h) ≤ G (y + h) - G y) :
    (∫ y in (0 : ℝ)..1, A y) ≤ M := by
  have hI {F : ℝ → ℝ} (hF : IntegrableOn F (Icc 0 1)) {u v : ℝ}
      (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : IntervalIntegrable F volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (hF.mono_set (Icc_subset_Icc hu hv))
  refine le_on_closure (s := Ioo (0 : ℝ) 1) (f := fun h ↦ ∫ y in h..1, A y) (g := fun _ ↦ M)
    (fun h hh ↦ ?_)
    (by simpa [closure_Ioo zero_ne_one] using
      intervalIntegral.continuousOn_primitive_interval_left (show IntegrableOn A (uIcc 0 1) by simpa using hA))
    continuousOn_const (by simp)
  have h1h : 0 < 1 - h := sub_pos.mpr hh.2
  have hAc : IntervalIntegrable (fun y ↦ A (y + h)) volume 0 (1 - h) := by
    rw [IntervalIntegrable.comp_add_right_iff]; simpa using hI hA hh.1.le hh.2.le le_rfl
  have hGc : IntervalIntegrable (fun y ↦ G (y + h)) volume 0 (1 - h) := by
    rw [IntervalIntegrable.comp_add_right_iff]; simpa using hI hG hh.1.le hh.2.le le_rfl
  have hG0 := hI hG le_rfl h1h.le (by linarith [hh.1])
  have hi : (∫ y in (0 : ℝ)..1 - h, h * A (y + h)) ≤ ∫ y in (0 : ℝ)..1 - h, (G (y + h) - G y) := by
    rw [intervalIntegral.integral_of_le h1h.le, intervalIntegral.integral_of_le h1h.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on ((hAc.const_mul h).1.mono_set Ioo_subset_Ioc_self)
      ((hGc.sub hG0).1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun y hy ↦
        hshift y h hy.1 hh.1 (by linarith [hy.2])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hGc hG0,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
    zero_add, sub_add_cancel,
    intervalIntegral.integral_interval_sub_interval_comm'
      (hI hG hh.1.le hh.2.le le_rfl) hG0 (hI hG le_rfl hh.1.le hh.2.le).symm] at hi
  have hlo : 0 ≤ ∫ y in (0 : ℝ)..h, G y :=
    intervalIntegral.integral_nonneg hh.1.le fun y hy ↦ h0 y ⟨hy.1, hy.2.trans hh.2.le⟩
  have hhi : (∫ y in 1 - h..1, G y) ≤ h * M :=
    (intervalIntegral.integral_mono_on (by linarith [hh.1]) (hI hG h1h.le (by linarith [hh.1]) le_rfl)
      intervalIntegrable_const fun y hy ↦ hM y ⟨h1h.trans_le hy.1, hy.2⟩).trans_eq (by simp)
  exact (mul_le_mul_iff_of_pos_left hh.1).mp (by linarith)

theorem isWeakTypeBound_weightedPositiveProjection {α : ℝ} (hα : -1 < α) :
    IsWeakTypeBound (weightedArea α) (weightedPositiveProjection α)
      (ENNReal.ofReal (gammaConstant α)) := by
  let := weightedArea_isProbabilityMeasure α hα
  intro f hf t ht
  let s := t / gammaConstant α; have hs : 0 < s := div_pos ht (gammaConstant_pos hα)
  let U := weightedDiskPotential α f; let ρ := massRadius α
  have hU : Measurable U := by
    have hnum : Measurable (fun z : ℂ ↦ ∫ w, ‖weightedKernel α z w‖ * ‖f w‖ ∂weightedArea α) := by
      let g := hf.norm.aestronglyMeasurable.mk
      have hm : StronglyMeasurable (fun p : ℂ × ℂ ↦ ‖weightedKernel α p.1 p.2‖ * g p.2) :=
        ((by simp_rw [norm_weightedKernel]; fun_prop :
          Measurable fun p : ℂ × ℂ ↦ ‖weightedKernel α p.1 p.2‖).stronglyMeasurable).mul
          (hf.norm.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
      rw [show (fun z : ℂ ↦ ∫ w, ‖weightedKernel α z w‖ * ‖f w‖ ∂weightedArea α) =
          fun z ↦ ∫ w, ‖weightedKernel α z w‖ * g w ∂weightedArea α from
        funext fun z ↦ integral_congr_ae (hf.norm.aestronglyMeasurable.ae_eq_mk.mono fun w hw ↦
          congrArg (‖weightedKernel α z w‖ * ·) hw)]
      exact hm.integral_prod_right'.measurable
    have hden : Measurable (fun z : ℂ ↦ jK (-(α + 2) / 2) ‖z‖) := by
      simp only [jK, angMean, intervalIntegral.integral_of_le two_pi_pos.le]
      exact measurable_const.mul ((by unfold pK pD pU; fun_prop : Measurable fun p : ℂ × ℝ ↦
        pK (-(α + 2) / 2) 1 ‖p.1‖ p.2).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc (0 : ℝ) (2 * π)))).measurable
    exact hnum.div hden
  have hUpos (z : ℂ) : 0 ≤ U z := div_nonneg (integral_nonneg fun _ ↦ by positivity) <|
    mul_nonneg (inv_nonneg.mpr two_pi_pos.le) <| intervalIntegral.integral_nonneg two_pi_pos.le fun θ _ ↦ by
      rw [pK, pD_eq_norm_sq]; positivity
  have hρ : Measurable ρ := by unfold ρ massRadius; fun_prop
  have hp : 0 < α + 1 := by linarith
  have hρ_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : ρ y ∈ Ioo (0 : ℝ) 1 := massRadius_mem hα hy
  have hci {g : ℂ → ℝ} (hg : Measurable g) {M : ℝ} (hb : ∀ z, ‖g z‖ ≤ M) (r : ℝ) : CircleIntegrable g 0 r := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Icc_of_le two_pi_pos.le]
    exact Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
      (hg.comp (continuous_circleMap 0 r).measurable).aestronglyMeasurable (.of_forall fun _ ↦ hb _)
  have hciL (y r : ℝ) : CircleIntegrable (fun z ↦ if s * y < U z then (1 : ℝ) else 0) 0 r :=
    hci (measurable_const.ite (measurableSet_lt measurable_const hU) measurable_const) (M := 1)
      (fun _ ↦ by split_ifs <;> norm_num) r
  have hciC {c : ℝ} (hc : 0 ≤ c) (r : ℝ) : CircleIntegrable (fun z ↦ min (U z) c) 0 r :=
    hci (hU.inf measurable_const) (fun z ↦ by
      dsimp only [Pi.inf_apply]; rw [norm_of_nonneg (le_min (hUpos z) hc)]; exact min_le_right _ _) r
  let L y := circleAverage (fun z ↦ if s * y < U z then (1 : ℝ) else 0) 0 (ρ y)
  let G y := circleAverage (fun z ↦ min (U z) (s * y)) 0 (ρ y)
  have hpt : Measurable (fun p : ℝ × ℝ ↦ circleMap 0 (ρ p.1) p.2) :=
    circleMap.continuous.measurable.comp ((hρ.comp measurable_fst).prodMk measurable_snd)
  have hmeas {F : ℝ → ℂ → ℝ} (hF : Measurable fun p : ℝ × ℝ ↦ F p.1 (circleMap 0 (ρ p.1) p.2)) :
      Measurable (fun y ↦ circleAverage (F y) 0 (ρ y)) := by
    simp only [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le two_pi_pos.le]
    exact measurable_const.mul (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) (2 * π)))).measurable
  have hLint : IntegrableOn L (Icc 0 1) :=
    Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
      (hmeas (measurable_const.ite (measurableSet_lt (measurable_const.mul measurable_fst) (hU.comp hpt))
        measurable_const)).aestronglyMeasurable (M := 1) <| .of_forall fun y ↦ by
      rw [norm_of_nonneg (circleAverage_nonneg_of_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
      exact circleAverage_mono_on_of_le_circle (hciL y _) fun _ _ ↦ by split_ifs <;> norm_num
  have hGint : IntegrableOn G (Icc 0 1) :=
    Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
      (hmeas ((hU.comp hpt).inf (measurable_const.mul measurable_fst))).aestronglyMeasurable (M := s) <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [norm_of_nonneg (circleAverage_nonneg_of_nonneg fun z _ ↦ le_min (hUpos z) (mul_nonneg hs.le hy.1))]
      exact (circleAverage_mono_on_of_le_circle (hciC (mul_nonneg hs.le hy.1) _) fun _ _ ↦ min_le_right _ _).trans
        (mul_le_of_le_one_right hs.le hy.2)
  have hi : (∫ y in (0 : ℝ)..1, s * L y) ≤ ∫ w, ‖f w‖ ∂weightedArea α := by
    refine integral_le_of_finite_diff (hLint.const_mul s) hGint
      (fun y hy ↦ circleAverage_nonneg_of_nonneg fun z _ ↦ le_min (hUpos z) (mul_nonneg hs.le hy.1))
      (fun y hy ↦ by
        have h := antitoneOn_circleAverage_min_weightedDiskPotential hf (s * y)
          (show (0 : ℝ) ∈ Ico 0 1 by simp)
          ⟨sqrt_nonneg _, (sqrt_lt' one_pos).mpr (show 1 - y ^ (α + 1)⁻¹ < 1 ^ 2 by
            simpa using rpow_pos_of_pos hy.1 (α + 1)⁻¹)⟩ (sqrt_nonneg _)
        simp only [circleAverage_zero, weightedDiskPotential, norm_zero, jK_zero,
          div_one, weightedKernel, zero_mul, sub_zero, Complex.one_cpow, norm_one, one_mul] at h
        exact h.trans (min_le_left _ _)) fun y h hy hh hyh ↦ ?_
    have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy, by linarith⟩
    have hyh' : y + h ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hyh⟩
    have hmono := antitoneOn_circleAverage_min_weightedDiskPotential hf (s * y)
      ⟨(hρ_mem hyh').1.le, (hρ_mem hyh').2⟩ ⟨(hρ_mem hy').1.le, (hρ_mem hy').2⟩
      (sqrt_le_sqrt <| sub_le_sub_left (rpow_le_rpow hy.le (by linarith) (inv_nonneg.mpr hp.le)) 1)
    have hinc : (h * s) * L (y + h) ≤ G (y + h) - circleAverage (fun z ↦ min (U z) (s * y)) 0 (ρ (y + h)) := by
      have hc : s * y ≤ s * (y + h) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      have h1 := hciC (mul_nonneg hs.le hyh'.1.le) (ρ (y + h))
      have h2 := hciC (mul_nonneg hs.le hy.le) (ρ (y + h))
      have havg := circleAverage_mono ((hciL (y + h) _).const_smul (a := h * s)) (h1.sub h2) fun z _ ↦ by
        dsimp only [Pi.smul_apply, Pi.sub_apply]
        by_cases hz : s * (y + h) < U z
        · rw [ite_eq_left hz, smul_eq_mul, mul_one, min_eq_right hz.le, min_eq_right (hc.trans hz.le)]; linarith
        · rw [ite_eq_right hz, smul_eq_mul, mul_zero]; exact sub_nonneg.mpr (min_le_min_left _ hc)
      rwa [circleAverage_smul, circleAverage_sub h1 h2] at havg
    nlinarith
  let S := {z : ℂ | s * (1 - ‖z‖ ^ 2) ^ (α + 1) < U z}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) hU
  have hLeq : (∫ y in (0 : ℝ)..1, L y) = (weightedArea α).real S := by
    have heq : (∫ y in (0 : ℝ)..1, L y) =
        ∫ y in (0 : ℝ)..1, circleAverage (S.indicator (fun _ ↦ (1 : ℝ))) 0 (ρ y) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ circleAverage_congr_sphere fun z hz ↦ ?_
      have hr := hρ_mem hy; have hn : ‖z‖ = ρ y := by simpa [abs_of_pos hr.1] using hz
      have hpred : z ∈ S ↔ s * y < U z := by simp only [S, mem_ofPred_eq, hn, ρ, massRadius_sq hα hy]
      by_cases hzS : z ∈ S <;> simp [hzS, hpred.mp, (not_congr hpred).mp]
    rw [heq, ← integral_weightedArea_eq_circleAverage_mass hα ((integrable_const 1).indicator hS)]
    simpa using integral_indicator_const (μ := weightedArea α) (1 : ℝ) hS
  rw [intervalIntegral.integral_const_mul, hLeq] at hi
  have hm : weightedArea α {z | ENNReal.ofReal t < weightedPositiveProjection α f z} ≤ weightedArea α S := by
    refine measure_mono_ae ((ae_mem_disk_weightedArea α).mono fun z hz hlev ↦ ?_)
    have hz1 := (mem_disk_iff z).mp hz
    have hJ : 0 < jK (-(α + 2) / 2) ‖z‖ := jK_pos _ ⟨norm_nonneg z, hz1⟩
    have hlt : weightedPositiveProjection α f z < ∞ := by
      simpa only [weightedPositiveProjection, enorm_mul, ofReal_norm] using
        hasFiniteIntegral_iff_enorm.mp (integrable_weightedKernel_mul hα hf hz).hasFiniteIntegral
    have hF : t < ∫ w, ‖weightedKernel α z w‖ * ‖f w‖ ∂weightedArea α := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
        (by simpa only [norm_mul] using (integrable_weightedKernel_mul hα hf hz).norm.aestronglyMeasurable)]
      simpa only [weightedPositiveProjection, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] using
        (ENNReal.ofReal_lt_iff_lt_toReal ht.le hlt.ne).mp hlev
    have hrm : (1 - ‖z‖ ^ 2) ^ (α + 1) * jK (-(α + 2) / 2) ‖z‖ ≤ gammaConstant α := by
      rw [radialMass_mul_jK α ⟨norm_nonneg z, hz1⟩]
      exact ge_of_tendsto (tendsto_jK_one hα) <| Eventually.mono (Ioo_mem_nhdsLT hz1) fun R hR ↦
        angMean_pK_one_mono (α / 2) ⟨norm_nonneg z, hz1⟩ ⟨(norm_nonneg z).trans hR.1.le, hR.2⟩ hR.1.le
    change s * (1 - ‖z‖ ^ 2) ^ (α + 1) < weightedDiskPotential α f z
    rw [weightedDiskPotential, lt_div_iff₀ hJ]
    have hsc := mul_le_mul_of_nonneg_left hrm hs.le
    rw [div_mul_cancel₀ t (gammaConstant_pos hα).ne'] at hsc
    nlinarith
  have he := ENNReal.ofReal_le_ofReal (show t * (weightedArea α).real {z | ENNReal.ofReal t < weightedPositiveProjection α f z} ≤
      gammaConstant α * ∫ w, ‖f w‖ ∂weightedArea α by
    have h2 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) hm) hs.le).trans hi)
      (gammaConstant_pos hα).le
    rwa [← mul_assoc, mul_div_cancel₀ t (gammaConstant_pos hα).ne'] at h2)
  rwa [ENNReal.ofReal_mul ht.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_mul (gammaConstant_pos hα).le, ofReal_integral_norm_eq_lintegral_enorm hf] at he

theorem weightedPositiveProjection_constant_eq (α : ℝ) (hα : -1 < α) :
    weakTypeConstant (weightedArea α) (weightedPositiveProjection α) =
      ENNReal.ofReal (gammaConstant α) := by
  let := weightedArea_isProbabilityMeasure α hα
  refine le_antisymm (sInf_le (isWeakTypeBound_weightedPositiveProjection hα))
    (le_sInf fun C hC ↦ le_of_tendsto
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| (tendsto_jK_one hα).congr' <|
        Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun _ hr ↦ (radialMass_mul_jK α ⟨hr.1.le, hr.2⟩).symm) ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
  have hnorm_lim : Tendsto (fun t : ℝ ↦ jK (-(α + 2) / 2) (t * R)) (𝓝[<] 1) (𝓝 (jK (-(α + 2) / 2) R)) :=
    (continuousOn_j (continuousOn_pK_all _).1 R ⟨hR.1.le, hR.2⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuousAt_id (x := (1 : ℝ))).mul_const R).tendsto.mono_left nhdsWithin_le_nhds,
        Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun _ ht ↦
          ⟨mul_nonneg ht.1.le hR.1.le, (mul_le_of_le_one_left hR.1.le ht.2.le).trans_lt hR.2⟩⟩
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hnorm_lim.const_mul ((1 - R ^ 2) ^ (α + 1)))) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have htR : t * R ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg ht.1.le hR.1.le, (mul_le_of_le_one_left hR.1.le ht.2.le).trans_lt hR.2⟩
  let Jt := jK (-(α + 2) / 2) (t * R); let s := {w : ℂ | t < ‖w‖}; let sR := {w : ℂ | R < ‖w‖}
  rw [Function.comp_apply, show ENNReal.ofReal ((1 - R ^ 2) ^ (α + 1) * Jt) = ENNReal.ofReal Jt * weightedArea α sR by
    rw [weightedArea_Ioi_norm hα hR.1.le hR.2.le, ← ENNReal.ofReal_mul (jK_pos _ htR).le, mul_comm]]
  refine ofReal_mul_le_of_forall_lt (jK_pos (-(α + 2) / 2) htR) fun ℓ hℓ ↦ ?_
  have hs : MeasurableSet s := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hspos : 0 < weightedArea α s := by
    rw [weightedArea_Ioi_norm hα ht.1.le ht.2.le]; exact ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _)
  let m := (weightedArea α).real s; have hm : 0 < m := ENNReal.toReal_pos hspos.ne' (measure_ne_top _ _)
  refine weakBound_indicator hC hs hspos hℓ.1 (measure_mono_ae ((ae_mem_disk_weightedArea α).mono fun z hzd hz ↦ ?_))
  have hz1 : ‖z‖ < 1 := (mem_disk_iff z).mp hzd
  have hK : Integrable (fun w ↦ ‖weightedKernel α z w‖) (weightedArea α) := by
    simpa only [mul_one] using (integrable_weightedKernel_mul hα (integrable_const (1 : ℂ)) hzd).norm
  have hproj : weightedPositiveProjection α (s.indicator (fun _ ↦ 1)) z =
      ENNReal.ofReal (∫ w in s, ‖weightedKernel α z w‖ ∂weightedArea α) := by
    rw [ofReal_integral_eq_lintegral_ofReal hK.integrableOn (.of_forall fun _ ↦ norm_nonneg _),
      weightedPositiveProjection, ← lintegral_indicator hs]
    exact lintegral_congr fun w ↦ by by_cases hw : w ∈ s <;> simp [hw, ← ofReal_norm]
  have hlow : Jt * m ≤ ∫ w in s, ‖weightedKernel α z w‖ ∂weightedArea α := by
    rw [← sub_nonneg, show (∫ w in s, ‖weightedKernel α z w‖ ∂weightedArea α) - Jt * m =
          ∫ w, s.indicator (fun w ↦ ‖weightedKernel α z w‖ - Jt) w ∂weightedArea α by
        rw [integral_indicator hs, integral_sub hK.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul, mul_comm],
      integral_weightedArea_eq_circleAverage_mass hα
        (f := s.indicator (fun w ↦ ‖weightedKernel α z w‖ - Jt)) ((hK.sub (integrable_const _)).indicator hs),
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_
    set r := massRadius α y; have hr : r ∈ Ioo (0 : ℝ) 1 := massRadius_mem hα hy
    have hw' {w : ℂ} (hw : w ∈ sphere (0 : ℂ) |r|) : ‖w‖ = r := by simpa [abs_of_pos hr.1] using hw
    by_cases htr : t < r
    · have hci1 : CircleIntegrable (fun w ↦ ‖weightedKernel α z w‖) 0 r :=
        ((continuousOn_weightedKernel α hzd).norm.mono fun w hw ↦
          (mem_disk_iff w).mpr (by rw [hw' hw]; exact hr.2)).circleIntegrable'
      rw [circleAverage_congr_sphere (c := 0) (R := r)
            (f₂ := fun w ↦ ‖weightedKernel α z w‖ - Jt) fun w hw ↦ by
            simp only [indicator_of_mem (show w ∈ s by simpa [s, hw' hw] using htr)],
        circleAverage_fun_sub hci1 continuousOn_const.circleIntegrable',
        circleAverage_weightedKernel_norm α z r, circleAverage_const, sub_nonneg]
      exact angMean_pK_one_mono _ htR
        ⟨mul_nonneg hr.1.le (norm_nonneg z), (mul_le_of_le_one_left (norm_nonneg z) hr.2.le).trans_lt hz1⟩
        (mul_le_mul htr.le (le_of_lt hz) hR.1.le hr.1.le)
    · exact circleAverage_nonneg_of_nonneg fun w hw ↦ by
        simp [indicator_of_notMem (show w ∉ s by simp [s, hw' hw, htr])]
  have hout := (mul_lt_mul_of_pos_right hℓ.2 hm).trans_le hlow
  simpa only [mem_ofPred_eq, hproj] using (ENNReal.ofReal_lt_ofReal_iff ((mul_pos hℓ.1 hm).trans hout)).mpr hout

theorem weightedProjection_constant_le (α : ℝ) (hα : -1 < α) :
    weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) ≤
      ENNReal.ofReal (gammaConstant α) := by
  rw [← weightedPositiveProjection_constant_eq α hα]
  exact le_sInf fun _ hC ↦ sInf_le fun f hf t ht ↦
    (mul_le_mul_right (measure_mono fun z hz ↦ hz.trans_le (show ‖weightedProjection α f z‖ₑ ≤ _ by
      simpa only [weightedProjection, weightedPositiveProjection, enorm_mul, ofReal_norm] using
        enorm_integral_le_lintegral_enorm (μ := weightedArea α) (fun w ↦ weightedKernel α z w * f w))) _).trans
      (hC f hf t ht)

theorem positiveProjection_constant_eq_one : weakTypeConstant diskArea positiveProjection = 1 := by
  simpa using weightedPositiveProjection_constant_eq 0 (by norm_num)

theorem projection_constant_eq_one :
    weakTypeConstant diskArea (fun f z ↦ ‖projection f z‖ₑ) = 1 :=
  le_antisymm
    (by simpa using weightedProjection_constant_le 0 (by norm_num))
    (by simpa using one_le_weightedProjection_constant 0 (by norm_num))

end BergmanWeakType

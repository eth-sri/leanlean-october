/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.ConditionedKernelProbability
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Shifted stochastic order for conditioned transition kernels -/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set Topology
open scoped ENNReal

namespace DOZZ.Proofs

private lemma integral_Iic_add_shift {f : ℝ → ℝ} (d z : ℝ) :
    (∫ y in Set.Iic z, f (y + d) ∂(volume : Measure ℝ)) =
      ∫ y in Set.Iic (z + d), f y ∂(volume : Measure ℝ) := by
  have he : MeasurableEmbedding (fun x : ℝ => x + d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have h := he.setIntegral_map (μ := (volume : Measure ℝ)) f (Set.Iic (z + d))
  rw [Measure.IsAddRightInvariant.map_add_right_eq_self d,
    show (fun x : ℝ => x + d) ⁻¹' Set.Iic (z + d) = Set.Iic z by ext; simp] at h
  exact h.symm

private lemma shifted_density_props {ν t x d : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) (hd : 0 ≤ d) :
    Integrable (fun y => conditionedPositiveTransitionDensity ν t x (y + d)) (volume : Measure ℝ) ∧
    (∫ y, conditionedPositiveTransitionDensity ν t x (y + d)) = 1 ∧
    0 < (∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x (y + d)) ∧
    (∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x (y + d)) ≤ 1 := by
  have he : MeasurableEmbedding (fun y : ℝ => y + d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap : (volume : Measure ℝ).map (fun y : ℝ => y + d) = volume :=
    Measure.IsAddRightInvariant.map_add_right_eq_self d
  have hg : Integrable (fun y => conditionedPositiveTransitionDensity ν t x (y + d)) volume :=
    he.integrable_map_iff (g := conditionedPositiveTransitionDensity ν t x) |>.1
      (by rw [hmap]; exact integrable_conditionedPositiveTransitionDensity hν ht hx)
  have hunit : (∫ y, conditionedPositiveTransitionDensity ν t x (y + d)) = 1 := by
    have h := he.integral_map (μ := (volume : Measure ℝ)) (conditionedPositiveTransitionDensity ν t x)
    rw [hmap] at h; rw [← h]; exact conditionedPositiveTransitionDensity_integral_eq_one hν ht hx
  have hng :=
    fun y => conditionedPositiveTransitionDensity_nonneg hν ht hx (y + d)
  have hmpos : 0 < ∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x (y + d) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn]
    refine lt_of_lt_of_le (by rw [Real.volume_Ioc]; simp : (0 : ℝ≥0∞) < volume (Set.Ioc (1 : ℝ) 2))
      (measure_mono fun y hy => ⟨(conditionedPositiveTransitionDensity_pos hν ht hx
        (by linarith [hy.1])).ne', lt_trans zero_lt_one hy.1⟩)
  have hmle : (∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x (y + d)) ≤ 1 := by
    have hsplit := integral_add_compl (μ := (volume : Measure ℝ)) (s := Set.Ioi 0) measurableSet_Ioi hg
    rw [Set.compl_Ioi, hunit] at hsplit
    linarith [setIntegral_nonneg (μ := (volume : Measure ℝ)) (s := Set.Iic 0) measurableSet_Iic fun y _ => hng y]
  exact ⟨hg, hunit, hmpos, hmle⟩

private lemma shifted_cdf_ge_of_antitone_ratio {ν₁ ν₂ t x₁ x₂ d : ℝ}
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (ht : 0 < t) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hd : 0 ≤ d)
    (r : ℝ → ℝ) (hfac : ∀ y, 0 < y → conditionedPositiveTransitionDensity ν₂ t x₂ (y + d) =
      r y * conditionedPositiveTransitionDensity ν₁ t x₁ y)
    (hrpos : ∀ y, 0 < y → 0 < r y) (hanti : AntitoneOn r (Set.Ioi 0)) (z : ℝ) :
    (∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν₁ t x₁ y) ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν₂ t x₂ (y + d) := by
  obtain ⟨hg, hunitg, hmpos, hmle⟩ := shifted_density_props hν₂ ht hx₂ hd
  exact integral_Iic_ge_of_shiftedAntitoneDensityRatio
    (integrable_conditionedPositiveTransitionDensity hν₁ ht hx₁) hg
    (fun y => conditionedPositiveTransitionDensity_nonneg hν₂ ht hx₂ (y + d))
    (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν₁ ht hx₁ hy)
    (conditionedPositiveTransitionDensity_integral_eq_one hν₁ ht hx₁) hunitg
    hmpos hmle rfl hfac hrpos hanti z

private lemma quantile_le_add_of_shifted_cdf {ν₁ ν₂ t x₁ x₂ d u : ℝ}
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (ht : 0 < t) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hu : 0 < u) (hu1 : u < 1)
    (hcdf : ∀ z, (∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν₁ t x₁ y) ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν₂ t x₂ (y + d)) :
    cdfGeneralizedQuantile (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν₂ t x₂)) u ≤
      cdfGeneralizedQuantile (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν₁ t x₁)) u + d := by
  have : IsProbabilityMeasure (conditionedPositiveTransitionMeasure ν₁ t x₁) :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure ν₁ t x₁ hν₁ ht hx₁
  have : IsProbabilityMeasure (conditionedPositiveTransitionMeasure ν₂ t x₂) :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure ν₂ t x₂ hν₂ ht hx₂
  have hne : {z | u ≤ ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν₁ t x₁) z}.Nonempty := by
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop _).eventually (Ioi_mem_nhds hu1))
    exact ⟨a, (ha a le_rfl).le⟩
  have hbdd : BddBelow {w | u ≤ ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν₂ t x₂) w} :=
    ⟨0, fun w hw => by
      by_contra hlt
      have hz : ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν₂ t x₂) w = 0 := by
        rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν₂ ht hx₂,
          setIntegral_congr_fun measurableSet_Iic fun y hy =>
            conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν₂ ht hx₂ (hy.trans (le_of_not_ge hlt))]
        simp
      linarith [show u ≤ _ from hw]⟩
  have hsub : cdfGeneralizedQuantile (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν₂ t x₂)) u - d ≤
      cdfGeneralizedQuantile (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν₁ t x₁)) u :=
    le_csInf hne fun z hz => sub_le_iff_le_add.2 <| csInf_le hbdd <| by
      change u ≤ ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν₂ t x₂) (z + d)
      rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν₂ ht hx₂, ← integral_Iic_add_shift d z]
      exact (show u ≤ _ from hz).trans <| by
        rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν₁ ht hx₁]; exact hcdf z
  linarith

private lemma antitoneOn_exp_mul_shift_ratio {c c' t d : ℝ} {g : ℝ → ℝ} {g' : ℝ → ℝ}
    (hc' : 0 < c') (hcc' : c' ≤ c) (hd : 0 ≤ d) (hshift : d / t = c - c')
    (hg_pos : ∀ y, 0 < y → 0 < g y)
    (hg_deriv : ∀ y, 0 < y → HasDerivAt g (g y * g' y) y)
    (hg'_nonpos : ∀ y, 0 < y → g' y ≤ 0) :
    AntitoneOn (fun y => Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * g y *
      (Real.sinh (c * (y + d)) / Real.sinh (c' * y))) (Set.Ioi 0) := by
  have hc : 0 < c := hc'.trans_le hcc'
  have hderiv : ∀ y, 0 < y → HasDerivAt (fun y => Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * g y *
      (Real.sinh (c * (y + d)) / Real.sinh (c' * y)))
      ((Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * g y * (Real.sinh (c * (y + d)) / Real.sinh (c' * y))) *
        (-(d / t) + g' y + (conditionedKernelScore c (y + d) - conditionedKernelScore c' y))) y := fun y hy => by
    have hlin : HasDerivAt (fun z : ℝ => -(d / t) * z - d ^ 2 / (2 * t)) (-(d / t)) y := by
      convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp
    convert (((Real.hasDerivAt_exp _).comp y hlin).mul (hg_deriv y hy)).mul
      (hasDerivAt_sinhShift_ratio hc' hc hy hd) using 1
    · funext z; simp
    · dsimp only [Function.comp_apply, Pi.mul_apply]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
  have hy0 : 0 < y := interior_subset hy
  rw [(hderiv y hy0).deriv]
  have hmixed := conditionedKernelScore_mixed_increment_upper hc' hy0 (z := y + d) (by linarith) hcc'
  have hnn : 0 ≤ Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * g y *
      (Real.sinh (c * (y + d)) / Real.sinh (c' * y)) := by
    have := hg_pos y hy0; have := Real.sinh_pos_iff.2 (mul_pos hc (show 0 < y + d by linarith))
    have := Real.sinh_pos_iff.2 (mul_pos hc' hy0); positivity
  exact mul_nonpos_of_nonneg_of_nonpos hnn (by linarith [hg'_nonpos y hy0])

/-- The common-uniform upper start bound for positive-drift conditioned transitions:
increasing the initial state by `d` raises the endpoint quantile by at most `d`. -/
theorem conditionedPositiveTransitionQuantile_start_add
    {ν t x x' u : ℝ} (hν : 0 < ν) (ht : 0 < t) (hx' : 0 < x')
    (hxx' : x' ≤ x) (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x')) u + (x - x') := by
  set d := x - x'
  have hd : 0 ≤ d := sub_nonneg.2 hxx'
  have hx : 0 < x := hx'.trans_le hxx'
  let coef : ℝ := Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) * (Real.sinh (ν * x') / Real.sinh (ν * x))
  have hcoef : 0 < coef := mul_pos (Real.exp_pos _) (div_pos (Real.sinh_pos_iff.2 (mul_pos hν hx'))
    (Real.sinh_pos_iff.2 (mul_pos hν hx)))
  let r : ℝ → ℝ := fun y => coef * (Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (Real.sinh (ν * (y + d)) / Real.sinh (ν * y)) * (Real.sinh (x / t * (y + d)) / Real.sinh (x' / t * y)))
  refine quantile_le_add_of_shifted_cdf hν.le hν.le ht hx' hx hu hu1
    (shifted_cdf_ge_of_antitone_ratio hν.le hν.le ht hx' hx hd r ?_ ?_ ?_)
  · intro y hy
    have h1 := Real.sinh_pos_iff.2 (mul_pos hν hx); have h2 := Real.sinh_pos_iff.2 (mul_pos hν hx')
    have h3 := Real.sinh_pos_iff.2 (mul_pos hν hy); have h4 := Real.sinh_pos_iff.2 (mul_pos hν (by linarith : 0 < y + d))
    have h5 := Real.sinh_pos_iff.2 (mul_pos (div_pos hx' ht) hy)
    rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hν ht hx (by linarith),
      conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hν ht hx' hy]
    dsimp [r, coef]
    rw [show Real.exp (-(y + d) ^ 2 / (2 * t)) = Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * Real.exp (-y ^ 2 / (2 * t)) by
      rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring]
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5.ne']
    rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
  · intro y hy
    have := Real.sinh_pos_iff.2 (mul_pos hν (by linarith : 0 < y + d))
    have := Real.sinh_pos_iff.2 (mul_pos hν hy)
    have := Real.sinh_pos_iff.2 (mul_pos (div_pos hx ht) (by linarith : 0 < y + d))
    have := Real.sinh_pos_iff.2 (mul_pos (div_pos hx' ht) hy)
    dsimp [r]; positivity
  · intro y₁ hy₁ y₂ hy₂ h12
    exact mul_le_mul_of_nonneg_left (antitoneOn_exp_mul_shift_ratio (t := t) (div_pos hx' ht)
      (div_le_div_of_nonneg_right hxx' ht.le) hd (by simp [d, sub_div])
      (fun y hy => div_pos (Real.sinh_pos_iff.2 (mul_pos hν (by linarith)))
        (Real.sinh_pos_iff.2 (mul_pos hν hy)))
      (fun y hy => hasDerivAt_sinhShift_ratio hν hν hy hd)
      (fun y hy => sub_nonpos.2 <| (conditionedKernelScore_strictAntiOn_state hν).antitoneOn
        hy (show 0 < y + d by linarith) (by linarith)) hy₁ hy₂ h12) hcoef.le

/-- The common-uniform upper start bound for the zero-drift BES(3) transition: increasing the
initial state by `d` raises the endpoint quantile by at most `d`. -/
theorem conditionedPositiveTransitionQuantile_start_add_zero
    {t x x' u : ℝ} (ht : 0 < t) (hx' : 0 < x')
    (hxx' : x' ≤ x) (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure 0 t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure 0 t x')) u + (x - x') := by
  set d := x - x'
  have hd : 0 ≤ d := sub_nonneg.2 hxx'
  have hx : 0 < x := hx'.trans_le hxx'
  let coef : ℝ := Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) * (x' / x)
  have hcoef : 0 < coef := by positivity
  let r : ℝ → ℝ := fun y => coef * (Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    ((y + d) / y) * (Real.sinh (x / t * (y + d)) / Real.sinh (x' / t * y)))
  refine quantile_le_add_of_shifted_cdf le_rfl le_rfl ht hx' hx hu hu1
    (shifted_cdf_ge_of_antitone_ratio le_rfl le_rfl ht hx' hx hd r ?_ ?_ ?_)
  · intro y hy
    have h5 := Real.sinh_pos_iff.2 (mul_pos (div_pos hx' ht) hy)
    have hroot : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
    rw [conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx (by linarith),
      conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx' hy]
    dsimp [r, coef]
    rw [show Real.exp (-(y + d) ^ 2 / (2 * t)) = Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * Real.exp (-y ^ 2 / (2 * t)) by
      rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring]
    field_simp [hx.ne', hx'.ne', hy.ne', h5.ne', hroot]
    rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
  · intro y hy
    have := Real.sinh_pos_iff.2 (mul_pos (div_pos hx ht) (by linarith : 0 < y + d))
    have := Real.sinh_pos_iff.2 (mul_pos (div_pos hx' ht) hy)
    dsimp [r]; positivity
  · intro y₁ hy₁ y₂ hy₂ h12
    exact mul_le_mul_of_nonneg_left (antitoneOn_exp_mul_shift_ratio (t := t)
      (g := fun y => (y + d) / y) (g' := fun y => 1 / (y + d) - 1 / y)
      (div_pos hx' ht) (div_le_div_of_nonneg_right hxx' ht.le) hd (by simp [d, sub_div])
      (fun y hy => by positivity)
      (fun y hy => by
        convert ((hasDerivAt_id y).add_const d).div (hasDerivAt_id y) hy.ne' using 1
        · funext z; simp
        · have hyD : y + d ≠ 0 := by linarith
          simp only [id_eq]; field_simp [hy.ne', hyD])
      (fun y hy => sub_nonpos.2 (one_div_le_one_div_of_le hy (by linarith))) hy₁ hy₂ h12) hcoef.le

/-- The common-uniform upper drift bound for positive conditioned transitions. Increasing drift
by `b-a` raises the endpoint quantile by at most `(b-a)t`. -/
theorem conditionedPositiveTransitionQuantile_drift_add
    {a b t x u : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hx : 0 < x)
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure b t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure a t x)) u + (b - a) * t := by
  have hb := ha.trans_le hab
  have hd := mul_nonneg (sub_nonneg.2 hab) ht.le
  refine quantile_le_add_of_shifted_cdf ha.le hb.le ht hx hx hu hu1
    (shifted_cdf_ge_of_antitone_ratio ha.le hb.le ht hx hx hd
      (fun y => conditionedPositiveTransitionDensity b t x (y + (b - a) * t) /
        conditionedPositiveTransitionDensity a t x y)
      (fun y hy => (div_mul_cancel₀ _ (conditionedPositiveTransitionDensity_pos ha.le ht hx hy).ne').symm)
      (fun y hy => div_pos (conditionedPositiveTransitionDensity_pos hb.le ht hx (by linarith))
        (conditionedPositiveTransitionDensity_pos ha.le ht hx hy))
      (conditionedPositiveTransitionDensity_shifted_ratio_antitoneOn ha hab ht hx hd (by field_simp [ht.ne'])))

/-- The common-uniform upper drift bound from the zero-drift BES(3) endpoint. Increasing the
positive drift by `b` raises the endpoint quantile by at most `b * t`. -/
theorem conditionedPositiveTransitionQuantile_drift_add_zero
    {b t x u : ℝ} (hb : 0 < b) (ht : 0 < t) (hx : 0 < x)
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure b t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure 0 t x)) u + b * t := by
  have hd := mul_nonneg hb.le ht.le
  obtain ⟨hg, hunitg, hmpos, hmle⟩ := shifted_density_props hb.le ht hx hd
  exact quantile_le_add_of_shifted_cdf le_rfl hb.le ht hx hx hu hu1 fun z =>
    conditionedPositiveTransitionDensity_shifted_zero_cdf_ge hb ht hx hd (by field_simp [ht.ne'])
      (integrable_conditionedPositiveTransitionDensity le_rfl ht hx) hg
      (fun y => conditionedPositiveTransitionDensity_nonneg hb.le ht hx (y + b * t))
      (conditionedPositiveTransitionDensity_integral_eq_one le_rfl ht hx) hunitg hmpos hmle rfl z

end DOZZ.Proofs

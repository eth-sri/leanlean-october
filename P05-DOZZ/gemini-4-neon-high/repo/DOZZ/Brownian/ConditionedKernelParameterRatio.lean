/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedKernelScoreParameter
public import DOZZ.Statements.Brownian.ConditionedPositiveTransitionDensity
public import DOZZ.Statements.Brownian.ConditionedPositiveEntranceDensity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Filter Topology

namespace DOZZ.Proofs

private theorem conditionedH_eq_sinh {ν z : ℝ} (hν : 0 < ν) :
    conditionedH ν z = 2 * Real.exp (-ν * z) * Real.sinh (ν * z) := by
  simp only [conditionedH, hν.ne', ite_false, Real.sinh_eq]
  rw [show 2 * Real.exp (-ν * z) * ((Real.exp (ν * z) - Real.exp (-(ν * z))) / 2) =
      Real.exp (-ν * z) * Real.exp (ν * z) - Real.exp (-ν * z) * Real.exp (-(ν * z)) by ring,
    ← Real.exp_add, ← Real.exp_add]
  rw [show -ν * z + ν * z = 0 by ring, show -ν * z + -(ν * z) = -(2 * ν * z) by ring, Real.exp_zero]
  ring_nf

private theorem brownianHeatDensity_sub_pos {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    0 < brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
  have harg : -((y + x) ^ 2) / (2 * t) < -((y - x) ^ 2) / (2 * t) :=
    div_lt_div_of_pos_right (by nlinarith) (by positivity)
  simpa [brownianHeatDensity, ht] using
    (div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt (2 * Real.pi * t))).2 (Real.exp_lt_exp.mpr harg)

private theorem monotoneOn_ratio_of_factor {f g h : ℝ → ℝ} (c : ℝ) (hc : 0 ≤ c)
    (hh : MonotoneOn h (Set.Ioi 0)) (hfac : ∀ y : ℝ, 0 < y → f y / g y = c * h y) :
    MonotoneOn (fun y => f y / g y) (Set.Ioi 0) := fun x hx y hy hxy => by
  dsimp only
  rw [hfac x hx, hfac y hy]
  exact mul_le_mul_of_nonneg_left (hh hx hy hxy) hc

/-- The hyperbolic likelihood ratio for two positive drift parameters. -/
noncomputable def conditionedKernelParameterRatio (a b y : ℝ) : ℝ :=
  Real.sinh (b * y) / Real.sinh (a * y)

/-- Increasing the drift parameter makes the hyperbolic likelihood ratio nondecreasing in the state. -/
theorem conditionedKernelParameterRatio_monotoneOn_state {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MonotoneOn (conditionedKernelParameterRatio a b) (Set.Ioi 0) := by
  have hb : 0 < b := ha.trans_le hab
  have hD {y : ℝ} (hy : 0 < y) : HasDerivAt (conditionedKernelParameterRatio a b)
      (conditionedKernelParameterRatio a b y * (conditionedKernelScore b y - conditionedKernelScore a y)) y := by
    have hA : 0 < Real.sinh (a * y) := Real.sinh_pos_iff.mpr (mul_pos ha hy)
    have hB : 0 < Real.sinh (b * y) := Real.sinh_pos_iff.mpr (mul_pos hb hy)
    have hq := ((Real.hasDerivAt_sinh (b * y)).comp y (by simpa using (hasDerivAt_id y).const_mul b)).div
      ((Real.hasDerivAt_sinh (a * y)).comp y (by simpa using (hasDerivAt_id y).const_mul a)) hA.ne'
    exact hq.congr_deriv (by dsimp [conditionedKernelParameterRatio, conditionedKernelScore]; field_simp [hA.ne', hB.ne'])
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn.div
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
      fun y hy => (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne')
    (fun y hy => (hD (by simpa using hy)).differentiableAt.differentiableWithinAt) fun y hy => by
      have hy' : 0 < y := by simpa using hy
      rw [(hD hy').deriv]
      exact mul_nonneg (div_nonneg (Real.sinh_pos_iff.mpr (mul_pos hb hy')).le
        (Real.sinh_pos_iff.mpr (mul_pos ha hy')).le) (conditionedKernelScore_increment_bounds ha hy' hab).1

/-- The likelihood ratio of positive-drift entrance densities is nondecreasing in the terminal state. -/
theorem conditionedPositiveEntranceDensity_ratio_monotoneOn_state
    {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    MonotoneOn (fun y => conditionedPositiveEntranceDensity b t y /
      conditionedPositiveEntranceDensity a t y) (Set.Ioi 0) := by
  have hb := ha.trans_le hab
  refine monotoneOn_ratio_of_factor (a / b * Real.exp (-((b ^ 2 - a ^ 2) * t / 2))) (by positivity)
    (conditionedKernelParameterRatio_monotoneOn_state ha hab) fun y hy => ?_
  have hden : 0 < conditionedPositiveEntranceDensity a t y := by
    simp only [conditionedPositiveEntranceDensity, ha.le, ht, hy, and_self, ite_true, ha.ne']; positivity
  rw [div_eq_iff hden.ne']
  simp [conditionedPositiveEntranceDensity, ha.le, hb.le, ht, hy, ha.ne', hb.ne', conditionedKernelParameterRatio]
  field_simp [ha.ne', hb.ne']
  rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring

/-- For fixed positive time and starting state, the ratio of transition densities with positive
drifts `a ≤ b` is nondecreasing in the endpoint. -/
theorem conditionedPositiveTransitionDensity_ratio_monotoneOn_state
    {a b t x : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hx : 0 < x) :
    MonotoneOn (fun y => conditionedPositiveTransitionDensity b t x y /
      conditionedPositiveTransitionDensity a t x y) (Set.Ioi 0) := by
  have hb := ha.trans_le hab
  have hHa : 0 < conditionedH a x := by rw [conditionedH_eq_sinh ha]; exact mul_pos (by positivity) (Real.sinh_pos_iff.mpr (mul_pos ha hx))
  have hHb : 0 < conditionedH b x := by rw [conditionedH_eq_sinh hb]; exact mul_pos (by positivity) (Real.sinh_pos_iff.mpr (mul_pos hb hx))
  refine monotoneOn_ratio_of_factor
    (Real.exp (-((b ^ 2 - a ^ 2) * t / 2) - (b - a) * x) * conditionedH a x / conditionedH b x)
    (div_nonneg (mul_nonneg (Real.exp_pos _).le hHa.le) hHb.le)
    (conditionedKernelParameterRatio_monotoneOn_state ha hab) fun y hy => ?_
  have hsa := Real.sinh_pos_iff.mpr (mul_pos ha hy)
  have hsb := Real.sinh_pos_iff.mpr (mul_pos hb hy)
  have hheat := brownianHeatDensity_sub_pos ht hx hy
  have hHay : 0 < conditionedH a y := by rw [conditionedH_eq_sinh ha]; positivity
  have hden : 0 < conditionedPositiveTransitionDensity a t x y := by
    simp only [conditionedPositiveTransitionDensity, ha.le, ht, hx, hy, and_self, ite_true]
    exact div_pos (mul_pos (mul_pos (Real.exp_pos _) hheat) hHay) hHa
  rw [div_eq_iff hden.ne']
  simp [conditionedPositiveTransitionDensity, ha.le, hb.le, ht, hx, hy,
    conditionedH_eq_sinh ha, conditionedH_eq_sinh hb, conditionedKernelParameterRatio]
  field_simp [hHa.ne', hHb.ne', hsa.ne', hsb.ne', hheat.ne']
  conv_rhs => rw [← Real.exp_add, ← Real.exp_add]
  conv_lhs => rw [← Real.exp_add]
  congr 1; ring

/-- At the zero-parameter endpoint, the score increment from its limiting value `1/y` is
nonnegative and at most the parameter itself. -/
theorem conditionedKernelScore_zero_increment_bounds {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    0 ≤ conditionedKernelScore b y - 1 / y ∧ conditionedKernelScore b y - 1 / y ≤ b := by
  have hlim : Tendsto (fun a : ℝ => conditionedKernelScore b y - conditionedKernelScore a y)
      (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (conditionedKernelScore b y - 1 / y)) :=
    tendsto_const_nhds.sub ((conditionedKernelScore_tendsto_zero_parameter hy).mono_left
      (nhdsWithin_mono 0 fun _ ha => ne_of_gt ha))
  have hsmall : ∀ᶠ a : ℝ in 𝓝[Set.Ioi 0] (0 : ℝ), a < b :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hb)
  refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩ <;>
    filter_upwards [hsmall, self_mem_nhdsWithin] with a hab ha <;>
    have h := conditionedKernelScore_increment_bounds ha hy hab.le <;>
    linarith [h.1, h.2, (show (0 : ℝ) < a from ha)]

private theorem zeroRatio_monotoneOn {b : ℝ} (hb : 0 < b) :
    MonotoneOn (fun y => Real.sinh (b * y) / (b * y)) (Set.Ioi 0) := by
  have hD {y : ℝ} (hy : 0 < y) : HasDerivAt (fun z => Real.sinh (b * z) / (b * z))
      (Real.sinh (b * y) / (b * y) * (conditionedKernelScore b y - 1 / y)) y := by
    have harg : HasDerivAt (fun z : ℝ => b * z) b y := by simpa using (hasDerivAt_id y).const_mul b
    have hs := Real.sinh_pos_iff.mpr (mul_pos hb hy)
    exact (((Real.hasDerivAt_sinh (b * y)).comp y harg).div harg (mul_ne_zero hb.ne' hy.ne')).congr_deriv
      (by dsimp [conditionedKernelScore]; field_simp [hb.ne', hy.ne', hs.ne'])
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn.div
      (continuous_const.mul continuous_id).continuousOn fun y hy => mul_ne_zero hb.ne' (ne_of_gt hy))
    (fun y hy => (hD (by simpa using hy)).differentiableAt.differentiableWithinAt) fun y hy => by
      have hy' : 0 < y := by simpa using hy
      rw [(hD hy').deriv]
      exact mul_nonneg (div_nonneg (Real.sinh_pos_iff.mpr (mul_pos hb hy')).le (mul_pos hb hy').le)
        (conditionedKernelScore_zero_increment_bounds hb hy').1

/-- The entrance density likelihood ratio against zero drift is increasing in the endpoint. -/
theorem conditionedPositiveEntranceDensity_zero_ratio_monotoneOn_state
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    MonotoneOn (fun y => conditionedPositiveEntranceDensity b t y /
      conditionedPositiveEntranceDensity 0 t y) (Set.Ioi 0) :=
  monotoneOn_ratio_of_factor (Real.exp (-b ^ 2 * t / 2)) (Real.exp_pos _).le (zeroRatio_monotoneOn hb) fun y hy => by
    have hzero : 0 < conditionedPositiveEntranceDensity 0 t y := by
      simp [conditionedPositiveEntranceDensity, ht, hy]; positivity
    rw [div_eq_iff hzero.ne']
    simp [conditionedPositiveEntranceDensity, hb.le, ht, hy, hb.ne']
    field_simp [hb.ne', hy.ne']
    rw [← Real.exp_add, mul_right_comm, ← Real.rpow_add ht]
    norm_num; field_simp [ht.ne']; ring

/-- The positive-to-zero-drift transition-kernel likelihood ratio is nondecreasing in the endpoint. -/
theorem conditionedPositiveTransitionDensity_zero_ratio_monotoneOn_state
    {b t x : ℝ} (hb : 0 < b) (ht : 0 < t) (hx : 0 < x) :
    MonotoneOn (fun y => conditionedPositiveTransitionDensity b t x y /
      conditionedPositiveTransitionDensity 0 t x y) (Set.Ioi 0) := by
  have hsx := Real.sinh_pos_iff.mpr (mul_pos hb hx)
  refine monotoneOn_ratio_of_factor
    (Real.exp (-b ^ 2 * t / 2) * (b * x / Real.sinh (b * x)))
    (mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_pos hb hx).le hsx.le))
    (zeroRatio_monotoneOn hb) fun y hy => ?_
  have hsy := Real.sinh_pos_iff.mpr (mul_pos hb hy)
  have hheat := brownianHeatDensity_sub_pos ht hx hy
  have hzero : 0 < conditionedPositiveTransitionDensity 0 t x y := by
    simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]; exact sub_pos.mp hheat
  rw [div_eq_iff hzero.ne', conditionedPositiveTransitionDensity, conditionedPositiveTransitionDensity]
  simp only [hb.le, ht, hx, hy, le_rfl, and_self, ite_true, conditionedH_eq_sinh hb]
  simp only [conditionedH, ite_true]
  field_simp [hb.ne', hx.ne', hy.ne', hsx.ne', hsy.ne', hheat.ne']
  simp only [← Real.exp_add]
  congr 1; ring

end DOZZ.Proofs

end

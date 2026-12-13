/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedKernelScoreParameter
public import DOZZ.Brownian.ConditionedKernelParameterRatio
public import DOZZ.Brownian.ConditionedKernelCDFOrder
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Shifted likelihood ratio for conditioned kernels -/

@[expose] public section

open MeasureTheory Topology Set

namespace DOZZ.Proofs

private lemma heatDensity_sub_factor {t x y : ℝ} (ht : 0 < t) :
    brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) =
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * (2 * Real.sinh (x * y / t) / Real.sqrt (2 * Real.pi * t)) := by
  have hden : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  simp only [brownianHeatDensity, ht, ite_true]
  rw [show -((y - x) ^ 2) / (2 * t) = -(x ^ 2 + y ^ 2) / (2 * t) + x * y / t by field_simp [ht.ne']; ring,
    show -((y + x) ^ 2) / (2 * t) = -(x ^ 2 + y ^ 2) / (2 * t) + -(x * y / t) by field_simp [ht.ne']; ring,
    Real.exp_add, Real.exp_add, Real.sinh_eq]
  field_simp [hden]

/-- For strictly positive drift, the transition density's endpoint dependence is a fixed positive
factor times its Gaussian and two hyperbolic-sine factors. -/
theorem conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor
    {ν t x y : ℝ} (hν : 0 < ν) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    conditionedPositiveTransitionDensity ν t x y =
      (2 * Real.exp (-ν ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
        (Real.sqrt (2 * Real.pi * t) * Real.sinh (ν * x))) *
        (Real.exp (-y ^ 2 / (2 * t)) * Real.sinh (ν * y) * Real.sinh (x * y / t)) := by
  have hH : ∀ z, conditionedH ν z = 2 * Real.exp (-ν * z) * Real.sinh (ν * z) := fun z => by
    simp only [conditionedH, ite_eq_right hν.ne']
    rw [Real.sinh_eq, mul_div_assoc', mul_sub, show 2 * Real.exp (-ν * z) * Real.exp (ν * z) = 2 * (Real.exp (-ν * z) * Real.exp (ν * z)) by ring,
      show 2 * Real.exp (-ν * z) * Real.exp (-(ν * z)) = 2 * (Real.exp (-ν * z) * Real.exp (-(ν * z))) by ring,
      ← Real.exp_add, ← Real.exp_add, show -ν * z + ν * z = 0 by ring, Real.exp_zero,
      show -ν * z + -(ν * z) = -2 * ν * z by ring]; ring
  have hsinhνx : Real.sinh (ν * x) ≠ 0 := (Real.sinh_pos_iff.2 (mul_pos hν hx)).ne'
  have hroot : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  simp [conditionedPositiveTransitionDensity, hν.le, ht, hx, hy, heatDensity_sub_factor ht, hH]
  field_simp [hroot, hsinhνx]
  conv_lhs => rw [← Real.exp_add, ← Real.exp_add]
  conv_rhs => rw [← Real.exp_add, ← Real.exp_add]
  congr 1; field_simp [ht.ne']; ring

theorem conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor
    {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    conditionedPositiveTransitionDensity 0 t x y =
      (2 * Real.exp (-x ^ 2 / (2 * t)) / (Real.sqrt (2 * Real.pi * t) * x)) *
        (Real.exp (-y ^ 2 / (2 * t)) * y * Real.sinh (x / t * y)) := by
  have hsqrt : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy, heatDensity_sub_factor ht]
  rw [show Real.exp ((-y ^ 2 + -x ^ 2) / (2 * t)) = Real.exp (-x ^ 2 / (2 * t)) * Real.exp (-y ^ 2 / (2 * t)) by
    rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring, show x * y / t = x / t * y by ring]
  field_simp [hx.ne', hsqrt]

theorem hasDerivAt_sinhShift_ratio
    {a b y d : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hd : 0 ≤ d) :
    HasDerivAt (fun z : ℝ => Real.sinh (b * (z + d)) / Real.sinh (a * z))
      ((Real.sinh (b * (y + d)) / Real.sinh (a * y)) *
        (conditionedKernelScore b (y + d) - conditionedKernelScore a y)) y := by
  have hnum := (Real.hasDerivAt_sinh (b * (y + d))).comp y
    (by convert ((hasDerivAt_id y).add_const d).const_mul b using 1)
  have hden := (Real.hasDerivAt_sinh (a * y)).comp y
    (by convert (hasDerivAt_id y).const_mul a using 1; simp)
  have hdp := (Real.sinh_pos_iff.2 (mul_pos ha hy)).ne'
  have hnp := (Real.sinh_pos_iff.2 (mul_pos hb (show 0 < y + d by linarith))).ne'
  convert hnum.div hden hdp using 1
  · funext z; simp
  · simp only [conditionedKernelScore, Function.comp_apply, id_eq]; field_simp [hnp, hdp]

private lemma antitoneOn_exp_mul_ratio {c t d : ℝ} {g g' : ℝ → ℝ}
    (hc : 0 < c) (hd : 0 ≤ d)
    (hg_pos : ∀ y, 0 < y → 0 < g y)
    (hg_deriv : ∀ y, 0 < y → HasDerivAt g (g y * g' y) y)
    (hg'_le : ∀ y, 0 < y → g' y ≤ d / t) :
    AntitoneOn (fun y => Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * g y *
      (Real.sinh (c * (y + d)) / Real.sinh (c * y))) (Set.Ioi 0) := by
  have hderiv : ∀ y, 0 < y → HasDerivAt (fun y => Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * g y *
      (Real.sinh (c * (y + d)) / Real.sinh (c * y)))
      ((Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * g y * (Real.sinh (c * (y + d)) / Real.sinh (c * y))) *
        (-(d / t) + g' y + (conditionedKernelScore c (y + d) - conditionedKernelScore c y))) y := fun y hy => by
    have hlin : HasDerivAt (fun z : ℝ => -(d / t) * z - d ^ 2 / (2 * t)) (-(d / t)) y := by
      convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp
    convert (((Real.hasDerivAt_exp _).comp y hlin).mul (hg_deriv y hy)).mul
      (hasDerivAt_sinhShift_ratio hc hc hy hd) using 1
    · funext z; simp
    · dsimp only [Function.comp_apply, Pi.mul_apply]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
  have hy0 : 0 < y := interior_subset hy
  rw [(hderiv y hy0).deriv]
  have hst := (conditionedKernelScore_strictAntiOn_state hc).antitoneOn hy0 (show 0 < y + d by linarith) (by linarith)
  have hnn : 0 ≤ Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * g y *
      (Real.sinh (c * (y + d)) / Real.sinh (c * y)) := by
    have := hg_pos y hy0; have := Real.sinh_pos_iff.2 (mul_pos hc (show 0 < y + d by linarith))
    have := Real.sinh_pos_iff.2 (mul_pos hc hy0); positivity
  exact mul_nonpos_of_nonneg_of_nonpos hnn (by linarith [hg'_le y hy0])

/-- The likelihood ratio of the actual positive-drift transition densities under the shift
`d/t = b-a` is nonincreasing in the endpoint. This is the upper single-crossing input for
stochastic order. -/
theorem conditionedPositiveTransitionDensity_shifted_ratio_antitoneOn
    {a b t x d : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (hx : 0 < x) (hd : 0 ≤ d) (hshift : d / t = b - a) :
    AntitoneOn
      (fun y => conditionedPositiveTransitionDensity b t x (y + d) /
        conditionedPositiveTransitionDensity a t x y) (Set.Ioi 0) := by
  have hb : 0 < b := ha.trans_le hab
  let C : ℝ := Real.exp (-((b ^ 2 - a ^ 2) * t / 2)) * (Real.sinh (a * x) / Real.sinh (b * x))
  have hC : 0 < C := mul_pos (Real.exp_pos _) (div_pos (Real.sinh_pos_iff.2 (mul_pos ha hx))
    (Real.sinh_pos_iff.2 (mul_pos hb hx)))
  have hfac : ∀ y, 0 < y → conditionedPositiveTransitionDensity b t x (y + d) /
      conditionedPositiveTransitionDensity a t x y =
      C * (Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * (Real.sinh (b * (y + d)) / Real.sinh (a * y)) *
        (Real.sinh (x / t * (y + d)) / Real.sinh (x / t * y))) := fun y hy => by
    have h1 := Real.sinh_pos_iff.2 (mul_pos ha hx); have h2 := Real.sinh_pos_iff.2 (mul_pos hb hx)
    have h3 := Real.sinh_pos_iff.2 (mul_pos ha hy); have h4 := Real.sinh_pos_iff.2 (mul_pos (div_pos hx ht) hy)
    have hroot : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
    rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hb ht hx (by linarith),
      conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor ha ht hx hy]
    dsimp [C]
    rw [show x * (y + d) / t = x / t * (y + d) by ring, show x * y / t = x / t * y by ring]
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne', hroot, (Real.exp_pos _).ne']
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
  have hanti := antitoneOn_exp_mul_ratio (t := t) (div_pos hx ht) hd
    (fun y hy => div_pos (Real.sinh_pos_iff.2 (mul_pos hb (by linarith))) (Real.sinh_pos_iff.2 (mul_pos ha hy)))
    (fun y hy => hasDerivAt_sinhShift_ratio ha hb hy hd)
    (fun y hy => by rw [hshift]; exact conditionedKernelScore_mixed_increment_upper ha hy (z := y + d) (by linarith) hab)
  intro y₁ hy₁ y₂ hy₂ h12
  change _ / _ ≤ _ / _
  rw [hfac y₁ hy₁, hfac y₂ hy₂]
  exact mul_le_mul_of_nonneg_left (hanti hy₁ hy₂ h12) hC.le

/-- Under the probability-density normalizations, the shifted positive-drift kernel's CDF is at
least the unshifted BES(3) CDF. The hypothesis `m` is the shifted law's mass on the positive
half-line; the remaining mass lies to the left of the comparison's common support. -/
theorem conditionedPositiveTransitionDensity_shifted_zero_cdf_ge
    {b t x d m : ℝ} (hb : 0 < b) (ht : 0 < t) (hx : 0 < x)
    (hd : 0 ≤ d) (hdt : d / t = b)
    (hf : Integrable (fun y : ℝ => conditionedPositiveTransitionDensity 0 t x y) (volume : Measure ℝ))
    (hg : Integrable (fun y : ℝ => conditionedPositiveTransitionDensity b t x (y + d)) (volume : Measure ℝ))
    (hng : ∀ y, 0 ≤ conditionedPositiveTransitionDensity b t x (y + d))
    (hunitf : ∫ y, conditionedPositiveTransitionDensity 0 t x y = 1)
    (hunitg : ∫ y, conditionedPositiveTransitionDensity b t x (y + d) = 1)
    (hmpos : 0 < m) (hmle : m ≤ 1)
    (hmass : (∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity b t x (y + d) ∂(volume : Measure ℝ)) = m)
    (z : ℝ) :
    ∫ y in Set.Iic z, conditionedPositiveTransitionDensity 0 t x y ∂(volume : Measure ℝ) ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity b t x (y + d) ∂(volume : Measure ℝ) := by
  let C : ℝ := Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x))
  have hC : 0 < C := mul_pos (Real.exp_pos _) (div_pos hx (Real.sinh_pos_iff.2 (mul_pos hb hx)))
  let r : ℝ → ℝ := fun y => C * (Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (Real.sinh (b * (y + d)) / y) * (Real.sinh (x / t * (y + d)) / Real.sinh (x / t * y)))
  refine integral_Iic_ge_of_shiftedAntitoneDensityRatio (r := r) hf hg hng
    (fun y hy => by simp [conditionedPositiveTransitionDensity, hy]) hunitf hunitg hmpos hmle hmass ?_ ?_ ?_ z
  · intro y hy
    have h1 := Real.sinh_pos_iff.2 (mul_pos hb hx); have h4 := Real.sinh_pos_iff.2 (mul_pos (div_pos hx ht) hy)
    have hroot : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
    rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hb ht hx (by linarith),
      conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy]
    dsimp [r, C]
    rw [show x * (y + d) / t = x / t * (y + d) by ring,
      show Real.exp (-b ^ 2 * t / 2 - x ^ 2 / (2 * t)) = Real.exp (-b ^ 2 * t / 2) * Real.exp (-x ^ 2 / (2 * t)) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-(y + d) ^ 2 / (2 * t)) = Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * Real.exp (-y ^ 2 / (2 * t)) by
        rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring]
    field_simp [hx.ne', hy.ne', h1.ne', h4.ne', hroot]
  · intro y hy
    have := Real.sinh_pos_iff.2 (mul_pos hb (show 0 < y + d by linarith))
    have := Real.sinh_pos_iff.2 (mul_pos (div_pos hx ht) (show 0 < y + d by linarith))
    have := Real.sinh_pos_iff.2 (mul_pos (div_pos hx ht) hy)
    dsimp [r]; positivity
  · have hanti := antitoneOn_exp_mul_ratio (t := t) (g' := fun y => conditionedKernelScore b (y + d) - 1 / y)
      (div_pos hx ht) hd
      (fun y hy => div_pos (Real.sinh_pos_iff.2 (mul_pos hb (show 0 < y + d by linarith))) hy)
      (fun y hy => by
        have hnum := (Real.hasDerivAt_sinh (b * (y + d))).comp y
          (by convert ((hasDerivAt_id y).add_const d).const_mul b using 1)
        convert hnum.div (hasDerivAt_id y) hy.ne' using 1
        · funext z; simp
        · simp only [conditionedKernelScore, Function.comp_apply, id_eq]
          field_simp [hy.ne', (Real.sinh_pos_iff.2 (mul_pos hb (show 0 < y + d by linarith))).ne'])
      (fun y hy => by
        rw [hdt]
        have h1 := (conditionedKernelScore_strictAntiOn_state hb).antitoneOn hy (show 0 < y + d by linarith) (by linarith)
        linarith [(conditionedKernelScore_zero_increment_bounds hb hy).2])
    exact fun _ h1 _ h2 h12 => mul_le_mul_of_nonneg_left (hanti h1 h2 h12) hC.le

end DOZZ.Proofs

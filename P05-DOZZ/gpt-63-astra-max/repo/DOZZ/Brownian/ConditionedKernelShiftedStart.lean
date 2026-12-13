/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedEntranceProbability
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-!
# Shifted stochastic order for conditioned transition kernels

The positive-drift start comparison for conditioned Brownian kernels shifts the larger-start
endpoint left by the difference in starting states. The shifted likelihood ratio is antitone, and
the shifted law's mass below zero supplies the other half of the single-crossing argument.
-/

/-- State likelihood ratio after shifting the endpoint of the larger-start kernel. -/
def conditionedKernelShiftedStartDensityRatio
    (ν c c' t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (Real.sinh (ν * (y + d)) / Real.sinh (ν * y)) *
      (Real.sinh (c * (y + d)) / Real.sinh (c' * y))

private theorem conditionedKernelShiftedStartDensityRatio_hasDerivAt
    {ν c c' t d y : ℝ} (hν : 0 < ν) (hc' : 0 < c') (hc : 0 < c)
    (hy : 0 < y) (hd : 0 ≤ d) :
    HasDerivAt (conditionedKernelShiftedStartDensityRatio ν c c' t d)
      (conditionedKernelShiftedStartDensityRatio ν c c' t d y *
        (-(d / t) +
          (conditionedKernelScore ν (y + d) - conditionedKernelScore ν y) +
          (conditionedKernelScore c (y + d) - conditionedKernelScore c' y))) y := by
  have hlinear : HasDerivAt (-(d / t) * · - d ^ 2 / (2 * t))
      (-(d / t)) y := by
    convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp
  convert (((Real.hasDerivAt_exp _).comp y hlinear).mul (hasDerivAt_sinhShift_ratio hν hν hy hd)).mul (hasDerivAt_sinhShift_ratio hc' hc hy hd) using 1
  · rfl
  · dsimp [conditionedKernelShiftedStartDensityRatio]
    ring_nf

/-- The shifted start likelihood ratio is antitone when `d = x - x'`. Its derivative is bounded
by `-d/t + (x-x')/t = 0`, using the score's state monotonicity and parameter Lipschitz bound. -/
theorem conditionedKernelShiftedStartDensityRatio_antitoneOn
    {ν c c' t d : ℝ} (hν : 0 < ν) (hc' : 0 < c') (hcc' : c' ≤ c)
    (_ht : 0 < t) (hd : 0 ≤ d) (hshift : d / t = c - c') :
    AntitoneOn (conditionedKernelShiftedStartDensityRatio ν c c' t d) (Set.Ioi 0) := by
  have hc := lt_of_lt_of_le hc' hcc'
  have hcont : ContinuousOn (conditionedKernelShiftedStartDensityRatio ν c c' t d)
      (Set.Ioi 0) := by
    have hExp : Continuous (fun y =>
        Real.exp (-(d / t) * y - d ^ 2 / (2 * t))) := by fun_prop
    have hnum1 : Continuous (fun y => Real.sinh (ν * (y + d))) := by fun_prop
    have hden1 : Continuous (fun y => Real.sinh (ν * y)) := by fun_prop
    have hnum2 : Continuous (fun y => Real.sinh (c * (y + d))) := by fun_prop
    have hden2 : Continuous (fun y => Real.sinh (c' * y)) := by fun_prop
    exact (hExp.continuousOn.mul (by
      apply hnum1.continuousOn.div hden1.continuousOn
      intro y hy
      exact (Real.sinh_pos_iff.mpr (mul_pos hν (by exact hy))).ne')).mul (by
      apply hnum2.continuousOn.div hden2.continuousOn
      intro y hy
      exact (Real.sinh_pos_iff.mpr (mul_pos hc' (by exact hy))).ne')
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont
  · intro y hy
    exact (conditionedKernelShiftedStartDensityRatio_hasDerivAt hν hc' hc
      (by simpa using hy) hd).differentiableAt.differentiableWithinAt
  · intro y hy
    have hypos : 0 < y := by simpa using hy
    rw [(conditionedKernelShiftedStartDensityRatio_hasDerivAt hν hc' hc hypos hd).deriv]
    have hνstate : conditionedKernelScore ν (y + d) - conditionedKernelScore ν y ≤ 0 := by
      exact sub_nonpos.mpr ((conditionedKernelScore_strictAntiOn_state hν).antitoneOn (Set.mem_Ioi.mpr hypos)
        (Set.mem_Ioi.mpr (by linarith)) (by linarith))
    have hmixed := conditionedKernelScore_mixed_increment_upper hc' hypos
      (z := y + d) (by linarith) hcc'
    have hratio : 0 ≤ conditionedKernelShiftedStartDensityRatio ν c c' t d y := by
      dsimp [conditionedKernelShiftedStartDensityRatio]
      positivity
    apply mul_nonpos_of_nonneg_of_nonpos hratio
    linarith

/-- The BES(3) endpoint likelihood ratio after shifting a larger start left by `d`. -/
def conditionedKernelZeroShiftedStartDensityRatio
    (c c' t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    ((y + d) / y) * (Real.sinh (c * (y + d)) / Real.sinh (c' * y))

private theorem conditionedKernelZeroShiftedStartDensityRatio_hasDerivAt
    {c c' t d y : ℝ} (hc' : 0 < c') (hc : 0 < c) (hy : 0 < y)
    (hd : 0 ≤ d) :
    HasDerivAt (conditionedKernelZeroShiftedStartDensityRatio c c' t d)
      (conditionedKernelZeroShiftedStartDensityRatio c c' t d y *
        (-(d / t) + (1 / (y + d) - 1 / y) +
          (conditionedKernelScore c (y + d) - conditionedKernelScore c' y))) y := by
  have hasDerivAt_linearShiftRatio :
      HasDerivAt (fun z => (z + d) / z)
        (((y + d) / y) * (1 / (y + d) - 1 / y)) y := by
    have hnum : HasDerivAt (· + d) 1 y := by
      convert (hasDerivAt_id y).add_const d using 1
      simp
    have hquot := hnum.div (hasDerivAt_id y) hy.ne'
    have hquot' : HasDerivAt (fun z => (z + d) / z)
        ((1 * y - (y + d) * 1) / y ^ 2) y := hquot
    have hyD : y + d ≠ 0 := ne_of_gt (by linarith)
    convert hquot' using 1
    symm
    field_simp
  have hlinear : HasDerivAt (-(d / t) * · - d ^ 2 / (2 * t))
      (-(d / t)) y := by
    convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp
  convert (((Real.hasDerivAt_exp _).comp y hlinear).mul (hasDerivAt_linearShiftRatio)).mul (hasDerivAt_sinhShift_ratio hc' hc hy hd) using 1
  · rfl
  · dsimp [conditionedKernelZeroShiftedStartDensityRatio]
    ring_nf

/-- The shifted BES(3) start likelihood ratio is antitone when `d=x-x'`. -/
theorem conditionedKernelZeroShiftedStartDensityRatio_antitoneOn
    {c c' t d : ℝ} (hc' : 0 < c') (hcc' : c' ≤ c) (_ht : 0 < t)
    (hd : 0 ≤ d) (hshift : d / t = c - c') :
    AntitoneOn (conditionedKernelZeroShiftedStartDensityRatio c c' t d) (Set.Ioi 0) := by
  have hc := lt_of_lt_of_le hc' hcc'
  have hcont : ContinuousOn (conditionedKernelZeroShiftedStartDensityRatio c c' t d)
      (Set.Ioi 0) := by
    have hExp : Continuous (fun y =>
        Real.exp (-(d / t) * y - d ^ 2 / (2 * t))) := by fun_prop
    have hlin : ContinuousOn (fun y => (y + d) / y) (Set.Ioi 0) := by
      apply (continuous_id.add continuous_const).continuousOn.div continuous_id.continuousOn
      intro y hy
      exact ne_of_gt hy
    have hnum : Continuous (fun y => Real.sinh (c * (y + d))) := by fun_prop
    have hratio : ContinuousOn (fun y =>
        Real.sinh (c * (y + d)) / Real.sinh (c' * y)) (Set.Ioi 0) := by
      apply hnum.continuousOn.div (Continuous.continuousOn (by fun_prop))
      intro y hy
      exact (Real.sinh_pos_iff.mpr (mul_pos hc' hy)).ne'
    exact (hExp.continuousOn.mul hlin).mul hratio
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont
  · intro y hy
    exact (conditionedKernelZeroShiftedStartDensityRatio_hasDerivAt hc' hc
      (by simpa using hy) hd).differentiableAt.differentiableWithinAt
  · intro y hy
    have hypos : 0 < y := by simpa using hy
    rw [(conditionedKernelZeroShiftedStartDensityRatio_hasDerivAt hc' hc hypos hd).deriv]
    have hlin : 1 / (y + d) - 1 / y ≤ 0 := by
      apply sub_nonpos.mpr
      exact one_div_le_one_div_of_le hypos (by linarith)
    have hmixed := conditionedKernelScore_mixed_increment_upper hc' hypos
      (z := y + d) (by linarith) hcc'
    have hbracket : -(d / t) + (1 / (y + d) - 1 / y) +
        (conditionedKernelScore c (y + d) - conditionedKernelScore c' y) ≤ 0 := by
      linarith
    have hratio : 0 ≤ conditionedKernelZeroShiftedStartDensityRatio c c' t d y := by
      dsimp [conditionedKernelZeroShiftedStartDensityRatio]
      positivity
    exact mul_nonpos_of_nonneg_of_nonpos hratio hbracket

def conditionedKernelShiftCoefficient (ν t x x' _d : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) *
    (Real.sinh (ν * x') / Real.sinh (ν * x))

private theorem volume_map_add_right (a : ℝ) :
    volume.map (· + a) = volume :=
  Measure.IsAddRightInvariant.map_add_right_eq_self a

private theorem integral_Iic_add_shift {f : ℝ → ℝ} (d z : ℝ)
    :
    (∫ y in Set.Iic z, f (y + d) ∂volume) =
      ∫ y in Set.Iic (z + d), f y ∂(volume : Measure ℝ) := by
  have he : MeasurableEmbedding (fun x : ℝ => x + d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have h := he.setIntegral_map (μ := (volume : Measure ℝ)) f (Set.Iic (z + d))
  rw [volume_map_add_right d] at h
  conv at h => rhs; lhs; rhs; equals Set.Iic z =>
    ext x
    simp [Set.mem_Iic]
  exact h.symm

/-- Shifting a positive-drift kernel from a larger start left by the start difference makes its
CDF dominate the kernel from the smaller start. -/
theorem conditionedPositiveTransitionDensity_start_shift_cdf_ge
    {ν t x x' d : ℝ} (hν : 0 < ν) (ht : 0 < t) (hx' : 0 < x')
    (hxx' : x' ≤ x) (hd : 0 ≤ d) (hshift : d = x - x') (z : ℝ) :
    (∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x' y) ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x (y + d) := by
  have hx := lt_of_lt_of_le hx' hxx'
  let f := conditionedPositiveTransitionDensity ν t x'
  let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity ν t x (y + d)
  let r : ℝ → ℝ := (conditionedKernelShiftCoefficient ν t x x' d *
      conditionedKernelShiftedStartDensityRatio ν (x / t) (x' / t) t d ·)
  let e := (Homeomorph.addRight d).toMeasurableEquiv
  have he :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap :=
    volume_map_add_right d
  have hg : Integrable g volume := by
    have hmapInt : Integrable (conditionedPositiveTransitionDensity ν t x)
        (volume.map (· + d)) := by
      rw [hmap]
      exact integrable_conditionedPositiveTransitionDensity hν.le ht hx
    exact he.integrable_map_iff.mp hmapInt
  have hunitg : ∫ y, g y = 1 := by
    trans ∫ y, conditionedPositiveTransitionDensity ν t x y
      ∂volume.map e
    · symm
      exact he.integral_map _
    refine Eq.trans ?_ (conditionedPositiveTransitionDensity_integral_eq_one hν.le ht hx)
    conv_lhs => arg 1; equals volume => exact hmap
  have hng : ∀ y, 0 ≤ g y := by
    intro y
    exact conditionedPositiveTransitionDensity_nonneg hν.le ht hx _
  let m := ∫ y in Set.Ioi 0, g y ∂volume
  have hmpos : 0 < m := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn]
    refine lt_of_lt_of_le (b := (volume : Measure ℝ) (Set.Ioc 1 2)) ?_ ?_
    · simp
    exact measure_mono (by
      intro y hy
      have hypos : 0 < y := lt_trans (by norm_num) hy.1
      exact ⟨by
        exact (ne_of_gt (conditionedPositiveTransitionDensity_pos hν.le ht hx
          (by linarith))), hypos⟩)
  have hmle : m ≤ 1 := by
    have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
      (f := g) (s := Set.Ioi 0) measurableSet_Ioi hg
    have hnonneg : 0 ≤ ∫ y in Set.Iic 0, g y ∂volume :=
      setIntegral_nonneg measurableSet_Iic (fun y _ => hng y)
    rw [Set.compl_Ioi, hunitg] at hsplit
    linarith [hnonneg]
  have hcoef : 0 < conditionedKernelShiftCoefficient ν t x x' d := by
    exact mul_pos (Real.exp_pos _) (div_pos
      (Real.sinh_pos_iff.mpr (mul_pos hν hx'))
      (Real.sinh_pos_iff.mpr (mul_pos hν hx)))
  have hrpos : ∀ y, 0 < y → 0 < r y := by
    intro y hy
    apply mul_pos hcoef
    dsimp [conditionedKernelShiftedStartDensityRatio]
    positivity
  have hcomp := integral_Iic_ge_of_shiftedAntitoneDensityRatio (integrable_conditionedPositiveTransitionDensity hν.le ht hx') hg hng (by
    intro y hy
    exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν.le ht hx' hy)
    (conditionedPositiveTransitionDensity_integral_eq_one hν.le ht hx') hunitg hmpos hmle rfl (by
      intro y hy
      /- The ratio of the shifted larger-start transition density to the smaller-start density is a
positive state-independent factor times the shifted likelihood ratio above. -/
      unfold r g
      have hx := lt_of_lt_of_le hx' hxx'
      have hyD : 0 < y + d := by linarith
      simp only [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hν ht hx hyD,
        conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hν ht hx' hy,
        conditionedKernelShiftCoefficient, conditionedKernelShiftedStartDensityRatio]
      rw [show Real.exp (-(y + d) ^ 2 / (2 * t)) =
        Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
          Real.exp (-y ^ 2 / (2 * t)) by
        rw [← Real.exp_add]
        congr 1
        rw [hshift]
        field_simp [ht.ne']
        ring_nf]
      field_simp [(Real.sinh_pos_iff.mpr (mul_pos hν hx)).ne', (Real.sinh_pos_iff.mpr (mul_pos hν hx')).ne', (Real.sinh_pos_iff.mpr (mul_pos hν hy)).ne', (Real.sinh_pos_iff.mpr (mul_pos hν hyD)).ne', (Real.sinh_pos_iff.mpr (mul_pos (div_pos hx' ht) hy)).ne', (Real.sinh_pos_iff.mpr (mul_pos (div_pos hx ht) hyD)).ne']
      rw [← Real.exp_add]
      ring) hrpos (by
      intro y₁ hy₁ y₂ hy₂ hy₁₂
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoef)
      exact conditionedKernelShiftedStartDensityRatio_antitoneOn hν
        (div_pos hx' ht) (div_le_div_of_nonneg_right hxx' ht.le)
        ht hd (by grind) hy₁ hy₂ hy₁₂) z
  assumption

/-- Under the shift `d/t = b-a`, the larger-drift transition law shifted left by `d`
has CDF at least the smaller-drift transition law. -/
theorem conditionedPositiveTransitionDensity_shifted_drift_cdf_ge
    {a b t x d : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (hx : 0 < x) (hd : 0 ≤ d) (hshift : d / t = b - a) (z : ℝ) :
    (∫ y in Set.Iic z, conditionedPositiveTransitionDensity a t x y) ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity b t x (y + d) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let f : ℝ → ℝ := conditionedPositiveTransitionDensity a t x
  let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity b t x (y + d)
  let r : ℝ → ℝ := fun y =>
    conditionedPositiveTransitionDensity b t x (y + d) /
      conditionedPositiveTransitionDensity a t x y
  let e := (Homeomorph.addRight d).toMeasurableEquiv
  have he :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap :=
    volume_map_add_right d
  have hg : Integrable g volume := by
    have hbase : Integrable (conditionedPositiveTransitionDensity b t x)
        (volume.map (· + d)) := by
      rw [hmap]
      exact integrable_conditionedPositiveTransitionDensity hb.le ht hx
    exact he.integrable_map_iff.mp hbase
  have hunitg : ∫ y, g y = 1 := by
    trans ∫ y, conditionedPositiveTransitionDensity b t x y ∂volume.map e
    · symm
      exact he.integral_map _
    refine Eq.trans ?_ (conditionedPositiveTransitionDensity_integral_eq_one hb.le ht hx)
    conv_lhs => arg 1; equals volume => exact hmap
  have hng : ∀ y, 0 ≤ g y := by
    intro y
    exact conditionedPositiveTransitionDensity_nonneg hb.le ht hx _
  let m := ∫ y in Set.Ioi 0, g y ∂volume
  have hmpos : 0 < m := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn]
    have hsubset : Set.Ioc 1 2 ⊆ Function.support g ∩ Set.Ioi 0 := by
      intro y hy
      have hypos : 0 < y := lt_trans (by norm_num) hy.1
      exact ⟨by
        exact ne_of_gt (conditionedPositiveTransitionDensity_pos hb.le ht hx
          (by linarith)), hypos⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsubset)
    simp
  have hmle : m ≤ 1 := by
    have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
      (f := g) (s := Set.Ioi 0) measurableSet_Ioi hg
    have hnonneg : 0 ≤ ∫ y in Set.Iic 0, g y ∂volume :=
      setIntegral_nonneg measurableSet_Iic (fun y _ => hng y)
    rw [Set.compl_Ioi, hunitg] at hsplit
    have hsplit' : m + ∫ y in Set.Iic 0, g y ∂volume = 1 := by
      assumption
    linarith
  have hmass : (∫ y in Set.Ioi 0, g y ∂volume) = m := rfl
  have hfp : ∀ y, 0 < y → 0 < f y := by
    intro y hy
    exact conditionedPositiveTransitionDensity_pos ha.le ht hx hy
  have hgp : ∀ y, 0 < y → 0 < g y := by
    intro y hy
    exact conditionedPositiveTransitionDensity_pos hb.le ht hx (by linarith)
  have hcomp := integral_Iic_ge_of_shiftedAntitoneDensityRatio (integrable_conditionedPositiveTransitionDensity ha.le ht hx) hg hng (by
    intro y hy
    exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos ha.le ht hx hy)
    (conditionedPositiveTransitionDensity_integral_eq_one ha.le ht hx) hunitg hmpos hmle hmass (by
      intro y hy
      simpa [r, f, g] using
        (div_mul_cancel₀ _
          (ne_of_gt (hfp y hy))).symm) (by
      intro y hy
      exact div_pos (hgp y hy) (hfp y hy)) (by
      /- The likelihood ratio of the actual positive-drift transition densities under the shift
`d/t = b-a` is nonincreasing in the endpoint. This is the upper single-crossing input for
stochastic order. -/
      have conditionedPositiveTransitionDensity_shifted_ratio_antitoneOn :
          AntitoneOn
            (fun y => conditionedPositiveTransitionDensity b t x (y + d) /
              conditionedPositiveTransitionDensity a t x y) (Set.Ioi 0) := by
        have hb : 0 < b := lt_of_lt_of_le ha hab
        let C : ℝ := Real.exp (-((b ^ 2 - a ^ 2) * t / 2)) *
          (Real.sinh (a * x) / Real.sinh (b * x))
        have hC : 0 < C := mul_pos (Real.exp_pos _)
          (div_pos (Real.sinh_pos_iff.mpr (mul_pos ha hx))
            (Real.sinh_pos_iff.mpr (mul_pos hb hx)))
        have hR := conditionedKernelShiftedDensityRatio_antitoneOn
          ha hab (div_pos hx ht) ht hd hshift
        have hdenPos (y : ℝ) (hy : 0 < y) :
            0 < conditionedPositiveTransitionDensity a t x y := by
          rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor ha ht hx hy]
          positivity
        have hfactor (y : ℝ) (hy : 0 < y) :
            conditionedPositiveTransitionDensity b t x (y + d) /
              conditionedPositiveTransitionDensity a t x y =
            C * conditionedKernelShiftedDensityRatio a b (x / t) t d y := by
          simp [conditionedPositiveTransitionDensity_shifted_eq_ratio ha hab ht hx hd hy, C]
          field_simp [(hdenPos y hy).ne']
        intro y₁ hy₁ y₂ hy₂ hy₁₂
        change conditionedPositiveTransitionDensity b t x (y₂ + d) /
            conditionedPositiveTransitionDensity a t x y₂ ≤
          conditionedPositiveTransitionDensity b t x (y₁ + d) /
            conditionedPositiveTransitionDensity a t x y₁
        rw [hfactor y₂ hy₂, hfactor y₁ hy₁]
        bound
      simpa [r] using conditionedPositiveTransitionDensity_shifted_ratio_antitoneOn) z
  assumption

/-- State-independent prefactor for shifting a zero-drift transition from a larger start. -/
def conditionedKernelZeroShiftCoefficient (t x x' _d : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) * (x' / x)

/-- The shifted BES(3) transition density is its smaller-start density times the explicit
state-independent coefficient and zero-drift shifted likelihood ratio. -/
theorem conditionedPositiveTransitionDensity_zero_shifted_start_eq_ratio
    {t x x' d y : ℝ} (ht : 0 < t) (hx' : 0 < x') (hxx' : x' ≤ x)
    (hd : 0 ≤ d) (hshift : d = x - x') (hy : 0 < y) :
    conditionedPositiveTransitionDensity 0 t x (y + d) =
      conditionedKernelZeroShiftCoefficient t x x' d *
        conditionedKernelZeroShiftedStartDensityRatio (x / t) (x' / t) t d y *
          conditionedPositiveTransitionDensity 0 t x' y := by
  have hx := lt_of_lt_of_le hx' hxx'
  have hyD : 0 < y + d := by linarith
  have hcx := div_pos hx ht
  have hcx' := div_pos hx' ht
  have hroot : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  rw [conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor
      ht hx hyD,
    conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx' hy]
  dsimp [conditionedKernelZeroShiftCoefficient,
    conditionedKernelZeroShiftedStartDensityRatio]
  rw [show Real.exp (-(y + d) ^ 2 / (2 * t)) =
    Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
      Real.exp (-y ^ 2 / (2 * t)) by
    rw [← Real.exp_add]
    congr 1
    rw [hshift]
    field_simp [ht.ne']
    ring]
  trans (Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) * (x' / x)) *
    ((2 * Real.exp (-x' ^ 2 / (2 * t)) /
      (Real.sqrt (2 * Real.pi * t) * x')) *
    (Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
      Real.exp (-y ^ 2 / (2 * t)) * (y + d) *
          Real.sinh (x / t * (y + d))))
  · trans (Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) * (x' / x) *
      (2 * Real.exp (-x' ^ 2 / (2 * t)) /
        (Real.sqrt (2 * Real.pi * t) * x'))) *
      (Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
        Real.exp (-y ^ 2 / (2 * t)) * (y + d) *
          Real.sinh (x / t * (y + d)))
    · conv_rhs => arg 1; equals 2 * Real.exp (-x ^ 2 / (2 * t)) /
        (Real.sqrt (2 * Real.pi * t) * x) =>
        rw [← show Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) *
            Real.exp (-x' ^ 2 / (2 * t)) = Real.exp (-x ^ 2 / (2 * t)) by
          rw [← Real.exp_add]
          congr 1
          field_simp [ht.ne']
          ring]
        field_simp [hx.ne', hx'.ne', hroot]
    ring
  trans (Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) * (x' / x)) *
    ((Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
      ((y + d) / y) *
      (Real.sinh (x / t * (y + d)) / Real.sinh (x' / t * y))) *
      ((2 * Real.exp (-x' ^ 2 / (2 * t)) /
        (Real.sqrt (2 * Real.pi * t) * x')) *
        (Real.exp (-y ^ 2 / (2 * t)) * y * Real.sinh (x' / t * y))))
  · field_simp
  ring

/-- The zero-drift shifted-start density comparison, including its mass to the left of zero. -/
theorem conditionedPositiveTransitionDensity_zero_start_shift_cdf_ge
    {t x x' d : ℝ} (ht : 0 < t) (hx' : 0 < x') (hxx' : x' ≤ x)
    (hd : 0 ≤ d) (hshift : d = x - x') (z : ℝ) :
    (∫ y in Set.Iic z, conditionedPositiveTransitionDensity 0 t x' y) ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity 0 t x (y + d) := by
  have hx : 0 < x := lt_of_lt_of_le hx' hxx'
  let f : ℝ → ℝ := conditionedPositiveTransitionDensity 0 t x'
  let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity 0 t x (y + d)
  let r : ℝ → ℝ := (conditionedKernelZeroShiftCoefficient t x x' d *
      conditionedKernelZeroShiftedStartDensityRatio (x / t) (x' / t) t d ·)
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight d).toMeasurableEquiv
  have he :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap :=
    volume_map_add_right d
  have hfx : Integrable (conditionedPositiveTransitionDensity 0 t x)
      volume := integrable_conditionedPositiveTransitionDensity (by norm_num) ht hx
  have hg := he.integrable_map_iff.mp (by
    exact hmap ▸ hfx)
  have hunitg : ∫ y, g y = 1 := by
    calc
      ∫ y, g y = ∫ y, conditionedPositiveTransitionDensity 0 t x y
          ∂volume.map e := by
            symm
            exact he.integral_map _
      _ = ∫ y, conditionedPositiveTransitionDensity 0 t x y := by
            conv_lhs => arg 1; equals volume => exact hmap
    exact conditionedPositiveTransitionDensity_integral_eq_one (by norm_num) ht hx
  have hng : ∀ y, 0 ≤ g y := by
    intro y
    exact conditionedPositiveTransitionDensity_nonneg (by norm_num) ht hx _
  have hzero : ∀ y, y ≤ 0 → f y = 0 := by
    intro y hy
    exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos (by norm_num) ht hx' hy
  let m : ℝ := ∫ y in Set.Ioi 0, g y ∂volume
  have hmpos : 0 < m := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn]
    have hsubset : Set.Ioc 1 2 ⊆ Function.support g ∩ Set.Ioi 0 := by
      intro y hy
      have hypos : 0 < y := lt_trans (by norm_num) hy.1
      exact ⟨by
        exact ne_of_gt (conditionedPositiveTransitionDensity_pos (by norm_num) ht hx
          (by linarith)), hypos⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsubset)
    simp
  have hmle : m ≤ 1 := by
    have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
      (f := g) (s := Set.Ioi 0) measurableSet_Ioi hg
    have hnonneg : 0 ≤ ∫ y in Set.Iic 0, g y ∂volume :=
      setIntegral_nonneg measurableSet_Iic (fun y _ => hng y)
    rw [Set.compl_Ioi, hunitg] at hsplit
    have hsplit' : m + ∫ y in Set.Iic 0, g y ∂volume = 1 := by
      assumption
    linarith
  have hcoef : 0 < conditionedKernelZeroShiftCoefficient t x x' d := by
    exact mul_pos (Real.exp_pos _) (div_pos hx' hx)
  have hfactor : ∀ y, 0 < y → g y = r y * f y := by
    intro y hy
    exact conditionedPositiveTransitionDensity_zero_shifted_start_eq_ratio ht hx'
      hxx' hd hshift hy
  have hrpos : ∀ y, 0 < y → 0 < r y := by
    intro y hy
    apply mul_pos hcoef
    dsimp [conditionedKernelZeroShiftedStartDensityRatio]
    have hyD : 0 < y + d := by linarith
    have hcy : 0 < x / t := div_pos hx ht
    have hcx' : 0 < x' / t := div_pos hx' ht
    positivity
  have hratio : AntitoneOn r (Set.Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoef)
    exact conditionedKernelZeroShiftedStartDensityRatio_antitoneOn
      (div_pos hx' ht) (div_le_div_of_nonneg_right hxx' ht.le) ht hd
      (by grind) hy₁ hy₂ hy₁₂
  have hcomp := integral_Iic_ge_of_shiftedAntitoneDensityRatio (integrable_conditionedPositiveTransitionDensity (by norm_num) ht hx') hg hng hzero
    (conditionedPositiveTransitionDensity_integral_eq_one (by norm_num) ht hx') hunitg hmpos hmle rfl hfactor hrpos hratio z
  assumption

/-- Probability measure associated to a shifted positive-drift transition density. -/
def conditionedPositiveTransitionShiftedMeasure (ν t x d : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (conditionedPositiveTransitionDensity ν t x (y + d)))

theorem isProbabilityMeasure_conditionedPositiveTransitionShiftedMeasure
    (ν t x d : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) :
    IsProbabilityMeasure (conditionedPositiveTransitionShiftedMeasure ν t x d) := by
  rw [isProbabilityMeasure_iff]
  have he :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap :=
    volume_map_add_right d
  have hlin := ofReal_integral_eq_lintegral_ofReal (by
    have hbase := integrable_conditionedPositiveTransitionDensity hν ht hx
    rw [← hmap] at hbase
    exact he.integrable_map_iff.mp hbase) (ae_of_all _ (fun y => conditionedPositiveTransitionDensity_nonneg hν ht hx (y + d)))
  rw [conditionedPositiveTransitionShiftedMeasure, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← hlin]
  conv_lhs => rhs; equals 1 =>
    trans ∫ y, conditionedPositiveTransitionDensity ν t x y ∂((volume : Measure ℝ).map (Homeomorph.addRight d).toMeasurableEquiv)
    · symm
      exact he.integral_map (conditionedPositiveTransitionDensity ν t x)
    refine Eq.trans ?_ (conditionedPositiveTransitionDensity_integral_eq_one hν ht hx)
    conv_lhs => arg 1; equals volume => exact hmap
  norm_num

/-- The CDF of a shifted transition measure is the original transition CDF translated by `d`. -/
theorem conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral
    {ν t x d z : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) :
    ProbabilityTheory.cdf (conditionedPositiveTransitionShiftedMeasure ν t x d) z =
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x (y + d) := by
  rw [@ProbabilityTheory.cdf_eq_real
      (conditionedPositiveTransitionShiftedMeasure ν t x d) (isProbabilityMeasure_conditionedPositiveTransitionShiftedMeasure ν t x d hν ht hx) z,
    measureReal_def, conditionedPositiveTransitionShiftedMeasure,
    withDensity_apply _ measurableSet_Iic]
  have hkernel : Integrable (fun y => conditionedPositiveTransitionDensity ν t x (y + d)) volume := by
    have hbase := integrable_conditionedPositiveTransitionDensity hν ht hx
    rw [← volume_map_add_right d] at hbase
    exact (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hbase
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => conditionedPositiveTransitionDensity_nonneg hν ht hx (y + d))) hkernel.integrableOn.aestronglyMeasurable]

private theorem cdf_superlevel_nonempty
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : u < 1) :
    {x | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu))
  refine ⟨max a 0, le_of_lt (ha _ (le_max_left _ _))⟩

private theorem cdf_superlevel_bddBelow
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 < u)
    (hzero : ∀ x ≤ 0, ProbabilityTheory.cdf μ x = 0) :
    BddBelow {x | u ≤ ProbabilityTheory.cdf μ x} := by
  refine ⟨0, ?_⟩
  intro x hx
  grind

/-- The common-uniform upper start bound for positive-drift conditioned transitions:
increasing the initial state by `d` raises the endpoint quantile by at most `d`. -/
theorem conditionedPositiveTransitionQuantile_start_add
    {ν t x x' u : ℝ} (hν : 0 < ν) (ht : 0 < t) (hx' : 0 < x')
    (hxx' : x' ≤ x) (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x')) u + (x - x') := by
  let d := x - x'
  let μsmall := conditionedPositiveTransitionMeasure ν t x'
  let μlarge := conditionedPositiveTransitionMeasure ν t x
  let μshift := conditionedPositiveTransitionShiftedMeasure ν t x d
  have hμlarge :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t x hν.le ht
      (lt_of_lt_of_le hx' hxx')
  have hzeroSmall (z : ℝ) (hz : z ≤ 0) : ProbabilityTheory.cdf μsmall z = 0 := by
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν.le ht hx', setIntegral_congr_fun measurableSet_Iic
          (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν.le ht hx'
            (hy.trans hz))]
    simp
  have hnonempty :=
    @cdf_superlevel_nonempty μsmall (isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t x' hν.le ht hx') u hu1
  have hcdfOrder : ∀ z, ProbabilityTheory.cdf μsmall z ≤ ProbabilityTheory.cdf μshift z := by
    intro z
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν.le ht hx',
      conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral hν.le ht
        (lt_of_lt_of_le hx' hxx')]
    exact conditionedPositiveTransitionDensity_start_shift_cdf_ge hν ht hx' hxx' (sub_nonneg.mpr hxx')
      (by rfl) z
  have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
      cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
    let S := {z | u ≤ ProbabilityTheory.cdf μlarge z}
    have hshiftcdf (z : ℝ) : ProbabilityTheory.cdf μshift z =
        ProbabilityTheory.cdf μlarge (z + d) := by
      rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral
          hν.le ht (lt_of_lt_of_le hx' hxx'),
        conditionedPositiveTransitionMeasure_cdf_eq_integral hν.le ht
          (lt_of_lt_of_le hx' hxx'), integral_Iic_add_shift d z]
    unfold cdfGeneralizedQuantile
    conv_lhs => rhs; equals (· - d) '' S =>
      ext z
      constructor
      · intro hz
        refine ⟨z + d, ?_, ?_⟩
        · change u ≤ ProbabilityTheory.cdf μshift z at hz
          rw [hshiftcdf] at hz
          assumption
        · ring
      · rintro ⟨y, hy, rfl⟩
        change u ≤ ProbabilityTheory.cdf μshift (y - d)
        rw [hshiftcdf]
        simpa [S] using hy
    conv_lhs => rhs; equals (OrderIso.addRight (-d)) '' S =>
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rfl⟩
      · rintro ⟨y, hy, hz⟩
        refine ⟨y, hy, ?_⟩
        assumption
    rw [← (OrderIso.addRight (-d)).map_csInf' (@cdf_superlevel_nonempty μlarge hμlarge u hu1) (@cdf_superlevel_bddBelow μlarge hμlarge u hu
      (fun z hz => by
        rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν.le ht
                  (lt_of_lt_of_le hx' hxx'), setIntegral_congr_fun measurableSet_Iic
                  (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν.le ht
                    (lt_of_lt_of_le hx' hxx') (hy.trans hz))]
        simp)),
      OrderIso.addRight_apply]
    ring
  have hzeroShift (z : ℝ) (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
    rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral
      hν.le ht (lt_of_lt_of_le hx' hxx')]
    have hzero : ∀ y, y ∈ Set.Iic z →
        conditionedPositiveTransitionDensity ν t x (y + d) = 0 := by
      intro y hy
      exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos
        hν.le ht
        (lt_of_lt_of_le hx' hxx') (by
          grind)
    simp [setIntegral_congr_fun measurableSet_Iic hzero]
  have hshiftBdd : BddBelow {z | u ≤ ProbabilityTheory.cdf μshift z} := by
    refine ⟨-d, ?_⟩
    intro z hz
    dsimp [Membership.mem] at hz
    by_contra hnot
    have hbelow : z ≤ -d := le_of_lt (lt_of_not_ge hnot)
    rw [hzeroShift z hbelow] at hz
    linarith
  have hqorder := cdfGeneralizedQuantile_antitone hcdfOrder hnonempty hshiftBdd
  linarith

/-- The common-uniform upper start bound for the zero-drift BES(3) transition: increasing the
initial state by `d` raises the endpoint quantile by at most `d`. -/
theorem conditionedPositiveTransitionQuantile_start_add_zero
    {t x x' u : ℝ} (ht : 0 < t) (hx' : 0 < x')
    (hxx' : x' ≤ x) (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure 0 t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure 0 t x')) u + (x - x') := by
  have hν : 0 ≤ (0 : ℝ) := le_rfl
  let d := x - x'
  let μsmall := conditionedPositiveTransitionMeasure 0 t x'
  let μlarge := conditionedPositiveTransitionMeasure 0 t x
  let μshift := conditionedPositiveTransitionShiftedMeasure 0 t x d
  have hμsmall : IsProbabilityMeasure μsmall :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure 0 t x' hν ht hx'
  have hμlarge : IsProbabilityMeasure μlarge :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure 0 t x hν ht
      (lt_of_lt_of_le hx' hxx')
  have hμshift : IsProbabilityMeasure μshift :=
    isProbabilityMeasure_conditionedPositiveTransitionShiftedMeasure 0 t x d hν ht
      (lt_of_lt_of_le hx' hxx')
  have hzeroSmall (z : ℝ) (hz : z ≤ 0) : ProbabilityTheory.cdf μsmall z = 0 := by
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx', setIntegral_congr_fun measurableSet_Iic
          (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx'
            (hy.trans hz))]
    simp
  have hnonempty :=
    @cdf_superlevel_nonempty μsmall hμsmall u hu1
  have hbddSmall :=
    @cdf_superlevel_bddBelow μsmall hμsmall u hu hzeroSmall
  have hcdfOrder : ∀ z, ProbabilityTheory.cdf μsmall z ≤ ProbabilityTheory.cdf μshift z := by
    intro z
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx',
      conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral hν ht
        (lt_of_lt_of_le hx' hxx')]
    exact conditionedPositiveTransitionDensity_zero_start_shift_cdf_ge ht hx' hxx' (sub_nonneg.mpr hxx')
      (by rfl) z
  have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
      cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
    let S := {z | u ≤ ProbabilityTheory.cdf μlarge z}
    have hshiftcdf (z : ℝ) : ProbabilityTheory.cdf μshift z =
        ProbabilityTheory.cdf μlarge (z + d) := by
      rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral
          hν ht (lt_of_lt_of_le hx' hxx'),
        conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht
          (lt_of_lt_of_le hx' hxx'), integral_Iic_add_shift d z]
    have hmap := (OrderIso.addRight (-d)).map_csInf' (@cdf_superlevel_nonempty μlarge hμlarge u hu1) (@cdf_superlevel_bddBelow μlarge hμlarge u hu
      (fun z hz => by
        rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht
                  (lt_of_lt_of_le hx' hxx'), setIntegral_congr_fun measurableSet_Iic
                  (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht
                    (lt_of_lt_of_le hx' hxx') (hy.trans hz))]
        simp))
    unfold cdfGeneralizedQuantile
    conv_lhs => rhs; equals (· - d) '' S =>
      ext z
      constructor
      · intro hz
        refine ⟨z + d, ?_, ?_⟩
        · change u ≤ ProbabilityTheory.cdf μshift z at hz
          rw [hshiftcdf] at hz
          assumption
        · ring
      · rintro ⟨y, hy, rfl⟩
        change u ≤ ProbabilityTheory.cdf μshift (y - d)
        rw [hshiftcdf]
        simpa [S] using hy
    conv_lhs => rhs; equals (OrderIso.addRight (-d)) '' S =>
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rfl⟩
      · rintro ⟨y, hy, hz⟩
        refine ⟨y, hy, ?_⟩
        assumption
    rw [← hmap, OrderIso.addRight_apply]
    ring
  have hzeroShift (z : ℝ) (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
    rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral
      hν ht (lt_of_lt_of_le hx' hxx')]
    have hzero : ∀ y, y ∈ Set.Iic z →
        conditionedPositiveTransitionDensity 0 t x (y + d) = 0 := by
      intro y hy
      exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos
        hν ht (lt_of_lt_of_le hx' hxx') (by
          grind)
    simp [setIntegral_congr_fun measurableSet_Iic hzero]
  have hshiftBdd : BddBelow {z | u ≤ ProbabilityTheory.cdf μshift z} := by
    refine ⟨-d, ?_⟩
    intro z hz
    dsimp [Membership.mem] at hz
    by_contra hnot
    have hbelow : z ≤ -d := le_of_lt (lt_of_not_ge hnot)
    rw [hzeroShift z hbelow] at hz
    linarith
  have hqorder := cdfGeneralizedQuantile_antitone hcdfOrder hnonempty hshiftBdd
  linarith

/-- The common-uniform upper drift bound for positive conditioned transitions. Increasing drift
by `b-a` raises the endpoint quantile by at most `(b-a)t`. -/
theorem conditionedPositiveTransitionQuantile_drift_add
    {a b t x u : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hx : 0 < x)
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure b t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure a t x)) u +
          (b - a) * t := by
  have hb := lt_of_lt_of_le ha hab
  let d := (b - a) * t
  have hdt : d / t = b - a := by
    dsimp [d]
    field_simp [ht.ne']
  let μsmall := conditionedPositiveTransitionMeasure a t x
  let μlarge := conditionedPositiveTransitionMeasure b t x
  let μshift := conditionedPositiveTransitionShiftedMeasure b t x d
  have hμlarge :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure b t x hb.le ht hx
  have hzeroSmall (z : ℝ) (hz : z ≤ 0) : ProbabilityTheory.cdf μsmall z = 0 := by
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral ha.le ht hx, setIntegral_congr_fun measurableSet_Iic
          (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos ha.le ht hx
            (hy.trans hz))]
    simp
  have hnonempty :=
    @cdf_superlevel_nonempty μsmall (isProbabilityMeasure_conditionedPositiveTransitionMeasure a t x ha.le ht hx) u hu1
  have hcdfOrder : ∀ z, ProbabilityTheory.cdf μsmall z ≤ ProbabilityTheory.cdf μshift z := by
    intro z
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral ha.le ht hx,
      conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral hb.le ht hx]
    exact conditionedPositiveTransitionDensity_shifted_drift_cdf_ge ha hab ht hx (mul_nonneg (sub_nonneg.mpr hab) ht.le) hdt z
  have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
      cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
    let S := {z | u ≤ ProbabilityTheory.cdf μlarge z}
    have hshiftcdf (z : ℝ) : ProbabilityTheory.cdf μshift z =
        ProbabilityTheory.cdf μlarge (z + d) := by
      rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral hb.le ht hx,
        conditionedPositiveTransitionMeasure_cdf_eq_integral hb.le ht hx,
        integral_Iic_add_shift d z]
    unfold cdfGeneralizedQuantile
    conv_lhs => rhs; equals (· - d) '' S =>
      ext z
      constructor
      · intro hz
        refine ⟨z + d, ?_, ?_⟩
        · change u ≤ ProbabilityTheory.cdf μshift z at hz
          rw [hshiftcdf] at hz
          assumption
        · ring
      · rintro ⟨y, hy, rfl⟩
        change u ≤ ProbabilityTheory.cdf μshift (y - d)
        rw [hshiftcdf]
        simpa [S] using hy
    conv_lhs => rhs; equals (OrderIso.addRight (-d)) '' S =>
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rfl⟩
      · rintro ⟨y, hy, hz⟩
        refine ⟨y, hy, ?_⟩
        assumption
    rw [← (OrderIso.addRight (-d)).map_csInf' (@cdf_superlevel_nonempty μlarge hμlarge u hu1) (@cdf_superlevel_bddBelow μlarge hμlarge u hu
      (fun z hz => by
        rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hb.le ht hx, setIntegral_congr_fun measurableSet_Iic
                  (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hb.le ht hx
                    (hy.trans hz))]
        simp)),
      OrderIso.addRight_apply]
    ring
  have hzeroShift (z : ℝ) (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
    rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral hb.le ht hx]
    have hzero : ∀ y, y ∈ Set.Iic z →
        conditionedPositiveTransitionDensity b t x (y + d) = 0 := by
      intro y hy
      exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos hb.le ht hx
        (by grind)
    simp [setIntegral_congr_fun measurableSet_Iic hzero]
  have hshiftBdd : BddBelow {z | u ≤ ProbabilityTheory.cdf μshift z} := by
    refine ⟨-d, ?_⟩
    intro z hz
    dsimp [Membership.mem] at hz
    by_contra hnot
    have hbelow : z ≤ -d := le_of_lt (lt_of_not_ge hnot)
    rw [hzeroShift z hbelow] at hz
    linarith
  have hqorder := cdfGeneralizedQuantile_antitone hcdfOrder hnonempty hshiftBdd
  linarith

/-- The common-uniform upper drift bound from the zero-drift BES(3) endpoint. Increasing the
positive drift by `b` raises the endpoint quantile by at most `b * t`. -/
theorem conditionedPositiveTransitionQuantile_drift_add_zero
    {b t x u : ℝ} (hb : 0 < b) (ht : 0 < t) (hx : 0 < x)
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure b t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure 0 t x)) u + b * t := by
  have hzeroDrift : 0 ≤ (0 : ℝ) := le_rfl
  let d := b * t
  have hd := mul_nonneg hb.le ht.le
  have hdt : d / t = b := by
    dsimp [d]
    field_simp [ht.ne']
  let μsmall := conditionedPositiveTransitionMeasure 0 t x
  let μlarge := conditionedPositiveTransitionMeasure b t x
  let μshift := conditionedPositiveTransitionShiftedMeasure b t x d
  have hμlarge :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure b t x hb.le ht hx
  have hzeroSmall (z : ℝ) (hz : z ≤ 0) : ProbabilityTheory.cdf μsmall z = 0 := by
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hzeroDrift ht hx, setIntegral_congr_fun measurableSet_Iic
          (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hzeroDrift ht hx
            (hy.trans hz))]
    simp
  let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity b t x (y + d)
  have hg : Integrable g volume := by
    let e := (Homeomorph.addRight d).toMeasurableEquiv
    have he :=
      (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
    have hmap :=
      volume_map_add_right d
    have hbase := integrable_conditionedPositiveTransitionDensity hb.le ht hx
    rw [← hmap] at hbase
    exact he.integrable_map_iff.mp hbase
  have hng : ∀ y, 0 ≤ g y := by
    intro y
    exact conditionedPositiveTransitionDensity_nonneg hb.le ht hx _
  have hunitg : ∫ y, g y = 1 := by
    have he :=
      (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
    have hmap :=
      volume_map_add_right d
    trans ∫ y, conditionedPositiveTransitionDensity b t x y ∂volume.map (Homeomorph.addRight d).toMeasurableEquiv
    · symm
      exact he.integral_map _
    refine Eq.trans ?_ (conditionedPositiveTransitionDensity_integral_eq_one hb.le ht hx)
    conv_lhs => arg 1; equals volume => exact hmap
  have hgpos : ∀ y, 0 < y → 0 < g y := by
    intro y hy
    exact conditionedPositiveTransitionDensity_pos hb.le ht hx (by linarith)
  let m : ℝ := ∫ y in Set.Ioi 0, g y
  have hmpos : 0 < m := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g :=
      ae_of_all _ hng
    have hIoi : 0 < volume (Set.Ioi (0 : ℝ)) :=
      isOpen_Ioi.measure_pos volume ⟨1, by norm_num⟩
    refine (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hg.integrableOn).2 (lt_of_lt_of_le hIoi (measure_mono ?_))
    intro y hy
    refine ⟨?_, hy⟩
    exact ne_of_gt (hgpos y hy)
  have hcomplNonneg : 0 ≤ ∫ y in Set.Iic 0, g y := by
    apply integral_nonneg_of_ae
    exact ae_of_all _ (fun y => hng y)
  have hsplit := integral_add_compl
    (s := Set.Ioi 0) measurableSet_Ioi hg
  have hmass_le : m ≤ 1 := by
    have hsum : m + (∫ y in Set.Iic 0, g y) = 1 := by
      dsimp [m]
      rw [Set.compl_Ioi] at hsplit
      exact Eq.trans hsplit hunitg
    linarith
  have hnonempty :=
    @cdf_superlevel_nonempty μsmall (isProbabilityMeasure_conditionedPositiveTransitionMeasure 0 t x hzeroDrift ht hx) u hu1
  have hcdfOrder : ∀ z, ProbabilityTheory.cdf μsmall z ≤ ProbabilityTheory.cdf μshift z := by
    intro z
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hzeroDrift ht hx,
      conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral hb.le ht hx]
    exact conditionedPositiveTransitionDensity_shifted_zero_cdf_ge
      hb ht hx hd hdt (integrable_conditionedPositiveTransitionDensity hzeroDrift ht hx) hg hng (conditionedPositiveTransitionDensity_integral_eq_one hzeroDrift ht hx) hunitg hmpos hmass_le rfl z
  have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
      cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
    let S := {z | u ≤ ProbabilityTheory.cdf μlarge z}
    have hshiftcdf (z : ℝ) : ProbabilityTheory.cdf μshift z =
        ProbabilityTheory.cdf μlarge (z + d) := by
      rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral hb.le ht hx,
        conditionedPositiveTransitionMeasure_cdf_eq_integral hb.le ht hx,
        integral_Iic_add_shift d z]
    unfold cdfGeneralizedQuantile
    conv_lhs => rhs; equals (· - d) '' S =>
      ext z
      constructor
      · intro hz
        refine ⟨z + d, ?_, ?_⟩
        · change u ≤ ProbabilityTheory.cdf μshift z at hz
          rw [hshiftcdf] at hz
          assumption
        · ring
      · rintro ⟨y, hy, rfl⟩
        change u ≤ ProbabilityTheory.cdf μshift (y - d)
        rw [hshiftcdf]
        simpa [S] using hy
    conv_lhs => rhs; equals (OrderIso.addRight (-d)) '' S =>
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rfl⟩
      · rintro ⟨y, hy, hz⟩
        refine ⟨y, hy, ?_⟩
        assumption
    rw [← (OrderIso.addRight (-d)).map_csInf' (@cdf_superlevel_nonempty μlarge hμlarge u hu1) (@cdf_superlevel_bddBelow μlarge hμlarge u hu
      (fun z hz => by
        rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hb.le ht hx, setIntegral_congr_fun measurableSet_Iic
                  (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hb.le ht hx
                    (hy.trans hz))]
        simp)),
      OrderIso.addRight_apply]
    ring
  have hzeroShift (z : ℝ) (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
    rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral hb.le ht hx]
    have hzero : ∀ y, y ∈ Set.Iic z →
        conditionedPositiveTransitionDensity b t x (y + d) = 0 := by
      intro y hy
      exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos hb.le ht hx
        (by grind)
    simp [setIntegral_congr_fun measurableSet_Iic hzero]
  have hshiftBdd : BddBelow {z | u ≤ ProbabilityTheory.cdf μshift z} := by
    refine ⟨-d, ?_⟩
    intro z hz
    dsimp [Membership.mem] at hz
    by_contra hnot
    have hbelow : z ≤ -d := le_of_lt (lt_of_not_ge hnot)
    rw [hzeroShift z hbelow] at hz
    linarith
  have hqorder := cdfGeneralizedQuantile_antitone hcdfOrder hnonempty hshiftBdd
  linarith

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-!
# Pathwise comparison of common-uniform conditioned kernel grids

The explicit one-step quantile inequalities propagate by induction along any shared sequence of
uniform levels. This is the finite-grid order estimate needed before constructing a measurable
uniform-driven chain and passing to continuous paths.
-/

/-- The generalized-inverse quantile of the positive conditioned transition kernel. -/
def conditionedTransitionQuantile (ν t x u : ℝ) : ℝ :=
  cdfGeneralizedQuantile
    (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u

/-- Increasing the start by `d` raises the common-uniform transition quantile by at most `d`,
including the BES(3) zero-drift endpoint. -/
theorem conditionedTransitionQuantile_start_add
    {ν t x x' u : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx' : 0 < x')
    (hxx' : x' ≤ x) (hu : 0 < u) (hu1 : u < 1) :
    conditionedTransitionQuantile ν t x u ≤
      conditionedTransitionQuantile ν t x' u + (x - x') := by
  by_cases hνzero : ν = 0
  · subst ν
    simpa [conditionedTransitionQuantile] using
      conditionedPositiveTransitionQuantile_start_add_zero ht hx' hxx' hu hu1
  · simpa [conditionedTransitionQuantile] using
      conditionedPositiveTransitionQuantile_start_add (lt_of_le_of_ne hν (Ne.symm hνzero)) ht hx' hxx' hu hu1

/-- Increasing the drift from `a` to `b` raises the common-uniform transition quantile by at most
`(b-a)t`, including `a=0`. -/
theorem conditionedTransitionQuantile_drift_add
    {a b t x u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) (hx : 0 < x)
    (hu : 0 < u) (hu1 : u < 1) :
    conditionedTransitionQuantile b t x u ≤
      conditionedTransitionQuantile a t x u + (b - a) * t := by
  by_cases hazero : a = 0
  · subst a
    by_cases hbzero : b = 0
    · subst b
      simp
    · simpa [conditionedTransitionQuantile] using
        conditionedPositiveTransitionQuantile_drift_add_zero (lt_of_le_of_ne (by positivity) (Ne.symm hbzero)) ht hx hu hu1
  · simpa [conditionedTransitionQuantile] using
      conditionedPositiveTransitionQuantile_drift_add (lt_of_le_of_ne ha (Ne.symm hazero)) hab ht hx hu hu1

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-!
# The generalized quantile samples its probability law

The common-uniform coupling uses generalized CDF inverses. This file verifies that the inverse
map, under a uniform level, has exactly the input probability law.
-/

/-- On uniform levels, the generalized inverse lies below `x` exactly when the CDF at `x`
reaches the level. -/
theorem cdfGeneralizedQuantile_le_iff
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {u x : ℝ}
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u ≤ x ↔
      u ≤ ProbabilityTheory.cdf μ x := by
  let F := ProbabilityTheory.cdf μ
  let S := {y | u ≤ F y}
  change sInf S ≤ x ↔ u ≤ F x
  constructor
  · intro hqx
    have hseq0 : Tendsto (fun n : ℕ => x + 1 / (n + 1)) atTop (𝓝 x) := by
      have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add hsmall
    have hFseq : Tendsto (fun n : ℕ => F (x + 1 / (n + 1))) atTop
        (𝓝 (F x)) := by
      convert (F.right_continuous x |>.tendsto).comp (by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨hseq0, Filter.Eventually.of_forall ?_⟩
        intro n
        simp only [Set.mem_Ici]
        exact le_add_of_nonneg_right (by positivity)) using 1
      rfl
    have hvalues : ∀ n : ℕ, u ≤ F (x + 1 / (n + 1)) := by
      intro n
      by_contra hnot
      have hbelow : x + 1 / (n + 1) ≤ sInf S := by
        apply le_csInf (by
          have hev :=
            (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu1)
          obtain ⟨y, hy⟩ := Filter.eventually_atTop.1 hev
          exact ⟨y, le_of_lt (hy y le_rfl)⟩)
        intro y hy
        change u ≤ F y at hy
        by_contra hxy
        exact (not_lt_of_ge hy) (lt_of_le_of_lt (ProbabilityTheory.monotone_cdf μ (le_of_lt (lt_of_not_ge hxy))) (lt_of_not_ge hnot))
      have he : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact isClosed_Ici.mem_of_tendsto hFseq (Filter.Eventually.of_forall hvalues)
  · intro hux
    refine csInf_le ?_ hux
    obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu))
    refine ⟨a, ?_⟩
    intro y hy
    change u ≤ _ at hy
    by_contra hnot
    exact (not_lt_of_ge hy) (ha y (le_of_lt (lt_of_not_ge hnot)))

/-- A uniform random variable on `(0,1)`, using unnormalized Lebesgue restriction (whose total
mass is one). -/
def uniformOpenUnit : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioo 0 1)

instance isProbabilityMeasure_uniformOpenUnit : IsProbabilityMeasure uniformOpenUnit := by
  refine ⟨?_⟩
  simp [uniformOpenUnit, Real.volume_Ioo]

/-- Applying the generalized quantile of a probability law to a uniform level has that law. -/
theorem cdfGeneralizedQuantile_map_uniformOpenUnit
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (uniformOpenUnit).map (cdfGeneralizedQuantile
      (ProbabilityTheory.cdf μ)) = μ := by
  let Q := cdfGeneralizedQuantile (ProbabilityTheory.cdf μ)
  have hQ : AEMeasurable Q uniformOpenUnit := by
    exact aemeasurable_cdfGeneralizedQuantile_Ioo μ
  let : IsProbabilityMeasure (uniformOpenUnit.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ).2 inferInstance
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply_of_aemeasurable hQ measurableSet_Iic, uniformOpenUnit,
    Measure.restrict_apply' measurableSet_Ioo]
  conv_lhs => rhs; equals Set.Ioc 0 (ProbabilityTheory.cdf μ x) ∩ Set.Iio 1 =>
    ext u
    constructor
    · intro hu
      have hq := hu.1
      have hu01 : u ∈ Set.Ioo 0 1 := hu.2
      have hux : u ≤ ProbabilityTheory.cdf μ x :=
        (cdfGeneralizedQuantile_le_iff μ hu01.1 hu01.2).mp hq
      grind
    · intro hu
      have hu01 : u ∈ Set.Ioo 0 1 := ⟨hu.1.1, hu.2⟩
      have hq : Q u ≤ x :=
        (cdfGeneralizedQuantile_le_iff μ hu01.1 hu01.2).mpr hu.1.2
      exact ⟨hq, hu01⟩
  refine Eq.trans ?_ (ProbabilityTheory.ofReal_cdf μ x)
  by_cases hF : ProbabilityTheory.cdf μ x < 1
  · have hsub : Set.Ioc 0 (ProbabilityTheory.cdf μ x) ⊆ Set.Iio 1 := by
      intro y hy
      exact lt_of_le_of_lt hy.2 hF
    simp [Set.inter_eq_left.mpr hsub, Real.volume_Ioc]
  · rw [le_antisymm (ProbabilityTheory.cdf_le_one μ x) (le_of_not_gt hF)]
    have hset' : Set.Ioc (0 : ℝ) 1 ∩ Set.Iio 1 =
        Set.Ioc 0 1 \ {1} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio,
        Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hpos, hle⟩, hlt⟩
        exact ⟨⟨hpos, hle⟩, by linarith⟩
      · grind
    simp [hset']

/-!
# Joint measurability of conditioned transition quantiles

For fixed time and drift, the transition CDF is antitone in the positive starting state. The
generalized inverse has rationally generated strict sublevel sets, giving joint measurability in
the state and uniform input.
-/

private theorem cdfGeneralizedQuantile_lt_iff_exists_rat
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {u a : ℝ}
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u < a ↔
      ∃ q : ℚ, q < a ∧ u ≤ ProbabilityTheory.cdf μ q := by
  let F := ProbabilityTheory.cdf μ
  let S := {y | u ≤ F y}
  have hbounded : BddBelow S := by
    obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu))
    refine ⟨b, ?_⟩
    intro y hy
    change u ≤ _ at hy
    by_contra hnot
    exact (not_lt_of_ge hy) (hb y (le_of_lt (lt_of_not_ge hnot)))
  change sInf S < a ↔ _
  constructor
  · intro hqa
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hqa
    have hqF : u ≤ F q := by
      by_contra hnot
      have hqLower : q ≤ sInf S := by
        apply le_csInf (by
          have hev :=
            (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu1)
          obtain ⟨y, hy⟩ := Filter.eventually_atTop.1 hev
          exact ⟨y, le_of_lt (hy y le_rfl)⟩)
        intro y hy
        change u ≤ _ at hy
        by_contra hyq
        exact (not_lt_of_ge hy) (lt_of_le_of_lt (ProbabilityTheory.monotone_cdf μ (le_of_lt (lt_of_not_ge hyq))) (lt_of_not_ge hnot))
      linarith
    grind
  · rintro ⟨q, hqa, hqF⟩
    exact (csInf_le hbounded hqF).trans_lt hqa

private theorem measurable_conditionedTransitionCDF_start
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (z : ℝ) :
    Measurable (fun x : Set.Ioi (0 : ℝ) =>
      ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x.1) z) := by
  apply Antitone.measurable
  intro x y hxy
  change ProbabilityTheory.cdf
      (conditionedPositiveTransitionMeasure ν t y.1) z ≤
    ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x.1) z
  rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht y.property,
    conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht x.property]
  exact conditionedPositiveTransitionDensity_start_cdf_le
    hν ht x.property hxy z

/-- The transition quantile restricted to positive starts and uniform levels is measurable in both
arguments. -/
theorem measurable_conditionedTransitionQuantileOn
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) :
    Measurable (fun z : Set.Ioi (0 : ℝ) × Set.Ioo (0 : ℝ) 1 =>
      conditionedTransitionQuantile ν t z.1.1 z.2.1) := by
  apply measurable_of_Iio
  intro a
  let E : ℚ → Set (Set.Ioi (0 : ℝ) × Set.Ioo (0 : ℝ) 1) := fun q =>
    {z | z.2.1 ≤ ProbabilityTheory.cdf
      (conditionedPositiveTransitionMeasure ν t z.1.1) q}
  conv => rhs; equals ⋃ q : {q : ℚ // q < a}, E q.1 =>
    ext z
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, E]
    let : IsProbabilityMeasure
        (conditionedPositiveTransitionMeasure ν t z.1.1) :=
      isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t _
        hν ht z.1.2
    exact (cdfGeneralizedQuantile_lt_iff_exists_rat
      (conditionedPositiveTransitionMeasure ν t z.1.1)
      z.2.2.1 z.2.2.2).trans (by
        simp)
  apply MeasurableSet.iUnion
  intro q
  exact (measurableSet_le measurable_fst measurable_snd).preimage ((measurable_subtype_coe.comp measurable_snd).prodMk
    ((measurable_conditionedTransitionCDF_start hν ht q.1).comp measurable_fst))

/-!
# Uniqueness of continuous path laws from entrance FDDs

The positive-time finite-dimensional laws determine the law on continuous paths once the value
at time zero is fixed almost surely. This isolates the uniqueness half of the conditioned entrance
law construction from its separate process-existence problem.
-/

private def conditionedEvalRect (I : Finset ℝ≥0) (S : ℝ≥0 → Set ℝ) : Set BrownianPath :=
  {p | ∀ t ∈ I, p t ∈ S t}

private def conditionedEvalRectangles : Set (Set BrownianPath) :=
  {A | ∃ I : Finset ℝ≥0, ∃ S : ℝ≥0 → Set ℝ,
    (∀ t, MeasurableSet (S t)) ∧ A = conditionedEvalRect I S}

private theorem conditionedEvalRect_measure_eq_of_pos
    {ν : ℝ} {P Q : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≠ 0)
    (S : ℝ≥0 → Set ℝ) (hS : ∀ t, MeasurableSet (S t)) :
    P (conditionedEvalRect I S) = Q (conditionedEvalRect I S) := by
  classical
  let n := I.card
  by_cases hIempty : I = ∅
  · simp [conditionedEvalRect, hIempty, hP.2.1.measure_univ, hQ.2.1.measure_univ]
  · have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIempty)
    let e := I.orderIsoOfFin rfl
    let times : Fin n → ℝ≥0 := fun i => (e i).val
    have htime : ∀ i, 0 < times i := by
      intro i
      exact_mod_cast (pos_iff_ne_zero.mpr (hI _ (e i).property))
    have hmono := e.strictMono
    have fddP := hP.2.2.2 n hn times htime hmono
    have fddQ := hQ.2.2.2 n hn times htime hmono
    let A : Set (Fin n → ℝ) := ⋂ i, {x | x i ∈ S (times i)}
    have hA : MeasurableSet A := by
      apply MeasurableSet.iInter
      intro i
      exact MeasurableSet.preimage (hS _) (measurable_pi_apply i)
    let f : BrownianPath → Fin n → ℝ := fun p i => p (times i)
    have hf : Measurable f := measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _
    have hpre : f ⁻¹' A = conditionedEvalRect I S := by
      ext p
      simp only [Set.mem_preimage, A, conditionedEvalRect, f, Set.mem_ofPred_eq,
        Set.mem_iInter]
      constructor
      · intro h t ht
        let i := e.symm ⟨t, ht⟩
        simpa [times, i] using h i
      · grind
    calc
      P (conditionedEvalRect I S) = P (f ⁻¹' A) := by rw [hpre]
      _ = (P.map f) A := (Measure.map_apply hf hA).symm
      _ = (Q.map f) A := by rw [fddP.trans fddQ.symm]
      _ = Q (f ⁻¹' A) := Measure.map_apply hf hA
    rw [hpre]

private theorem conditionedEvalRectangles_isPiSystem :
    IsPiSystem conditionedEvalRectangles := by
  classical
  intro A hA B hB
  rcases hA with ⟨I, S, hS, rfl⟩
  rcases hB with ⟨J, T, hT, rfl⟩
  intro _hne
  let R : ℝ≥0 → Set ℝ := fun t =>
    (if t ∈ I then S t else Set.univ) ∩ (if t ∈ J then T t else Set.univ)
  refine ⟨I ∪ J, R, ?_, ?_⟩
  · intro t
    measurability
  ext p
  simp only [Set.mem_inter_iff, conditionedEvalRect, Set.mem_ofPred_eq, R]
  constructor
  · grind
  · grind

/-- Two conditioned entrance laws with the same parameter coincide as measures on continuous
paths. The value at zero and the positive-time entrance FDDs generate the path sigma algebra. -/
theorem isNegativeConditionedBrownianLaw_eq
    (ν : ℝ) {P Q : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hQ : IsNegativeConditionedBrownianLaw ν Q) : P = Q := by
  classical
  have hgen : (inferInstance : MeasurableSpace BrownianPath) =
      MeasurableSpace.generateFrom conditionedEvalRectangles := by
    apply le_antisymm
    · rw [brownianPath_measurableSpace_eq_iSup_comap_eval]
      apply iSup_le
      intro t
      rw [MeasurableSpace.le_def]
      intro s hs
      rcases hs with ⟨u, hu, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{t}, fun _ => u, (fun _ => hu), ?_⟩
      ext p
      simp [conditionedEvalRect, Finset.mem_singleton]
    · apply MeasurableSpace.generateFrom_le
      intro A hA
      rcases hA with ⟨I, S, hS, rfl⟩
      rw [show conditionedEvalRect I S = ⋂ t : {t : ℝ≥0 // t ∈ I},
        {p : BrownianPath | p t.val ∈ S t.val} by
        ext p
        simp [conditionedEvalRect]]
      apply MeasurableSet.iInter
      intro t
      exact MeasurableSet.preimage (hS t.val) (ContinuousMap.measurable_eval t.val)
  have : IsProbabilityMeasure P := hP.2.1
  have : IsProbabilityMeasure Q := hQ.2.1
  refine ext_of_generate_finite conditionedEvalRectangles hgen
    conditionedEvalRectangles_isPiSystem ?_ ?_
  · intro A hA
    rcases hA with ⟨I, S, hS, rfl⟩
    classical
    by_cases h0 : 0 ∈ I
    · let J := I.erase 0
      let T := S
      by_cases hval : 0 ∈ S 0
      · have hPae : conditionedEvalRect I S =ᵐ[P]
            conditionedEvalRect J T := by
          filter_upwards [hP.2.2.1] with p hp0
          apply propext
          simp only [conditionedEvalRect, Set.mem_ofPred_eq]
          constructor
          · grind
          · grind
        have hQae : conditionedEvalRect I S =ᵐ[Q]
            conditionedEvalRect J T := by
          filter_upwards [hQ.2.2.1] with p hp0
          apply propext
          simp only [conditionedEvalRect, Set.mem_ofPred_eq]
          constructor
          · grind
          · grind
        rw [measure_congr hPae, measure_congr hQae]
        exact conditionedEvalRect_measure_eq_of_pos hP hQ J (by
          intro t ht
          exact (Finset.mem_erase.mp ht).1) T hS
      · trans 0
        · rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hP.2.2.1] with p hp0
          intro hp
          have hmem := hp 0 h0
          rw [hp0] at hmem
          exact hval hmem
        rw [show Q (conditionedEvalRect I S) = 0 by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hQ.2.2.1] with p hp0
          intro hp
          have hmem := hp 0 h0
          rw [hp0] at hmem
          exact hval hmem]
    · exact conditionedEvalRect_measure_eq_of_pos hP hQ I (by
        grind) S hS
  · simp

/-- Once a conditioned entrance law has been constructed, the FDD characterization
`DOZZ.IsNegativeConditionedBrownianLaw` fixes it uniquely. This packages the completed
uniqueness argument for the existence proof. -/
theorem existsUnique_negativeConditionedBrownianLaw_of_exists
    (ν : ℝ)
    (hex : ∃ P : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν P) :
    ∃! P : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν P := by
  obtain ⟨P, hP⟩ := hex
  refine ⟨P, hP, ?_⟩
  intro Q hQ
  exact (isNegativeConditionedBrownianLaw_eq ν hP hQ).symm

end DOZZ.Proofs

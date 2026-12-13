/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ReflectionMassMeasurability
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-!
# Hyperbolic score estimates for conditioned Brownian kernels

The comparison proof for conditioned Brownian kernels uses the logarithmic derivative
`a * coth (a*y)`. This file records its state monotonicity, the score estimate needed for shifted
kernel ratios.
-/

/-- The logarithmic derivative of the hyperbolic factor `sinh (a*y)` in the transition kernel. -/
def conditionedKernelScore (a y : ℝ) : ℝ :=
  a * Real.cosh (a * y) / Real.sinh (a * y)

/-- Derivative of the hyperbolic score in the state variable. -/
theorem hasDerivAt_conditionedKernelScore_state
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
  HasDerivAt (conditionedKernelScore a)
      (-a ^ 2 / Real.sinh (a * y) ^ 2) y := by
  have harg : HasDerivAt (a * ·) a y :=
    by simpa using (hasDerivAt_id y).const_mul a
  have hcosh' : HasDerivAt (fun z => Real.cosh (a * z))
      (Real.sinh (a * y) * a) y := by
    convert (Real.hasDerivAt_cosh (a * y)).comp y harg using 1
    · funext z
      rfl
  have hquot := (hcosh'.const_mul a).div ((Real.hasDerivAt_sinh (a * y)).comp y harg) (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne'
  have hquot' : HasDerivAt (fun z =>
      a * Real.cosh (a * z) / Real.sinh (a * z))
      ((a * (Real.sinh (a * y) * a) * Real.sinh (a * y) -
          a * Real.cosh (a * y) * (Real.cosh (a * y) * a)) /
        Real.sinh (a * y) ^ 2) y := by
    convert hquot using 1
    · funext z
      rfl
    · rfl
  unfold conditionedKernelScore
  convert hquot' using 1
  symm
  trans a ^ 2 * (Real.sinh (a * y) ^ 2 - Real.cosh (a * y) ^ 2) /
    Real.sinh (a * y) ^ 2
  · ring
  rw [show Real.sinh (a * y) ^ 2 - Real.cosh (a * y) ^ 2 = -1 by
    nlinarith [Real.cosh_sq_sub_sinh_sq (a * y)]]; ring

/-- For a positive kernel parameter, its hyperbolic score strictly decreases with the state. -/
theorem conditionedKernelScore_strictAntiOn_state {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (conditionedKernelScore a) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · have hnum : Continuous (fun y => a * Real.cosh (a * y)) := by
      fun_prop
    apply hnum.continuousOn.div (Continuous.continuousOn (by fun_prop))
    intro y hy
    exact (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne'
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    exact (hasDerivAt_conditionedKernelScore_state ha hy').deriv ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ha))
      (sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos ha hy')))

/-!
# Parameter derivative of the conditioned-kernel score

The ordered coupling needs the score to be increasing and one-Lipschitz in its drift parameter.
This file proves the derivative formula and its pointwise bounds away from the zero-parameter
limit.
-/

/-- The derivative of `a ↦ a coth (a*y)` in the positive parameter regime. -/
def conditionedKernelScoreParameterSlope (a y : ℝ) : ℝ :=
  (Real.sinh (a * y) * Real.cosh (a * y) - a * y) / Real.sinh (a * y) ^ 2

/-- Derivative of the conditioned-kernel score in its parameter. -/
theorem hasDerivAt_conditionedKernelScore_parameter
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => conditionedKernelScore x y)
      (conditionedKernelScoreParameterSlope a y) a := by
  have harg : HasDerivAt (· * y) y a := by
    simpa using (hasDerivAt_id a).mul_const y
  have hcosh' : HasDerivAt (fun x => Real.cosh (x * y))
      (Real.sinh (a * y) * y) a := by
    convert (Real.hasDerivAt_cosh (a * y)).comp a harg using 1
    · funext x
      rfl
  have hsinh' : HasDerivAt (fun x => Real.sinh (x * y))
      (Real.cosh (a * y) * y) a := by
    convert (Real.hasDerivAt_sinh (a * y)).comp a harg using 1
    funext x
    rfl
  have hsinh_pos :=
    Real.sinh_pos_iff.mpr (mul_pos ha hy)
  have hquot' : HasDerivAt (fun x =>
      x * Real.cosh (x * y) / Real.sinh (x * y))
      (((Real.cosh (a * y) + a * (Real.sinh (a * y) * y)) * Real.sinh (a * y) -
        a * Real.cosh (a * y) * (Real.cosh (a * y) * y)) /
        Real.sinh (a * y) ^ 2) a := by
    convert ((hasDerivAt_id a).mul hcosh').div hsinh' hsinh_pos.ne' using 1
    · funext x
      rfl
    · simp
  have htrig :=
    Real.cosh_sq_sub_sinh_sq (a * y)
  change HasDerivAt (fun x => x * Real.cosh (x * y) / Real.sinh (x * y))
    _ a
  convert hquot' using 1
  symm
  dsimp [conditionedKernelScoreParameterSlope]
  field_simp [hsinh_pos.ne']
  trans Real.cosh (a * y) * Real.sinh (a * y) +
    a * y * (Real.sinh (a * y) ^ 2 - Real.cosh (a * y) ^ 2)
  · ring
  rw [show Real.sinh (a * y) ^ 2 - Real.cosh (a * y) ^ 2 = -1 by
    linarith]; ring

/-- The score parameter derivative lies between zero and one. -/
theorem conditionedKernelScoreParameterSlope_bounds
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    0 ≤ conditionedKernelScoreParameterSlope a y ∧
      conditionedKernelScoreParameterSlope a y ≤ 1 := by
  let u : ℝ := a * y
  have hu := mul_pos ha hy
  have hs := Real.sinh_pos_iff.mpr hu
  have hcosh := Real.one_le_cosh u
  have hself := Real.self_le_sinh_iff.mpr hu.le
  have hlow : 0 ≤ Real.sinh u * Real.cosh u - u := by
    have hprod : Real.sinh u ≤ Real.sinh u * Real.cosh u := by
      bound
    linarith
  have hexp : 1 - Real.exp (-2 * u) ≤ 2 * u := by
    have h := Real.add_one_le_exp (-2 * u)
    nlinarith
  have hupperNumerator : Real.sinh u * Real.cosh u - u ≤ Real.sinh u ^ 2 := by
    have hbound : Real.sinh u * Real.exp (-u) ≤ u := by
      conv_lhs => equals (1 - Real.exp (-2 * u)) / 2 =>
        rw [Real.sinh_eq]
        trans (Real.exp (u + -u) - Real.exp (-u + -u)) / 2
        · rw [Real.exp_add (-u) _, Real.exp_add u (-u)]
          ring
        congr 1
        rw [show u + -u = 0 by ring, Real.exp_zero]
        ring
      linarith
    nlinarith [(congrArg (fun z => Real.sinh u * z) (Real.cosh_sub_sinh u)), hbound]
  constructor
  · dsimp [conditionedKernelScoreParameterSlope, u]
    positivity
  · dsimp [conditionedKernelScoreParameterSlope, u]
    bound

/-- The conditioned-kernel score has the continuous zero-parameter limit `1/y`. -/
theorem conditionedKernelScore_tendsto_zero_parameter
    {y : ℝ} (hy : 0 < y) :
    Tendsto (conditionedKernelScore · y)
      (𝓝[≠] 0) (𝓝 (1 / y)) := by
  have hxy : Tendsto (· * y) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (· * y) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden_ne : ∀ᶠ a : ℝ in 𝓝[≠] 0, a * y ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 := ha
    exact mul_ne_zero ha0 hy.ne'
  have hcosh : Tendsto (fun a => Real.cosh (a * y))
      (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.continuous_cosh.tendsto 0).comp hxy
    simpa [Function.comp_def] using h
  have hscaled : Tendsto
      (fun a => Real.cosh (a * y) / (Real.sinh (a * y) / (a * y)) * (1 / y))
      (𝓝[≠] 0) (𝓝 (1 / y)) := by
    simpa using (hcosh.div ((Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp
      (Real.isEquivalent_sinh.comp_tendsto hxy)) (by norm_num)).mul_const (1 / y)
  have heq : (conditionedKernelScore · y) =ᶠ[𝓝[≠] 0]
      (fun a => Real.cosh (a * y) / (Real.sinh (a * y) / (a * y)) * (1 / y)) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 := ha
    dsimp [conditionedKernelScore]
    field_simp [ha0, hy.ne', Real.sinh_ne_zero.mpr (mul_ne_zero ha0 hy.ne')]
  exact hscaled.congr' heq.symm

/-- Increasing the positive parameter increases the score by at most the parameter increment. -/
theorem conditionedKernelScore_increment_bounds
    {a b y : ℝ} (ha : 0 < a) (hy : 0 < y) (hab : a ≤ b) :
    0 ≤ conditionedKernelScore b y - conditionedKernelScore a y ∧
      conditionedKernelScore b y - conditionedKernelScore a y ≤ b - a := by
  by_cases hEq : a = b
  · subst b
    simp
  have hablt := lt_of_le_of_ne hab hEq
  let f : ℝ → ℝ := (conditionedKernelScore · y)
  let f' : ℝ → ℝ := (conditionedKernelScoreParameterSlope · y)
  have hfc : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    have hxpos := lt_of_lt_of_le ha hx.1
    have hsne :=
      Real.sinh_ne_zero.mpr (mul_ne_zero hxpos.ne' hy.ne')
    have hden : ContinuousAt (fun z => Real.sinh (z * y)) x := by fun_prop
    simpa [f, conditionedKernelScore, Pi.div_def] using (ContinuousAt.div (by fun_prop) hden hsne).continuousWithinAt
  obtain ⟨x, hx, hmean⟩ :=
    exists_hasDerivAt_eq_slope f f' hablt hfc (by
      intro x hx
      have hxpos := lt_trans ha hx.1
      simpa [f, f'] using hasDerivAt_conditionedKernelScore_parameter hxpos hy)
  have hbounds := conditionedKernelScoreParameterSlope_bounds
    (lt_trans ha hx.1) hy
  have hquotHi : (conditionedKernelScore b y - conditionedKernelScore a y) / (b - a) ≤ 1 := by
    exact hmean.symm ▸ hbounds.2
  have hdiffLo : 0 ≤ conditionedKernelScore b y - conditionedKernelScore a y := by
    rcases (div_nonneg_iff.mp (by
      rw [← hmean]
      exact hbounds.1)) with ⟨hn, _⟩ | ⟨_, hd⟩
    · exact hn
    · linarith
  have hdiffHi : conditionedKernelScore b y - conditionedKernelScore a y ≤ b - a :=
    by simpa using (div_le_iff₀ (sub_pos.mpr hablt)).mp hquotHi
  grind

/-- Combining state antitonicity with the one-Lipschitz parameter bound controls a mixed
parameter-and-state increment. This is the score estimate in the shifted-density comparison for
the upper quantile bound. -/
theorem conditionedKernelScore_mixed_increment_upper
    {a b y z : ℝ} (ha : 0 < a) (hy : 0 < y) (hyz : y ≤ z) (hab : a ≤ b) :
    conditionedKernelScore b z - conditionedKernelScore a y ≤ b - a := by
  have hstate : conditionedKernelScore b z ≤ conditionedKernelScore b y := by
    by_cases hyz' : y = z
    · simp [hyz']
    · exact ((conditionedKernelScore_strictAntiOn_state (lt_of_lt_of_le ha hab))
        (Set.mem_Ioi.mpr hy) (Set.mem_Ioi.mpr (lt_of_lt_of_le hy hyz)) (lt_of_le_of_ne hyz hyz')).le
  have hparam := conditionedKernelScore_increment_bounds ha hy hab
  linarith

/-!
# Monotone likelihood ratio in the drift parameter

The ordered coupling compares conditioned transition densities by their likelihood ratios. The
hyperbolic factor `sinh (b*y) / sinh (a*y)` is nondecreasing in the state when `0 < a ≤ b`.
-/

private theorem conditionedH_pos_of_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 < conditionedH ν x := by
  simp only [conditionedH, hν.ne']
  apply sub_pos.mpr
  apply (Real.exp_lt_one_iff).2
  nlinarith

private theorem brownianHeatDensity_sub_pos
    {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    0 < brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
  have harg : -((y + x) ^ 2) / (2 * t) < -((y - x) ^ 2) / (2 * t) := by
    apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) ht)
    nlinarith
  have hden : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
  simpa [brownianHeatDensity, ht] using (div_lt_div_iff_of_pos_right hden).2 (Real.exp_lt_exp.mpr harg)

private theorem one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh (z : ℝ) :
    1 - Real.exp (-2 * z) = 2 * Real.exp (-z) * Real.sinh z := by
  rw [show 1 = Real.exp ((-z) + z) by
    simp]
  conv_lhs => arg 2; equals Real.exp ((-z) + (-z)) => ring
  rw [Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

/-- The hyperbolic likelihood ratio for two positive drift parameters. -/
def conditionedKernelParameterRatio (a b y : ℝ) : ℝ :=
  Real.sinh (b * y) / Real.sinh (a * y)

/-- The state derivative of the hyperbolic likelihood ratio is the ratio times the score
increment. -/
theorem hasDerivAt_conditionedKernelParameterRatio
    {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    HasDerivAt (conditionedKernelParameterRatio a b)
      (conditionedKernelParameterRatio a b y *
        (conditionedKernelScore b y - conditionedKernelScore a y)) y := by
  have hApos :=
    Real.sinh_pos_iff.mpr (mul_pos ha hy)
  have hquot' : HasDerivAt (fun z => Real.sinh (b * z) / Real.sinh (a * z))
      ((Real.cosh (b * y) * b * Real.sinh (a * y) -
          Real.sinh (b * y) * (Real.cosh (a * y) * a)) /
        Real.sinh (a * y) ^ 2) y := by
    convert ((Real.hasDerivAt_sinh (b * y)).comp y (by simpa using (hasDerivAt_id y).const_mul b)).div ((Real.hasDerivAt_sinh (a * y)).comp y (by simpa using (hasDerivAt_id y).const_mul a)) hApos.ne' using 1
    · funext z
      rfl
    · rfl
  conv => arg 1; unfold conditionedKernelParameterRatio
  convert hquot' using 1
  symm
  dsimp [conditionedKernelParameterRatio, conditionedKernelScore]
  field_simp [hApos.ne', (Real.sinh_pos_iff.mpr (mul_pos hb hy)).ne']

/-- Increasing the drift parameter makes the hyperbolic likelihood ratio nondecreasing in the
state. -/
theorem conditionedKernelParameterRatio_monotoneOn_state
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MonotoneOn (conditionedKernelParameterRatio a b) (Set.Ioi 0) := by
  have hb := lt_of_lt_of_le ha hab
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · apply (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn.div
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
    intro y hy
    exact (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne'
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    exact (hasDerivAt_conditionedKernelParameterRatio ha hb hy').differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    rw [(hasDerivAt_conditionedKernelParameterRatio ha hb hy').deriv]
    have hratio := div_pos
      (Real.sinh_pos_iff.mpr (mul_pos hb hy'))
      (Real.sinh_pos_iff.mpr (mul_pos ha hy'))
    have hscore := conditionedKernelScore_increment_bounds ha hy' hab
    bound

/-- At fixed positive time and starting state, the ratio of two conditioned transition
densities is a positive constant times the hyperbolic likelihood ratio. -/
theorem conditionedPositiveTransitionDensity_eq_parameter_ratio_mul
    {a b t x y : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) :
    conditionedPositiveTransitionDensity b t x y =
      (Real.exp (-((b ^ 2 - a ^ 2) * t / 2) - (b - a) * x) *
        conditionedH a x / conditionedH b x) *
        conditionedKernelParameterRatio a b y *
          conditionedPositiveTransitionDensity a t x y := by
  have hb := lt_of_lt_of_le ha hab
  have hHay : conditionedH a y = 2 * Real.exp (-a * y) * Real.sinh (a * y) := by
    simp only [conditionedH, ite_eq_right (ne_of_gt ha)]
    simpa only [mul_assoc, neg_mul] using
      one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh (a * y)
  have hHby : conditionedH b y = 2 * Real.exp (-b * y) * Real.sinh (b * y) := by
    simp only [conditionedH, ite_eq_right (ne_of_gt hb)]
    simpa only [mul_assoc, neg_mul] using
      one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh (b * y)
  have hHax : conditionedH a x = 2 * Real.exp (-a * x) * Real.sinh (a * x) := by
    simp only [conditionedH, ite_eq_right (ne_of_gt ha)]
    simpa only [mul_assoc, neg_mul] using
      one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh (a * x)
  have hHbx : conditionedH b x = 2 * Real.exp (-b * x) * Real.sinh (b * x) := by
    simp only [conditionedH, ite_eq_right (ne_of_gt hb)]
    simpa only [mul_assoc, neg_mul] using
      one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh (b * x)
  simp [conditionedPositiveTransitionDensity, ha.le, hb.le, ht, hx, hy,
    hHay, hHby, hHax, hHbx, conditionedKernelParameterRatio]
  field_simp [(conditionedH_pos_of_pos ha hx).ne', (conditionedH_pos_of_pos hb hx).ne', (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne', (Real.sinh_pos_iff.mpr (mul_pos hb hy)).ne', (brownianHeatDensity_sub_pos ht hx hy).ne']
  conv_rhs => rw [← Real.exp_add, ← Real.exp_add]
  conv_lhs => rw [← Real.exp_add]
  congr 1
  ring_nf

/-- The likelihood ratio of positive-drift entrance densities is nondecreasing in the terminal
state. This is the initial-time counterpart of the transition-kernel MLR comparison. -/
theorem conditionedPositiveEntranceDensity_ratio_monotoneOn_state
    {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    MonotoneOn
      (fun y => conditionedPositiveEntranceDensity b t y /
        conditionedPositiveEntranceDensity a t y) (Set.Ioi 0) := by
  have hb := lt_of_lt_of_le ha hab
  have hratio := conditionedKernelParameterRatio_monotoneOn_state ha hab
  have hfactor (y : ℝ) (hy : 0 < y) :
      conditionedPositiveEntranceDensity b t y /
        conditionedPositiveEntranceDensity a t y =
          (a / b * Real.exp (-((b ^ 2 - a ^ 2) * t / 2))) *
            conditionedKernelParameterRatio a b y := by
    have conditionedPositiveEntranceDensity_pos_of_pos : 0 < conditionedPositiveEntranceDensity a t y := by
      simp only [conditionedPositiveEntranceDensity, ha.le, ht, hy, and_self, ite_true, ha.ne']
      positivity
    conv_lhs => lhs; equals (a / b * Real.exp (-((b ^ 2 - a ^ 2) * t / 2))) *
      conditionedKernelParameterRatio a b y *
        conditionedPositiveEntranceDensity a t y =>
      have hb := lt_of_lt_of_le ha hab
      simp [conditionedPositiveEntranceDensity, ha.le, hb.le, ht, hy, ha.ne', hb.ne',
        conditionedKernelParameterRatio]
      field_simp [ha.ne', hb.ne']
      rw [← Real.exp_add]
      field_simp; ring
    field_simp [(conditionedPositiveEntranceDensity_pos_of_pos).ne']
  intro x hx y hy hxy
  change conditionedPositiveEntranceDensity b t x /
      conditionedPositiveEntranceDensity a t x ≤
    conditionedPositiveEntranceDensity b t y /
      conditionedPositiveEntranceDensity a t y
  rw [hfactor x hx, hfactor y hy]
  bound

/-- For fixed positive time and starting state, the ratio of transition densities with positive
drifts `a≤b` is nondecreasing in the endpoint. -/
theorem conditionedPositiveTransitionDensity_ratio_monotoneOn_state
    {a b t x : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hx : 0 < x) :
    MonotoneOn
      (fun y => conditionedPositiveTransitionDensity b t x y /
        conditionedPositiveTransitionDensity a t x y) (Set.Ioi 0) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hratio := conditionedKernelParameterRatio_monotoneOn_state ha hab
  have hconst : 0 < Real.exp (-((b ^ 2 - a ^ 2) * t / 2) - (b - a) * x) *
      conditionedH a x / conditionedH b x := by
    exact div_pos (mul_pos (Real.exp_pos _) (conditionedH_pos_of_pos ha hx))
      (conditionedH_pos_of_pos hb hx)
  have hfactor (y : ℝ) (hy : 0 < y) :
      conditionedPositiveTransitionDensity b t x y /
        conditionedPositiveTransitionDensity a t x y =
          (Real.exp (-((b ^ 2 - a ^ 2) * t / 2) - (b - a) * x) *
            conditionedH a x / conditionedH b x) *
            conditionedKernelParameterRatio a b y := by
    have conditionedPositiveTransitionDensity_pos_of_pos :
        0 < conditionedPositiveTransitionDensity a t x y := by
      simp only [conditionedPositiveTransitionDensity, ha.le, ht, hx, hy, and_self, ite_true]
      exact div_pos
        (mul_pos (mul_pos (Real.exp_pos _) (brownianHeatDensity_sub_pos ht hx hy))
          (conditionedH_pos_of_pos ha hy))
        (conditionedH_pos_of_pos ha hx)
    rw [conditionedPositiveTransitionDensity_eq_parameter_ratio_mul ha hab ht hx hy]
    field_simp [(conditionedPositiveTransitionDensity_pos_of_pos).ne']
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  change conditionedPositiveTransitionDensity b t x y₁ /
      conditionedPositiveTransitionDensity a t x y₁ ≤
    conditionedPositiveTransitionDensity b t x y₂ /
      conditionedPositiveTransitionDensity a t x y₂
  rw [hfactor y₁ hy₁, hfactor y₂ hy₂]
  bound

/-- The likelihood-ratio factor that appears when comparing a positive drift with zero drift. -/
def conditionedKernelZeroParameterRatio (b y : ℝ) : ℝ :=
  Real.sinh (b * y) / (b * y)

private theorem conditionedKernelScore_ge_reciprocal
    {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    1 / y ≤ conditionedKernelScore b y := by
  have hsmall : ∀ᶠ a : ℝ in 𝓝[Set.Ioi 0] 0, a < b := by
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hb)
  have hbound : ∀ᶠ a : ℝ in 𝓝[Set.Ioi 0] 0,
      conditionedKernelScore a y ≤ conditionedKernelScore b y := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with a hab ha
    have h := conditionedKernelScore_increment_bounds (ha) hy hab.le
    linarith [h.1]
  exact le_of_tendsto ((conditionedKernelScore_tendsto_zero_parameter hy).mono_left (nhdsWithin_mono 0 (by intro a ha; exact ne_of_gt ha))) hbound

/-- At the zero-parameter endpoint, the score increment from its limiting value `1/y` is
nonnegative and at most the parameter itself. -/
theorem conditionedKernelScore_zero_increment_bounds
    {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    0 ≤ conditionedKernelScore b y - 1 / y ∧
      conditionedKernelScore b y - 1 / y ≤ b := by
  have hlo := conditionedKernelScore_ge_reciprocal hb hy
  have hlim' :=
    (conditionedKernelScore_tendsto_zero_parameter hy).mono_left (nhdsWithin_mono 0 (by intro a ha; exact ne_of_gt ha))
  have hlimR : Tendsto (conditionedKernelScore b y - conditionedKernelScore · y)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (conditionedKernelScore b y - 1 / y)) :=
    tendsto_const_nhds.sub hlim'
  refine ⟨by linarith,
    le_of_tendsto hlimR ?_⟩
  filter_upwards [(by
    have hbase : ∀ᶠ a : ℝ in 𝓝 0, a < b := Iio_mem_nhds hb
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds hbase), self_mem_nhdsWithin] with a hab ha
  have h := conditionedKernelScore_increment_bounds ha hy hab.le
  have ha0 := le_of_lt (by exact ha)
  linarith [h.2]

private theorem hasDerivAt_conditionedKernelZeroParameterRatio
    {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    HasDerivAt (conditionedKernelZeroParameterRatio b)
      (conditionedKernelZeroParameterRatio b y *
        (conditionedKernelScore b y - 1 / y)) y := by
  have harg : HasDerivAt (b * ·) b y := by
    simpa using (hasDerivAt_id y).const_mul b
  have hnum := (Real.hasDerivAt_sinh (b * y)).comp y harg
  have hquot' : HasDerivAt (fun z => Real.sinh (b * z) / (b * z))
      ((Real.cosh (b * y) * b * (b * y) - Real.sinh (b * y) * b) /
        (b * y) ^ 2) y := by
    convert hnum.div harg (mul_ne_zero hb.ne' hy.ne') using 1 <;> rfl
  have halg :
      (Real.cosh (b * y) * b * (b * y) - Real.sinh (b * y) * b) /
        (b * y) ^ 2 =
      conditionedKernelZeroParameterRatio b y *
        (conditionedKernelScore b y - 1 / y) := by
    dsimp [conditionedKernelZeroParameterRatio, conditionedKernelScore]
    field_simp [hb.ne', hy.ne', (Real.sinh_pos_iff.mpr (mul_pos hb hy)).ne']
  conv => arg 1; unfold conditionedKernelZeroParameterRatio
  convert hquot' using 1
  exact halg.symm

/-- The zero-parameter likelihood ratio is nondecreasing in the endpoint. Its logarithmic
derivative is the positive-parameter score minus its zero-drift limit `1/y`. -/
theorem conditionedKernelZeroParameterRatio_monotoneOn_state
    {b : ℝ} (hb : 0 < b) :
    MonotoneOn (conditionedKernelZeroParameterRatio b) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (by
    apply (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn.div
      (continuous_const.mul continuous_id).continuousOn
    intro y hy
    exact mul_ne_zero hb.ne' (ne_of_gt hy)) ?_ ?_
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    exact (hasDerivAt_conditionedKernelZeroParameterRatio hb hy').differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    rw [(hasDerivAt_conditionedKernelZeroParameterRatio hb hy').deriv]
    exact mul_nonneg (le_of_lt (div_pos (Real.sinh_pos_iff.mpr (mul_pos hb hy')) (mul_pos hb hy')))
      (sub_nonneg.mpr (conditionedKernelScore_ge_reciprocal hb hy'))

/-- Comparing a positive-drift entrance density with the BES(3) entrance density gives the
continuous zero-parameter likelihood ratio. -/
theorem conditionedPositiveEntranceDensity_eq_zero_parameter_ratio_mul
    {b t y : ℝ} (hb : 0 < b) (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity b t y =
      Real.exp (-b ^ 2 * t / 2) * conditionedKernelZeroParameterRatio b y *
        conditionedPositiveEntranceDensity 0 t y := by
  simp [conditionedPositiveEntranceDensity, conditionedKernelZeroParameterRatio,
    hb.le, ht, hy, hb.ne']
  field_simp [hb.ne', hy.ne']
  rw [← Real.exp_add]
  have hpow : t ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add ht]
    norm_num
  have hexp : Real.exp ((-y ^ 2 - b ^ 2 * t ^ 2) / (2 * t)) =
      Real.exp (-(b ^ 2 * t / 2) + -(y ^ 2 / (2 * t))) := by
    congr 1
    field_simp [ht.ne']
    ring
  trans (t ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ)) *
    Real.exp ((-y ^ 2 - b ^ 2 * t ^ 2) / (2 * t))
  · ring
  refine Eq.trans ?_ hexp
  grind

/-- The entrance density likelihood ratio against zero drift is increasing in the endpoint. -/
theorem conditionedPositiveEntranceDensity_zero_ratio_monotoneOn_state
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    MonotoneOn
      (fun y => conditionedPositiveEntranceDensity b t y /
        conditionedPositiveEntranceDensity 0 t y) (Set.Ioi 0) := by
  have hratio := conditionedKernelZeroParameterRatio_monotoneOn_state hb
  have hfactor (y : ℝ) (hy : 0 < y) :
      conditionedPositiveEntranceDensity b t y /
        conditionedPositiveEntranceDensity 0 t y =
          Real.exp (-b ^ 2 * t / 2) * conditionedKernelZeroParameterRatio b y := by
    rw [conditionedPositiveEntranceDensity_eq_zero_parameter_ratio_mul hb ht hy]
    -- The zero-drift density is the Maxwell density and is strictly positive.
    have hzero : 0 < conditionedPositiveEntranceDensity 0 t y := by
      simp [conditionedPositiveEntranceDensity, ht, hy]
      positivity
    field_simp [hzero.ne']
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  change conditionedPositiveEntranceDensity b t y₁ /
      conditionedPositiveEntranceDensity 0 t y₁ ≤
    conditionedPositiveEntranceDensity b t y₂ /
      conditionedPositiveEntranceDensity 0 t y₂
  rw [hfactor y₁ hy₁, hfactor y₂ hy₂]
  bound

/-- The positive-to-zero-drift transition-kernel likelihood ratio is nondecreasing in the
endpoint. -/
theorem conditionedPositiveTransitionDensity_zero_ratio_monotoneOn_state
    {b t x : ℝ} (hb : 0 < b) (ht : 0 < t) (hx : 0 < x) :
    MonotoneOn
      (fun y => conditionedPositiveTransitionDensity b t x y /
        conditionedPositiveTransitionDensity 0 t x y) (Set.Ioi 0) := by
  have hratio := conditionedKernelZeroParameterRatio_monotoneOn_state hb
  have hsx := Real.sinh_pos_iff.mpr (mul_pos hb hx)
  have hfactor (y : ℝ) (hy : 0 < y) :
      conditionedPositiveTransitionDensity b t x y /
        conditionedPositiveTransitionDensity 0 t x y =
          (Real.exp (-b ^ 2 * t / 2) * (b * x / Real.sinh (b * x))) *
            conditionedKernelZeroParameterRatio b y := by
    /- A positive-drift transition density relative to the zero-drift BES(3) kernel has the same
increasing endpoint likelihood ratio as the entrance density. -/
    conv_lhs => lhs; equals (Real.exp (-b ^ 2 * t / 2) * (b * x / Real.sinh (b * x))) *
      conditionedKernelZeroParameterRatio b y *
        conditionedPositiveTransitionDensity 0 t x y =>
      simp [conditionedPositiveTransitionDensity, conditionedH,
        conditionedKernelZeroParameterRatio, hb.le, ht, hx, hy, hb.ne']
      rw [show -(2 * b * y) = -2 * (b * y) by ring, one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh,
        show -(2 * b * x) = -2 * (b * x) by ring, one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh (b * x)]
      field_simp [hb.ne', hx.ne', hy.ne', (Real.sinh_pos_iff.mpr (mul_pos hb hx)).ne', (Real.sinh_pos_iff.mpr (mul_pos hb hy)).ne', (brownianHeatDensity_sub_pos ht hx hy).ne']
      conv_lhs => rw [← Real.exp_add]
      conv_rhs => rw [← Real.exp_add]
      congr 1
      ring
    have hzero : 0 < conditionedPositiveTransitionDensity 0 t x y := by
      simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]
      exact sub_pos.mp (brownianHeatDensity_sub_pos ht hx hy)
    field_simp [hzero.ne']
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  change conditionedPositiveTransitionDensity b t x y₁ /
      conditionedPositiveTransitionDensity 0 t x y₁ ≤
    conditionedPositiveTransitionDensity b t x y₂ /
      conditionedPositiveTransitionDensity 0 t x y₂
  rw [hfactor y₁ hy₁, hfactor y₂ hy₂]
  bound

/-!
# Monotone likelihood ratio in the start state

For fixed nonnegative drift, changing the positive start state contributes the increasing
hyperbolic ratio `sinh((x/t)y)/sinh((x'/t)y)`. This is the start-order density comparison used in
the explicit-kernel coupling argument.
-/

private theorem conditionedH_pos_of_nonneg
    {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) : 0 < conditionedH ν x := by
  by_cases hzero : ν = 0
  · simp [conditionedH, hzero, hx]
  · simp only [conditionedH, ite_eq_right hzero]
    apply sub_pos.mpr
    have hνpos := lt_of_le_of_ne hν (Ne.symm hzero)
    apply (Real.exp_lt_one_iff).2
    nlinarith

private theorem brownianHeatDensity_sub_factor
    {t x y : ℝ} (ht : 0 < t) :
    brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) =
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) *
        (2 * Real.sinh (x * y / t) / Real.sqrt (2 * Real.pi * t)) := by
  have he₁ : -((y - x) ^ 2) / (2 * t) =
      -(x ^ 2 + y ^ 2) / (2 * t) + x * y / t := by
    field_simp [ht.ne']
    ring
  have he₂ : -((y + x) ^ 2) / (2 * t) =
      -(x ^ 2 + y ^ 2) / (2 * t) + -(x * y / t) := by
    field_simp [ht.ne']
    ring
  simp only [brownianHeatDensity, ht, ite_true, he₁, he₂, Real.exp_add]
  rw [Real.sinh_eq]
  ring

private theorem conditionedPositiveTransitionDensity_pos_of_nonneg
    {ν t x y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    0 < conditionedPositiveTransitionDensity ν t x y := by
  have hHₓ := conditionedH_pos_of_nonneg hν hx
  have hHᵧ := conditionedH_pos_of_nonneg hν hy
  have hheat : 0 < brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
    rw [brownianHeatDensity_sub_factor ht]
    positivity
  simp only [conditionedPositiveTransitionDensity, hν, ht, hx, hy,
    and_self, ite_true]
  positivity

/-- For fixed positive time and nonnegative drift, the transition density ratio from ordered
positive start states is nondecreasing in the endpoint, including the BES(3) zero-drift case. -/
theorem conditionedPositiveTransitionDensity_start_ratio_monotoneOn_state
    {ν t x x' : ℝ} (hν : 0 ≤ ν) (ht : 0 < t)
    (hx' : 0 < x') (hxx' : x' ≤ x) :
    MonotoneOn
      (fun y => conditionedPositiveTransitionDensity ν t x y /
        conditionedPositiveTransitionDensity ν t x' y) (Set.Ioi 0) := by
  have hx : 0 < x := lt_of_lt_of_le hx' hxx'
  have hratio := conditionedKernelParameterRatio_monotoneOn_state
    (div_pos hx' ht) ((div_le_div_iff_of_pos_right ht).2 hxx')
  have hconst : 0 < Real.exp (-ν * (x - x') - (x ^ 2 - x' ^ 2) / (2 * t)) *
      conditionedH ν x' / conditionedH ν x := by
    exact div_pos (mul_pos (Real.exp_pos _) (conditionedH_pos_of_nonneg hν hx'))
      (conditionedH_pos_of_nonneg hν hx)
  have hfactor (y : ℝ) (hy : 0 < y) :
      conditionedPositiveTransitionDensity ν t x y /
        conditionedPositiveTransitionDensity ν t x' y =
          (Real.exp (-ν * (x - x') - (x ^ 2 - x' ^ 2) / (2 * t)) *
            conditionedH ν x' / conditionedH ν x) *
            conditionedKernelParameterRatio (x' / t) (x / t) y := by
    /- The transition density from a larger positive start is a positive constant times the
hyperbolic state ratio and the density from the smaller start. -/
    conv_lhs => lhs; equals (Real.exp (-ν * (x - x') - (x ^ 2 - x' ^ 2) / (2 * t)) *
      conditionedH ν x' / conditionedH ν x) *
      conditionedKernelParameterRatio (x' / t) (x / t) y *
        conditionedPositiveTransitionDensity ν t x' y =>
      have hx := lt_of_lt_of_le hx' hxx'
      simp only [conditionedPositiveTransitionDensity, hν, ht, hx, hx', hy,
        and_self, ite_true]
      rw [brownianHeatDensity_sub_factor ht, brownianHeatDensity_sub_factor ht (x := x') (y := y)]
      simp only [conditionedKernelParameterRatio]
      field_simp [(conditionedH_pos_of_nonneg hν hx).ne', (conditionedH_pos_of_nonneg hν hx').ne', (conditionedH_pos_of_nonneg hν hy).ne', (Real.sinh_pos_iff.mpr (div_pos (mul_pos hx' hy) ht)).ne', (Real.sinh_pos_iff.mpr (div_pos (mul_pos hx hy) ht)).ne', ht.ne']
      simp_rw [← Real.exp_add]
      grind
    field_simp [(conditionedPositiveTransitionDensity_pos_of_nonneg hν ht hx' hy).ne']
  intro y₁ hy₁ y₂ hy₂ hyy
  change conditionedPositiveTransitionDensity ν t x y₁ /
      conditionedPositiveTransitionDensity ν t x' y₁ ≤
    conditionedPositiveTransitionDensity ν t x y₂ /
      conditionedPositiveTransitionDensity ν t x' y₂
  rw [hfactor y₁ hy₁, hfactor y₂ hy₂]
  bound

/-!
# CDF comparison from a monotone likelihood ratio

This is the integration step between the explicit likelihood-ratio calculations and the
single-step stochastic order needed for the ordered coupling. It is stated for general densities
supported on the positive half-line so entrance and transition densities can use the same result.
-/

/-- The generalized inverse of a real-valued cumulative distribution function. -/
def cdfGeneralizedQuantile (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {x | u ≤ F x}

/-- A probability law with no mass at or below zero has strictly positive common-level
generalized quantiles at every level in `(0,1)`. Right continuity of the CDF at zero supplies a
positive lower bound for its superlevel set. -/
theorem cdfGeneralizedQuantile_pos_of_cdf_zero_nonpos
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : 0 < u) (hu1 : u < 1)
    (hzero : ∀ x ≤ 0, ProbabilityTheory.cdf μ x = 0) :
    0 < cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u := by
  let S := {x | u ≤ ProbabilityTheory.cdf μ x}
  have hcdf : Tendsto (fun n : ℕ => ProbabilityTheory.cdf μ
      (1 / (n + 1))) atTop (𝓝 0) := by
    have h := ((ProbabilityTheory.cdf μ).right_continuous 0).tendsto.comp (by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      exact Filter.Eventually.of_forall fun n => by
        change 0 ≤ 1 / ((n : ℝ) + 1)
        positivity)
    rw [hzero 0 le_rfl] at h
    exact h.congr' (Filter.Eventually.of_forall fun n => rfl)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hcdf.eventually (isOpen_Iio.mem_nhds hu))
  let x₀ := 1 / ((N : ℝ) + 1)
  have hlower : x₀ ≤ sInf S := by
    apply le_csInf (by
      obtain ⟨x, hx⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (isOpen_Ioi.mem_nhds hu1))
      refine ⟨max x 0, ?_⟩
      exact le_of_lt (hx _ (le_max_left _ _)))
    intro x hx
    change u ≤ _ at hx
    by_contra hnot
    have hxlt := lt_of_not_ge hnot
    have hmono := ProbabilityTheory.monotone_cdf μ hxlt.le
    have hsmall := hN N (le_refl N)
    dsimp [x₀] at hxlt ⊢
    linarith
  refine lt_of_lt_of_le ?_ (by assumption)
  positivity

/-- Pointwise CDF order reverses the order of generalized quantiles whenever the lower CDF reaches
the quantile level and the upper CDF's superlevel set is bounded below. -/
theorem cdfGeneralizedQuantile_antitone
    {F G : ℝ → ℝ} {u : ℝ}
    (hFG : ∀ x, F x ≤ G x)
    (hF : {x | u ≤ F x}.Nonempty)
    (hG : BddBelow {x | u ≤ G x}) :
    cdfGeneralizedQuantile G u ≤ cdfGeneralizedQuantile F u := by
  apply csInf_le_csInf hG hF
  grind

/-- If two probability densities on `(0,∞)` have an increasing likelihood ratio, the second
density assigns no more mass to any lower half-line. -/
theorem integral_Iic_le_of_monotoneDensityRatio
    {f g r : ℝ → ℝ}
    (hf : Integrable f volume)
    (hg : Integrable g volume)
    (hnf : ∀ x, 0 ≤ f x)
    (hzero_f : ∀ x, x ≤ 0 → f x = 0)
    (hzero_g : ∀ x, x ≤ 0 → g x = 0)
    (hunit_f : ∫ x, f x = 1) (hunit_g : ∫ x, g x = 1)
    (hfactor : ∀ x, 0 < x → g x = r x * f x)
    (hratio : MonotoneOn r (Set.Ioi 0))
    (z : ℝ) :
    ∫ x in Set.Iic z, g x ∂volume ≤
      ∫ x in Set.Iic z, f x ∂volume := by
  by_cases hz : z ≤ 0
  · rw [setIntegral_congr_fun measurableSet_Iic (fun x hx => hzero_g x (hx.trans hz)),
      setIntegral_congr_fun measurableSet_Iic (fun x hx => hzero_f x (hx.trans hz))]
  · have hzpos := lt_of_not_ge hz
    by_cases hrz : r z ≤ 1
    · apply setIntegral_mono_on
        hg.integrableOn hf.integrableOn measurableSet_Iic
      intro x hx
      by_cases hx0 : x ≤ 0
      · rw [hzero_g x hx0, hzero_f x hx0]
      · have hxpos := lt_of_not_ge hx0
        rw [hfactor x hxpos]
        have hratio_xz := hratio hxpos (Set.mem_Ioi.mpr hzpos) hx
        nlinarith [hnf x]
    · have htail :
          ∫ x in Set.Ioi z, f x ∂volume ≤
            ∫ x in Set.Ioi z, g x ∂volume := by
        apply setIntegral_mono_on
          hf.integrableOn hg.integrableOn measurableSet_Ioi
        intro x hx
        have hxpos := lt_trans hzpos hx
        have hrzx := hratio (Set.mem_Ioi.mpr hzpos) (Set.mem_Ioi.mpr hxpos) hx.le
        rw [hfactor x hxpos]
        nlinarith [hnf x]
      have hsplit_f :
          (∫ x in Set.Iic z, f x ∂(volume : Measure ℝ)) +
            ∫ x in Set.Ioi z, f x ∂(volume : Measure ℝ) = 1 := by
        have hs := integral_add_compl (μ := (volume : Measure ℝ))
          (f := f) (s := Set.Iic z) measurableSet_Iic hf
        simpa [compl_Iic, hunit_f] using hs
      have hsplit_g :
          (∫ x in Set.Iic z, g x ∂volume) +
            ∫ x in Set.Ioi z, g x ∂volume = 1 := by
        simpa [compl_Iic, hunit_g] using integral_add_compl
          measurableSet_Iic hg
      linarith

/-- A translated law may have extra mass to the left of zero. If its positive-half-line mass is
`m≤1` and its likelihood ratio against a normalized positive-half-line law is antitone, then its
full lower-tail distribution function is larger. This is the single-crossing step for the shifted
transition kernels. -/
theorem integral_Iic_ge_of_shiftedAntitoneDensityRatio
    {f g r : ℝ → ℝ} {m : ℝ}
    (hf : Integrable f (volume : Measure ℝ))
    (hg : Integrable g (volume : Measure ℝ))
    (hng : ∀ x, 0 ≤ g x)
    (hzero_f : ∀ x, x ≤ 0 → f x = 0)
    (hunit_f : ∫ x, f x = 1) (hunit_g : ∫ x, g x = 1)
    (hmpos : 0 < m) (hmle : m ≤ 1)
    (hpositiveMass : (∫ x in Set.Ioi 0, g x ∂(volume : Measure ℝ)) = m)
    (hfactor : ∀ x, 0 < x → g x = r x * f x)
    (hrpos : ∀ x, 0 < x → 0 < r x)
    (hratio : AntitoneOn r (Set.Ioi 0))
    (z : ℝ) :
    ∫ x in Set.Iic z, f x ∂(volume : Measure ℝ) ≤
      ∫ x in Set.Iic z, g x ∂(volume : Measure ℝ) := by
  let gpos : ℝ → ℝ := Set.Ioi 0 |>.indicator (fun x => g x / m)
  have hgdiv : Integrable (fun x : ℝ => g x / m) (volume : Measure ℝ) := hg.div_const m
  have hgpos : Integrable gpos volume := hgdiv.indicator measurableSet_Ioi
  have hngpos : ∀ x, 0 ≤ gpos x := by
    intro x
    by_cases hx : 0 < x
    · simp [gpos, hx]
      bound
    · simp [gpos, not_lt.mpr (le_of_not_gt hx)]
  have hzero_gpos : ∀ x, x ≤ 0 → gpos x = 0 := by
    intro x hx
    simp [gpos, not_lt.mpr hx]
  have hunit_gpos : ∫ x, gpos x ∂volume = 1 := by
    rw [integral_indicator measurableSet_Ioi]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, hpositiveMass]
    field_simp [hmpos.ne']
  let rpos : ℝ → ℝ := fun x => r x / m
  have hrpos' : ∀ x, 0 < x → 0 < rpos x := by
    intro x hx
    exact div_pos (hrpos x hx) hmpos
  have hfactor' : ∀ x, 0 < x → gpos x = rpos x * f x := by
    intro x hx
    simp [gpos, rpos, hx, hfactor x hx]
    field_simp [hmpos.ne']
  have hratio' : AntitoneOn rpos (Set.Ioi 0) := by
    intro x hx y hy hxy
    exact (div_le_div_iff_of_pos_right hmpos).2 (hratio hx hy hxy)
  /- If the likelihood ratio of a second positive-half-line density is antitone, then its lower-tail
mass is at least that of the first density. This is the reverse single-crossing direction needed
for the shifted-kernel comparison. -/
  have hCDFpos :
      ∫ x in Set.Iic z, f x ∂volume ≤
        ∫ x in Set.Iic z, gpos x ∂volume := by
    let rinv := (1 / rpos ·)
    have hfactor' : ∀ x, 0 < x → f x = rinv x * gpos x := by
      intro x hx
      simp only [hfactor' x hx, rinv]
      field_simp [ne_of_gt (hrpos' x hx)]
    exact integral_Iic_le_of_monotoneDensityRatio
      hgpos hf (by
        assumption) hzero_gpos hzero_f hunit_gpos hunit_f hfactor' (by
        intro x hx y hy hxy
        exact one_div_le_one_div_of_le (hrpos' y (hy)) (hratio' hx hy hxy)) z
  by_cases hz : z ≤ 0
  · simp [setIntegral_congr_fun measurableSet_Iic (fun x hx => hzero_f x (hx.trans hz))]
    exact setIntegral_nonneg measurableSet_Iic (fun x hx => hng x)
  · have hzpos : 0 < z := lt_of_not_ge hz
    have htailpos_le :
        ∫ x in Set.Ioi z, gpos x ∂volume ≤
          ∫ x in Set.Ioi z, f x ∂volume := by
      have hsplitF :
          (∫ x in Set.Iic z, f x ∂(volume : Measure ℝ)) +
            ∫ x in Set.Ioi z, f x ∂(volume : Measure ℝ) = 1 := by
        have hs := integral_add_compl (μ := (volume : Measure ℝ))
          (f := f) (s := Set.Iic z) measurableSet_Iic hf
        simpa [compl_Iic, hunit_f] using hs
      have hsplitGpos :
          (∫ x in Set.Iic z, gpos x ∂(volume : Measure ℝ)) +
            ∫ x in Set.Ioi z, gpos x ∂(volume : Measure ℝ) = 1 := by
        have hs := integral_add_compl (μ := (volume : Measure ℝ))
          (f := gpos) (s := Set.Iic z) measurableSet_Iic hgpos
        simpa [compl_Iic, hunit_gpos] using hs
      linarith
    have htailg_le :
        ∫ x in Set.Ioi z, g x ∂volume ≤
          ∫ x in Set.Ioi z, f x ∂volume := by
      conv_lhs => equals m * ∫ x in Set.Ioi z, gpos x ∂volume =>
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [gpos, lt_trans hzpos hx]
        field_simp
      exact le_trans (mul_le_of_le_one_left (setIntegral_nonneg measurableSet_Ioi (fun x hx => hngpos x)) hmle) htailpos_le
    have hsplitG :
        (∫ x in Set.Iic z, g x ∂(volume : Measure ℝ)) +
          ∫ x in Set.Ioi z, g x ∂(volume : Measure ℝ) = 1 := by
      have hs := integral_add_compl (μ := (volume : Measure ℝ))
        (f := g) (s := Set.Iic z) measurableSet_Iic hg
      simpa [compl_Iic, hunit_g] using hs
    have hsplitF :
        (∫ x in Set.Iic z, f x ∂volume) +
          ∫ x in Set.Ioi z, f x ∂(volume : Measure ℝ) = 1 := by
      simpa [compl_Iic, hunit_f] using integral_add_compl
        (f := f) (s := Set.Iic z) measurableSet_Iic hf
    linarith

/-!
# Normalization of the zero-drift conditioned kernel

The BES(3) transition mass is reduced to two Gaussian first-moment tails. Their primitive
boundary terms cancel by heat-kernel symmetry, and the remaining term is the reflected
half-line Gaussian mass.
-/

theorem integrable_mul_brownianHeatDensity {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => z * brownianHeatDensity t z) (volume : Measure ℝ) := by
  have hcoef : 0 < 1 / (2 * t) := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
  refine ((integrable_mul_exp_neg_mul_sq hcoef).mul_const ((Real.sqrt (2 * Real.pi * t))⁻¹)).congr ?_
  filter_upwards [] with z
  rw [show brownianHeatDensity t z =
    Real.exp (-(1 / (2 * t)) * z ^ 2) * (Real.sqrt (2 * Real.pi * t))⁻¹ by
    simp only [brownianHeatDensity, ite_eq_left ht]
    rw [div_eq_mul_inv]
    congr 1
    field_simp [ht.ne', hsqrt.ne']]
  ring

private theorem integrable_mul_brownianHeatDensity_translate {t a : ℝ} (ht : 0 < t) :
    Integrable (fun y => (y + a) * brownianHeatDensity t (y + a))
      volume := by
  have hmapInt : Integrable (fun z => z * brownianHeatDensity t z)
      (volume.map (· + a)) := by
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self a]
    exact integrable_mul_brownianHeatDensity ht
  exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt

private theorem brownianHeatDensity_hasDerivAt {t z : ℝ} (ht : 0 < t) :
    HasDerivAt (brownianHeatDensity t) (-(z / t) * brownianHeatDensity t z) z := by
  have harg : HasDerivAt (fun w => -(w ^ 2) / (2 * t)) (-(z / t)) z := by
    convert ((hasDerivAt_id z).pow 2).const_mul (-(1 / (2 * t))) using 1
    · funext w
      field_simp [ht.ne']
      rfl
    · grind
  rw [show brownianHeatDensity t = fun w =>
    Real.exp (-(w ^ 2) / (2 * t)) * (Real.sqrt (2 * Real.pi * t))⁻¹ by
    funext w
    simp only [brownianHeatDensity, ite_eq_left ht, div_eq_mul_inv]]
  convert ((Real.hasDerivAt_exp _).comp z harg).const_mul ((Real.sqrt (2 * Real.pi * t))⁻¹) using 1
  · grind
  · ring

private theorem integrableOn_mul_brownianHeatDensity_translate {t a : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y => (y + a) * brownianHeatDensity t (y + a))
      (Set.Ioi 0) volume :=
  (integrable_mul_brownianHeatDensity_translate ht).integrableOn

/-- A Gaussian first-moment tail is its heat-kernel boundary value. -/
private theorem integral_brownianHeatDensity_linear_tail {t a : ℝ} (ht : 0 < t) :
    ∫ y in Set.Ioi 0, (y + a) * brownianHeatDensity t (y + a)
      ∂volume = t * brownianHeatDensity t a := by
  let F : ℝ → ℝ := fun y => -t * brownianHeatDensity t (y + a)
  have hderiv : ∀ y ∈ Set.Ici 0,
      HasDerivAt F ((y + a) * brownianHeatDensity t (y + a)) y := by
    intro y hy
    have hshift : HasDerivAt (· + a) 1 y := (hasDerivAt_id y).add_const a
    have hq := (brownianHeatDensity_hasDerivAt ht).comp y hshift
    have hF := hq.const_mul (-t)
    convert hF using 1
    · rfl
    · field_simp
  have harg : Tendsto (fun y => -((y + a) ^ 2) / (2 * t)) atTop atBot := by
    have hpow : Tendsto (fun y => (y + a) ^ 2) atTop atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro b
      refine Filter.eventually_atTop.2 ⟨max 1 b - a, ?_⟩
      intro y hy
      have h1 : 1 ≤ y + a := by have := le_max_left 1 b; linarith
      have hb : b ≤ y + a := by have := le_max_right 1 b; linarith
      have hz : 0 ≤ y + a := le_trans (by norm_num) h1
      have hprod : 0 ≤ (y + a) * (y + a - 1) := mul_nonneg hz (by linarith)
      nlinarith
    have hcoef : 0 < 1 / (2 * t) := by positivity
    convert hpow.const_mul_atTop_of_neg (neg_lt_zero.mpr hcoef) using 1
    field_simp [ht.ne']
  have hqtendsto : Tendsto (fun y => brownianHeatDensity t (y + a)) atTop (𝓝 0) := by
    simpa [brownianHeatDensity, ht, div_eq_mul_inv, mul_comm] using
      (Real.tendsto_exp_atBot.comp harg).const_mul ((Real.sqrt (2 * Real.pi * t))⁻¹)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_brownianHeatDensity_translate ht) (by simpa [F] using hqtendsto.const_mul (-t))
  simpa [F] using hint

private theorem integrable_brownianHeatDensity_translate_local {t a : ℝ} (ht : 0 < t) :
    Integrable (fun y => brownianHeatDensity t (y + a)) volume := by
  have hmapInt : Integrable (brownianHeatDensity t)
      (volume.map (· + a)) := by
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self a]
    exact integrable_brownianHeatDensity ht
  exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt

private theorem integrableOn_brownianHeatDensity_translate {t a : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y => brownianHeatDensity t (y + a))
      (Set.Ioi 0) volume :=
  (integrable_brownianHeatDensity_translate_local ht).integrableOn

/-- The BES(3) Doob transition density has unit mass on the positive half-line. -/
theorem conditionedPositiveTransitionDensity_integral_eq_one_zero
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity 0 t x y
      ∂(volume : Measure ℝ) = 1 := by
  have hkernel : ∀ y : ℝ, 0 < y →
      conditionedPositiveTransitionDensity 0 t x y =
        (y / x) * (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) := by
    intro y hy
    simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]
    ring
  have hscale :
      (∫ y in Set.Ioi 0, (y / x) *
        (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x))
        ∂(volume : Measure ℝ)) = 1 := by
    conv_lhs => arg 2; equals fun y => x⁻¹ * (y *
      (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x))) =>
      field_simp
    rw [integral_const_mul]
    conv_lhs => rhs; equals x =>
      have hlin :
          (∫ y in Set.Ioi 0,
            ((y - x) * brownianHeatDensity t (y - x) -
              (y + x) * brownianHeatDensity t (y + x) +
              x * (brownianHeatDensity t (y - x) + brownianHeatDensity t (y + x)))
            ∂(volume : Measure ℝ)) = x := by
        have hleft := integral_brownianHeatDensity_linear_tail (t := t) (a := -x) ht
        have hright := integral_brownianHeatDensity_linear_tail (t := t) (a := x) ht
        have hpair := integral_brownianHeatDensity_halfline_pair (t := t) (a := x) ht
        have hA : IntegrableOn (fun y : ℝ => (y - x) * brownianHeatDensity t (y - x))
            (Set.Ioi 0) (volume : Measure ℝ) := by
          simpa only [sub_eq_add_neg] using
            integrableOn_mul_brownianHeatDensity_translate (t := t) (a := -x) ht
        have hB := integrableOn_mul_brownianHeatDensity_translate (t := t) (a := x) ht
        have hqA : IntegrableOn (fun y : ℝ => brownianHeatDensity t (y - x))
            (Set.Ioi 0) (volume : Measure ℝ) := by
          simpa only [sub_eq_add_neg] using
            integrableOn_brownianHeatDensity_translate (t := t) (a := -x) ht
        have hqB := integrableOn_brownianHeatDensity_translate (t := t) (a := x) ht
        have hsumMul :=
          (hqA.add hqB).integrable.const_mul x
        trans t * brownianHeatDensity t (-x) - t * brownianHeatDensity t x + x * 1
        · rw [← hpair, ← integral_add hqA hqB, ← hright]
          conv_rhs => arg 1; arg 1; equals ∫ y in Set.Ioi 0, (y - x) * brownianHeatDensity t (y - x)
            ∂(volume : Measure ℝ) =>
            symm
            assumption
          calc
            _ = (∫ y in Set.Ioi 0,
                  (y - x) * brownianHeatDensity t (y - x) -
                    (y + x) * brownianHeatDensity t (y + x)
                  ∂(volume : Measure ℝ)) +
                ∫ y in Set.Ioi 0,
                  x * (brownianHeatDensity t (y - x) + brownianHeatDensity t (y + x))
                  ∂(volume : Measure ℝ) :=
                integral_add (hA.sub hB) hsumMul
            _ = _ := by
                rw [integral_sub hA hB, integral_const_mul]
        rw [show brownianHeatDensity t (-x) = brownianHeatDensity t x by
          simp [brownianHeatDensity, ht]]
        ring
      refine Eq.trans ?_ hlin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      ring
    field_simp [hx.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi]
  · exact hscale
  · assumption

/-!
# Measurability of common-uniform quantiles

For a probability law, its generalized CDF inverse is monotone on uniform levels in `(0,1)`. This
makes the one-dimensional sampling map measurable with respect to the restricted uniform law.
Joint measurability in a transition kernel's starting state is a separate requirement.
-/

private theorem cdf_superlevel_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u < 1) :
    {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually
    (isOpen_Ioi.mem_nhds hu))
  exact ⟨x, (hx x le_rfl).le⟩

private theorem cdf_superlevel_bddBelow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u : ℝ} (hu : 0 < u) :
    BddBelow {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} := by
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually
    (isOpen_Iio.mem_nhds hu))
  refine ⟨a, ?_⟩
  intro x hx
  by_contra hnot
  grind

/-- The generalized quantile is monotone as a function of the uniform level on `(0,1)`. -/
theorem cdfGeneralizedQuantile_monoOn_Ioo
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (cdfGeneralizedQuantile (ProbabilityTheory.cdf μ))
      (Set.Ioo 0 1) := by
  intro u hu v hv huv
  apply csInf_le_csInf
    (cdf_superlevel_bddBelow hu.1)
    (cdf_superlevel_nonempty hv.2)
  gcongr

/-- The generalized CDF inverse is almost everywhere measurable under Lebesgue measure restricted
to `(0,1)`, hence under the standard uniform distribution. -/
theorem aemeasurable_cdfGeneralizedQuantile_Ioo
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    AEMeasurable (cdfGeneralizedQuantile (ProbabilityTheory.cdf μ))
      (volume.restrict (Set.Ioo 0 1)) := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    (cdfGeneralizedQuantile_monoOn_Ioo μ)

/-!
# Rational-coordinate kernel for a conditioned entrance future

Continuous-path space is not currently registered as a standard Borel space in this checkout.
The future is therefore disintegrated through its countable rational evaluation sequence. This
retains the path sigma algebra once the rational evaluations are shown to generate it, and avoids
any extension of finite-dimensional distributions.
-/

/-- Two finite measures on a product of coordinate spaces agree if they agree on every rectangle
whose factors are measurable cylinders. This is the π-system/monotone-class extension used to
turn finite past/future coordinate identities into a full path-history/future factorization. -/
theorem measure_eq_of_cylinder_rectangles
    {ι ι' : Type*} {α : ι → Type*} {β : ι' → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)]
    (μ ν : Measure ((∀ i, α i) × (∀ j, β j))) [IsFiniteMeasure μ]
    (hrect : ∀ s ∈ MeasureTheory.measurableCylinders α,
      ∀ t ∈ MeasureTheory.measurableCylinders β, μ (s ×ˢ t) = ν (s ×ˢ t))
    (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  let C :=
    Set.image2 (· ×ˢ ·) (MeasureTheory.measurableCylinders α)
      (MeasureTheory.measurableCylinders β)
  have hpi : IsPiSystem C := by
    intro u hu v hv huv
    rcases hu with ⟨s, hs, t, ht, rfl⟩
    rcases hv with ⟨s', hs', t', ht', rfl⟩
    refine ⟨s ∩ s', MeasureTheory.inter_mem_measurableCylinders hs hs',
      t ∩ t', MeasureTheory.inter_mem_measurableCylinders ht ht', ?_⟩
    ext z
    simp [and_assoc, and_left_comm]
  apply MeasureTheory.ext_of_generate_finite C (_root_.generateFrom_eq_prod
    (hC := MeasureTheory.generateFrom_measurableCylinders)
    (hD := MeasureTheory.generateFrom_measurableCylinders) ⟨fun _ => Set.univ, fun _ => MeasureTheory.univ_mem_measurableCylinders α,
      by ext x; simp⟩ ⟨fun _ => Set.univ, fun _ => MeasureTheory.univ_mem_measurableCylinders β,
      by ext x; simp⟩).symm hpi ?_ huniv
  grind

/-- The positive-coordinate state of a negative conditioned path at time `t`. -/
def conditionedPositiveStateAt (t : ℝ≥0) (p : BrownianPath) : ℝ := -(p t)

/-- The positive-coordinate future path, with time origin moved to the deterministic time `t`. -/
def conditionedPositiveFuturePath (t : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun s => -(p (t + s)), (p.continuous.comp (continuous_const.add continuous_id)).neg⟩

/-- The positive-coordinate future on nonnegative rational time offsets. -/
def conditionedPositiveFutureRationalEvals (t : ℝ≥0) (p : BrownianPath) : ℚ → ℝ :=
  fun q => conditionedPositiveFuturePath t p ⟨max (q : ℝ) 0, le_max_right _ _⟩

/-- The positive-coordinate process value at an absolute time. -/
def conditionedPositiveProcessValue (s : ℝ≥0) (p : BrownianPath) : ℝ := -(p s)

/-- The whole positive-coordinate history up to a deterministic time, recorded by its evaluations
on `Set.Iic t`. -/
def conditionedPositiveHistory (t : ℝ≥0) (p : BrownianPath) : Set.Iic t → ℝ :=
  fun s => conditionedPositiveProcessValue s.1 p

/-- The raw natural sigma algebra of the positive-coordinate process at time `t`. -/
@[instance_reducible]
def conditionedPositiveNaturalFiltration (t : ℝ≥0) : MeasurableSpace BrownianPath :=
  ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t),
    MeasurableSpace.comap (conditionedPositiveProcessValue s) inferInstance

theorem measurable_conditionedPositiveProcessValue (s : ℝ≥0) :
    Measurable (conditionedPositiveProcessValue s) :=
  (ContinuousMap.measurable_eval s).neg

theorem measurable_conditionedPositiveHistory (t : ℝ≥0) :
    Measurable (conditionedPositiveHistory t) := by
  apply measurable_pi_iff.mpr
  intro s
  exact measurable_conditionedPositiveProcessValue _

/-- The stopped-history evaluation map generates precisely the raw natural sigma algebra. -/
theorem conditionedPositiveHistory_sigma_eq (t : ℝ≥0) :
    MeasurableSpace.comap (conditionedPositiveHistory t) inferInstance =
      conditionedPositiveNaturalFiltration t := by
  unfold conditionedPositiveHistory
  rw [MeasurableSpace.comap_process_pi]
  apply le_antisymm
  · refine iSup_le fun s => ?_
    exact le_iSup_of_le _ (le_iSup_of_le s.2 le_rfl)
  · refine iSup_le fun s => iSup_le fun hst => ?_
    exact le_iSup_of_le ⟨s, hst⟩ le_rfl

@[simp]
theorem conditionedPositiveHistory_current (t : ℝ≥0) (p : BrownianPath) :
    conditionedPositiveHistory t p ⟨t, le_rfl⟩ = conditionedPositiveStateAt t p := rfl

@[fun_prop]
theorem measurable_conditionedPositiveStateAt (t : ℝ≥0) :
    Measurable (conditionedPositiveStateAt t) :=
  (ContinuousMap.measurable_eval t).neg

theorem measurable_conditionedPositiveFutureRationalEvals (t : ℝ≥0) :
    Measurable (conditionedPositiveFutureRationalEvals t) := by
  apply measurable_pi_iff.mpr
  intro q
  exact (ContinuousMap.measurable_eval _).comp
    (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro s
      exact (ContinuousMap.measurable_eval (t + s)).neg)

/-- The conditional law of the rational future evaluation sequence given the current radial
state. -/
def conditionedPositiveFutureKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] : Kernel ℝ (ℚ → ℝ) :=
  condDistrib (conditionedPositiveFutureRationalEvals t)
    (conditionedPositiveStateAt t) P

/-- The regular conditional law of the rational future sequence given the complete path history
up to deterministic time `t`. -/
def conditionedPositiveFutureHistoryKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    Kernel (Set.Iic t → ℝ) (ℚ → ℝ) :=
  condDistrib (conditionedPositiveFutureRationalEvals t)
    (conditionedPositiveHistory t) P

/-- The candidate Markov kernel that first reads the endpoint of a stopped history and then uses
the state-conditioned future kernel. -/
def conditionedPositiveEndpointFutureKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    Kernel (Set.Iic t → ℝ) (ℚ → ℝ) :=
  conditionedPositiveFutureKernel t P ∘ₖ
    Kernel.deterministic (fun h : Set.Iic t → ℝ => h ⟨t, le_rfl⟩) (by fun_prop)

instance isMarkovKernel_conditionedPositiveFutureKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    IsMarkovKernel (conditionedPositiveFutureKernel t P) := by
  dsimp [conditionedPositiveFutureKernel]
  infer_instance

instance isMarkovKernel_conditionedPositiveEndpointFutureKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    IsMarkovKernel (conditionedPositiveEndpointFutureKernel t P) := by
  dsimp [conditionedPositiveEndpointFutureKernel]
  infer_instance

/-- The state/future-coordinate law is the composition product of the state marginal and its
regular conditional future kernel. -/
theorem conditionedPositiveFutureKernel_compProd (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    (P.map (conditionedPositiveStateAt t)) ⊗ₘ conditionedPositiveFutureKernel t P =
      P.map (fun p =>
        (conditionedPositiveStateAt t p, conditionedPositiveFutureRationalEvals t p)) := compProd_map_condDistrib
    (measurable_conditionedPositiveStateAt t).aemeasurable
    (measurable_conditionedPositiveFutureRationalEvals t).aemeasurable

/-- It is enough to check the full-history/future composition-product identity on rectangles
whose history and future factors are finite-coordinate cylinders. The preceding general π-system
lemma extends that finite-coordinate check to the complete product sigma algebra. -/
theorem conditionedPositiveFutureHistoryKernel_ae_eq_endpoint_of_cylinder_rectangles
    (t : ℝ≥0) (P : Measure BrownianPath) [IsFiniteMeasure P]
    (hrect : ∀ s ∈ MeasureTheory.measurableCylinders
        (fun _ : Set.Iic t => ℝ),
      ∀ u ∈ MeasureTheory.measurableCylinders (fun _ : ℚ => ℝ),
        P.map (fun p =>
          (conditionedPositiveHistory t p, conditionedPositiveFutureRationalEvals t p))
            (s ×ˢ u) =
          ((P.map (conditionedPositiveHistory t)) ⊗ₘ
            conditionedPositiveEndpointFutureKernel t P) (s ×ˢ u)) :
    conditionedPositiveFutureHistoryKernel t P =ᵐ[P.map (conditionedPositiveHistory t)]
      conditionedPositiveEndpointFutureKernel t P := by
  /- The full-history kernel is the endpoint kernel exactly when the joint history/future law
factorizes through that endpoint kernel. This is the measure identity to prove from the FDD split. -/
  have conditionedPositiveFutureHistoryKernel_eq_endpoint_iff_compProd :
      conditionedPositiveFutureHistoryKernel t P =ᵐ[P.map (conditionedPositiveHistory t)]
          conditionedPositiveEndpointFutureKernel t P ↔
        P.map (fun p =>
          (conditionedPositiveHistory t p, conditionedPositiveFutureRationalEvals t p)) =
          (P.map (conditionedPositiveHistory t)) ⊗ₘ
            conditionedPositiveEndpointFutureKernel t P := by
    simpa [conditionedPositiveFutureHistoryKernel] using
      (condDistrib_ae_eq_iff_measure_eq_compProd
        (μ := P)
        (hX := (measurable_conditionedPositiveHistory t).aemeasurable)
        (hY := (measurable_conditionedPositiveFutureRationalEvals t).aemeasurable)
        (κ := conditionedPositiveEndpointFutureKernel t P))
  have huniv := hrect Set.univ (MeasureTheory.univ_mem_measurableCylinders
      _) Set.univ
    (MeasureTheory.univ_mem_measurableCylinders _)
  exact (conditionedPositiveFutureHistoryKernel_eq_endpoint_iff_compProd).mpr (by
    apply measure_eq_of_cylinder_rectangles
    · assumption
    · simpa using huniv)

/-- Once the history and endpoint conditional kernels are identified from the FDDs, the
full-filtration conditional expectation is the endpoint-kernel integral for every integrable
future functional. -/
theorem conditionedPositiveFutureHistoryKernel_condExp_of_ae_eq_endpoint
    (t : ℝ≥0) (P : Measure BrownianPath) [IsFiniteMeasure P]
    (G : (ℚ → ℝ) → ℝ) (hG : StronglyMeasurable G)
    (hGint : Integrable (fun p => G (conditionedPositiveFutureRationalEvals t p)) P)
    (hkernel : ∀ᵐ p ∂P,
      conditionedPositiveFutureHistoryKernel t P (conditionedPositiveHistory t p) =
        conditionedPositiveFutureKernel t P (conditionedPositiveStateAt t p)) :
    P[fun p => G (conditionedPositiveFutureRationalEvals t p) |
        conditionedPositiveNaturalFiltration t] =ᵐ[P]
      fun p => ∫ x, G x ∂conditionedPositiveFutureKernel t P
        (conditionedPositiveStateAt t p) := by
  /- Every integrable measurable functional of the entire rational future sequence has conditional
expectation given the complete deterministic-time history equal to its integral under the history
kernel. -/
  have conditionedPositiveFutureHistoryKernel_condExp :
      P[fun p => G (conditionedPositiveFutureRationalEvals t p) |
          (inferInstance : MeasurableSpace (Set.Iic t → ℝ)).comap
            (conditionedPositiveHistory t)] =ᵐ[P]
        fun p => ∫ x, G x ∂conditionedPositiveFutureHistoryKernel t P
          (conditionedPositiveHistory t p) := by
    simpa [conditionedPositiveFutureHistoryKernel] using
      (condExp_ae_eq_integral_condDistrib
       
        (hX := measurable_conditionedPositiveHistory t)
        (hY := (measurable_conditionedPositiveFutureRationalEvals t).aemeasurable)
        hG hGint)
  rw [← conditionedPositiveHistory_sigma_eq t]
  filter_upwards [(conditionedPositiveFutureHistoryKernel_condExp), hkernel] with p hp hk
  refine Eq.trans hp ?_
  rw [hk]

end DOZZ.Proofs

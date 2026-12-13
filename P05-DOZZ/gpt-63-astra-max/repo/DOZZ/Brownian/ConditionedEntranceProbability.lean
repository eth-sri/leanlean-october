/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedKernelParameterRatio

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-!
# Probability-density bounds for the conditioned transition kernels

The ordered coupling compares normalized endpoint laws. This module provides the pointwise
nonnegativity and Lebesgue integrability needed to regard the explicit Doob kernels as probability
densities; their unit-mass identities are proved in the imported normalization modules.
-/

@[fun_prop] private theorem measurable_brownianHeatDensity_probability (t : ℝ) :
    Measurable (brownianHeatDensity t) := by
  unfold brownianHeatDensity
  split_ifs <;> fun_prop

@[fun_prop] private theorem measurable_conditionedH_probability (ν : ℝ) :
    Measurable (conditionedH ν) := by
  unfold conditionedH
  split_ifs <;> fun_prop

private theorem brownianHeatDensity_nonneg {t : ℝ} (ht : 0 < t) (z : ℝ) :
    0 ≤ brownianHeatDensity t z := by
  simp only [brownianHeatDensity, ite_eq_left ht]
  positivity

theorem brownianHeatDensity_sub_factor_probability
    {t x y : ℝ} (ht : 0 < t) :
    brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) =
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) *
        (2 * Real.sinh (x * y / t) / Real.sqrt (2 * Real.pi * t)) := by
  simp only [brownianHeatDensity, ht, ite_true]
  conv_lhs => lhs; lhs; rhs; equals -(x ^ 2 + y ^ 2) / (2 * t) + x * y / t =>
    field_simp [ht.ne']
    ring
  conv_lhs => rhs; lhs; rhs; equals -(x ^ 2 + y ^ 2) / (2 * t) - x * y / t =>
    field_simp [ht.ne']
    ring
  conv_lhs => rhs; lhs; rhs; equals -(x ^ 2 + y ^ 2) / (2 * t) + -(x * y / t) => ring
  rw [Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

private theorem conditionedH_pos_of_pos_drift
    {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) : 0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  apply sub_pos.mpr
  apply (Real.exp_lt_one_iff).2
  nlinarith

private theorem conditionedH_bounds_of_pos_drift
    {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 ≤ conditionedH ν x ∧ conditionedH ν x ≤ 1 := by
  have hp := conditionedH_pos_of_pos_drift hν hx
  have hxexp : 0 < Real.exp (-2 * ν * x) := Real.exp_pos _
  have hexplt : Real.exp (-2 * ν * x) < 1 := by
    apply (Real.exp_lt_one_iff).2
    nlinarith
  rw [conditionedH, ite_eq_right hν.ne']
  constructor <;> linarith [hexplt, hxexp]

/-- The explicit conditioned transition density is strictly positive at every positive endpoint. -/
theorem conditionedPositiveTransitionDensity_pos
    {ν t x y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    0 < conditionedPositiveTransitionDensity ν t x y := by
  have hdiff : 0 < brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
    rw [brownianHeatDensity_sub_factor_probability ht]
    positivity
  have hHx : 0 < conditionedH ν x := by
    by_cases hνzero : ν = 0
    · simpa [conditionedH, hνzero] using hx
    · exact conditionedH_pos_of_pos_drift (lt_of_le_of_ne hν (Ne.symm hνzero)) hx
  have hHy : 0 < conditionedH ν y := by
    by_cases hνzero : ν = 0
    · simpa [conditionedH, hνzero] using hy
    · exact conditionedH_pos_of_pos_drift (lt_of_le_of_ne hν (Ne.symm hνzero)) hy
  simp only [conditionedPositiveTransitionDensity, hν, ht, hx, hy,
    and_self, ite_true]
  positivity

private theorem integrable_heatDensity_translate_probability
    {t a : ℝ} (ht : 0 < t) :
    Integrable (fun y => brownianHeatDensity t (y + a)) volume := by
  have hmapInt : Integrable (brownianHeatDensity t)
      (volume.map (· + a)) := by
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self a]
    exact integrable_brownianHeatDensity ht
  exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt

private theorem integrable_mul_heatDensity_translate_probability
    {t a : ℝ} (ht : 0 < t) :
    Integrable (fun y => (y + a) * brownianHeatDensity t (y + a))
      volume := by
  have hmapInt : Integrable (fun z => z * brownianHeatDensity t z)
      (volume.map (· + a)) := by
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self a]
    exact integrable_mul_brownianHeatDensity ht
  exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt

/-- The explicit conditioned transition density is nonnegative on all of `ℝ` for every
nonnegative drift, positive elapsed time, and positive starting state. -/
theorem conditionedPositiveTransitionDensity_nonneg
    {ν t x : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) (y : ℝ) :
    0 ≤ conditionedPositiveTransitionDensity ν t x y := by
  by_cases hy : 0 < y
  · have hdiff : 0 ≤ brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
      rw [brownianHeatDensity_sub_factor_probability ht]
      positivity
    by_cases hνzero : ν = 0
    · have hHy : conditionedH ν y = y := by simp [conditionedH, hνzero]
      rw [conditionedPositiveTransitionDensity, ite_eq_left ⟨hν, ht, hx, hy⟩]
      conv_rhs => rhs; simp [conditionedH, hνzero]
      rw [hHy]
      positivity
    · have hνpos := lt_of_le_of_ne hν (Ne.symm hνzero)
      have hHx := conditionedH_pos_of_pos_drift hνpos hx
      have hHy := conditionedH_bounds_of_pos_drift hνpos hy
      simp only [conditionedPositiveTransitionDensity, hν, ht, hx, hy,
        and_self, ite_true]
      bound
  · simp [conditionedPositiveTransitionDensity, hν, ht, hx, not_lt.mpr (le_of_not_gt hy)]

private theorem conditionedPositiveTransitionDensity_zero_formula
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (y : ℝ) :
    conditionedPositiveTransitionDensity 0 t x y =
      if 0 < y then
        (y / x) * (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x))
      else 0 := by
  by_cases hy : 0 < y
  · simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]
    ring_nf
  · simp [conditionedPositiveTransitionDensity, ht, hx, hy]

/-- Every nonnegative-drift conditioned transition density is Lebesgue integrable on `ℝ` when
extended by zero outside the positive half-line. -/
theorem integrable_conditionedPositiveTransitionDensity
    {ν t x : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) :
    Integrable (conditionedPositiveTransitionDensity ν t x) volume := by
  have hmeasKernel : Measurable (conditionedPositiveTransitionDensity ν t x) := by
    unfold conditionedPositiveTransitionDensity
    have heq : (fun y =>
        if 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < y then
          Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
            (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) *
              conditionedH ν y / conditionedH ν x
        else 0) = fun y =>
          if 0 < y then
            Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
              (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) *
                conditionedH ν y / conditionedH ν x
          else 0 := by
      funext y
      simp [hν, ht, hx]
    exact heq ▸ Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) measurable_const
  by_cases hνzero : ν = 0
  · subst ν
    let C := x⁻¹
    let g : ℝ → ℝ := fun y => C *
      (‖(y - x) * brownianHeatDensity t (y - x)‖ +
        x * brownianHeatDensity t (y - x))
    have hq : Integrable (fun y => brownianHeatDensity t (y - x))
        volume := by
      simpa only [sub_eq_add_neg] using
        integrable_heatDensity_translate_probability ht
    have hmq : Integrable (fun y => (y - x) * brownianHeatDensity t (y - x))
        volume := by
      simpa only [sub_eq_add_neg] using
        integrable_mul_heatDensity_translate_probability ht
    have hg := (hmq.norm.add (hq.const_mul x)).const_mul x⁻¹
    have hbound : ∀ y : ℝ,
        ‖conditionedPositiveTransitionDensity 0 t x y‖ ≤ g y := by
      intro y
      by_cases hy : 0 < y
      · rw [conditionedPositiveTransitionDensity_zero_formula ht hx y, ite_eq_left hy]
        have hdiff_le : brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) ≤
            brownianHeatDensity t (y - x) := by
          linarith [brownianHeatDensity_nonneg ht (y + x)]
        have hqnonneg := brownianHeatDensity_nonneg ht (y - x)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (le_of_lt hy) (le_of_lt hx)) (by
          rw [brownianHeatDensity_sub_factor_probability ht]
          positivity))]
        have hsum : y * brownianHeatDensity t (y - x) ≤
            ‖(y - x) * brownianHeatDensity t (y - x)‖ +
              x * brownianHeatDensity t (y - x) := by
          have hfirst : (y - x) * brownianHeatDensity t (y - x) ≤
              ‖(y - x) * brownianHeatDensity t (y - x)‖ := le_abs_self _
          refine le_of_eq_of_le (b := (y - x) * brownianHeatDensity t (y - x) +
            x * brownianHeatDensity t (y - x)) ?_ ?_
          · ring
          linarith
        trans C * (y * brownianHeatDensity t (y - x))
        · refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hdiff_le (div_nonneg (le_of_lt hy) (le_of_lt hx))) ?_
          ring
        bound
      · have hy' : ¬ 0 < y := not_lt.mpr (le_of_not_gt hy)
        simp only [conditionedPositiveTransitionDensity_zero_formula ht hx y, ite_eq_right hy',
          Real.norm_eq_abs, abs_zero]
        dsimp [g, C]
        have hqnonneg := brownianHeatDensity_nonneg ht (y - x)
        positivity
    exact Integrable.mono' hg hmeasKernel.aestronglyMeasurable (ae_of_all _ hbound)
  · have hνpos := lt_of_le_of_ne hν (Ne.symm hνzero)
    let Hx := conditionedH ν x
    let C := Hx⁻¹
    let g : ℝ → ℝ := fun y => C * brownianHeatDensity t (y - (x + ν * t))
    have hHx := conditionedH_pos_of_pos_drift hνpos hx
    have hg : Integrable g volume := by
      exact (integrable_heatDensity_translate_probability ht).const_mul C
    have hbound : ∀ y : ℝ,
        ‖conditionedPositiveTransitionDensity ν t x y‖ ≤ g y := by
      intro y
      by_cases hy : 0 < y
      · have hdiffle : brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) ≤
            brownianHeatDensity t (y - x) := by
          linarith [brownianHeatDensity_nonneg ht (y + x)]
        have hqpos := brownianHeatDensity_nonneg ht (y - x)
        have hHy := conditionedH_bounds_of_pos_drift hνpos hy
        have hnum :
            Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
                (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) *
                conditionedH ν y ≤
              Real.exp (ν * (y - x) - ν ^ 2 * t / 2) * brownianHeatDensity t (y - x) := by
          trans (Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
            brownianHeatDensity t (y - x)) * conditionedH ν y
          · bound
          refine le_of_le_of_eq (b := (Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
            brownianHeatDensity t (y - x)) * 1) ?_ ?_
          · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hHy.2 (mul_nonneg (Real.exp_pos _).le hqpos))
            ring
          ring
        have htilt := brownianHeatDensity_tilt (t := t) (ν := ν) (z := y - x) ht
        rw [Real.norm_eq_abs, abs_of_nonneg
          (conditionedPositiveTransitionDensity_nonneg hν ht hx y), show conditionedPositiveTransitionDensity ν t x y =
          (Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
            (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) *
            conditionedH ν y) / Hx by
          simp [conditionedPositiveTransitionDensity, hν, ht, hx, hy, Hx]]
        refine le_of_le_of_eq (div_le_div_of_nonneg_right hnum hHx.le) ?_
        grind
      · have hzero : conditionedPositiveTransitionDensity ν t x y = 0 := by
          simp [conditionedPositiveTransitionDensity, hν, ht, hx, not_lt.mpr (le_of_not_gt hy)]
        simp only [hzero, Real.norm_eq_abs, abs_zero]
        exact mul_nonneg (inv_nonneg.mpr hHx.le) (brownianHeatDensity_nonneg ht _)
    exact Integrable.mono' hg hmeasKernel.aestronglyMeasurable (ae_of_all _ hbound)

theorem conditionedPositiveTransitionDensity_eq_zero_of_nonpos
    {ν t x y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) (hy : y ≤ 0) :
    conditionedPositiveTransitionDensity ν t x y = 0 := by
  simp [conditionedPositiveTransitionDensity, hν, ht, hx, not_lt.mpr hy]

/-- The full-line Lebesgue integral of the zero-extended conditioned transition density is one.
The imported kernel calculations evaluate its positive-half-line mass separately for positive
drift and for the BES(3) zero-drift endpoint. -/
theorem conditionedPositiveTransitionDensity_integral_eq_one
    {ν t x : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) :
    ∫ y : ℝ, conditionedPositiveTransitionDensity ν t x y = 1 := by
  have hIoi : ∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x y = 1 := by
    by_cases hνzero : ν = 0
    · subst ν
      exact conditionedPositiveTransitionDensity_integral_eq_one_zero ht hx
    · exact conditionedPositiveTransitionDensity_integral_eq_one_pos
        (lt_of_le_of_ne hν (Ne.symm hνzero)) ht hx
  have hIic : ∫ y in Set.Iic 0, conditionedPositiveTransitionDensity ν t x y = 0 := by
    trans ∫ y in Set.Iic 0, (fun _ : ℝ => (0 : ℝ)) y
    · apply setIntegral_congr_fun measurableSet_Iic
      intro y hy
      exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx hy
    simp
  have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
    (f := conditionedPositiveTransitionDensity ν t x) (s := Set.Iic 0)
    measurableSet_Iic (integrable_conditionedPositiveTransitionDensity hν ht hx)
  trans (∫ y in Set.Iic 0, conditionedPositiveTransitionDensity ν t x y) +
    ∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x y
  · simpa using hsplit.symm
  grind

/-- The probability measure whose density is the explicit positive conditioned transition
kernel, extended by zero to the whole real line. -/
def conditionedPositiveTransitionMeasure (ν t x : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (conditionedPositiveTransitionDensity ν t x y))

theorem isProbabilityMeasure_conditionedPositiveTransitionMeasure
    (ν t x : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) :
    IsProbabilityMeasure (conditionedPositiveTransitionMeasure ν t x) := by
  rw [isProbabilityMeasure_iff]
  rw [conditionedPositiveTransitionMeasure,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_conditionedPositiveTransitionDensity hν ht hx) (ae_of_all _ (conditionedPositiveTransitionDensity_nonneg hν ht hx)),
    conditionedPositiveTransitionDensity_integral_eq_one hν ht hx]
  norm_num

/-- Increasing endpoint likelihood ratio for a larger start yields lower-tail CDF order: the
transition law from the larger positive state puts less mass below every fixed threshold. -/
theorem conditionedPositiveTransitionDensity_start_cdf_le
    {ν t x x' : ℝ} (hν : 0 ≤ ν) (ht : 0 < t)
    (hx' : 0 < x') (hxx' : x' ≤ x) (z : ℝ) :
    (∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x y) ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x' y := by
  have hx := lt_of_lt_of_le hx' hxx'
  let r : ℝ → ℝ := fun y =>
    conditionedPositiveTransitionDensity ν t x y /
      conditionedPositiveTransitionDensity ν t x' y
  have hfactor : ∀ y, 0 < y →
      conditionedPositiveTransitionDensity ν t x y = r y *
        conditionedPositiveTransitionDensity ν t x' y := by
    intro y hy
    dsimp [r]
    field_simp [(conditionedPositiveTransitionDensity_pos hν ht hx' hy).ne']
  exact integral_Iic_le_of_monotoneDensityRatio (integrable_conditionedPositiveTransitionDensity hν ht hx') (integrable_conditionedPositiveTransitionDensity hν ht hx) (conditionedPositiveTransitionDensity_nonneg hν ht hx')
    (fun y => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx') (fun y => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx) (conditionedPositiveTransitionDensity_integral_eq_one hν ht hx') (conditionedPositiveTransitionDensity_integral_eq_one hν ht hx) hfactor (by
      simpa only [r] using
        conditionedPositiveTransitionDensity_start_ratio_monotoneOn_state
          hν ht hx' hxx') z

/-- The CDF of the kernel probability measure is the integral of its explicit density. -/
theorem conditionedPositiveTransitionMeasure_cdf_eq_integral
    {ν t x z : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) :
    ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x) z =
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x y := by
  rw [@ProbabilityTheory.cdf_eq_real
      (conditionedPositiveTransitionMeasure ν t x) (isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t x hν ht hx) z,
    measureReal_def, conditionedPositiveTransitionMeasure,
    withDensity_apply _ measurableSet_Iic]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (conditionedPositiveTransitionDensity_nonneg hν ht hx)) (integrable_conditionedPositiveTransitionDensity hν ht hx).integrableOn.aestronglyMeasurable]

private theorem probability_cdf_superlevel_nonempty
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : u < 1) :
    {x | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu))
  refine ⟨max a 0, ?_⟩
  change u ≤ _
  apply le_of_lt
  exact ha _ (le_max_left _ _)

private theorem probability_cdf_superlevel_bddBelow_of_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 < u)
    (hzero : ∀ x ≤ 0, ProbabilityTheory.cdf μ x = 0) :
    BddBelow {x | u ≤ ProbabilityTheory.cdf μ x} := by
  refine ⟨0, ?_⟩
  intro x hx
  grind

private theorem conditionedPositiveTransitionMeasure_cdf_eq_zero_of_nonpos
    {ν t x z : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) (hz : z ≤ 0) :
    ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x) z = 0 := by
  rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx, setIntegral_congr_fun measurableSet_Iic
      (fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx
        (hy.trans hz))]
  simp

/-- Every common-level quantile of a positive-start conditioned transition kernel is strictly
positive. -/
theorem conditionedPositiveTransitionQuantile_pos
    {ν t x u : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x)
    (hu : 0 < u) (hu1 : u < 1) :
    0 < cdfGeneralizedQuantile
      (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u := by
  exact @cdfGeneralizedQuantile_pos_of_cdf_zero_nonpos
    (conditionedPositiveTransitionMeasure ν t x) (isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t x hν ht hx) u hu hu1
    (fun z => conditionedPositiveTransitionMeasure_cdf_eq_zero_of_nonpos
      hν ht hx)

/-- The one-step probability kernels are stochastically increasing in the starting state, in
quantile form. The same uniform variable can therefore order the next endpoint at every fixed
time step. -/
theorem conditionedPositiveTransitionQuantile_start_le
    {ν t x x' u : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx' : 0 < x')
    (hxx' : x' ≤ x) (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x')) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u := by
  have hx := lt_of_lt_of_le hx' hxx'
  have hF := @probability_cdf_superlevel_nonempty (conditionedPositiveTransitionMeasure ν t x) (isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t x hν ht hx) u hu1
  exact cdfGeneralizedQuantile_antitone (by
    intro z
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx,
      conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx']
    exact conditionedPositiveTransitionDensity_start_cdf_le hν ht hx' hxx' z) hF (@probability_cdf_superlevel_bddBelow_of_zero (conditionedPositiveTransitionMeasure ν t x') (isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t x' hν ht hx') u hu
    (fun z => conditionedPositiveTransitionMeasure_cdf_eq_zero_of_nonpos hν ht hx'))

/-- Increasing the drift parameter moves every common-uniform quantile of the conditioned
transition law to the right. -/
theorem conditionedPositiveTransitionQuantile_drift_le
    {ν ν' t x u : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (ht : 0 < t) (hx : 0 < x)
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν' t x)) u := by
  have hν' := hν.trans hνν'
  have hF := @probability_cdf_superlevel_nonempty (conditionedPositiveTransitionMeasure ν' t x) (isProbabilityMeasure_conditionedPositiveTransitionMeasure ν' t x hν' ht hx) u hu1
  exact cdfGeneralizedQuantile_antitone (by
    intro z
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν' ht hx,
      conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx]
    /- Increasing drift likelihood ratio yields lower-tail CDF order for the positive conditioned
transition kernels at a fixed start. -/
    have hν' := hν.trans hνν'
    let r : ℝ → ℝ := fun y =>
      conditionedPositiveTransitionDensity ν' t x y /
        conditionedPositiveTransitionDensity ν t x y
    have hratio : MonotoneOn r (Set.Ioi 0) := by
      by_cases hνzero : ν = 0
      · subst ν
        by_cases hν'zero : ν' = 0
        · subst ν'
          intro y hy z hz _
          have hpy := conditionedPositiveTransitionDensity_pos (ν := 0)
            (x := x) (y := y) (by norm_num) ht hx hy
          have hpz := conditionedPositiveTransitionDensity_pos (ν := 0)
            (x := x) (y := z) (by norm_num) ht hx hz
          grind
        · simpa only [r] using
            conditionedPositiveTransitionDensity_zero_ratio_monotoneOn_state
              (lt_of_le_of_ne hνν' (Ne.symm hν'zero)) ht hx
      · simpa only [r] using conditionedPositiveTransitionDensity_ratio_monotoneOn_state
          (lt_of_le_of_ne hν (Ne.symm hνzero)) hνν' ht hx
    exact integral_Iic_le_of_monotoneDensityRatio (integrable_conditionedPositiveTransitionDensity hν ht hx) (integrable_conditionedPositiveTransitionDensity hν' ht hx) (conditionedPositiveTransitionDensity_nonneg hν ht hx)
      (fun y => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx) (fun y => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν' ht hx) (conditionedPositiveTransitionDensity_integral_eq_one hν ht hx) (conditionedPositiveTransitionDensity_integral_eq_one hν' ht hx) (by
        intro y hy
        dsimp [r]
        field_simp [(conditionedPositiveTransitionDensity_pos hν ht hx hy).ne']) hratio z) hF (@probability_cdf_superlevel_bddBelow_of_zero (conditionedPositiveTransitionMeasure ν t x) (isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t x hν ht hx) u hu
    (fun z => conditionedPositiveTransitionMeasure_cdf_eq_zero_of_nonpos hν ht hx))

/-!
# Shifted likelihood ratio for conditioned kernels

The upper quantile bounds used to couple conditioned Brownian kernels compare a shifted endpoint
density with an unshifted one. This module proves the required antitonicity of its state-dependent
ratio for strictly positive drift parameters.
-/

/-- The endpoint-dependent part of the ratio between a shifted `(b,c)` kernel and an unshifted
`(a,c)` kernel. The omitted factor is positive and independent of the endpoint. -/
def conditionedKernelShiftedDensityRatio
    (a b c t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (Real.sinh (b * (y + d)) / Real.sinh (a * y)) *
      (Real.sinh (c * (y + d)) / Real.sinh (c * y))

private theorem shiftedRatio_heatDensity_sub_factor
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
  simp only [brownianHeatDensity, ht, ite_true, he₁, he₂, Real.exp_add, Real.sinh_eq]
  ring

private theorem shiftedRatio_one_sub_exp_eq_sinh (z : ℝ) :
    1 - Real.exp (-2 * z) = 2 * Real.exp (-z) * Real.sinh z := by
  calc
    1 - Real.exp (-2 * z) =
        Real.exp ((-z) + z) - Real.exp ((-z) + (-z)) := by
          rw [show (-z) + z = 0 by ring, Real.exp_zero]
          ring
    _ = Real.exp (-z) * (Real.exp z - Real.exp (-z)) := by
          rw [Real.exp_add, Real.exp_add]
          ring
  rw [Real.sinh_eq]
  ring

private theorem shiftedRatio_conditionedH_sinh
    {ν x : ℝ} (hν : 0 < ν) :
    conditionedH ν x = 2 * Real.exp (-ν * x) * Real.sinh (ν * x) := by
  simp only [conditionedH, ite_eq_right (ne_of_gt hν)]
  have h := shiftedRatio_one_sub_exp_eq_sinh (ν * x)
  grind

/-- For strictly positive drift, the transition density's endpoint dependence is a fixed positive
factor times its Gaussian and two hyperbolic-sine factors. -/
theorem conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor
    {ν t x y : ℝ} (hν : 0 < ν) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    conditionedPositiveTransitionDensity ν t x y =
      (2 * Real.exp (-ν ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
        (Real.sqrt (2 * Real.pi * t) * Real.sinh (ν * x))) *
        (Real.exp (-y ^ 2 / (2 * t)) * Real.sinh (ν * y) * Real.sinh (x * y / t)) := by
  have hroot : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
  simp [conditionedPositiveTransitionDensity, hν.le, ht, hx, hy,
    shiftedRatio_heatDensity_sub_factor, shiftedRatio_conditionedH_sinh (x := y) hν, shiftedRatio_conditionedH_sinh (x := x) hν]
  field_simp [hroot.ne', (Real.sinh_pos_iff.mpr (mul_pos hν hx)).ne']
  conv_lhs => rw [← Real.exp_add, ← Real.exp_add]
  conv_rhs => rw [← Real.exp_add, ← Real.exp_add]
  field_simp; ring

/-- The shifted ratio proved monotone above is exactly the state-dependent part of the ratio of
the positive-drift transition densities. -/
theorem conditionedPositiveTransitionDensity_shifted_eq_ratio
    {a b t x d y : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (hx : 0 < x) (hd : 0 ≤ d) (hy : 0 < y) :
    conditionedPositiveTransitionDensity b t x (y + d) =
      (Real.exp (-((b ^ 2 - a ^ 2) * t / 2)) *
        (Real.sinh (a * x) / Real.sinh (b * x))) *
        conditionedKernelShiftedDensityRatio a b (x / t) t d y *
          conditionedPositiveTransitionDensity a t x y := by
  have hb := lt_of_lt_of_le ha hab
  have hyD : 0 < y + d := by linarith
  have hcy :=
    (Real.sinh_pos_iff.mpr (mul_pos (div_pos hx ht) hy)).ne'
  have hcbD :=
    (Real.sinh_pos_iff.mpr (mul_pos hb hyD)).ne'
  have hcaY :=
    (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne'
  have hcoef :
      2 * Real.exp (-b ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
          (Real.sqrt (2 * Real.pi * t) * Real.sinh (b * x)) =
      Real.exp (-((b ^ 2 - a ^ 2) * t / 2)) *
        (Real.sinh (a * x) / Real.sinh (b * x)) *
          (2 * Real.exp (-a ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
            (Real.sqrt (2 * Real.pi * t) * Real.sinh (a * x))) := by
    field_simp [(Real.sinh_pos_iff.mpr (mul_pos ha hx)).ne', (Real.sinh_pos_iff.mpr (mul_pos hb hx)).ne']
    rw [← Real.exp_add]
    congr 1
    field_simp [ht.ne']
    ring_nf
  have hExp : Real.exp (-(y + d) ^ 2 / (2 * t)) =
      Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
        Real.exp (-y ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [ht.ne']
    ring_nf
  simp only [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hb ht hx hyD,
    conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor ha ht hx hy, hcoef,
    conditionedKernelShiftedDensityRatio]
  grind

theorem hasDerivAt_sinhShift_ratio
    {a b y d : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hd : 0 ≤ d) :
    HasDerivAt (fun z => Real.sinh (b * (z + d)) / Real.sinh (a * z))
      ((Real.sinh (b * (y + d)) / Real.sinh (a * y)) *
        (conditionedKernelScore b (y + d) - conditionedKernelScore a y)) y := by
  have hnumArg : HasDerivAt (fun z => b * (z + d)) b y := by
    convert ((hasDerivAt_id y).add_const d).const_mul b using 1 <;> simp
  have hdenArg : HasDerivAt (a * ·) a y := by
    convert (hasDerivAt_id y).const_mul a using 1 <;> simp
  have hnum := (Real.hasDerivAt_sinh (b * (y + d))).comp y hnumArg
  have hden := (Real.hasDerivAt_sinh (a * y)).comp y hdenArg
  have hdenPos := Real.sinh_pos_iff.mpr (mul_pos ha hy)
  have hnumPos :=
    Real.sinh_pos_iff.mpr (mul_pos hb (by linarith))
  have hquot' : HasDerivAt
      (fun z => Real.sinh (b * (z + d)) / Real.sinh (a * z))
      ((Real.cosh (b * (y + d)) * b * Real.sinh (a * y) -
          Real.sinh (b * (y + d)) * (Real.cosh (a * y) * a)) /
        Real.sinh (a * y) ^ 2) y := by
    convert hnum.div hden hdenPos.ne' using 1
    · funext z
      rfl
    · rfl
  convert hquot' using 1
  symm
  dsimp [conditionedKernelScore]
  field_simp [hnumPos.ne', hdenPos.ne']

/-- The shifted kernel likelihood ratio has logarithmic derivative equal to the sum of the
Gaussian shift and two hyperbolic score increments. -/
theorem hasDerivAt_conditionedKernelShiftedDensityRatio
    {a b c t d y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hy : 0 < y) (hd : 0 ≤ d) :
    HasDerivAt (conditionedKernelShiftedDensityRatio a b c t d)
      (conditionedKernelShiftedDensityRatio a b c t d y *
        (-(d / t) + (conditionedKernelScore b (y + d) - conditionedKernelScore a y) +
          (conditionedKernelScore c (y + d) - conditionedKernelScore c y))) y := by
  have hlinear : HasDerivAt (-(d / t) * · - d ^ 2 / (2 * t))
      (-(d / t)) y := by
    convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp
  convert (((Real.hasDerivAt_exp _).comp y hlinear).mul (hasDerivAt_sinhShift_ratio ha hb hy hd)).mul (hasDerivAt_sinhShift_ratio hc hc hy hd) using 1
  · rfl
  · dsimp [conditionedKernelShiftedDensityRatio]
    ring_nf

/-- Under the shift `d/t=b-a`, the shifted likelihood ratio is nonincreasing in the
endpoint. This is the analytic upper-bound input for the corresponding quantile comparison. -/
theorem conditionedKernelShiftedDensityRatio_antitoneOn
    {a b c t d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (_ht : 0 < t) (hd : 0 ≤ d) (hshift : d / t = b - a) :
    AntitoneOn (conditionedKernelShiftedDensityRatio a b c t d) (Set.Ioi 0) := by
  have hb := lt_of_lt_of_le ha hab
  have hcont : ContinuousOn (conditionedKernelShiftedDensityRatio a b c t d) (Set.Ioi 0) := by
    have hExp : Continuous (fun y =>
        Real.exp (-(d / t) * y - d ^ 2 / (2 * t))) := by fun_prop
    have hn1 : Continuous (fun y => Real.sinh (b * (y + d))) := by fun_prop
    have hn2 : Continuous (fun y => Real.sinh (c * (y + d))) := by fun_prop
    exact (hExp.continuousOn.mul (by
      apply hn1.continuousOn.div (Continuous.continuousOn (by fun_prop))
      intro y hy
      exact (Real.sinh_pos_iff.mpr (mul_pos ha (hy))).ne')).mul (by
      apply hn2.continuousOn.div (Continuous.continuousOn (by fun_prop))
      intro y hy
      exact (Real.sinh_pos_iff.mpr (mul_pos hc (hy))).ne')
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont
  · intro y hy
    have hypos : 0 < y := by simpa using hy
    exact (hasDerivAt_conditionedKernelShiftedDensityRatio ha hb hc hypos hd).differentiableAt.differentiableWithinAt
  · intro y hy
    have hypos : 0 < y := by simpa using hy
    rw [(hasDerivAt_conditionedKernelShiftedDensityRatio ha hb hc hypos hd).deriv]
    have hparam := conditionedKernelScore_mixed_increment_upper ha hypos
      (z := y + d) (by linarith) hab
    have hstate : conditionedKernelScore c (y + d) - conditionedKernelScore c y ≤ 0 := sub_nonpos.mpr ((conditionedKernelScore_strictAntiOn_state hc).antitoneOn (Set.mem_Ioi.mpr hypos)
        (Set.mem_Ioi.mpr (by linarith)) (by linarith))
    have hratio : 0 ≤ conditionedKernelShiftedDensityRatio a b c t d y := by
      dsimp [conditionedKernelShiftedDensityRatio]
      positivity
    apply mul_nonpos_of_nonneg_of_nonpos hratio
    linarith

/-- Endpoint-dependent likelihood ratio for shifting a positive-drift transition density against
the zero-drift BES(3) kernel. The factor `sinh (b (y+d)) / y` is the continuous zero-parameter
limit of the first hyperbolic quotient in `conditionedKernelShiftedDensityRatio`. -/
def conditionedKernelShiftedZeroDensityRatio
    (b c t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (Real.sinh (b * (y + d)) / y) *
      (Real.sinh (c * (y + d)) / Real.sinh (c * y))

private theorem hasDerivAt_sinhShift_div_state
    {b y d : ℝ} (hb : 0 < b) (hy : 0 < y) (hd : 0 ≤ d) :
    HasDerivAt (fun z => Real.sinh (b * (z + d)) / z)
      ((Real.sinh (b * (y + d)) / y) *
        (conditionedKernelScore b (y + d) - 1 / y)) y := by
  have harg : HasDerivAt (fun z => b * (z + d)) b y := by
    convert ((hasDerivAt_id y).add_const d).const_mul b using 1 <;> simp
  have hnum := (Real.hasDerivAt_sinh (b * (y + d))).comp y harg
  have hquot' : HasDerivAt (fun z => Real.sinh (b * (z + d)) / z)
      ((Real.cosh (b * (y + d)) * b * y - Real.sinh (b * (y + d))) / y ^ 2) y := by
    convert hnum.div (hasDerivAt_id y) hy.ne' using 1
    · rfl
    · simp
  have hden : Real.sinh (b * (y + d)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hb (by linarith))).ne'
  convert hquot' using 1
  symm
  dsimp [conditionedKernelScore]
  field_simp [hy.ne', hden]

private theorem hasDerivAt_shiftedExpFactor
    {t d y : ℝ} (_ht : 0 < t) :
    HasDerivAt (fun z => Real.exp (-(d / t) * z - d ^ 2 / (2 * t)))
      (Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * (-(d / t))) y := by
  exact (Real.hasDerivAt_exp _).comp y (by
    convert ((hasDerivAt_id y).const_mul (-(d / t))).add_const (-(d ^ 2 / (2 * t))) using 1
    · rfl
    · ring)

/-- The shifted zero-drift likelihood ratio has logarithmic derivative equal to its shifted-score
difference. -/
theorem hasDerivAt_conditionedKernelShiftedZeroDensityRatio
    {b c t d y : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hd : 0 ≤ d) (hy : 0 < y) :
    HasDerivAt (conditionedKernelShiftedZeroDensityRatio b c t d)
      (conditionedKernelShiftedZeroDensityRatio b c t d y *
        (-(d / t) + (conditionedKernelScore b (y + d) - 1 / y) +
          (conditionedKernelScore c (y + d) - conditionedKernelScore c y))) y := by
  change HasDerivAt (fun z =>
    (Real.exp (-(d / t) * z - d ^ 2 / (2 * t)) *
      (Real.sinh (b * (z + d)) / z)) *
        (Real.sinh (c * (z + d)) / Real.sinh (c * z))) _ y
  convert ((hasDerivAt_shiftedExpFactor ht (d := d) (y := y)).mul (hasDerivAt_sinhShift_div_state hb hy hd)).mul (hasDerivAt_sinhShift_ratio hc hc hy hd) using 1
  · dsimp [conditionedKernelShiftedZeroDensityRatio]
    ring_nf

/-- The zero-drift endpoint of the shifted-kernel score estimate: when `d/t=b`, this likelihood
ratio is antitone in the endpoint. -/
theorem conditionedKernelShiftedZeroDensityRatio_antitoneOn
    {b c t d : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hd : 0 ≤ d) (hdt : d / t = b) :
    AntitoneOn (conditionedKernelShiftedZeroDensityRatio b c t d) (Set.Ioi 0) := by
  have hcont : ContinuousOn (conditionedKernelShiftedZeroDensityRatio b c t d)
      (Set.Ioi 0) := by
    have hE : Continuous (fun y => Real.exp (-(d / t) * y - d ^ 2 / (2 * t))) := by
      fun_prop
    refine (hE.continuousOn.mul ?_).mul (by
      apply (Real.continuous_sinh.comp
        (continuous_const.mul (continuous_id.add continuous_const))).continuousOn.div
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
      intro y hy
      exact (Real.sinh_pos_iff.mpr (mul_pos hc (by exact hy))).ne')
    apply (Real.continuous_sinh.comp
      (continuous_const.mul (continuous_id.add continuous_const))).continuousOn.div
      continuousOn_id
    intro y hy
    exact ne_of_gt (by exact hy)
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont ?_ ?_
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    exact (hasDerivAt_conditionedKernelShiftedZeroDensityRatio hb hc ht hd hy').differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    rw [(hasDerivAt_conditionedKernelShiftedZeroDensityRatio hb hc ht hd hy').deriv]
    have hyD : 0 < y + d := by linarith
    have hscoreStateB : conditionedKernelScore b (y + d) ≤ conditionedKernelScore b y := by
      have hanti := (conditionedKernelScore_strictAntiOn_state hb).antitoneOn
      exact hanti (Set.mem_Ioi.mpr hy') (Set.mem_Ioi.mpr hyD) (by linarith)
    have hscoreB := conditionedKernelScore_zero_increment_bounds hb hy'
    have hscoreStateC : conditionedKernelScore c (y + d) ≤ conditionedKernelScore c y := by
      exact (conditionedKernelScore_strictAntiOn_state hc).antitoneOn (Set.mem_Ioi.mpr hy') (Set.mem_Ioi.mpr hyD) (by linarith)
    have hlast :=
      sub_nonpos.mpr hscoreStateC
    have hfirst : conditionedKernelScore b (y + d) - 1 / y ≤ b := by
      bound
    refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt ?_) (by
      linarith)
    dsimp [conditionedKernelShiftedZeroDensityRatio]
    have hsB : 0 < Real.sinh (b * (y + d)) :=
      Real.sinh_pos_iff.mpr (mul_pos hb hyD)
    have hsCy : 0 < Real.sinh (c * y) :=
      Real.sinh_pos_iff.mpr (mul_pos hc hy')
    have hsCyd : 0 < Real.sinh (c * (y + d)) :=
      Real.sinh_pos_iff.mpr (mul_pos hc hyD)
    positivity

theorem conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor
    {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    conditionedPositiveTransitionDensity 0 t x y =
      (2 * Real.exp (-x ^ 2 / (2 * t)) /
        (Real.sqrt (2 * Real.pi * t) * x)) *
        (Real.exp (-y ^ 2 / (2 * t)) * y * Real.sinh (x / t * y)) := by
  simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]
  rw [shiftedRatio_heatDensity_sub_factor ht (x := x) (y := y)]
  have hexp : Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) =
      Real.exp (-x ^ 2 / (2 * t)) * Real.exp (-y ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [ht.ne']
    ring_nf
  grind

/-- The actual positive-drift transition kernel shifted by `d` is the zero-drift kernel times the
zero-endpoint shifted likelihood ratio, up to a positive factor independent of `y`. -/
theorem conditionedPositiveTransitionDensity_shifted_from_zero_eq_ratio
    {b t x d y : ℝ} (hb : 0 < b) (ht : 0 < t) (hx : 0 < x)
    (hd : 0 ≤ d) (hy : 0 < y) :
    conditionedPositiveTransitionDensity b t x (y + d) =
      (Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x))) *
        conditionedKernelShiftedZeroDensityRatio b (x / t) t d y *
          conditionedPositiveTransitionDensity 0 t x y := by
  have hc := div_pos hx ht
  have hyD : 0 < y + d := by linarith
  have hpos := conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor
    hb ht hx hyD
  have hzero := conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy
  have hsqrt : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  let Cb := 2 * Real.exp (-b ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
      (Real.sqrt (2 * Real.pi * t) * Real.sinh (b * x))
  let C0 := 2 * Real.exp (-x ^ 2 / (2 * t)) /
      (Real.sqrt (2 * Real.pi * t) * x)
  let K := Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x))
  have hC : Cb = K * C0 := by
    dsimp [Cb, C0, K]
    field_simp [hsqrt, (Real.sinh_pos_iff.mpr (mul_pos hb hx)).ne', hx.ne', ht.ne']
    rw [← Real.exp_add]
    congr 1
    field_simp [ht.ne']
    ring_nf
  have hCexplicit :
      2 * Real.exp (-b ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
          (Real.sqrt (2 * Real.pi * t) * Real.sinh (b * x)) =
        (Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x))) *
          (2 * Real.exp (-x ^ 2 / (2 * t)) /
            (Real.sqrt (2 * Real.pi * t) * x)) := hC
  rw [hpos, hzero, show Real.exp (-(y + d) ^ 2 / (2 * t)) =
    Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
      Real.exp (-y ^ 2 / (2 * t)) by
    rw [← Real.exp_add]
    congr 1
    field_simp [ht.ne']
    ring_nf,
    hCexplicit]
  dsimp [conditionedKernelShiftedZeroDensityRatio]
  field_simp

/-- Under the probability-density normalizations, the shifted positive-drift kernel's CDF is at
least the unshifted BES(3) CDF. The hypothesis `m` is the shifted law's mass on the positive
half-line; the remaining mass lies to the left of the comparison's common support. -/
theorem conditionedPositiveTransitionDensity_shifted_zero_cdf_ge
    {b t x d m : ℝ} (hb : 0 < b) (ht : 0 < t) (hx : 0 < x)
    (hd : 0 ≤ d) (hdt : d / t = b)
    (hf : Integrable (conditionedPositiveTransitionDensity 0 t x)
      volume)
    (hg : Integrable (fun y => conditionedPositiveTransitionDensity b t x (y + d))
      volume)
    (hng : ∀ y, 0 ≤ conditionedPositiveTransitionDensity b t x (y + d))
    (hunitf : ∫ y, conditionedPositiveTransitionDensity 0 t x y = 1)
    (hunitg : ∫ y, conditionedPositiveTransitionDensity b t x (y + d) = 1)
    (hmpos : 0 < m) (hmle : m ≤ 1)
    (hmass : (∫ y in Set.Ioi 0,
      conditionedPositiveTransitionDensity b t x (y + d) ∂volume) = m)
    (z : ℝ) :
    ∫ y in Set.Iic z, conditionedPositiveTransitionDensity 0 t x y ∂volume ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity b t x (y + d)
        ∂volume := by
  let f := conditionedPositiveTransitionDensity 0 t x
  let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity b t x (y + d)
  let r : ℝ → ℝ := fun y => g y / f y
  have hzero : ∀ y, y ≤ 0 → f y = 0 := by
    intro y hy
    simp [f, conditionedPositiveTransitionDensity, hy]
  have hfpos : ∀ y, 0 < y → 0 < f y := by
    intro y hy
    unfold f
    rw [conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy]
    positivity
  have hgpos : ∀ y, 0 < y → 0 < g y := by
    intro y hy
    unfold g
    rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hb ht hx
      (by linarith)]
    positivity
  have hratio : AntitoneOn r (Set.Ioi 0) := by
    /- The actual transition-density likelihood ratio from drift `b` with endpoint shift `b*t`,
compared to the unshifted zero-drift kernel, is antitone. This closes the zero-parameter endpoint
of the drift quantile comparison. -/
    have conditionedPositiveTransitionDensity_shifted_zero_ratio_antitoneOn :
        AntitoneOn
          (fun y => conditionedPositiveTransitionDensity b t x (y + d) /
            conditionedPositiveTransitionDensity 0 t x y) (Set.Ioi 0) := by
      have hR := conditionedKernelShiftedZeroDensityRatio_antitoneOn hb (div_pos hx ht) ht hd hdt
      have hC : 0 < Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x)) := by
        positivity
      have hden (y : ℝ) (hy : 0 < y) :
          0 < conditionedPositiveTransitionDensity 0 t x y := by
        rw [conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy]
        positivity
      have hfactor (y : ℝ) (hy : 0 < y) :
          conditionedPositiveTransitionDensity b t x (y + d) /
            conditionedPositiveTransitionDensity 0 t x y =
          (Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x))) *
            conditionedKernelShiftedZeroDensityRatio b (x / t) t d y := by
        rw [conditionedPositiveTransitionDensity_shifted_from_zero_eq_ratio hb ht hx hd hy]
        field_simp [(hden y hy).ne']
      intro y₁ hy₁ y₂ hy₂ hy₁₂
      change conditionedPositiveTransitionDensity b t x (y₂ + d) /
          conditionedPositiveTransitionDensity 0 t x y₂ ≤
        conditionedPositiveTransitionDensity b t x (y₁ + d) /
          conditionedPositiveTransitionDensity 0 t x y₁
      rw [hfactor y₂ hy₂, hfactor y₁ hy₁]
      bound
    intro y₁ hy₁ y₂ hy₂ hyy
    exact conditionedPositiveTransitionDensity_shifted_zero_ratio_antitoneOn hy₁ hy₂ hyy
  have hrpos : ∀ y, 0 < y → 0 < r y := by
    intro y hy
    exact div_pos (hgpos y hy) (hfpos y hy)
  have hfactor : ∀ y, 0 < y → g y = r y * f y := by
    intro y hy
    dsimp [r]
    field_simp [ne_of_gt (hfpos y hy)]
  exact integral_Iic_ge_of_shiftedAntitoneDensityRatio
    (by assumption) (by assumption)
    (by assumption) hzero
    (by assumption) (by assumption)
    hmpos hmle (by assumption)
    (by assumption)
    (by assumption) (by assumption) z

/-!
# Probability laws for the conditioned entrance densities

The entrance density is a translated zero-drift Doob kernel when the drift is positive. At zero
drift it is the Maxwell density, whose normalization is the half-line second moment of a Gaussian.
-/

private theorem sqrt_two_pi_mul_time {t : ℝ} :
    Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t := by
  conv_lhs => arg 1; equals (2 * Real.pi) * t => ring
  rw [Real.sqrt_mul (by positivity)]

private theorem entrance_density_coefficient {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    2 / (Real.sqrt (2 * Real.pi * t) * (ν * t)) =
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) / ν := by
  rw [sqrt_two_pi_mul_time, Real.rpow_neg (le_of_lt ht)]
  conv_rhs => lhs; rhs; rhs; equals t * Real.sqrt t =>
    conv_lhs => arg 2; equals 1 + 1 / 2 => norm_num
    rw [Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrtπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hroot : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity)]
    rw [Real.sq_sqrt (by positivity)]
  grind

private theorem brownianHeatDensity_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) :
    brownianHeatDensity t =
      gaussianPDFReal 0 ⟨t, le_of_lt ht⟩ := by
  funext x
  let v : ℝ≥0 := ⟨t, le_of_lt ht⟩
  have hv : v = t := rfl
  have hpdf : gaussianPDFReal 0 v x =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) := by
    simp [gaussianPDFReal_def, hv, sub_zero]
  simp only [brownianHeatDensity, ite_eq_left ht]
  grind

private theorem integrable_sq_mul_brownianHeatDensity {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => x ^ 2 * brownianHeatDensity t x) volume := by
  let v : ℝ≥0 := ⟨t, le_of_lt ht⟩
  have hv : v ≠ 0 := ne_of_gt (show 0 < v from ht)
  have hsq : Integrable (· ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  apply ((integrable_withDensity_iff (measurable_gaussianPDF _ _) (by
    filter_upwards [] with x
    simp [gaussianPDF])).mp (by
    rw [← gaussianReal_of_var_ne_zero 0 hv]
    exact hsq)).congr
  filter_upwards [] with x
  rw [toReal_gaussianPDF, ← brownianHeatDensity_eq_gaussianPDFReal ht]

private theorem integral_sq_mul_brownianHeatDensity {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, x ^ 2 * brownianHeatDensity t x = t := by
  let v : ℝ≥0 := ⟨t, le_of_lt ht⟩
  have hmoment' : ∫ x : ℝ, x ^ 2 ∂((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) = t := by
    rw [← gaussianReal_of_var_ne_zero 0 (ne_of_gt (show 0 < v from ht))]
    have hvariance := variance_eq_integral
      (μ := gaussianReal 0 v) (measurable_id'.aemeasurable : AEMeasurable id _)
    rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hvariance
    norm_num [v] at hvariance ⊢
    exact hvariance.symm
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _) (by
    filter_upwards [] with x
    simp [gaussianPDF]) (fun x : ℝ => x ^ 2)] at hmoment'
  convert hmoment' using 1
  symm
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smul_eq_mul, toReal_gaussianPDF, ← brownianHeatDensity_eq_gaussianPDFReal ht]
  ring

private theorem integral_sq_mul_brownianHeatDensity_Ioi {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Ioi 0, x ^ 2 * brownianHeatDensity t x = t / 2 := by
  let f : ℝ → ℝ := fun x => x ^ 2 * brownianHeatDensity t x
  have hreflect : ∫ x in Set.Ioi 0, f x = ∫ x in Set.Iic 0, f x := by
    trans ∫ x in Set.Ioi 0, f (-x)
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp [f, brownianHeatDensity, ht]
    simp
  have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
    (f := f) (s := Set.Iic 0) measurableSet_Iic (integrable_sq_mul_brownianHeatDensity ht)
  have hsum : (∫ x in Set.Iic 0, f x) + ∫ x in Set.Ioi 0, f x = t := by
    rw [integral_sq_mul_brownianHeatDensity ht] at hsplit
    simpa [f, Set.compl_Iic] using hsplit
  linarith

/-- At positive drift, the entrance density is the zero-drift BES(3) transition kernel started at
the deterministic state `ν*t`. This is the scalar entrance identity from the norm construction. -/
theorem conditionedPositiveEntranceDensity_eq_zeroDriftTransition
    {ν t y : ℝ} (hν : 0 < ν) (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity ν t y =
      conditionedPositiveTransitionDensity 0 t (ν * t) y := by
  conv_rhs => equals (y / (ν * t)) *
    (brownianHeatDensity t (y - ν * t) - brownianHeatDensity t (y + ν * t)) =>
    simp [conditionedPositiveTransitionDensity, conditionedH, ht, mul_pos hν ht, hy]
    ring
  conv_rhs => rhs; equals Real.exp (-(y ^ 2) / (2 * t) - ν ^ 2 * t / 2) *
    (2 * Real.sinh (ν * y) / Real.sqrt (2 * Real.pi * t)) =>
    rw [brownianHeatDensity_sub_factor_probability ht]
    have harg : (ν * t) * y / t = ν * y := by
      field_simp
    rw [harg]
    conv_lhs => arg 1; arg 1; equals -(y ^ 2) / (2 * t) - ν ^ 2 * t / 2 =>
      field_simp [ht.ne']
      ring
  rw [conditionedPositiveEntranceDensity]
  simp only [hν.le, ht, hy, and_self, ite_true, hν.ne']
  let G := y * Real.sinh (ν * y) *
    Real.exp (-(y ^ 2) / (2 * t) - ν ^ 2 * t / 2)
  calc
    _ = (Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) / ν) * G := (by
      dsimp [G]
      field_simp [hν.ne'])
    _ = (2 / (Real.sqrt (2 * Real.pi * t) * (ν * t))) * G := by
      rw [entrance_density_coefficient hν ht]
  symm
  dsimp [G]
  field_simp [hν.ne', ht.ne', Real.sqrt_ne_zero'.mpr (by positivity)]

/-- At zero drift the entrance density is the normalized Maxwell density. -/
theorem conditionedPositiveEntranceDensity_zero_eq_heat
    {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity 0 t y =
      (2 / t) * y ^ 2 * brownianHeatDensity t y := by
  have hcoef := entrance_density_coefficient (ν := 1) (by norm_num) ht
  simp only [conditionedPositiveEntranceDensity, le_rfl, ht, hy, and_self, ite_true]
  calc
    _ = (Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ))) *
        (y ^ 2 * Real.exp (-(y ^ 2) / (2 * t))) := (by
          rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt ht)]
          ring)
    _ = (2 / (t * Real.sqrt (2 * Real.pi * t))) *
        (y ^ 2 * Real.exp (-(y ^ 2) / (2 * t))) := by conv_lhs => arg 1; equals 2 / (t * Real.sqrt (2 * Real.pi * t)) => grind
  symm
  rw [brownianHeatDensity, ite_eq_left ht]
  field_simp [ht.ne', Real.sqrt_ne_zero'.mpr (by positivity)]

private theorem conditionedPositiveEntranceDensity_eq_zero_of_nonpos
    {ν t y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hy : y ≤ 0) :
    conditionedPositiveEntranceDensity ν t y = 0 := by
  simp [conditionedPositiveEntranceDensity, hν, ht, not_lt.mpr hy]

private theorem conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (y : ℝ) :
    conditionedPositiveEntranceDensity ν t y =
      conditionedPositiveTransitionDensity 0 t (ν * t) y := by
  by_cases hy : 0 < y
  · exact conditionedPositiveEntranceDensity_eq_zeroDriftTransition hν ht hy
  · have hy' := le_of_not_gt hy
    exact conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν.le ht hy' ▸ conditionedPositiveTransitionDensity_eq_zero_of_nonpos
      (by norm_num) ht
      (mul_pos hν ht) hy' |>.symm

/-- The entrance density is integrable on the real line for every nonnegative drift and positive
time. For positive drift it is a BES(3) transition density; at zero drift it is the Maxwell
density controlled by the Gaussian second moment. -/
theorem integrable_conditionedPositiveEntranceDensity
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    Integrable (conditionedPositiveEntranceDensity ν t) volume := by
  by_cases hνzero : ν = 0
  · subst ν
    let f : ℝ → ℝ := fun y => (2 / t) * (y ^ 2 * brownianHeatDensity t y)
    have hbase : Integrable f volume := (integrable_sq_mul_brownianHeatDensity ht).const_mul _
    apply (hbase.indicator measurableSet_Ioi).congr
    filter_upwards [] with y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
      simp [f, conditionedPositiveEntranceDensity_zero_eq_heat ht hy]
      ring
    · have hnot : y ∉ Set.Ioi 0 := hy
      rw [Set.indicator_of_notMem hnot,
        conditionedPositiveEntranceDensity_eq_zero_of_nonpos (by norm_num) ht (le_of_not_gt hy)]
  · have hνpos := lt_of_le_of_ne hν (Ne.symm hνzero)
    have htransition := integrable_conditionedPositiveTransitionDensity
      (ν := 0) (by norm_num) ht (mul_pos hνpos ht)
    exact htransition.congr (Eventually.of_forall fun y =>
      (conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all hνpos ht y).symm)

/-- The explicit entrance density has unit mass, including its Maxwell endpoint at zero drift. -/
theorem conditionedPositiveEntranceDensity_integral_eq_one
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    ∫ y : ℝ, conditionedPositiveEntranceDensity ν t y = 1 := by
  by_cases hνzero : ν = 0
  · subst ν
    have hIoi : ∫ y in Set.Ioi 0, conditionedPositiveEntranceDensity 0 t y = 1 := by
      trans ∫ y in Set.Ioi 0, (2 / t) * (y ^ 2 * brownianHeatDensity t y)
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        rw [conditionedPositiveEntranceDensity_zero_eq_heat ht hy]
        ring
      rw [integral_const_mul, integral_sq_mul_brownianHeatDensity_Ioi ht]
      field_simp
    have hIic : ∫ y in Set.Iic 0, conditionedPositiveEntranceDensity 0 t y = 0 := by
      trans ∫ y in Set.Iic 0, (fun _ : ℝ => (0 : ℝ)) y
      · apply setIntegral_congr_fun measurableSet_Iic
        intro y hy
        exact conditionedPositiveEntranceDensity_eq_zero_of_nonpos (by norm_num) ht hy
      simp
    have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
      (f := conditionedPositiveEntranceDensity 0 t) (s := Set.Iic 0)
      measurableSet_Iic (integrable_conditionedPositiveEntranceDensity (ν := 0) (by norm_num) ht)
    trans (∫ y in Set.Iic 0, conditionedPositiveEntranceDensity 0 t y) +
      ∫ y in Set.Ioi 0, conditionedPositiveEntranceDensity 0 t y
    · simpa using hsplit.symm
    grind
  · have hνpos := lt_of_le_of_ne hν (Ne.symm hνzero)
    trans ∫ y : ℝ, conditionedPositiveTransitionDensity 0 t (ν * t) y
    · apply integral_congr_ae
      exact Eventually.of_forall (conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all hνpos ht)
    exact conditionedPositiveTransitionDensity_integral_eq_one (by norm_num) ht (mul_pos hνpos ht)

/-- The probability measure of the explicit conditioned entrance density. -/
def conditionedPositiveEntranceMeasure (ν t : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (conditionedPositiveEntranceDensity ν t y))

theorem isProbabilityMeasure_conditionedPositiveEntranceMeasure
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) :
    IsProbabilityMeasure (conditionedPositiveEntranceMeasure ν t) := by
  rw [isProbabilityMeasure_iff]
  have hkernel := integrable_conditionedPositiveEntranceDensity hν ht
  have hnonneg : 0 ≤ᵐ[volume] conditionedPositiveEntranceDensity ν t :=
    ae_of_all _ (fun y => by
      by_cases hνzero : ν = 0
      · subst ν
        by_cases hy : 0 < y
        · rw [conditionedPositiveEntranceDensity_zero_eq_heat ht hy]
          apply mul_nonneg
          · positivity
          · simp [brownianHeatDensity, ht]
            positivity
        · rw [conditionedPositiveEntranceDensity_eq_zero_of_nonpos (by norm_num) ht
            (le_of_not_gt hy)]
          exact le_rfl
      · have hνpos := lt_of_le_of_ne hν (Ne.symm hνzero)
        rw [conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all hνpos ht]
        exact conditionedPositiveTransitionDensity_nonneg (by norm_num) ht
          (mul_pos hνpos ht) y)
  rw [conditionedPositiveEntranceMeasure,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hkernel hnonneg,
    conditionedPositiveEntranceDensity_integral_eq_one hν ht]
  norm_num

/-- The CDF of the entrance probability measure is the integral of the explicit entrance density. -/
theorem conditionedPositiveEntranceMeasure_cdf_eq_integral
    {ν t z : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) z =
      ∫ y in Set.Iic z, conditionedPositiveEntranceDensity ν t y := by
  have hμ :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure ν t hν ht
  rw [@ProbabilityTheory.cdf_eq_real
      (conditionedPositiveEntranceMeasure ν t) hμ z,
    measureReal_def, conditionedPositiveEntranceMeasure,
    withDensity_apply _ measurableSet_Iic]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Iic z)]
      conditionedPositiveEntranceDensity ν t :=
    ae_of_all _ (fun y => by
      by_cases hνzero : ν = 0
      · subst ν
        by_cases hy : 0 < y
        · rw [conditionedPositiveEntranceDensity_zero_eq_heat ht hy]
          apply mul_nonneg
          · positivity
          · simp [brownianHeatDensity, ht]
            positivity
        · rw [conditionedPositiveEntranceDensity_eq_zero_of_nonpos (by norm_num) ht
            (le_of_not_gt hy)]
          exact le_rfl
      · have hνpos := lt_of_le_of_ne hν (Ne.symm hνzero)
        rw [conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all hνpos ht]
        exact conditionedPositiveTransitionDensity_nonneg (by norm_num) ht
          (mul_pos hνpos ht) y)
  rw [← integral_eq_lintegral_of_nonneg_ae hnonneg (integrable_conditionedPositiveEntranceDensity hν ht).integrableOn.aestronglyMeasurable]

private theorem conditionedPositiveEntranceDensity_pos
    {ν t y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hy : 0 < y) :
    0 < conditionedPositiveEntranceDensity ν t y := by
  by_cases hνzero : ν = 0
  · subst ν
    rw [conditionedPositiveEntranceDensity_zero_eq_heat ht hy]
    have hq : 0 < brownianHeatDensity t y := by
      rw [brownianHeatDensity, ite_eq_left ht]
      positivity
    positivity
  · have hνpos := lt_of_le_of_ne hν (Ne.symm hνzero)
    exact conditionedPositiveEntranceDensity_eq_zeroDriftTransition hνpos ht hy ▸ conditionedPositiveTransitionDensity_pos (by norm_num) ht
      (mul_pos hνpos ht) hy

/-- Increasing the drift moves the entrance law to the right in lower-tail order. -/
theorem conditionedPositiveEntranceDensity_drift_cdf_le
    {ν ν' t : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (ht : 0 < t) (z : ℝ) :
    (∫ y in Set.Iic z, conditionedPositiveEntranceDensity ν' t y) ≤
      ∫ y in Set.Iic z, conditionedPositiveEntranceDensity ν t y := by
  have hν' := hν.trans hνν'
  let r : ℝ → ℝ := fun y =>
    conditionedPositiveEntranceDensity ν' t y /
      conditionedPositiveEntranceDensity ν t y
  have hratio : MonotoneOn r (Set.Ioi 0) := by
    by_cases hνzero : ν = 0
    · subst ν
      by_cases hν'zero : ν' = 0
      · subst ν'
        intro y hy z hz hyz
        have hpy := conditionedPositiveEntranceDensity_pos (ν := 0) (by norm_num) ht
          hy
        have hpz := conditionedPositiveEntranceDensity_pos (ν := 0) (by norm_num) ht
          hz
        grind
      · simpa only [r] using
          conditionedPositiveEntranceDensity_zero_ratio_monotoneOn_state (lt_of_le_of_ne hν' (Ne.symm hν'zero)) ht
    · simpa only [r] using conditionedPositiveEntranceDensity_ratio_monotoneOn_state
        (lt_of_le_of_ne hν (Ne.symm hνzero)) hνν' ht
  exact integral_Iic_le_of_monotoneDensityRatio (integrable_conditionedPositiveEntranceDensity hν ht) (integrable_conditionedPositiveEntranceDensity hν' ht) (by
    intro y
    by_cases hy : 0 < y
    · exact le_of_lt (conditionedPositiveEntranceDensity_pos hν ht hy)
    · rw [conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν ht
        (le_of_not_gt hy)])
    (fun y => conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν ht) (fun y => conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν' ht) (conditionedPositiveEntranceDensity_integral_eq_one hν ht) (conditionedPositiveEntranceDensity_integral_eq_one hν' ht) (by
      intro y hy
      dsimp [r]
      field_simp [(conditionedPositiveEntranceDensity_pos hν ht hy).ne']) hratio z

private theorem entrance_cdf_superlevel_nonempty
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : u < 1) :
    {x | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu))
  refine ⟨max a 0, ?_⟩
  exact le_of_lt (ha _ (le_max_left _ _))

private theorem entrance_cdf_superlevel_bddBelow
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 < u)
    (hzero : ∀ x ≤ 0, ProbabilityTheory.cdf μ x = 0) :
    BddBelow {x | u ≤ ProbabilityTheory.cdf μ x} := by
  refine ⟨0, ?_⟩
  intro x hx
  grind

private theorem conditionedPositiveEntranceMeasure_cdf_eq_zero_of_nonpos
    {ν t z : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hz : z ≤ 0) :
    ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) z = 0 := by
  rw [conditionedPositiveEntranceMeasure_cdf_eq_integral hν ht, setIntegral_congr_fun measurableSet_Iic
      (fun y hy => conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν ht
        (hy.trans hz))]
  simp

/-- Every common-level quantile of the conditioned entrance law is strictly positive. -/
theorem conditionedPositiveEntranceQuantile_pos
    {ν t u : ℝ} (hν : 0 ≤ ν) (ht : 0 < t)
    (hu : 0 < u) (hu1 : u < 1) :
    0 < cdfGeneralizedQuantile
      (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t)) u := by
  exact @cdfGeneralizedQuantile_pos_of_cdf_zero_nonpos
    (conditionedPositiveEntranceMeasure ν t) (isProbabilityMeasure_conditionedPositiveEntranceMeasure ν t hν ht) u hu hu1
    (fun z => conditionedPositiveEntranceMeasure_cdf_eq_zero_of_nonpos
      hν ht)

/-- Increasing the drift moves every common-level entrance quantile to the right. -/
theorem conditionedPositiveEntranceQuantile_drift_le
    {ν ν' t u : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (ht : 0 < t)
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν' t)) u := by
  have hν' := hν.trans hνν'
  have hF := @entrance_cdf_superlevel_nonempty (conditionedPositiveEntranceMeasure ν' t) (isProbabilityMeasure_conditionedPositiveEntranceMeasure ν' t hν' ht) u hu1
  exact cdfGeneralizedQuantile_antitone (by
    intro z
    rw [conditionedPositiveEntranceMeasure_cdf_eq_integral hν' ht,
      conditionedPositiveEntranceMeasure_cdf_eq_integral hν ht]
    exact conditionedPositiveEntranceDensity_drift_cdf_le hν hνν' ht z) hF (@entrance_cdf_superlevel_bddBelow (conditionedPositiveEntranceMeasure ν t) (isProbabilityMeasure_conditionedPositiveEntranceMeasure ν t hν ht) u hu
    (fun z => conditionedPositiveEntranceMeasure_cdf_eq_zero_of_nonpos hν ht))

end DOZZ.Proofs

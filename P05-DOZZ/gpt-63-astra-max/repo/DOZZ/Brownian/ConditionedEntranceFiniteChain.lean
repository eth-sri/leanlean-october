/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Brownian.ConditionedKernelShiftedStart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-!
# The Rogers--Pitman radial path map

This module implements the pathwise part of the conditioned entrance construction: from three
continuous coordinate paths `V`, form `t ↦ |V_t + μ t e₁|`. Continuity is built into the
resulting `BrownianPath`; no extension of the conditioned finite-dimensional laws is involved.
-/

/-- Three continuous real paths, viewed as the coordinates of a vector path in `ℝ³`. -/
abbrev BrownianTriple := Fin 3 → BrownianPath

/-- The product of three copies of a one-dimensional path law. -/
def brownianTripleMeasure (W : Measure BrownianPath) : Measure BrownianTriple :=
  Measure.pi fun _ : Fin 3 => W

instance isProbabilityMeasure_brownianTripleMeasure (W : Measure BrownianPath)
    [IsProbabilityMeasure W] : IsProbabilityMeasure (brownianTripleMeasure W) := by
  unfold brownianTripleMeasure
  infer_instance

/-- The drifted vector at time `t`, with drift in the first coordinate. -/
def rogersPitmanVectorAt (μ : ℝ) (V : BrownianTriple) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    V i t + (if i = 0 then μ * (t : ℝ) else 0))

/-- The continuous Rogers--Pitman radial path `t ↦ |V_t + μ t e₁|`. -/
def rogersPitmanPath (μ : ℝ) (V : BrownianTriple) : BrownianPath :=
  ⟨fun t => ‖rogersPitmanVectorAt μ V t‖, by
    apply Continuous.norm
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    split_ifs <;> fun_prop⟩

theorem measurable_rogersPitmanPath (μ : ℝ) :
    Measurable (rogersPitmanPath μ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (‖rogersPitmanVectorAt μ · t‖)
  apply Measurable.norm
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  split_ifs <;> exact ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).add_const _

theorem rogersPitmanPath_zero (μ : ℝ) (V : BrownianTriple)
    (hV : ∀ i, V i 0 = 0) :
    rogersPitmanPath μ V 0 = 0 := by
  unfold DFunLike.coe
  apply norm_eq_zero.mpr
  ext i
  simp [rogersPitmanVectorAt, hV]

/-- The probability candidate for the positive conditioned entrance path, obtained by mapping the
product of three Brownian path laws through the radial construction. -/
def rogersPitmanEntranceMeasure (μ : ℝ) (W : Measure BrownianPath) :
    Measure BrownianPath :=
  (brownianTripleMeasure W).map (rogersPitmanPath μ)

/-- The negative conditioned path is the negative of the positive radial entrance path. -/
def negativeRogersPitmanPath (μ : ℝ) (V : BrownianTriple) : BrownianPath :=
  -(rogersPitmanPath μ V)

theorem measurable_negativeRogersPitmanPath (μ : ℝ) :
    Measurable (negativeRogersPitmanPath μ) := (measurable_rogersPitmanPath μ).neg

/-- The negative entrance candidate is the pushforward under `-R`. -/
def negativeRogersPitmanEntranceMeasure (μ : ℝ) (W : Measure BrownianPath) :
    Measure BrownianPath :=
  (brownianTripleMeasure W).map (negativeRogersPitmanPath μ)

instance isProbabilityMeasure_negativeRogersPitmanEntranceMeasure (μ : ℝ)
    (W : Measure BrownianPath) [IsProbabilityMeasure W] :
    IsProbabilityMeasure (negativeRogersPitmanEntranceMeasure μ W) := by
  unfold negativeRogersPitmanEntranceMeasure
  infer_instance

theorem negativeRogersPitmanPath_zero (μ : ℝ) (V : BrownianTriple)
    (hV : ∀ i, V i 0 = 0) :
    negativeRogersPitmanPath μ V 0 = 0 := by
  simp [negativeRogersPitmanPath, rogersPitmanPath_zero μ V hV]

/-!
# Independent Brownian coordinates for the Rogers--Pitman map

Given a continuous-path Brownian law, its three-fold product supplies three independent Brownian
coordinate paths. The radial Rogers--Pitman map itself is defined in `RogersPitman.lean`; this
module verifies the probabilistic input without using an extension theorem.
-/

/-- The `i`th coordinate path under the three-fold product law has the original Brownian path
law. -/
theorem brownianTriple_coordinatePath_hasLaw
    (W : Measure BrownianPath) [IsProbabilityMeasure W] (i : Fin 3) :
    HasLaw (· i) W (brownianTripleMeasure W) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  simp [brownianTripleMeasure, Measure.pi_map_eval]

/-!
# Drift shift bound for the conditioned entrance quantiles

The entrance density is a Gaussian factor times `y * sinh (ν*y) / ν`, with the Maxwell limit
`y^2` at zero drift. Comparing the shifted densities gives the upper common-quantile bound used
by the rational-drift coupling.
-/

/-- The non-Gaussian factor in the entrance density, including its zero-drift limit. -/
def conditionedEntranceShape (ν y : ℝ) : ℝ :=
  if ν = 0 then y ^ 2 else y * Real.sinh (ν * y) / ν

/-- The logarithmic derivative of the entrance shape in its positive state variable. -/
def conditionedEntranceScore (ν y : ℝ) : ℝ :=
  if ν = 0 then 2 / y else 1 / y + conditionedKernelScore ν y

private theorem conditionedEntranceShape_pos
    {ν y : ℝ} (hν : 0 ≤ ν) (hy : 0 < y) :
    0 < conditionedEntranceShape ν y := by
  by_cases hν0 : ν = 0
  · simp [conditionedEntranceShape, hν0, sq_pos_of_pos hy]
  · simp only [conditionedEntranceShape, hν0, ite_false]
    positivity

private theorem hasDerivAt_conditionedEntranceShape
    {ν y : ℝ} (hν : 0 ≤ ν) (hy : 0 < y) :
    HasDerivAt (conditionedEntranceShape ν)
      (conditionedEntranceShape ν y * conditionedEntranceScore ν y) y := by
  by_cases hν0 : ν = 0
  · subst ν
    have hscore : conditionedEntranceScore 0 y = 2 / y := by
      simp [conditionedEntranceScore]
    rw [show conditionedEntranceShape 0 = (· ^ 2) by
      funext z
      simp [conditionedEntranceShape],
      hscore]
    convert (hasDerivAt_id y).pow 2 using 1
    · ext z
      rfl
    · simp only [id_eq]
      field_simp; ring
  · have hνpos := lt_of_le_of_ne hν (Ne.symm hν0)
    have hprod := (hasDerivAt_id y).mul ((Real.hasDerivAt_sinh (ν * y)).comp y (by simpa using (hasDerivAt_id y).const_mul ν))
    rw [show conditionedEntranceShape ν =
      (fun z => z * Real.sinh (ν * z) / ν) by
      funext z
      simp [conditionedEntranceShape, hν0], show conditionedEntranceScore ν y =
        1 / y + conditionedKernelScore ν y by
      simp [conditionedEntranceScore, hν0]]
    have hquot' : HasDerivAt (fun z => z * Real.sinh (ν * z) / ν)
        ((Real.sinh (ν * y) + y * (Real.cosh (ν * y) * ν)) / ν) y := by
      convert hprod.div_const ν using 1
      · rfl
      · simp
    exact hquot'.congr_deriv (by
      dsimp [conditionedKernelScore]
      field_simp [hνpos.ne', hy.ne', (Real.sinh_pos_iff.mpr (mul_pos hνpos hy)).ne'])

private theorem conditionedEntranceScore_antitoneOn_state
    {ν : ℝ} (hν : 0 ≤ ν) : AntitoneOn (conditionedEntranceScore ν) (Set.Ioi 0) := by
  intro y hy z hz hyz
  by_cases hν0 : ν = 0
  · rw [show conditionedEntranceScore ν = (2 / ·) by
      funext x
      simp [conditionedEntranceScore, hν0]]
    bound
  · simp only [conditionedEntranceScore, hν0, ite_false]
    apply add_le_add
    · gcongr
    · exact (conditionedKernelScore_strictAntiOn_state (lt_of_le_of_ne hν (Ne.symm hν0))).antitoneOn
        hy hz hyz

/-- The shifted entrance-density likelihood ratio. -/
def conditionedEntranceShiftedDensityRatio
    (a b t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (conditionedEntranceShape b (y + d) / conditionedEntranceShape a y)

private theorem conditionedEntranceShiftedDensityRatio_hasDerivAt
    {a b t d y : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (ht : 0 < t)
    (hd : 0 ≤ d) (hy : 0 < y) :
    HasDerivAt (conditionedEntranceShiftedDensityRatio a b t d)
      (conditionedEntranceShiftedDensityRatio a b t d y *
        (-(d / t) + conditionedEntranceScore b (y + d) -
          conditionedEntranceScore a y)) y := by
  have hyD : 0 < y + d := by linarith
  have hlinear : HasDerivAt (-(d / t) * · - d ^ 2 / (2 * t))
      (-(d / t)) y := by
    convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp
  have hshift : HasDerivAt (fun z => conditionedEntranceShape b (z + d))
      (conditionedEntranceShape b (y + d) * conditionedEntranceScore b (y + d)) y := by
    convert (hasDerivAt_conditionedEntranceShape (le_trans ha hb) hyD).comp y (HasDerivAt.add_const d (hasDerivAt_id y)) using 1
    · ext z
      rfl
    · ring
  have hquot := hshift.div (hasDerivAt_conditionedEntranceShape ha hy) (conditionedEntranceShape_pos ha hy).ne'
  convert ((Real.hasDerivAt_exp _).comp y hlinear).mul hquot using 1
  · rfl
  · dsimp [conditionedEntranceShiftedDensityRatio]
    field_simp; ring

/-- The shifted entrance likelihood ratio is antitone for the exact shift
`d = (b-a)t`, including the Maxwell endpoint `a=0`. -/
theorem conditionedEntranceShiftedDensityRatio_antitoneOn
    {a b t d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t)
    (hd : 0 ≤ d) (hshift : d / t = b - a) :
    AntitoneOn (conditionedEntranceShiftedDensityRatio a b t d) (Set.Ioi 0) := by
  have hcont : ContinuousOn (conditionedEntranceShiftedDensityRatio a b t d) (Set.Ioi 0) := by
    have hshape : Continuous (conditionedEntranceShape b) := by
      unfold conditionedEntranceShape
      split_ifs <;> fun_prop
    have hshapeA : Continuous (conditionedEntranceShape a) := by
      unfold conditionedEntranceShape
      split_ifs <;> fun_prop
    have hexp : Continuous (fun y => Real.exp (-(d / t) * y - d ^ 2 / (2 * t))) := by
      fun_prop
    apply hexp.continuousOn.mul
    apply (hshape.comp (continuous_id.add continuous_const)).continuousOn.div hshapeA.continuousOn
    intro y hy
    exact ne_of_gt (conditionedEntranceShape_pos ha hy)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont
  · intro y hy
    exact (conditionedEntranceShiftedDensityRatio_hasDerivAt ha hab ht hd
      (by simpa using hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hypos : 0 < y := by simpa using hy
    rw [(conditionedEntranceShiftedDensityRatio_hasDerivAt ha hab ht hd hypos).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (div_pos
        (conditionedEntranceShape_pos (le_trans ha hab) (by linarith))
        (conditionedEntranceShape_pos ha hypos)))) (sub_nonpos.mpr (by
        have h : conditionedEntranceScore b (y + d) - conditionedEntranceScore a y ≤ b - a := by
          have hyz : y ≤ (y + d) := by linarith
          have hstate :=
            conditionedEntranceScore_antitoneOn_state (le_trans ha hab)
              (Set.mem_Ioi.mpr hypos) (Set.mem_Ioi.mpr (lt_of_lt_of_le hypos hyz)) hyz
          have hparam : conditionedEntranceScore b y - conditionedEntranceScore a y ≤ b - a := by
            by_cases ha0 : a = 0
            · subst a
              by_cases hb0 : b = 0
              · subst b
                simp
              · have hbpos := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb0)
                simp only [conditionedEntranceScore, hb0, ite_false, ite_eq_left]
                have hs := conditionedKernelScore_zero_increment_bounds hbpos hypos
                grind
            · by_cases hb0 : b = 0
              · have : a = 0 := le_antisymm (by linarith) ha
                contradiction
              · simp only [conditionedEntranceScore, ha0, hb0, ite_false]
                have hs := conditionedKernelScore_increment_bounds (lt_of_le_of_ne ha (Ne.symm ha0)) hypos hab
                linarith
          linarith
        linarith))

private theorem conditionedPositiveEntranceDensity_eq_shape
    {ν t y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity ν t y =
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) *
        conditionedEntranceShape ν y *
          Real.exp (-(y ^ 2) / (2 * t) - ν ^ 2 * t / 2) := by
  by_cases hν0 : ν = 0
  · subst ν
    simp only [conditionedPositiveEntranceDensity, le_rfl, ht, hy, and_self, ite_true]
    rw [Real.rpow_neg (le_of_lt ht)]
    have hshape : conditionedEntranceShape 0 y = y ^ 2 := by
      simp [conditionedEntranceShape]
    grind
  · have hshape : conditionedEntranceShape ν y = y * Real.sinh (ν * y) / ν := by
      simp [conditionedEntranceShape, hν0]
    simp [conditionedPositiveEntranceDensity, hshape, hν, ht, hy, hν0]

private theorem conditionedPositiveEntranceDensity_shifted_factor
    {a b t d y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t)
    (hd : 0 ≤ d) (hshift : d / t = b - a) (hy : 0 < y) :
    conditionedPositiveEntranceDensity b t (y + d) =
      Real.exp ((a ^ 2 - b ^ 2) * t / 2) *
        conditionedEntranceShiftedDensityRatio a b t d y *
          conditionedPositiveEntranceDensity a t y := by
  have hyD : 0 < y + d := by linarith
  simp only [conditionedPositiveEntranceDensity_eq_shape (ha.trans hab) ht hyD,
    conditionedPositiveEntranceDensity_eq_shape ha ht hy,
    conditionedEntranceShiftedDensityRatio]
  have hshapeA :=
    (conditionedEntranceShape_pos ha hy).ne'
  have hdrel : d = (b - a) * t := by
    have hmul := (div_eq_iff ht.ne').mp hshift
    nlinarith
  have hExpFactor : Real.exp ((a ^ 2 - b ^ 2) * t / 2) * Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * Real.exp (-y ^ 2 / (2 * t) - a ^ 2 * t / 2) =
      Real.exp (-((y + d) ^ 2) / (2 * t) - b ^ 2 * t / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    grind
  grind

private theorem conditionedPositiveEntranceDensity_zero_of_nonpos
    {ν t y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hy : y ≤ 0) :
    conditionedPositiveEntranceDensity ν t y = 0 := by
  simp [conditionedPositiveEntranceDensity, hν, ht, hy]

private theorem volume_map_add_right (d : ℝ) :
    volume.map (· + d) = volume :=
  Measure.IsAddRightInvariant.map_add_right_eq_self d

/-- The entrance law with its endpoint shifted left by `d`. -/
def conditionedPositiveEntranceShiftedMeasure (ν t d : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (conditionedPositiveEntranceDensity ν t (y + d)))

private theorem integrable_conditionedPositiveEntranceDensity_shifted
    {ν t d : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    Integrable (fun y => conditionedPositiveEntranceDensity ν t (y + d))
      volume := by
  have hbase := integrable_conditionedPositiveEntranceDensity hν ht
  rw [← volume_map_add_right d] at hbase
  exact (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hbase

private theorem conditionedPositiveEntranceDensity_shifted_integral_eq_one
    {ν t d : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    ∫ y : ℝ, conditionedPositiveEntranceDensity ν t (y + d) = 1 := by
  have he :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap := volume_map_add_right d
  trans ∫ y, conditionedPositiveEntranceDensity ν t y ∂volume.map
    (Homeomorph.addRight d).toMeasurableEquiv
  · symm
    exact he.integral_map _
  simp_all
  exact conditionedPositiveEntranceDensity_integral_eq_one hν ht

private theorem isProbabilityMeasure_conditionedPositiveEntranceShiftedMeasure
    (ν t d : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) :
    IsProbabilityMeasure (conditionedPositiveEntranceShiftedMeasure ν t d) := by
  rw [isProbabilityMeasure_iff]
  rw [conditionedPositiveEntranceShiftedMeasure,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_conditionedPositiveEntranceDensity_shifted hν ht) (ae_of_all _ (fun y => conditionedPositiveEntranceDensity_nonneg (y := y + d) hν ht)),
    conditionedPositiveEntranceDensity_shifted_integral_eq_one hν ht]
  norm_num

private theorem conditionedPositiveEntranceShiftedMeasure_cdf_eq_integral
    {ν t d z : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    ProbabilityTheory.cdf (conditionedPositiveEntranceShiftedMeasure ν t d) z =
      ∫ y in Set.Iic z, conditionedPositiveEntranceDensity ν t (y + d) := by
  rw [@ProbabilityTheory.cdf_eq_real
      (conditionedPositiveEntranceShiftedMeasure ν t d) (isProbabilityMeasure_conditionedPositiveEntranceShiftedMeasure ν t d hν ht) z,
    measureReal_def, conditionedPositiveEntranceShiftedMeasure,
    withDensity_apply _ measurableSet_Iic]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => conditionedPositiveEntranceDensity_nonneg (y := y + d) hν ht)) (integrable_conditionedPositiveEntranceDensity_shifted (d := d) hν ht).integrableOn.aestronglyMeasurable]

private theorem integral_Iic_add_shift {f : ℝ → ℝ} (d z : ℝ) :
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

private theorem entranceShift_cdf_superlevel_nonempty
    {μ : Measure ℝ} (hμ : IsProbabilityMeasure μ) {u : ℝ} (hu : u < 1) :
    {x | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  let := hμ
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu))
  refine ⟨max a 0, ?_⟩
  exact le_of_lt (ha _ (le_max_left _ _))

private theorem entranceShift_cdf_superlevel_bddBelow
    {μ : Measure ℝ} (hμ : IsProbabilityMeasure μ) {u : ℝ} (hu : 0 < u)
    (hzero : ∀ x ≤ 0, ProbabilityTheory.cdf μ x = 0) :
    BddBelow {x | u ≤ ProbabilityTheory.cdf μ x} := by
  let := hμ
  refine ⟨0, ?_⟩
  intro x hx
  grind

/-- Translating the larger-drift entrance density left by its drift increment gives a CDF that
dominates the smaller-drift entrance CDF. -/
theorem conditionedPositiveEntranceDensity_shifted_cdf_ge
    {a b t d z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t)
    (hd : 0 ≤ d) (hshift : d / t = b - a) :
    (∫ y in Set.Iic z, conditionedPositiveEntranceDensity a t y) ≤
      ∫ y in Set.Iic z, conditionedPositiveEntranceDensity b t (y + d) := by
  have hb : 0 ≤ b := ha.trans hab
  let f := conditionedPositiveEntranceDensity a t
  let g : ℝ → ℝ := fun y => conditionedPositiveEntranceDensity b t (y + d)
  let C := Real.exp ((a ^ 2 - b ^ 2) * t / 2)
  let r : ℝ → ℝ := fun y => C * conditionedEntranceShiftedDensityRatio a b t d y
  have hg :=
    integrable_conditionedPositiveEntranceDensity_shifted (d := d) hb ht
  have hng : ∀ y, 0 ≤ g y := fun y =>
    conditionedPositiveEntranceDensity_nonneg (y := y + d) hb ht
  have hzero : ∀ y, y ≤ 0 → f y = 0 := by
    intro y hy
    exact conditionedPositiveEntranceDensity_zero_of_nonpos ha ht hy
  have hunitg : ∫ y, g y = 1 :=
    conditionedPositiveEntranceDensity_shifted_integral_eq_one hb ht
  have hmassPos : 0 < ∫ y in Set.Ioi 0, g y := by
    have hpos : ∀ y, 0 < y → 0 < g y := by
      intro y hy
      unfold g
      have hy : 0 < (y + d) := by linarith
      exact conditionedPositiveEntranceDensity_eq_shape hb ht hy ▸ mul_pos (mul_pos (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos ht _))
        (conditionedEntranceShape_pos hb hy)) (Real.exp_pos _)
    have hsubset : Set.Ioi 0 ⊆ Function.support g ∩ Set.Ioi 0 := by
      intro y hy
      refine ⟨?_, hy⟩
      exact ne_of_gt (hpos y hy)
    have hsupport :=
      lt_of_lt_of_le (isOpen_Ioi.measure_pos volume ⟨1, by norm_num⟩) (measure_mono hsubset)
    exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn).2 hsupport
  have hmassLe : (∫ y in Set.Ioi 0, g y) ≤ 1 := by
    have hcomp : 0 ≤ ∫ y in Set.Iic 0, g y :=
      setIntegral_nonneg measurableSet_Iic (fun y _ => hng y)
    have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
      (s := Set.Ioi 0) measurableSet_Ioi hg
    rw [Set.compl_Ioi] at hsplit
    rw [hunitg] at hsplit
    linarith
  have hrpos : ∀ y, 0 < y → 0 < r y := by
    intro y hy
    exact mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _)
      (div_pos (conditionedEntranceShape_pos hb (by linarith))
        (conditionedEntranceShape_pos ha hy)))
  refine integral_Iic_ge_of_shiftedAntitoneDensityRatio (integrable_conditionedPositiveEntranceDensity ha ht) hg hng hzero (conditionedPositiveEntranceDensity_integral_eq_one ha ht) hunitg
    hmassPos hmassLe (by rfl) ?_ hrpos (by
      intro y hy z hz hyz
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
      exact conditionedEntranceShiftedDensityRatio_antitoneOn ha hab ht hd hshift hy hz hyz) z
  intro y hy
  simpa [g, r, C, f] using
    conditionedPositiveEntranceDensity_shifted_factor ha hab ht hd hshift hy

/-- The upper common-uniform drift bound for the conditioned entrance law. -/
theorem conditionedPositiveEntranceQuantile_drift_add
    {a b t u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t)
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure b t)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure a t)) u + (b - a) * t := by
  have hb := ha.trans hab
  let d := (b - a) * t
  let μsmall := conditionedPositiveEntranceMeasure a t
  let μlarge := conditionedPositiveEntranceMeasure b t
  let μshift := conditionedPositiveEntranceShiftedMeasure b t d
  have hμlarge :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure b t hb ht
  have hzeroSmall (z : ℝ) (hz : z ≤ 0) : ProbabilityTheory.cdf μsmall z = 0 := by
    rw [conditionedPositiveEntranceMeasure_cdf_eq_integral ha ht, setIntegral_congr_fun measurableSet_Iic
          (fun y hy => conditionedPositiveEntranceDensity_zero_of_nonpos ha ht (hy.trans hz))]
    simp
  have hnonempty :=
    entranceShift_cdf_superlevel_nonempty (isProbabilityMeasure_conditionedPositiveEntranceMeasure a t ha ht) hu1
  have hcdfOrder : ∀ z, ProbabilityTheory.cdf μsmall z ≤ ProbabilityTheory.cdf μshift z := by
    intro z
    rw [conditionedPositiveEntranceMeasure_cdf_eq_integral ha ht,
      conditionedPositiveEntranceShiftedMeasure_cdf_eq_integral hb ht]
    exact conditionedPositiveEntranceDensity_shifted_cdf_ge ha hab ht (mul_nonneg (sub_nonneg.mpr hab) ht.le) (by
      dsimp [d]
      field_simp [ht.ne'])
  have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
      cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
    let S := {z | u ≤ ProbabilityTheory.cdf μlarge z}
    have hzeroLarge (z : ℝ) (hz : z ≤ 0) : ProbabilityTheory.cdf μlarge z = 0 := by
      rw [conditionedPositiveEntranceMeasure_cdf_eq_integral hb ht, setIntegral_congr_fun measurableSet_Iic
              (fun y hy => conditionedPositiveEntranceDensity_zero_of_nonpos hb ht
                (hy.trans hz))]
      simp
    have hshiftcdf (z : ℝ) : ProbabilityTheory.cdf μshift z =
        ProbabilityTheory.cdf μlarge (z + d) := by
      rw [conditionedPositiveEntranceShiftedMeasure_cdf_eq_integral hb ht,
        conditionedPositiveEntranceMeasure_cdf_eq_integral hb ht,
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
    rw [← (OrderIso.addRight (-d)).map_csInf' (entranceShift_cdf_superlevel_nonempty hμlarge hu1) (entranceShift_cdf_superlevel_bddBelow hμlarge hu hzeroLarge),
      OrderIso.addRight_apply]
    ring
  have hzeroShift (z : ℝ) (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
    rw [conditionedPositiveEntranceShiftedMeasure_cdf_eq_integral hb ht]
    have hzero : ∀ y, y ∈ Set.Iic z →
        conditionedPositiveEntranceDensity b t (y + d) = 0 := by
      intro y hy
      exact conditionedPositiveEntranceDensity_zero_of_nonpos hb ht (by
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

end DOZZ.Proofs

section

/-!
# Measurable uniform-driven entrance chains

Use one uniform coordinate for the entrance value and fresh later coordinates for each transition.
This matches the finite-grid comparison and gives a measurable sampled chain at every finite time.
-/

open MeasureTheory ProbabilityTheory
open Topology
open scoped Topology
attribute [local instance] Measure.Subtype.measureSpace

namespace DOZZ.Proofs

/-- The positive-state chain started from the entrance quantile at `t₀`. Coordinate zero samples
the entrance law; coordinate `n+1` samples the transition from step `n` to step `n+1`. -/
def conditionedPositiveEntranceQuantileWalkOn
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (u : ℕ → Set.Ioo (0 : ℝ) 1)
    (hν : 0 ≤ ν) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n) : ℕ → Set.Ioi (0 : ℝ)
  | 0 => ⟨cdfGeneralizedQuantile
      (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t₀)) (u 0).1,
      conditionedPositiveEntranceQuantile_pos hν ht₀ (u 0).2.1 (u 0).2.2⟩
  | n + 1 => ⟨conditionedTransitionQuantile ν (dt n)
      (conditionedPositiveEntranceQuantileWalkOn ν t₀ dt u hν ht₀ hdt n).1
      (u (n + 1)).1,
      conditionedPositiveTransitionQuantile_pos hν (hdt n)
        (conditionedPositiveEntranceQuantileWalkOn ν t₀ dt u hν ht₀ hdt n).2
        (u (n + 1)).2.1 (u (n + 1)).2.2⟩

private theorem measurable_conditionedPositiveEntranceQuantile
    {ν t₀ : ℝ} (hν : 0 ≤ ν) (ht₀ : 0 < t₀) :
    Measurable (fun u : Set.Ioo (0 : ℝ) 1 =>
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t₀)) u.1) := by
  let : IsProbabilityMeasure (conditionedPositiveEntranceMeasure ν t₀) :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure ν t₀ hν ht₀
  apply Monotone.measurable
  intro u v huv
  exact cdfGeneralizedQuantile_monoOn_Ioo
    (conditionedPositiveEntranceMeasure ν t₀) u.2 v.2 huv

/-- Every fixed-time coordinate of the entrance quantile walk is measurable in the whole sequence
of independent uniform inputs. -/
theorem measurable_conditionedPositiveEntranceQuantileWalkOn
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) (n : ℕ) :
    Measurable (conditionedPositiveEntranceQuantileWalkOn ν t₀ dt · hν ht₀ hdt n) := by
  induction n with
  | zero =>
      have hbase := measurable_conditionedPositiveEntranceQuantile hν ht₀
      have hreal : Measurable (fun u : ℕ → Set.Ioo (0 : ℝ) 1 =>
          cdfGeneralizedQuantile
            (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t₀))
            (u 0).1) := hbase.comp (measurable_pi_apply 0)
      exact hreal.subtype_mk (h := fun u =>
        conditionedPositiveEntranceQuantile_pos hν ht₀ (u 0).2.1 (u 0).2.2
      )
  | succ n ih =>
      exact ((measurable_conditionedTransitionQuantileOn ν (dt n) hν (hdt n)).comp (ih.prodMk (measurable_pi_apply (n + 1)))).subtype_mk

end DOZZ.Proofs

end

section

/-!
# One finite Markov step from an independent uniform input

This measure-theoretic lemma identifies rectangle probabilities for a sampled transition from
the one-step pushforward law. It uses an ordinary two-factor product measure; no countable product
or extension theorem is involved.
-/

open MeasureTheory
open scoped ENNReal
attribute [local instance] Measure.Subtype.measureSpace

namespace DOZZ.Proofs

/-- If each fresh input `u` samples the transition law `K x`, then an independent input pair
`(x,u)` gives the Markov rectangle formula for the graph `(x,f(x,u))`. -/
theorem map_prod_graph_apply_rect
    {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure U) [SFinite η] (f : X × U → Y) (hf : Measurable f)
    (K : X → Measure Y)
    (hK : ∀ x, η.map (fun u => f (x, u)) = K x)
    (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.prod η).map (fun z => (z.1, f z)) (A ×ˢ B) =
      ∫⁻ x in A, K x B ∂μ := by
  let F : X × U → X × Y := fun z => (z.1, f z)
  have hF := measurable_fst.prodMk hf
  have hRect := hA.prod hB
  have hPre : MeasurableSet (F ⁻¹' (A ×ˢ B)) := hRect.preimage hF
  rw [Measure.map_apply hF hRect, Measure.prod_apply hPre, ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · have hfx : Measurable (fun u => f (x, u)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hset : Prod.mk x ⁻¹' (F ⁻¹' (A ×ˢ B)) =
        (fun u => f (x, u)) ⁻¹' B := by
      ext u
      simp [F, hx]
    rw [hset, Set.indicator_of_mem hx, ← Measure.map_apply hfx hB, hK x]
  · have hset : Prod.mk x ⁻¹' (F ⁻¹' (A ×ˢ B)) = ∅ := by
      ext u
      simp [F, hx]
    simp [hset, hx]

/-- A fresh uniform level in the subtype `(0,1)` samples the explicit transition probability
measure from every positive start. -/
theorem conditionedPositiveTransitionQuantile_map_uniformSubtype
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x : Set.Ioi (0 : ℝ)) :
    (volume : Measure (Set.Ioo (0 : ℝ) 1)).map
      (conditionedTransitionQuantile ν t x.1 ·.1) =
        conditionedPositiveTransitionMeasure ν t x.1 := by
  let μ := conditionedPositiveTransitionMeasure ν t x.1
  let q := cdfGeneralizedQuantile (ProbabilityTheory.cdf μ)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t _ hν ht x.2
  have hcoe :
      (volume : Measure (Set.Ioo (0 : ℝ) 1)).map Subtype.val = uniformOpenUnit := by
    rw [MeasurableSet.map_coe_volume measurableSet_Ioo, uniformOpenUnit]
  trans uniformOpenUnit.map q
  · rw [← hcoe]
    exact (AEMeasurable.map_map_of_aemeasurable (by
      rw [hcoe]
      exact id (aemeasurable_cdfGeneralizedQuantile_Ioo μ)) measurable_subtype_coe.aemeasurable).symm
  /- The transition-kernel quantile sampler pushes uniform levels to the explicit conditioned
transition law. -/
  let : IsProbabilityMeasure (conditionedPositiveTransitionMeasure ν t (↑x)) :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure ν t (↑x) hν ht x.2
  exact cdfGeneralizedQuantile_map_uniformOpenUnit
    _

end DOZZ.Proofs

end

section

/-!
# Finite entrance chains driven by fresh uniform coordinates

Build each finite conditioned entrance chain by adding one independent uniform coordinate at a
time. The resulting finite path measures satisfy the deterministic-grid Markov rectangle formula
at every step; no countable product or path-space extension is used.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] Measure.Subtype.measureSpace

namespace DOZZ.Proofs

abbrev ConditionedUnitInput := Set.Ioo (0 : ℝ) 1
abbrev ConditionedPositiveState := Set.Ioi (0 : ℝ)
abbrev ConditionedEntranceGridPath (n : ℕ) := Fin (n + 1) → ConditionedPositiveState

private theorem isProbabilityMeasure_unitInput :
    IsProbabilityMeasure (volume : Measure ConditionedUnitInput) := by
  refine ⟨?_⟩
  trans ((volume : Measure ConditionedUnitInput).map Subtype.val) Set.univ
  · simp [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  trans uniformOpenUnit Set.univ
  · rw [MeasurableSet.map_coe_volume measurableSet_Ioo, uniformOpenUnit]
  simp

/-- The entrance quantile as a positive subtype-valued function of one uniform input. -/
def conditionedPositiveEntranceQuantileOnSubtype
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (u : ConditionedUnitInput) :
    ConditionedPositiveState :=
  ⟨cdfGeneralizedQuantile
      (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t)) u.1,
    conditionedPositiveEntranceQuantile_pos hν ht u.2.1 u.2.2⟩

/-- One fresh uniform input produces the positive subtype version of the explicit transition
quantile. -/
def conditionedPositiveTransitionQuantileOnSubtype
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (x : ConditionedPositiveState)
    (u : ConditionedUnitInput) : ConditionedPositiveState :=
  ⟨conditionedTransitionQuantile ν t x.1 u.1,
    conditionedPositiveTransitionQuantile_pos hν ht x.2 u.2.1 u.2.2⟩

/-- The jointly measurable positive-subtype transition sampler in its start and uniform input. -/
def conditionedPositiveTransitionQuantilePairOnSubtype
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t)
    (z : ConditionedPositiveState × ConditionedUnitInput) : ConditionedPositiveState :=
  ⟨conditionedTransitionQuantile ν t z.1.1 z.2.1,
    conditionedPositiveTransitionQuantile_pos hν ht z.1.2 z.2.2.1 z.2.2.2⟩

private theorem measurable_conditionedPositiveTransitionQuantilePairOnSubtype
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) :
    Measurable (conditionedPositiveTransitionQuantilePairOnSubtype ν t hν ht) := by
  exact (measurable_conditionedTransitionQuantileOn ν t hν ht).subtype_mk

/-- The subtype-valued transition law obtained from one fresh uniform coordinate. -/
def conditionedPositiveTransitionSubtypeMeasure
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (x : ConditionedPositiveState) :
    Measure ConditionedPositiveState :=
  (volume : Measure ConditionedUnitInput).map
    (conditionedPositiveTransitionQuantileOnSubtype ν t hν ht x)

/-- Forgetting the positive subtype recovers the explicit Doob transition probability measure. -/
theorem conditionedPositiveTransitionSubtypeMeasure_map_coe
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (x : ConditionedPositiveState) :
    (conditionedPositiveTransitionSubtypeMeasure ν t hν ht x).map Subtype.val =
      conditionedPositiveTransitionMeasure ν t x.1 := by
  have hq' : Measurable (conditionedPositiveTransitionQuantileOnSubtype ν t hν ht x) := by
    change Measurable (fun u =>
      conditionedPositiveTransitionQuantilePairOnSubtype ν t hν ht (x, u))
    exact (measurable_conditionedPositiveTransitionQuantilePairOnSubtype ν t hν ht).comp
      (measurable_const.prodMk measurable_id)
  rw [conditionedPositiveTransitionSubtypeMeasure,
    Measure.map_map measurable_subtype_coe
      hq']
  exact conditionedPositiveTransitionQuantile_map_uniformSubtype hν ht x

/-- Add the next transition state to a finite positive path. -/
def conditionedPositiveEntranceGridStep
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) (x : ConditionedEntranceGridPath n) (u : ConditionedUnitInput) :
    ConditionedPositiveState :=
  conditionedPositiveTransitionQuantilePairOnSubtype ν (dt n) hν (hdt n)
    (x (Fin.last n), u)

private theorem measurable_conditionedPositiveEntranceGridStep
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) :
    Measurable (fun z : ConditionedEntranceGridPath n × ConditionedUnitInput =>
      conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2) := by
  exact (measurable_conditionedPositiveTransitionQuantilePairOnSubtype
    ν _ hν _).comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst |>.prodMk
    measurable_snd)

/-- Append one positive state to a finite grid path. -/
def conditionedPositiveEntranceGridAppend
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) (z : ConditionedEntranceGridPath n × ConditionedUnitInput) :
    ConditionedEntranceGridPath (n + 1) :=
  fun i => Fin.lastCases
    (conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2) z.1 i

theorem conditionedPositiveEntranceGridAppend_last
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) (z : ConditionedEntranceGridPath n × ConditionedUnitInput) :
    conditionedPositiveEntranceGridAppend ν dt hν hdt n z (Fin.last (n + 1)) =
      conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2 := by
  simp [conditionedPositiveEntranceGridAppend, Fin.lastCases_last]

theorem conditionedPositiveEntranceGridAppend_castSucc
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) (z : ConditionedEntranceGridPath n × ConditionedUnitInput)
    (i : Fin (n + 1)) :
    conditionedPositiveEntranceGridAppend ν dt hν hdt n z i.castSucc = z.1 i := by
  simp [conditionedPositiveEntranceGridAppend, Fin.lastCases_castSucc]

/-- The finite path law is defined recursively by adding one independent uniform coordinate and
applying the explicit entrance or transition quantile. -/
def conditionedPositiveEntranceGridMeasure
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) :
    (n : ℕ) → Measure (ConditionedEntranceGridPath n)
  | 0 => (volume : Measure ConditionedUnitInput).map (fun u =>
      fun _ : Fin 1 => conditionedPositiveEntranceQuantileOnSubtype ν t₀ hν ht₀ u)
  | n + 1 =>
      ((conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt n).prod
        (volume : Measure ConditionedUnitInput)).map (fun z =>
          conditionedPositiveEntranceGridAppend ν dt hν hdt n z)

theorem conditionedPositiveEntranceGridMeasure_zero
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) :
    conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt 0 =
      volume.map (fun u =>
        fun _ => conditionedPositiveEntranceQuantileOnSubtype ν t₀ hν ht₀ u) := rfl

theorem conditionedPositiveEntranceGridMeasure_succ
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) (n : ℕ) :
    conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt (n + 1) =
      ((conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt n).prod
        volume).map (conditionedPositiveEntranceGridAppend ν dt hν hdt n) := rfl

/-- The base coordinate of the finite entrance chain has the entrance law. -/
theorem conditionedPositiveEntranceGridMeasure_initial_law
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) :
      (conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt 0).map
  (fun p => (p 0).1) = conditionedPositiveEntranceMeasure ν t₀ := by
  rw [conditionedPositiveEntranceGridMeasure_zero, Measure.map_map (by fun_prop) (by
      apply measurable_pi_iff.mpr
      intro i
      let μ := conditionedPositiveEntranceMeasure ν t₀
      let : IsProbabilityMeasure μ := isProbabilityMeasure_conditionedPositiveEntranceMeasure
        ν t₀ hν ht₀
      have hreal : Measurable (fun u : ConditionedUnitInput =>
          cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u.1) := by
        apply Monotone.measurable
        intro u v huv
        exact cdfGeneralizedQuantile_monoOn_Ioo μ u.2 v.2 huv
      exact hreal.subtype_mk)]
  /- The time-zero coordinate of the measurable entrance chain has the explicit entrance law under
a single uniform input. -/
  let μ := conditionedPositiveEntranceMeasure ν t₀
  let q := cdfGeneralizedQuantile (ProbabilityTheory.cdf μ)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure ν t₀ hν ht₀
  have hqUniform : AEMeasurable q uniformOpenUnit := id (aemeasurable_cdfGeneralizedQuantile_Ioo μ)
  have hcoe :
      (volume : Measure (Set.Ioo (0 : ℝ) 1)).map Subtype.val = uniformOpenUnit := by
    rw [MeasurableSet.map_coe_volume measurableSet_Ioo, uniformOpenUnit]
  have hsubtypeSampler :
      (volume : Measure (Set.Ioo (0 : ℝ) 1)).map (q ·.1) = μ := by
    refine Eq.trans (AEMeasurable.map_map_of_aemeasurable (by
      exact hcoe ▸ hqUniform) measurable_subtype_coe.aemeasurable).symm ?_
    rw [hcoe]
    /- The entrance-density quantile sampler pushes uniform levels to the explicit entrance law. -/
    let : IsProbabilityMeasure (conditionedPositiveEntranceMeasure ν t₀) :=
      isProbabilityMeasure_conditionedPositiveEntranceMeasure ν t₀ hν ht₀
    exact cdfGeneralizedQuantile_map_uniformOpenUnit
      _
  exact hsubtypeSampler

/-- At every deterministic grid step, the finite entrance-chain law satisfies the Markov
rectangle formula with the explicit positive Doob transition kernel. -/
theorem conditionedPositiveEntranceGridMeasure_markov_rect
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) (n : ℕ)
    (A : Set (ConditionedEntranceGridPath n)) (B : Set ConditionedPositiveState)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt (n + 1)).map
      (fun p => (Fin.init p, p (Fin.last (n + 1))))) (A ×ˢ B) =
        ∫⁻ x in A,
          conditionedPositiveTransitionSubtypeMeasure ν (dt n) hν (hdt n)
            (x (Fin.last n)) B ∂
          conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt n := by
  let μ := conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt n
  let U : Measure ConditionedUnitInput := volume
  let : IsProbabilityMeasure U := isProbabilityMeasure_unitInput
  let f : ConditionedEntranceGridPath n × ConditionedUnitInput → ConditionedPositiveState := fun z =>
    conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2
  have hmap :
      (conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt _).map
          (fun p => (Fin.init p, p (Fin.last _))) =
        (μ.prod U).map (fun z => (z.1, f z)) := by
    have measurable_conditionedPositiveEntranceGridAppend :
        Measurable (conditionedPositiveEntranceGridAppend ν dt hν hdt n) := by
      apply measurable_pi_iff.mpr
      intro i
      induction i using Fin.lastCases with
      | last =>
          have hEq :
              (conditionedPositiveEntranceGridAppend ν dt hν hdt n · (Fin.last (n + 1))) =
              (fun z => conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2) := by
            funext z
            exact conditionedPositiveEntranceGridAppend_last ν dt hν hdt n z
          exact hEq ▸ measurable_conditionedPositiveEntranceGridStep ν dt hν hdt n
      | cast j =>
          have hEq :
              (conditionedPositiveEntranceGridAppend ν dt hν hdt n · j.castSucc) =
              (·.1 j) := by
            funext z
            exact conditionedPositiveEntranceGridAppend_castSucc ν dt hν hdt n z j
          measurability
    rw [conditionedPositiveEntranceGridMeasure_succ, Measure.map_map (by fun_prop)
          (measurable_conditionedPositiveEntranceGridAppend)]
    exact congrArg (μ.prod U).map (by
      funext z
      apply Prod.ext
      · funext i
        exact conditionedPositiveEntranceGridAppend_castSucc ν dt hν hdt n z i
      · exact conditionedPositiveEntranceGridAppend_last ν dt hν hdt n z)
  exact hmap ▸ map_prod_graph_apply_rect μ U f (measurable_conditionedPositiveEntranceGridStep ν dt hν hdt n)
    (fun x => conditionedPositiveTransitionSubtypeMeasure ν (dt n) hν (hdt n)
      (x (Fin.last n))) (by intro x; rfl) A B hA hB

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-!
# Full-history deterministic-time Markov property

The finite-schedule factorization extends from coordinate vectors to the complete path history
and rational future by the cylinder π-system.
-/

/-- The endpoint-conditioned rational future has the current value at every nonpositive
relative rational time, almost surely under the state disintegration. -/
theorem conditionedPositiveEndpointFutureKernel_nonpos_coordinate_ae
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (t : ℝ≥0) (q : ℚ) (hq : (q : ℝ) ≤ 0) :
    ∀ᵐ z ∂((P.map (conditionedPositiveHistory t)) ⊗ₘ
      conditionedPositiveEndpointFutureKernel t P),
      z.2 q = z.1 ⟨t, le_rfl⟩ := by
  have _ := ν
  classical
  let X : BrownianPath → ℝ := conditionedPositiveStateAt t
  let Y : BrownianPath → (ℚ → ℝ) := conditionedPositiveFutureRationalEvals t
  have hX : Measurable X := (ContinuousMap.measurable_eval t).neg
  have hY : Measurable Y := measurable_conditionedPositiveFutureRationalEvals t
  have hpathDiag : ∀ᵐ p ∂P, Y p q = X p := by
    let s : ℝ≥0 := ⟨max q 0, le_max_right _ _⟩
    filter_upwards with p
    change -p (t + s) = -p t
    rw [show s = 0 by
      apply Subtype.ext
      simp [s, max_eq_right hq], add_zero]
  have hdiagSet : MeasurableSet {z : ℝ × (ℚ → ℝ) | z.2 q = z.1} :=
    measurableSet_eq_fun ((measurable_pi_apply q).comp measurable_snd) measurable_fst
  have hdiag : ∀ᵐ z ∂P.map (fun p => (X p, Y p)), z.2 q = z.1 := by
    rw [ae_map_iff (hX.prodMk hY).aemeasurable hdiagSet]
    exact hpathDiag
  have hstateDiag : ∀ᵐ x ∂P.map X, ∀ᵐ y ∂conditionedPositiveFutureKernel t P x,
      y q = x := by
    rw [← conditionedPositiveFutureKernel_compProd t P] at hdiag
    exact Measure.ae_ae_of_ae_compProd hdiag
  let endpoint : (Set.Iic t → ℝ) → ℝ := (· ⟨t, le_rfl⟩)
  have hendpoint : Measurable endpoint := measurable_pi_apply _
  have hstateMarg : (P.map (conditionedPositiveHistory t)).map endpoint = P.map X := by
    rw [Measure.map_map hendpoint (measurable_conditionedPositiveHistory t)]
    rfl
  have hstateDiagHistory : ∀ᵐ h ∂P.map (conditionedPositiveHistory t),
      ∀ᵐ y ∂conditionedPositiveFutureKernel t P (endpoint h), y q = endpoint h := by
    have h := Filter.Eventually.filter_mono
      ((P.map (conditionedPositiveHistory t)).tendsto_ae_map hendpoint.aemeasurable)
      (hstateMarg ▸ hstateDiag)
    exact h
  have hdiagHistory : ∀ᵐ z ∂((P.map (conditionedPositiveHistory t)) ⊗ₘ
      conditionedPositiveEndpointFutureKernel t P), z.2 q = endpoint z.1 := by
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun ((measurable_pi_apply q).comp measurable_snd)
        (hendpoint.comp measurable_fst))
    filter_upwards [hstateDiagHistory] with h hh
    simpa [conditionedPositiveEndpointFutureKernel, endpoint,
      Kernel.comp_deterministic_eq_comap, Kernel.comap_apply] using hh
  assumption

/-- The full-history/rational-future composition measure agrees with the explicit finite-schedule
factorization on every pair of cylinder sets. -/
theorem conditionedPositiveFutureHistoryKernel_cylinder_rectangles
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ∀ s ∈ MeasureTheory.measurableCylinders (fun _ : Set.Iic t => ℝ),
      ∀ u ∈ MeasureTheory.measurableCylinders (fun _ : ℚ => ℝ),
        P.map (fun p =>
          (conditionedPositiveHistory t p, conditionedPositiveFutureRationalEvals t p))
            (s ×ˢ u) =
          ((P.map (conditionedPositiveHistory t)) ⊗ₘ
            conditionedPositiveEndpointFutureKernel t P) (s ×ˢ u) := by
  intro s hs u hu
  classical
  obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).mp hs
  obtain ⟨J, T, hT, rfl⟩ := (MeasureTheory.mem_measurableCylinders u).mp hu
  let pastGrid : Finset (Set.Iic t) :=
    I.filter (fun i => 0 < (i : ℝ) ∧ (i : ℝ) < (t : ℝ))
  let futureGrid : Finset ℚ := J.filter (fun q => 0 < (q : ℝ))
  let k := pastGrid.card
  let n := futureGrid.card
  let pastTimes : Fin (k + 1) → ℝ≥0 := Fin.lastCases t
    (fun i => (pastGrid.orderIsoOfFin rfl i).val.val)
  let offsets : Fin n → ℚ := fun i => (futureGrid.orderIsoOfFin rfl i).val
  let futureTimes : Fin n → ℝ≥0 := fun i => t + (offsets i : ℝ).toNNReal
  have hLast : pastTimes (Fin.last k) = t := by
    simp [pastTimes, Fin.lastCases_last]
  have hPastCast (i : Fin k) :
      pastTimes i.castSucc = (pastGrid.orderIsoOfFin rfl i).val.val := by
    simp [pastTimes, Fin.lastCases_castSucc]
  have hPastPos : ∀ i, 0 < pastTimes i := by
    intro i
    cases i using Fin.lastCases with
    | last => exact hLast ▸ ht
    | cast i =>
        have hi := (Finset.mem_filter.mp (pastGrid.orderIsoOfFin rfl i).2).2.1
        rw [hPastCast]
        exact_mod_cast hi
  have hPastBound : ∀ i, pastTimes i ≤ t := by
    intro i
    cases i using Fin.lastCases with
    | last => rw [hLast]
    | cast i =>
        grind
  have hPastMono : StrictMono pastTimes := by
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last j)) hij)
    | cast i =>
        cases j using Fin.lastCases with
        | last =>
            have hi := (Finset.mem_filter.mp (pastGrid.orderIsoOfFin rfl i).2).2.2
            rw [hLast]
            have hi' : pastTimes i.castSucc < t := by
              rw [hPastCast]
              exact_mod_cast hi
            exact NNReal.coe_lt_coe.mpr hi'
        | cast j =>
            have hij' : i < j := by
              apply Fin.lt_def.mpr
              have hv := Fin.lt_def.mp hij
              simpa using hv
            have hij'' := (pastGrid.orderIsoOfFin rfl).strictMono hij'
            rw [hPastCast, hPastCast]
            exact_mod_cast hij''
  have hOffsetsPos : ∀ i, 0 < (offsets i : ℝ) := by
    intro i
    exact (Finset.mem_filter.mp (futureGrid.orderIsoOfFin rfl i).2).2
  have hOffsetsMono : StrictMono offsets := by
    intro i j hij
    simpa [offsets] using (futureGrid.orderIsoOfFin rfl).strictMono hij
  have hFutureMono : StrictMono futureTimes := by
    intro i j hij
    have hq := hOffsetsMono hij
    have hqReal : (offsets i : ℝ) < offsets j := by exact_mod_cast hq
    have hqNN : (offsets i : ℝ).toNNReal < (offsets j : ℝ).toNNReal := by
      apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ (hOffsetsPos i).le,
        Real.coe_toNNReal _ (hOffsetsPos j).le]
      exact hqReal
    simpa [futureTimes] using add_lt_add_left hqNN t
  have hMonoTotal : StrictMono (Fin.append pastTimes futureTimes) :=
    strictMono_finAppend_of_cross pastTimes futureTimes hPastMono hFutureMono
      (fun i j => lt_of_le_of_lt (hPastBound i) (by
        have hq : 0 < (offsets j : ℝ).toNNReal := by
          apply NNReal.coe_pos.mp
          simpa using hOffsetsPos j
        grind))
  have hOneMono : StrictMono (fun _ : Fin 1 => t) := by
    intro i j hij
    fin_cases i
    fin_cases j
    omega
  have hMonoEndpoint : StrictMono
      (Fin.append (fun _ : Fin 1 => t) futureTimes) :=
    strictMono_finAppend_of_cross _ futureTimes hOneMono hFutureMono
      (fun _ j => by
        have hq : 0 < (offsets j : ℝ).toNNReal := by
          apply NNReal.coe_pos.mp
          simpa using hOffsetsPos j
        grind)
  let pastProject : (Set.Iic t → ℝ) → Fin (k + 1) → ℝ :=
    fun h i => h ⟨pastTimes i, hPastBound i⟩
  let futureProject : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
  let pairProject : ((Set.Iic t → ℝ) × (ℚ → ℝ)) →
      ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) :=
    fun z => (pastProject z.1, futureProject z.2)
  let readPast : (Fin (k + 1) → ℝ) → (∀ i : I, ℝ) := fun x i =>
    if h0 : (i : Set.Iic t) = ⟨0, t.property⟩ then 0
    else if ht' : (i : Set.Iic t) = ⟨t, le_rfl⟩ then x (Fin.last k)
    else
      x (((pastGrid.orderIsoOfFin rfl).symm ⟨i, by
        apply Finset.mem_filter.mpr
        refine ⟨i.property, ?_⟩
        constructor
        · have hi0 : (i : ℝ) ≠ 0 := by
            intro h
            apply h0
            apply Subtype.ext
            exact_mod_cast h
          positivity
        · have hit : (i : ℝ) ≠ t := by
            intro h
            apply ht'
            apply Subtype.ext
            exact_mod_cast h
          have hibound : i ≤ (t : ℝ) := by exact_mod_cast i.val.property
          exact lt_of_le_of_ne hibound hit
      ⟩).castSucc)
  let readFuture : ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) → (∀ j : J, ℝ) :=
    fun z j => if hq : 0 < (j : ℝ) then
      z.2 ((futureGrid.orderIsoOfFin rfl).symm ⟨j, by
        grind⟩)
    else z.1 (Fin.last k)
  let readPair : ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) →
      ((∀ i : I, ℝ) × (∀ j : J, ℝ)) := fun z => (readPast z.1, readFuture z)
  have hPastReadMeas : Measurable readPast := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h0 : (i : Set.Iic t) = ⟨0, t.property⟩
    · simp [readPast, h0]
    · by_cases ht' : (i : Set.Iic t) = ⟨t, le_rfl⟩
      · have ht0 : (⟨t, le_rfl⟩ : Set.Iic t) ≠ ⟨0, t.property⟩ := by
          intro he
          have he' := congrArg Subtype.val he
          exact (ne_of_gt ht) (by exact_mod_cast he')
        simp only [readPast, dite_eq_right h0, dite_eq_left ht']
        fun_prop
      · simp only [readPast, dite_eq_right h0, dite_eq_right ht']
        fun_prop
  have hFutureReadMeas : Measurable readFuture := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hq : 0 < (j : ℝ)
    · simp only [readFuture, dite_eq_left hq]
      fun_prop
    · simp only [readFuture, dite_eq_right hq]
      fun_prop
  have hReadPairMeas : Measurable readPair := by
    exact (hPastReadMeas.comp measurable_fst).prodMk hFutureReadMeas
  have hPastProjectMeas : Measurable pastProject := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  have hFutureProjectMeas : Measurable futureProject := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  have hPairProjectMeas : Measurable pairProject :=
    hPastProjectMeas.comp measurable_fst |>.prodMk
      (hFutureProjectMeas.comp measurable_snd)
  let μhist := P.map (conditionedPositiveHistory t)
  let κhist := conditionedPositiveEndpointFutureKernel t P
  let μpair := μhist ⊗ₘ κhist
  let pathPair : BrownianPath → ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) :=
    fun p => (fun i => -p (pastTimes i), fun i => -p (futureTimes i))
  have hfiniteProjection : μpair.map pairProject = P.map pathPair := by
    simpa [μhist, κhist, pairProject, pastProject, futureProject, pathPair,
      pastTimes, futureTimes] using
      (conditionedPositiveFutureHistory_finite_projection_compProd
        hP t ht pastTimes hPastPos hPastBound hPastMono hLast offsets hOffsetsPos
        hMonoTotal hMonoEndpoint)
  have hReadLeftAE : ∀ᵐ z ∂μpair,
      readPair (pairProject z) =
        (I.restrict z.1, J.restrict z.2) := by
    let hzero : (Set.Iic t → ℝ) → ℝ := (· ⟨0, t.property⟩)
    have hzeroMeas : Measurable hzero :=
      measurable_pi_apply _
    have hzeroAE : ∀ᵐ h ∂μhist, hzero h = 0 := by
      rw [ae_map_iff (measurable_conditionedPositiveHistory t).aemeasurable
        (measurableSet_eq_fun hzeroMeas measurable_const)]
      filter_upwards [hP.2.2.1] with p hp
      change -p 0 = 0
      rw [hp]
      norm_num
    have hzeroPair : ∀ᵐ z ∂μpair, z.1 ⟨0, t.property⟩ = 0 := by
      exact Measure.ae_compProd_of_ae_fst κhist
        (measurableSet_eq_fun (measurable_pi_apply _) measurable_const) hzeroAE
    have hnonposPair : ∀ᵐ z ∂μpair, ∀ q : J, (q : ℝ) ≤ 0 →
        z.2 q = z.1 ⟨t, le_rfl⟩ := by
      apply ae_all_iff.mpr
      intro q
      by_cases hq : (q : ℝ) ≤ 0
      · have hqae := conditionedPositiveEndpointFutureKernel_nonpos_coordinate_ae
          (ν := ν) (P := P) t (q : ℚ) hq
        filter_upwards [hqae] with z hz
        intro _
        exact hz
      · exact Filter.Eventually.of_forall fun z hq' => False.elim (hq hq')
    filter_upwards [hzeroPair, hnonposPair] with z hz0 hzq
    apply Prod.ext
    · funext i
      by_cases hi0 : (i : Set.Iic t) = ⟨0, t.property⟩
      · simp [readPair, readPast, hi0, hz0]
      · by_cases hit : (i : Set.Iic t) = ⟨t, le_rfl⟩
        · have ht0 : (⟨t, le_rfl⟩ : Set.Iic t) ≠ ⟨0, t.property⟩ := by
            intro he
            have he' := congrArg Subtype.val he
            exact (ne_of_gt ht) (by exact_mod_cast he')
          have hpoint :
              (⟨pastTimes (Fin.last k), hPastBound _⟩ : Set.Iic t) =
                ⟨t, le_rfl⟩ := by
            apply Subtype.ext
            exact_mod_cast hLast
          simp only [readPair, readPast, dite_eq_right hi0, dite_eq_left hit, pairProject, pastProject]
          simp_all
        · have hiGrid : (i : Set.Iic t) ∈ pastGrid := by
            apply Finset.mem_filter.mpr
            refine ⟨i.property, ?_⟩
            constructor
            · have hi : (i : ℝ) ≠ 0 := by
                intro h
                apply hi0
                apply Subtype.ext
                exact_mod_cast h
              positivity
            · have hi : (i : ℝ) ≠ t := by
                intro h
                apply hit
                apply Subtype.ext
                exact_mod_cast h
              have hibound : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast i.val.property
              exact lt_of_le_of_ne hibound hi
          let j : Fin k := (pastGrid.orderIsoOfFin rfl).symm ⟨i, hiGrid⟩
          have hj : pastGrid.orderIsoOfFin rfl j = ⟨i, hiGrid⟩ :=
            (pastGrid.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiGrid⟩
          have htime : pastTimes j.castSucc = i.val.val := by
            rw [hPastCast]
            exact congrArg (fun x => x.val.val) hj
          have hidx :
              pastGrid.orderEmbOfFin rfl j = i := by
            exact congrArg Subtype.val hj
          simp [readPair, readPast, dite_eq_right hi0, dite_eq_right hit, pairProject, pastProject,
            j, htime]
    · funext j
      by_cases hq : 0 < (j : ℝ)
      · have hjGrid : (j : ℚ) ∈ futureGrid :=
          Finset.mem_filter.mpr ⟨j.property, hq⟩
        let i : Fin n := (futureGrid.orderIsoOfFin rfl).symm ⟨j, hjGrid⟩
        have hi : futureGrid.orderIsoOfFin rfl i = ⟨j, hjGrid⟩ :=
          (futureGrid.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjGrid⟩
        have hoff : offsets i = j := congrArg Subtype.val hi
        have hq' : 0 < (j : ℝ) := hq
        simp only [readPair, readFuture, dite_eq_left hq']
        simp [pairProject, futureProject, i, hoff]
      · have hz := hzq j (le_of_not_gt hq)
        have hq' : ¬ 0 < (j : ℝ) := hq
        simp only [readPair, readFuture, dite_eq_right hq']
        simp [pairProject, pastProject, hLast, hz]
  have hReadRightAE : ∀ᵐ p ∂P,
      readPair (pathPair p) =
        (I.restrict (conditionedPositiveHistory t p),
          J.restrict (conditionedPositiveFutureRationalEvals t p)) := by
    filter_upwards [hP.2.2.1] with p hp0
    apply Prod.ext
    · funext i
      by_cases hi0 : (i : Set.Iic t) = ⟨0, t.property⟩
      · simp [readPair, readPast, pathPair, hi0, hp0, conditionedPositiveHistory,
          conditionedPositiveProcessValue]
      · by_cases hit : (i : Set.Iic t) = ⟨t, le_rfl⟩
        · have ht0 : (⟨t, le_rfl⟩ : Set.Iic t) ≠ ⟨0, t.property⟩ := by
            intro he
            have he' := congrArg Subtype.val he
            exact (ne_of_gt ht) (by exact_mod_cast he')
          simp [readPair, readPast, pathPair, hit, ht0, hLast,
            conditionedPositiveHistory, conditionedPositiveProcessValue]
        · have hiGrid : (i : Set.Iic t) ∈ pastGrid := by
            apply Finset.mem_filter.mpr
            refine ⟨i.property, ?_⟩
            constructor
            · have hi : (i : ℝ) ≠ 0 := by
                intro h
                apply hi0
                apply Subtype.ext
                exact_mod_cast h
              positivity
            · have hi : (i : ℝ) ≠ t := by
                intro h
                apply hit
                apply Subtype.ext
                exact_mod_cast h
              have hibound : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast i.val.property
              exact lt_of_le_of_ne hibound hi
          let j : Fin k := (pastGrid.orderIsoOfFin rfl).symm ⟨i, hiGrid⟩
          have hj : pastGrid.orderIsoOfFin rfl j = ⟨i, hiGrid⟩ :=
            (pastGrid.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiGrid⟩
          have htime : pastTimes j.castSucc = i.val.val := by
            simpa only [pastTimes, Fin.lastCases_castSucc] using
              congrArg (fun x => x.val.val) hj
          have hidxSymm :
              pastGrid.orderEmbOfFin rfl
                ((pastGrid.orderIsoOfFin rfl).symm ⟨i, hiGrid⟩) = i := by
            exact congrArg Subtype.val
              ((pastGrid.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiGrid⟩)
          simp [readPair, readPast, pathPair, hi0, hit,             hidxSymm, pastTimes, Fin.lastCases_castSucc, conditionedPositiveHistory,
            conditionedPositiveProcessValue]
    · funext j
      by_cases hq : 0 < (j : ℝ)
      · have hjGrid : (j : ℚ) ∈ futureGrid :=
          Finset.mem_filter.mpr ⟨j.property, hq⟩
        let i : Fin n := (futureGrid.orderIsoOfFin rfl).symm ⟨j, hjGrid⟩
        have hi : futureGrid.orderIsoOfFin rfl i = ⟨j, hjGrid⟩ :=
          (futureGrid.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjGrid⟩
        have hoff : offsets i = j := congrArg Subtype.val hi
        let qtime : ℝ≥0 := (j : ℝ).toNNReal
        have hreal : (offsets i : ℝ) = j := by exact_mod_cast hoff
        have hoffTime : (offsets i : ℝ).toNNReal = qtime := by
          apply Subtype.ext
          simp [Real.coe_toNNReal', qtime, hreal]
        have hqTime :
            ⟨max j 0, le_max_right _ _⟩ = qtime := by
          apply Subtype.ext
          simp [Real.coe_toNNReal', qtime]
        simp only [readPair, readFuture, dite_eq_left hq]
        let s : ℝ≥0 := ⟨max j 0, le_max_right _ _⟩
        change -p (futureTimes i) = -p (t + s)
        simp [futureTimes, hoffTime]
        rw [← hqTime]
      · have hq0 : (j : ℝ) ≤ 0 := le_of_not_gt hq
        simp only [readPair, readFuture, dite_eq_right hq]
        let s : ℝ≥0 := ⟨max j 0, le_max_right _ _⟩
        change -p (pastTimes (Fin.last k)) = -p (t + s)
        rw [hLast, show s = 0 by
          apply Subtype.ext
          simp [s, max_eq_right hq0], add_zero]
  have hmapEventLeft :
      μpair (cylinder I S ×ˢ cylinder J T) =
        (μpair.map pairProject).map readPair (S ×ˢ T) := by
    rw [Measure.map_map hReadPairMeas hPairProjectMeas,
      Measure.map_apply (hReadPairMeas.comp hPairProjectMeas)
        (MeasurableSet.prod hS hT)]
    apply (measure_congr ?_).symm
    filter_upwards [hReadLeftAE] with z hz
    simp [MeasureTheory.cylinder, hz]
  have hfiniteRead := congrArg (fun μ => μ.map readPair) hfiniteProjection
  trans (P.map pathPair).map readPair (S ×ˢ T)
  · have hOriginalMeas : Measurable (fun p =>
        (conditionedPositiveHistory t p, conditionedPositiveFutureRationalEvals t p)) := by
      exact (measurable_conditionedPositiveHistory t).prodMk
        (measurable_conditionedPositiveFutureRationalEvals t)
    rw [Measure.map_apply hOriginalMeas (MeasurableSet.prod hS.cylinder hT.cylinder),
      Measure.map_map hReadPairMeas (by fun_prop),
      Measure.map_apply (hReadPairMeas.comp (by fun_prop)) (MeasurableSet.prod hS hT)]
    exact measure_congr (by
      filter_upwards [hReadRightAE] with p hp
      simp [MeasureTheory.cylinder, hp])
  exact hfiniteRead.symm ▸ hmapEventLeft.symm

/-- The complete rational future conditioned on the path history through deterministic time `t`
depends on that history only through its endpoint. -/
theorem conditionedPositiveFutureHistoryKernel_ae_eq_endpoint
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) :
    conditionedPositiveFutureHistoryKernel t P =ᵐ[P.map (conditionedPositiveHistory t)]
      conditionedPositiveEndpointFutureKernel t P := by
  apply conditionedPositiveFutureHistoryKernel_ae_eq_endpoint_of_cylinder_rectangles
  intro s hs u hu
  exact conditionedPositiveFutureHistoryKernel_cylinder_rectangles hP t ht s hs u hu

/-- Conditional expectation of any integrable rational-future functional given the complete
history through `t` is its endpoint-kernel integral. -/
theorem conditionedPositiveHistory_condExp_rationalFuture
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t)
    (G : (ℚ → ℝ) → ℝ) (hG : StronglyMeasurable G)
    (hGint : Integrable (fun p => G (conditionedPositiveFutureRationalEvals t p)) P) :
    P[fun p => G (conditionedPositiveFutureRationalEvals t p) |
        conditionedPositiveNaturalFiltration t] =ᵐ[P]
      fun p => ∫ y, G y ∂conditionedPositiveEndpointFutureKernel t P
        (conditionedPositiveHistory t p) := by
  have hcond := conditionedPositiveFutureHistoryKernel_condExp_of_ae_eq_endpoint
    t P G hG hGint (by
      have hk' := Filter.Eventually.filter_mono
        (P.tendsto_ae_map (measurable_conditionedPositiveHistory t).aemeasurable) (conditionedPositiveFutureHistoryKernel_ae_eq_endpoint hP t ht)
      filter_upwards [hk'] with p hp
      simpa [conditionedPositiveEndpointFutureKernel,
        Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
        conditionedPositiveHistory_current] using hp)
  filter_upwards [hcond] with p hp
  simpa [conditionedPositiveEndpointFutureKernel,
    Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
    conditionedPositiveHistory_current] using hp

end DOZZ.Proofs

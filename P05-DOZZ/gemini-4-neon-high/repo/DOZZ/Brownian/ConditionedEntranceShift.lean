/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedEntranceProbability
public import DOZZ.Brownian.ConditionedKernelCDFOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Drift shift bound for the conditioned entrance quantiles -/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

private noncomputable def entranceShape (ν y : ℝ) : ℝ :=
  if ν = 0 then y ^ 2 else y * Real.sinh (ν * y) / ν

private noncomputable def entranceScore (ν y : ℝ) : ℝ :=
  if ν = 0 then 2 / y else 1 / y + conditionedKernelScore ν y

private lemma entranceShape_pos {ν y : ℝ} (hν : 0 ≤ ν) (hy : 0 < y) : 0 < entranceShape ν y := by
  by_cases h : ν = 0
  · simp [entranceShape, h, sq_pos_of_pos hy]
  · have hνp : 0 < ν := lt_of_le_of_ne hν (Ne.symm h)
    simp only [entranceShape, h, ite_false]
    exact div_pos (mul_pos hy (Real.sinh_pos_iff.2 (mul_pos hνp hy))) hνp

private lemma hasDerivAt_entranceShape {ν y : ℝ} (hν : 0 ≤ ν) (hy : 0 < y) :
    HasDerivAt (entranceShape ν) (entranceShape ν y * entranceScore ν y) y := by
  by_cases h : ν = 0
  · subst h
    convert (hasDerivAt_id y).pow 2 using 1
    · funext z; simp [entranceShape]
    · simp [entranceShape, entranceScore]; field_simp [hy.ne']
  · have hνp : 0 < ν := lt_of_le_of_ne hν (Ne.symm h)
    have hsinh := (Real.hasDerivAt_sinh (ν * y)).comp y (by convert (hasDerivAt_id y).const_mul ν using 1; simp)
    convert ((hasDerivAt_id y).mul hsinh).div_const ν using 1
    · funext z; simp [entranceShape, h]
    · simp only [entranceShape, entranceScore, h, ite_false, conditionedKernelScore, Function.comp_apply, id_eq]
      field_simp [hνp.ne', hy.ne', (Real.sinh_pos_iff.2 (mul_pos hνp hy)).ne']

private lemma entranceDensity_eq_shape {ν t y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity ν t y =
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * entranceShape ν y *
        Real.exp (-(y ^ 2) / (2 * t) - ν ^ 2 * t / 2) := by
  by_cases h : ν = 0
  · subst h
    simp only [conditionedPositiveEntranceDensity, le_rfl, ht, hy, and_self, ite_true, entranceShape,
      Real.rpow_neg ht.le]
    field_simp [(Real.rpow_pos_of_pos ht (3 / 2 : ℝ)).ne']; simp; ring
  · simp [conditionedPositiveEntranceDensity, entranceShape, hν, ht, hy, h]

/-- The upper common-uniform drift bound for the conditioned entrance law. -/
theorem conditionedPositiveEntranceQuantile_drift_add
    {a b t u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t)
    (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure b t)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure a t)) u + (b - a) * t := by
  have hb : 0 ≤ b := ha.trans hab
  set d := (b - a) * t
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.2 hab) ht.le
  have hdt : d / t = b - a := by dsimp [d]; field_simp [ht.ne']
  have hzero : ∀ {ν} (hν : 0 ≤ ν) {y : ℝ}, y ≤ 0 → conditionedPositiveEntranceDensity ν t y = 0 :=
    fun {_} hν {_} hy => by simp [conditionedPositiveEntranceDensity, hν, ht, not_lt.2 hy]
  have hnn : ∀ {ν} (hν : 0 ≤ ν) (y : ℝ), 0 ≤ conditionedPositiveEntranceDensity ν t y := fun hν y => by
    by_cases hy : 0 < y
    · rw [entranceDensity_eq_shape hν ht hy]; have := entranceShape_pos hν hy; positivity
    · rw [hzero hν (le_of_not_gt hy)]
  have he : MeasurableEmbedding (fun y : ℝ => y + d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap : (volume : Measure ℝ).map (fun y : ℝ => y + d) = volume :=
    Measure.IsAddRightInvariant.map_add_right_eq_self d
  have hg : Integrable (fun y => conditionedPositiveEntranceDensity b t (y + d)) volume :=
    he.integrable_map_iff (g := conditionedPositiveEntranceDensity b t) |>.1
      (by rw [hmap]; exact integrable_conditionedPositiveEntranceDensity hb ht)
  have hunitg : (∫ y, conditionedPositiveEntranceDensity b t (y + d)) = 1 := by
    have h := he.integral_map (μ := (volume : Measure ℝ)) (conditionedPositiveEntranceDensity b t)
    rw [hmap] at h; rw [← h]; exact conditionedPositiveEntranceDensity_integral_eq_one hb ht
  have hmpos : 0 < ∫ y in Set.Ioi 0, conditionedPositiveEntranceDensity b t (y + d) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y => hnn hb (y + d)) hg.integrableOn]
    refine lt_of_lt_of_le (by rw [Real.volume_Ioc]; simp : (0 : ℝ≥0∞) < volume (Set.Ioc (1 : ℝ) 2))
      (measure_mono fun y hy => ⟨by
        have hy0 : 0 < y := lt_trans zero_lt_one hy.1
        rw [Function.mem_support, entranceDensity_eq_shape hb ht (by linarith)]
        have := entranceShape_pos hb (show 0 < y + d by linarith); positivity, lt_trans zero_lt_one hy.1⟩)
  have hmle : (∫ y in Set.Ioi 0, conditionedPositiveEntranceDensity b t (y + d)) ≤ 1 := by
    have hsplit := integral_add_compl (μ := (volume : Measure ℝ)) (s := Set.Ioi 0) measurableSet_Ioi hg
    rw [Set.compl_Ioi, hunitg] at hsplit
    linarith [setIntegral_nonneg (μ := (volume : Measure ℝ)) (s := Set.Iic 0) measurableSet_Iic fun y _ => hnn hb (y + d)]
  let r : ℝ → ℝ := fun y => Real.exp ((a ^ 2 - b ^ 2) * t / 2) *
    (Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) * (entranceShape b (y + d) / entranceShape a y))
  have hr_deriv : ∀ y, 0 < y → HasDerivAt r
      (r y * (-(d / t) + entranceScore b (y + d) - entranceScore a y)) y := fun y hy => by
    have hlin : HasDerivAt (fun z : ℝ => -(d / t) * z - d ^ 2 / (2 * t)) (-(d / t)) y := by
      convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp
    have hshB : HasDerivAt (fun z : ℝ => entranceShape b (z + d))
        (entranceShape b (y + d) * entranceScore b (y + d)) y := by
      have harg : HasDerivAt (fun z : ℝ => z + d) 1 y := by simpa using (hasDerivAt_id y).add_const d
      convert (hasDerivAt_entranceShape hb (show 0 < y + d by linarith)).comp y harg using 1
      · funext z; simp
      · ring
    have hq := hshB.div (hasDerivAt_entranceShape ha hy) (entranceShape_pos ha hy).ne'
    convert (((Real.hasDerivAt_exp _).comp y hlin).mul hq).const_mul (Real.exp ((a ^ 2 - b ^ 2) * t / 2)) using 1
    · funext z; simp [r]
    · dsimp only [r, Function.comp_apply, Pi.div_apply]; field_simp [(entranceShape_pos ha hy).ne']; ring
  have hr_anti : AntitoneOn r (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun y hy => (hr_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hr_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => by
        have hy0 : 0 < y := interior_subset hy
        rw [(hr_deriv y hy0).deriv]
        have hst : entranceScore b (y + d) ≤ entranceScore b y := by
          by_cases hb0 : b = 0
          · simp only [entranceScore, hb0, ite_true]
            exact div_le_div_of_nonneg_left zero_le_two hy0 (by linarith)
          · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            simp only [entranceScore, hb0, ite_false]
            exact add_le_add (one_div_le_one_div_of_le hy0 (by linarith))
              ((conditionedKernelScore_strictAntiOn_state hbp).antitoneOn hy0 (show 0 < y + d by linarith) (by linarith))
        have hpar : entranceScore b y - entranceScore a y ≤ b - a := by
          by_cases ha0 : a = 0
          · subst ha0
            by_cases hb0 : b = 0
            · simp [entranceScore, hb0]
            · simp only [entranceScore, hb0, ite_false, ite_true]
              rw [show 1 / y + conditionedKernelScore b y - 2 / y = conditionedKernelScore b y - 1 / y by ring]
              linarith [(conditionedKernelScore_zero_increment_bounds (lt_of_le_of_ne hb (Ne.symm hb0)) hy0).2]
          · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hb0 : b ≠ 0 := (hap.trans_le hab).ne'
            simp only [entranceScore, ha0, hb0, ite_false]
            linarith [(conditionedKernelScore_increment_bounds hap hy0 hab).2]
        have hr0 : 0 ≤ r y := by
          dsimp [r]; have := entranceShape_pos hb (show 0 < y + d by linarith)
          have := entranceShape_pos ha hy0; positivity
        exact mul_nonpos_of_nonneg_of_nonpos hr0 (by rw [hdt]; linarith)
  have hcdf : ∀ z, (∫ y in Set.Iic z, conditionedPositiveEntranceDensity a t y) ≤
      ∫ y in Set.Iic z, conditionedPositiveEntranceDensity b t (y + d) := fun z =>
    integral_Iic_ge_of_shiftedAntitoneDensityRatio (r := r)
      (integrable_conditionedPositiveEntranceDensity ha ht) hg (fun y => hnn hb (y + d))
      (fun y hy => hzero ha hy)
      (conditionedPositiveEntranceDensity_integral_eq_one ha ht) hunitg hmpos hmle rfl
      (fun y hy => by
        rw [entranceDensity_eq_shape hb ht (show 0 < y + d by linarith), entranceDensity_eq_shape ha ht hy,
          show Real.exp (-(y + d) ^ 2 / (2 * t) - b ^ 2 * t / 2) =
            Real.exp ((a ^ 2 - b ^ 2) * t / 2) * Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
              Real.exp (-y ^ 2 / (2 * t) - a ^ 2 * t / 2) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [d]; field_simp [ht.ne']; ring]
        dsimp [r]; field_simp [(entranceShape_pos ha hy).ne'])
      (fun y hy => by
        dsimp [r]; have := entranceShape_pos hb (show 0 < y + d by linarith)
        have := entranceShape_pos ha hy; positivity) hr_anti z
  have : IsProbabilityMeasure (conditionedPositiveEntranceMeasure a t) :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure a t ha ht
  have : IsProbabilityMeasure (conditionedPositiveEntranceMeasure b t) :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure b t hb ht
  have hne : {z | u ≤ ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure a t) z}.Nonempty := by
    obtain ⟨c, hc⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop _).eventually (Ioi_mem_nhds hu1))
    exact ⟨c, (hc c le_rfl).le⟩
  have hbdd : BddBelow {w | u ≤ ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure b t) w} :=
    ⟨0, fun w hw => by
      by_contra hlt
      have hz : ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure b t) w = 0 := by
        rw [conditionedPositiveEntranceMeasure_cdf_eq_integral hb ht,
          setIntegral_congr_fun measurableSet_Iic fun y hy => hzero hb (hy.trans (le_of_not_ge hlt))]
        simp
      linarith [show u ≤ _ from hw]⟩
  have hsub : cdfGeneralizedQuantile (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure b t)) u - d ≤
      cdfGeneralizedQuantile (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure a t)) u :=
    le_csInf hne fun z hz => sub_le_iff_le_add.2 <| csInf_le hbdd <| by
      change u ≤ ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure b t) (z + d)
      rw [conditionedPositiveEntranceMeasure_cdf_eq_integral hb ht]
      have hsh : (∫ y in Set.Iic (z + d), conditionedPositiveEntranceDensity b t y) =
          ∫ y in Set.Iic z, conditionedPositiveEntranceDensity b t (y + d) := by
        have h := he.setIntegral_map (μ := (volume : Measure ℝ)) (conditionedPositiveEntranceDensity b t) (Set.Iic (z + d))
        rw [hmap, show (fun x : ℝ => x + d) ⁻¹' Set.Iic (z + d) = Set.Iic z by ext; simp] at h
        exact h
      rw [hsh]
      exact (show u ≤ _ from hz).trans <| by
        rw [conditionedPositiveEntranceMeasure_cdf_eq_integral ha ht]; exact hcdf z
  linarith

end DOZZ.Proofs

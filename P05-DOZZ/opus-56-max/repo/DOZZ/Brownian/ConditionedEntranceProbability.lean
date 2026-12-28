module

public import DOZZ.Brownian.ConditionedKernelProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.L2Space
import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DOZZ.Brownian.ReflectionExponentBounds

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {ν ν' t u y : ℝ} (hν : 0 ≤ ν) {z : ℝ} (hνν' : ν ≤ ν') (ht : 0 < t) (hu : 0 < u)
  (hy : 0 < y) (hu1 : u < 1)

include ht

theorem entrance_density_coefficient (hν : 0 < ν) :
    2 / (Real.sqrt (2 * Real.pi * t) * (ν * t)) =
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) / ν := by
  rw [show Real.sqrt _ = Real.sqrt (2 * Real.pi) * Real.sqrt t by
      rw [show 2 * Real.pi * t =  2 * Real.pi  * t by ring,
        Real.sqrt_mul (by positivity)], Real.rpow_neg (le_of_lt ht), show t ^ (3 / 2 : ℝ) = t * Real.sqrt t by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]]
  have hroot : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  grind

theorem brownianHeatDensity_eq_gaussianPDFReal :
    brownianHeatDensity t =
      gaussianPDFReal 0 ⟨t, le_of_lt ht⟩ := by
  funext x
  let v : ℝ≥0 := ⟨t, le_of_lt ht⟩
  have hv : v = t := rfl
  have hpdf : gaussianPDFReal 0 v x =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (- x ^ 2  / (2 * t)) := by
    rw [gaussianPDFReal_def]
    grind
  simp only [brownianHeatDensity, ite_eq_left ht]
  grind

theorem integrable_sq_mul_brownianHeatDensity :
    Integrable (fun x  => x ^ 2 * brownianHeatDensity t x) volume := by
  let v : ℝ≥0 := ⟨t, le_of_lt ht⟩
  have hv : v ≠ 0 := ne_of_gt  ht 
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hmul := (integrable_withDensity_iff (measurable_gaussianPDF ..) (by
      filter_upwards [] with x
      simp [gaussianPDF])).mp (by
      rw [← gaussianReal_of_var_ne_zero 0 hv]
      assumption)
  apply hmul.congr
  filter_upwards [] with x
  rw [toReal_gaussianPDF, ← brownianHeatDensity_eq_gaussianPDFReal ht]

include hy

/-- At positive drift, the entrance density is the zero-drift BES(3) transition kernel started at
the deterministic state `ν*t`. This is the scalar entrance identity from the norm construction. -/
theorem conditionedPositiveEntranceDensity_eq_zeroDriftTransition (hν : 0 < ν) :
    conditionedPositiveEntranceDensity ν t y =
      conditionedPositiveTransitionDensity 0 t (ν * t) y := by
  rw [show conditionedPositiveTransitionDensity .. =
       y / (ν * t)  *
        (brownianHeatDensity .. - brownianHeatDensity t (y + ν * t)) by
      simp [conditionedPositiveTransitionDensity, conditionedH, ht, mul_pos hν ht, hy]
      ring, show brownianHeatDensity .. -
      brownianHeatDensity .. =
        Real.exp (- y ^ 2  / (2 * t) - ν ^ 2 * t / 2) *
          (2 * Real.sinh (ν * y) / Real.sqrt (2 * Real.pi * t)) by
      rw [brownianHeatDensity_sub_factor ht]
      grind, conditionedPositiveEntranceDensity]
  simp only [hν.le, ht, hy, and_self, ite_true, hν.ne']
  let G  := y * Real.sinh (ν * y) *
    Real.exp (- y ^ 2  / (2 * t) - ν ^ 2 * t / 2)
  exact ((show Real.sqrt _ * t ^ (-(3 / 2 : ℝ)) *
      (y * Real.sinh _ / ν) *
        Real.exp _ =
       Real.sqrt _ * t ^ (-(3 / 2 : ℝ)) / ν  * G by ring).trans (by rw [entrance_density_coefficient ht hν])).trans (show y / (ν * t) *
      (Real.exp _ *
        (2 * Real.sinh _ / Real.sqrt _)) =
       2 / (Real.sqrt _ * (ν * t))  * G by ring).symm

/-- At zero drift the entrance density is the normalized Maxwell density. -/
theorem conditionedPositiveEntranceDensity_zero_eq_heat :
    conditionedPositiveEntranceDensity 0 t y =
       2 / t  * y ^ 2 * brownianHeatDensity t y := by
  have hcoef := entrance_density_coefficient (ν := 1) (t := t) ht (by norm_num)
  rw [conditionedPositiveEntranceDensity]
  simp only [le_rfl, ht, hy, and_self, ite_true]
  have hL : Real.sqrt (2 / Real.pi) * y ^ 2 / t ^ (3 / 2 : ℝ) *
      Real.exp (- y ^ 2  / (2 * t)) =
       Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ))  *
        (y ^ 2 * Real.exp (- y ^ 2  / (2 * t))) := by
    grind [Real.rpow_neg]
  have hR :  2 / t  * y ^ 2 * brownianHeatDensity t y =
       2 / (t * Real.sqrt (2 * Real.pi * t))  *
        (y ^ 2 * Real.exp (- y ^ 2  / (2 * t))) := by
    rw [brownianHeatDensity, ite_eq_left ht]
    ring
  grind

omit hy

include hν

theorem conditionedPositiveEntranceDensity_eq_zero_of_nonpos (hy : y ≤ 0) :
    conditionedPositiveEntranceDensity ν t y = 0 := by
  grind [conditionedPositiveEntranceDensity]

omit ht hν in
theorem conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (y : ℝ) :
    conditionedPositiveEntranceDensity ν t y =
      conditionedPositiveTransitionDensity 0 t (ν * t) y := by
  by_cases hy : 0 < y
  · exact conditionedPositiveEntranceDensity_eq_zeroDriftTransition ht hy hν
  · have hy'  := le_of_not_gt hy
    rw [conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν.le ht hy']
    exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos
          (by norm_num) ht
      (by positivity) hy' |>.symm

/-- The entrance density is integrable on the real line for every nonnegative drift and positive
time. For positive drift it is a BES(3) transition density; at zero drift it is the Maxwell
density controlled by the Gaussian second moment. -/
theorem integrable_conditionedPositiveEntranceDensity :
    Integrable (conditionedPositiveEntranceDensity ν t) volume := by
  by_cases hνzero : ν = 0
  · subst ν
    let f (y : ℝ) := 2 / t  * (y ^ 2 * brownianHeatDensity t y)
    apply ((show Integrable f volume by
        exact (integrable_sq_mul_brownianHeatDensity ht).const_mul _).indicator measurableSet_Ioi).congr
    filter_upwards [] with y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), conditionedPositiveEntranceDensity_zero_eq_heat ht hy]
      ring
    grind [Set.indicator_of_notMem, conditionedPositiveEntranceDensity_eq_zero_of_nonpos]
  · exact (integrable_conditionedPositiveTransitionDensity
   (by norm_num) ht (by positivity)).congr (Eventually.of_forall fun y =>
      (conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all (lt_of_le_of_ne hν (Ne.symm hνzero)) ht y).symm)

/-- The explicit entrance density has unit mass, including its Maxwell endpoint at zero drift. -/
theorem conditionedPositiveEntranceDensity_integral_eq_one :
    ∫ y , conditionedPositiveEntranceDensity ν t y = 1 := by
  by_cases hνzero : ν = 0
  · subst ν
    have hIoi : ∫ y in Set.Ioi 0, conditionedPositiveEntranceDensity 0 t y = 1 := by
      calc
        _ =
            ∫ y in Set.Ioi 0,  2 / t  * (y ^ 2 * brownianHeatDensity t y) := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro y hy
              grind [conditionedPositiveEntranceDensity_zero_eq_heat]
        _ =  2 / t  * ∫ y in Set.Ioi 0, y ^ 2 * brownianHeatDensity t y := by
              rw [integral_const_mul]
        _ = 1 := by
              rw [show ∫ x in Set.Ioi 0, x ^ 2 * brownianHeatDensity t x = t / 2 by
                  let f (x : ℝ) := x ^ 2 * brownianHeatDensity t x
                  have hreflect : ∫ x in Set.Ioi 0, f x = ∫ x in Set.Iic 0, f x := by
                    calc
                      _ = ∫ x in Set.Ioi 0, f (-x) := by
                        simp [f, brownianHeatDensity]
                      _ = _ := by
                        simp
                  have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
                    (f := f) (s := Set.Iic 0) measurableSet_Iic (integrable_sq_mul_brownianHeatDensity ht)
                  have hsum : (∫ x in Set.Iic 0, f x) + ∫ x in Set.Ioi 0, f x = t := by
                    rw [show ∫ x , x ^ 2 * brownianHeatDensity .. = t by
                        let v : ℝ≥0 := ⟨t, le_of_lt ht⟩
                        have hmoment : ∫ x , x ^ 2 ∂gaussianReal 0 v = t := by
                          have hvariance := variance_eq_integral
                            (μ := gaussianReal 0 v) (measurable_id'.aemeasurable : AEMeasurable id _)
                          rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hvariance
                          norm_num [v] at hvariance ⊢
                          exact hvariance.symm
                        have hmoment' : ∫ x , x ^ 2 ∂ volume.withDensity (gaussianPDF 0 v)  = t := by
                          rw [← gaussianReal_of_var_ne_zero 0 (ne_of_gt  ht )]
                          assumption
                        rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by
                            simp [gaussianPDF]) _] at hmoment'
                        have hEq :  ∫ x , (gaussianPDF 0 v x).toReal • x ^ 2  =
                            ∫ x , x ^ 2 * brownianHeatDensity t x := by
                          apply integral_congr_ae
                          filter_upwards [] with x
                          rw [smul_eq_mul, toReal_gaussianPDF, ← brownianHeatDensity_eq_gaussianPDFReal ht]
                          ring
                        grind] at hsplit
                    simp_all
                  grind]
              field_simp
    have hIic : ∫ y in Set.Iic 0, conditionedPositiveEntranceDensity 0 t y = 0 := by
      calc
        _ =
            ∫ y in Set.Iic 0, (fun _ : ℝ => (0 : ℝ)) y := by
              apply setIntegral_congr_fun measurableSet_Iic
              intro y hy
              apply conditionedPositiveEntranceDensity_eq_zero_of_nonpos <;> assumption
        _ = 0 := by simp
    have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
      (f := conditionedPositiveEntranceDensity 0 t) (s := Set.Iic 0)
      measurableSet_Iic (integrable_conditionedPositiveEntranceDensity (ν := 0) (by norm_num) ht)
    simp_all
  · have hEq := conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all (lt_of_le_of_ne hν (Ne.symm hνzero)) ht
    calc
      _ =
          ∫ y , conditionedPositiveTransitionDensity 0 t (ν * t) y := by
            grind
      _ = 1 := conditionedPositiveTransitionDensity_integral_eq_one (by norm_num) ht (by positivity)

omit ht hν in
/-- The probability measure of the explicit conditioned entrance density. -/
def conditionedPositiveEntranceMeasure (ν t : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (conditionedPositiveEntranceDensity ν t y))

theorem isProbabilityMeasure_conditionedPositiveEntranceMeasure :
    IsProbabilityMeasure (conditionedPositiveEntranceMeasure ν t) := by
  rw [isProbabilityMeasure_iff, conditionedPositiveEntranceMeasure,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_conditionedPositiveEntranceDensity hν ht) (ae_of_all _ fun y => by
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
                                                                                                                    assumption
                                                                                                                · rw [conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all (lt_of_le_of_ne hν (Ne.symm hνzero)) ht]
                                                                                                                  apply conditionedPositiveTransitionDensity_nonneg <;> positivity),
    conditionedPositiveEntranceDensity_integral_eq_one hν ht]
  norm_num

/-- The CDF of the entrance probability measure is the integral of the explicit entrance density. -/
theorem conditionedPositiveEntranceMeasure_cdf_eq_integral :
    ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) z =
      ∫ y in Set.Iic z, conditionedPositiveEntranceDensity ν t y := by
  rw [@ProbabilityTheory.cdf_eq_real
    (conditionedPositiveEntranceMeasure ν t) (isProbabilityMeasure_conditionedPositiveEntranceMeasure hν ht) z, measureReal_def, conditionedPositiveEntranceMeasure,
    withDensity_apply _ measurableSet_Iic, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by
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
                                                 assumption
                                             · rw [conditionedPositiveEntranceDensity_eq_zeroDriftTransition_all (lt_of_le_of_ne hν (Ne.symm hνzero)) ht]
                                               apply conditionedPositiveTransitionDensity_nonneg <;> positivity) (integrable_conditionedPositiveEntranceDensity hν ht).integrableOn.aestronglyMeasurable]

include hy in
theorem conditionedPositiveEntranceDensity_pos :
    0 < conditionedPositiveEntranceDensity ν t y := by
  by_cases hνzero : ν = 0
  · subst ν
    rw [conditionedPositiveEntranceDensity_zero_eq_heat ht hy]
    have hq : 0 < brownianHeatDensity t y := by
      rw [brownianHeatDensity, ite_eq_left ht]
      positivity
    positivity
  · grind [conditionedPositiveEntranceDensity_eq_zeroDriftTransition, conditionedPositiveTransitionDensity_pos, mul_pos]

include hνν' in
/-- Increasing the drift moves the entrance law to the right in lower-tail order. -/
theorem conditionedPositiveEntranceDensity_drift_cdf_le :
     ∫ y in Set.Iic z, conditionedPositiveEntranceDensity ν' t y  ≤
      ∫ y in Set.Iic z, conditionedPositiveEntranceDensity ν t y := by
  have hν'  := hν.trans hνν'
  let r (y : ℝ) := conditionedPositiveEntranceDensity ν' t y /
                     conditionedPositiveEntranceDensity ν t y
  have hfactor y : 0 < y →
      conditionedPositiveEntranceDensity ν' t y = r y *
        conditionedPositiveEntranceDensity ν t y := by
    grind [conditionedPositiveEntranceDensity_pos]
  exact integral_Iic_le_of_monotoneDensityRatio z (integrable_conditionedPositiveEntranceDensity hν ht) (integrable_conditionedPositiveEntranceDensity hν' ht) (by
      grind [conditionedPositiveEntranceDensity_pos, conditionedPositiveEntranceDensity_eq_zero_of_nonpos]) (fun y => conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν ht) (fun y => conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν' ht) (conditionedPositiveEntranceDensity_integral_eq_one hν ht) (conditionedPositiveEntranceDensity_integral_eq_one hν' ht) hfactor (by
      by_cases hνzero : ν = 0
      · subst ν
        by_cases hν'zero : ν' = 0
        · subst ν'
          intro y hy z hz hyz
          have hpy := conditionedPositiveEntranceDensity_pos (ν := 0) (by norm_num) ht
            (hy)
          have hpz := conditionedPositiveEntranceDensity_pos (ν := 0) (by norm_num) ht
            (by exact hz)
          grind
        · have hb := (lt_of_le_of_ne hν' (Ne.symm hν'zero))
          have hratio := conditionedKernelZeroParameterRatio_monotoneOn_state hb
          have hconst : 0 < Real.exp (-ν' ^ 2 * t / 2) := Real.exp_pos _
          have hfactor y (hy : 0 < y) :
              conditionedPositiveEntranceDensity ν' t y /
                conditionedPositiveEntranceDensity 0 t y =
                  Real.exp (-ν' ^ 2 * t / 2) * conditionedKernelZeroParameterRatio ν' y := by
            rw [show conditionedPositiveEntranceDensity .. = Real.exp (-ν' ^ 2 * t / 2) * conditionedKernelZeroParameterRatio ν' y * conditionedPositiveEntranceDensity 0 t y by
                simp [conditionedPositiveEntranceDensity, conditionedKernelZeroParameterRatio,
                  hb.le, ht, hy, hb.ne']
                field_simp
                rw [← Real.exp_add]
                have hpow : t ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) = 1 := by
                  simp [← Real.rpow_add ht]
                grind]
            -- The zero-drift density is the Maxwell density and is strictly positive.
            have hzero : 0 < conditionedPositiveEntranceDensity 0 t y := by
              simp [conditionedPositiveEntranceDensity, ht, hy]
              positivity
            field_simp
          intro y₁ hy₁ y₂ hy₂ hy₁₂
          aesop
      · exact (by
 have ha := (lt_of_le_of_ne hν (Ne.symm hνzero))
 have hb  := lt_of_lt_of_le ha hνν'
 have hratio := conditionedKernelParameterRatio_monotoneOn_state ha hνν'
 have hconst : 0 < ν / ν' * Real.exp (-((ν' ^ 2 - ν ^ 2) * t / 2)) := by
   positivity
 have hfactor y (hy : 0 < y) :
     conditionedPositiveEntranceDensity ν' t y /
       conditionedPositiveEntranceDensity ν t y =
          ν / ν' * Real.exp (-((ν' ^ 2 - ν ^ 2) * t / 2))  *
           conditionedKernelParameterRatio ν ν' y := by
   rw [show conditionedPositiveEntranceDensity ν' t y = (ν / ν' * Real.exp (-((ν' ^ 2 - ν ^ 2) * t / 2))) * conditionedKernelParameterRatio ν ν' y * conditionedPositiveEntranceDensity ν t y by
       have hb  := lt_of_lt_of_le ha hνν'
       simp [conditionedPositiveEntranceDensity, ha.le, hb.le, ht, hy, ha.ne', hb.ne',
         conditionedKernelParameterRatio]
       field_simp
       rw [← Real.exp_add]
       grind]
   have hden : 0 < conditionedPositiveEntranceDensity ν t y := by
       simp only [conditionedPositiveEntranceDensity, ha.le, ht, hy, and_self, ite_true, ha.ne']
       positivity
   field_simp
 intro x hx y hy hxy
 aesop))

theorem conditionedPositiveEntranceMeasure_cdf_eq_zero_of_nonpos (hz : z ≤ 0) :
    ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) z = 0 := by
  rw [conditionedPositiveEntranceMeasure_cdf_eq_integral hν ht, setIntegral_congr_fun measurableSet_Iic
    fun y hy => conditionedPositiveEntranceDensity_eq_zero_of_nonpos hν ht
     (hy.trans hz)]
  simp

include hu hu1

/-- Every common-level quantile of the conditioned entrance law is strictly positive. -/
theorem conditionedPositiveEntranceQuantile_pos :
    0 < cdfGeneralizedQuantile
      (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t)) u := @cdfGeneralizedQuantile_pos_of_cdf_zero_nonpos
                                                                        _ (isProbabilityMeasure_conditionedPositiveEntranceMeasure hν ht) u hu hu1
                                                                        fun z => conditionedPositiveEntranceMeasure_cdf_eq_zero_of_nonpos
                                                                         hν ht

include hνν'

/-- Increasing the drift moves every common-level entrance quantile to the right. -/
theorem conditionedPositiveEntranceQuantile_drift_le :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν' t)) u := cdfGeneralizedQuantile_antitone (by
                                                                             grind [conditionedPositiveEntranceMeasure_cdf_eq_integral, conditionedPositiveEntranceDensity_drift_cdf_le]) (@probability_cdf_superlevel_nonempty _ (isProbabilityMeasure_conditionedPositiveEntranceMeasure (hν.trans hνν') ht) u hu1) (@probability_cdf_superlevel_bddBelow_of_zero _ (isProbabilityMeasure_conditionedPositiveEntranceMeasure hν ht) u hu
                                                                                                                            fun z => conditionedPositiveEntranceMeasure_cdf_eq_zero_of_nonpos hν ht)

end DOZZ.Proofs

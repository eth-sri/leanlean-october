module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory

namespace DOZZ

end DOZZ

section

open MeasureTheory

open Set

open scoped ENNReal Interval

namespace DOZZ

/-- The probability measure on the unit circle centered at the origin. -/
theorem circleMeasure_zero_isProbability : IsProbabilityMeasure (circleMeasure 0 0) := by
  refine ⟨?_⟩
  rw [circleMeasure, neg_zero, Real.exp_zero, Measure.smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply_univ]
  rw [Real.volume_Ioc]
  simp only [sub_zero]
  calc
    ENNReal.ofReal  (2 * Real.pi)⁻¹  * ENNReal.ofReal (2 * Real.pi) =
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * (2 * Real.pi)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
    _ = 1 := by rw [inv_mul_cancel₀ (by positivity)]; norm_num

attribute [instance] circleMeasure_zero_isProbability

/-- Integrating against `circleMeasure 0 0` is the unit circle average. -/
theorem integral_circleMeasure_zero_eq_circleAverage (f : ℂ → ℝ) (hf : Measurable f) :
    ∫ z, f z ∂circleMeasure 0 0 = Real.circleAverage f 0 1 := by
  rw [circleMeasure, integral_smul_measure]
  simp only [neg_zero, Real.exp_zero]
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable, ← intervalIntegral.integral_of_le Real.two_pi_pos.le, ENNReal.toReal_ofReal (by positivity), Real.circleAverage_def]

/-- A circle-integrable measurable function is integrable against `circleMeasure 0 0`. -/
theorem integrable_circleMeasure_of_circleIntegrable {f : ℂ → ℝ}
    (hf : Measurable f) (hcircle : CircleIntegrable f 0 1) :
    Integrable f (circleMeasure 0 0) := by
  rw [circleMeasure, neg_zero, Real.exp_zero]
  exact (show Integrable f _ by
      rw [integrable_map_measure hf.aestronglyMeasurable
        (by fun_prop)]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hcircle).smul_measure (by simp)

/-- The logarithmic kernel has an integrable section against the unit-circle measure, for every
fixed pole, including poles on the circle. -/
theorem integrable_log_norm_sub_circleMeasure (x : ℂ) :
    Integrable (fun y  => Real.log ‖x - y‖) (circleMeasure 0 0) := integrable_circleMeasure_of_circleIntegrable (by fun_prop) (by
                                                                    simpa [norm_sub_rev] using
                                                                       circleIntegrable_log_norm_sub_const (a := x) (c := 0) (r := 1) )

/-- The unit-circle logarithmic potential is `log |x|_+`. -/
theorem integral_log_norm_sub_circleMeasure (x : ℂ) :
    Integrable (fun y  => Real.log ‖x - y‖) (circleMeasure 0 0) ∧
      ∫ y, Real.log ‖x - y‖ ∂circleMeasure 0 0 = Real.log (normPlus x) := ⟨integrable_log_norm_sub_circleMeasure x, ((integral_circleMeasure_zero_eq_circleAverage _ (by fun_prop)).trans (Eq.trans (by
                                                                                                             apply congrArg fun f  => Real.circleAverage f 0 1
                                                                                                             funext y
                                                                                                             rw [norm_sub_rev]) circleAverage_log_norm_sub_const_eq_posLog)).trans (by grind [normPlus, Real.posLog_eq_log_max_one])⟩

/-- The pinning potential is integrable on the unit circle. -/
theorem integrable_log_normPlus_circleMeasure :
    Integrable (fun z  => Real.log (normPlus z)) (circleMeasure 0 0) := integrable_circleMeasure_of_circleIntegrable (Real.measurable_log.comp (by
                                                                         change Measurable fun z : ℂ => max ..
                                                                         fun_prop))
                                                                       (by
      refine (circleIntegrable_congr (c := (0 : ℂ)) (R := (1 : ℝ))
        (f₁ := fun z : ℂ => Real.log _) (f₂ := fun _ : ℂ => 0) ?_).2 ?_
      · intro z hz
        simp [normPlus, show ‖z‖ = 1 by simp_all]
      simp)

/-- The unit-circle average of the pinned covariance kernel vanishes at every pole. -/
theorem integral_gffKernel_circleMeasure (x : ℂ) :
    ∫ z , gffKernel x z ∂circleMeasure 0 0 = 0 := by
  have hconst : Integrable (fun _ : ℂ => Real.log (normPlus x)) (circleMeasure 0 0) :=
    integrable_const _
  have hgroup : (gffKernel x) =
      (fun z => -Real.log ‖x - z‖ +
        (Real.log (normPlus x) + Real.log (normPlus z))) := by
    grind [gffKernel]
  have hsplit :
      ∫ z , -Real.log ‖x - z‖ +
          (Real.log (normPlus x) + Real.log (normPlus z)) ∂circleMeasure 0 0 =
        (∫ z , -Real.log ‖x - z‖ ∂circleMeasure 0 0) +
          ((∫ z , Real.log (normPlus x) ∂circleMeasure 0 0) +
          (∫ z , Real.log (normPlus z) ∂circleMeasure 0 0)) := by
    calc
      _ = (∫ z , -Real.log ‖x - z‖ ∂circleMeasure 0 0) +
            ∫ z , Real.log (normPlus x) + Real.log (normPlus z)
              ∂circleMeasure 0 0 := integral_add (integrable_log_norm_sub_circleMeasure x).neg (hconst.add integrable_log_normPlus_circleMeasure)
      _ = _ := by rw [integral_add hconst integrable_log_normPlus_circleMeasure]
  exact (Eq.trans (by grind) hsplit).trans (by
          rw [integral_neg, (integral_log_norm_sub_circleMeasure x).2,
            show ∫ z , Real.log _ ∂circleMeasure .. = Real.log (normPlus x) by simp, show ∫ z , Real.log _ ∂circleMeasure .. = 0 by
              rw [integral_circleMeasure_zero_eq_circleAverage _ (by
                  change Measurable fun z : ℂ => Real.log (max 1 _)
                  fun_prop)]
              exact Eq.trans (by
                      apply Real.circleAverage_congr_sphere
                      intro z hz
                      simp [normPlus, show ‖z‖ = 1 by simp_all]) (Real.circleAverage_const ..)]
          ring)

/-- The pinned covariance pairs to zero with the equator measure. -/
theorem circleCross_zero (f : TestFn) : circleCross 0 0 f = 0 := by
  simp [circleCross, integral_gffKernel_circleMeasure]

/-- The equator measure has zero self-energy for the pinned kernel. -/
theorem circleSelfEnergy_zero : circleSelfEnergy 0 0 = 0 := by
  simp [circleSelfEnergy, integral_gffKernel_circleMeasure]

/-- At the pinning circle, the energy gap reduces to the test-function covariance. -/
theorem circleEnergyGap_zero (f : TestFn) : circleEnergyGap 0 0 f = gffCov f f := by
  simp [circleEnergyGap, circleCross_zero, circleSelfEnergy_zero]

end DOZZ

end

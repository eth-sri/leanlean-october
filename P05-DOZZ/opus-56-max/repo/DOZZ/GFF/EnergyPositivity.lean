module

public import DOZZ.GFF.RadialEnergy
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma
public import DOZZ.GFF.Potential
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DOZZ

variable (n : ℕ) (z : ℂ)

/-- The radial probability density is nonnegative at positive radii. -/
theorem annularRadiusLaw_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ annularRadiusLaw n r := by
  rw [annularRadiusLaw, annularProbabilityRadial]
  exact mul_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.mpr (annularProfileMass_pos n).le)
      (annularProfile_nonneg ..))

/-- The radial logarithmic potential is uniformly close to the unit-circle potential. -/
theorem abs_annularLogPotential_sub_logmax {t : ℝ} :
    |(∫ r in Ioi 0,
        annularRadiusLaw n r * Real.log (max r t)) - Real.log (max 1 t)| ≤
      2 / (n + 2) := by
  let δ  := 1 / ((n : ℝ) + 2)
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  have hpotInt : Integrable (fun r => annularRadiusLaw n r * Real.log (max r t)) ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
      let extLog (r : ℝ) := Real.log (max r (max t (1 / 2)))
      have hbase : Integrable (fun r => _ * extLog r)
          (volume : _) := ((continuous_annularRadiusLaw n).mul (by
                                     apply (continuous_id.max continuous_const).log
                                     intro r
                                     positivity)).integrable_of_hasCompactSupport (hasCompactSupport_annularRadiusLaw n).mul_right
      have heq :
          (fun r => annularRadiusLaw n r * Real.log (max r t)) =
            (fun r => annularRadiusLaw n r * extLog r) := by
        funext r
        by_cases hrzero : annularRadiusLaw n r = 0
        · grind
        · have hrhalf  :=
            (support_annularRadiusLaw_subset n (by assumption)).1
          grind
      exact (hbase.restrict).congr
        (Filter.Eventually.of_forall fun r => (congrFun heq r).symm)
  have hmassInt := integrable_annularRadiusLawOn n
  let c  := Real.log (max 1 t)
  have hcInt : Integrable (fun r : ℝ => c * _) μ :=
    hmassInt.const_mul c
  have hmass  :=
    integral_annularRadiusLaw n
  have hcIntegral : ∫ r in Ioi (0 : ℝ), c * annularRadiusLaw n r = c := by
    simp [integral_const_mul, hmass]
  have hbound :
      |(∫ r in Ioi (0 : ℝ), annularRadiusLaw n r * Real.log (max r t)) - c| ≤
        2 * δ := by
    rw [← show (∫ r in Ioi _,
        annularRadiusLaw n r * (Real.log _ - c)) =
        (∫ r in Ioi _,
          annularRadiusLaw n r * Real.log _) - c by exact Eq.trans (by field_simp) ((integral_sub hpotInt hcInt).trans (by grind))]
    calc
      _ ≤ ∫ r in Ioi (0 : ℝ), (2 * δ) * annularRadiusLaw n r := abs_integral_le_integral_abs.trans (by
            apply integral_mono_ae (show Integrable
      (fun r : ℝ => annularRadiusLaw .. * (Real.log (max ..) - c)) μ by
                apply (hpotInt.sub hcInt).congr
                filter_upwards with r
                change annularRadiusLaw .. * Real.log _ -
                    c * annularRadiusLaw .. =
                  annularRadiusLaw .. * (Real.log _ - c)
                ring).norm (hmassInt.const_mul _ : Integrable
      _ μ)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            by_cases hzero : annularRadiusLaw n r = 0
            · simp [hzero]
            · have hradial : annularProbabilityRadial n r ≠ 0 := by
                grind [annularRadiusLaw]
              have hnonneg := annularRadiusLaw_nonneg n hr
              have hlog : |Real.log (max r t) - Real.log (max 1 t)| ≤ 2 * δ := by
                  have hδ : 0 ≤ δ := (show 0 < δ by positivity).le
                  have hδhalf : δ ≤ 1 / 2 := (by bound)
                  have hnear : _ ≤ δ := (show |r - 1| < δ by grind [annularProbabilityRadial, annularProfile_radius_bound]).le
                  let a := max r t
                  let b := max 1 t
                  have ha  := lt_of_lt_of_le hr (le_max_left r t)
                  have hb  := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
                  have hab : |a - b| ≤ δ := by
                    grind
                  have haHalf : 1 / 2 ≤ a := by
                    grind
                  have hbOne : 1 ≤ b := le_max_left ..
                  have hratioInv : |b / a - 1| ≤ 2 * δ := by
                    rw [show b / a - 1 = (b - a) / a by field_simp, abs_div,
                      abs_of_pos ha]
                    apply (div_le_iff₀ ha).2
                    have hδa : δ ≤ 2 * δ * a := by
                      nlinarith
                    grind
                  have hq  := div_pos ha hb
                  have hlogUpper : Real.log (a / b) ≤ 2 * δ := by
                    calc
                      Real.log (a / b) ≤ δ := (Real.log_le_sub_one_of_pos hq).trans ((le_abs_self _).trans (by
                        rw [show a / b - 1 = (a - b) / b by field_simp, abs_div,
                          abs_of_pos hb]
                        apply (div_le_iff₀ hb).2
                        nlinarith))
                      _ ≤ 2 * δ := by linarith
                  have hlogLower : -Real.log (a / b) ≤ 2 * δ := by
                    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq : 0 < (a / b)⁻¹)
                    rw [Real.log_inv] at h
                    exact (h.trans_eq (by simp)).trans ((le_abs_self _).trans hratioInv)
                  have hlog :
                      Real.log a - Real.log b = Real.log (a / b) := (Real.log_div ha.ne' hb.ne').symm
                  grind
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
              nlinarith)
      _ = 2 * δ := by
          simp [integral_const_mul, hmass]
  grind

/-- The planar logarithmic potential generated by the annular probability density. -/
def annularLogPotential (n : ℕ) (z : ℂ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    annularRadiusLaw n r * Real.log (max r ‖z‖)

theorem abs_annularLogPotential_sub_logPlus :
    |annularLogPotential n z - Real.log (max 1 ‖z‖)| ≤
      2 / (n + 2) := abs_annularLogPotential_sub_logmax n

/-- On the support annulus, the unit-circle potential `log (max 1 ‖z‖)` is small. -/
theorem abs_logPlus_of_annularDensity_ne_zero (hz : annularProbabilityDensity n z ≠ 0) :
    |Real.log (max 1 ‖z‖)| ≤ 1 / (n + 2) := by
  let δ  := 1 / ((n : ℝ) + 2)
  have hδ : 0 < δ := by
    positivity
  have hnear := annularProbabilityDensity_radius_bound n hz
  have htUpper : max 1 ‖z‖ ≤ 1 + δ :=
    max_le (by linarith) (by grind)
  rw [abs_of_nonneg (Real.log_nonneg (le_max_left ..))]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

theorem annularProbabilityDensity_nonneg :
    0 ≤ annularProbabilityDensity n z := by
  rw [annularProbabilityDensity]
  exact mul_nonneg (inv_nonneg.mpr (annularProfileMass_pos n).le)
    (annularProfile_nonneg ..)

end DOZZ

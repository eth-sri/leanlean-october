module

public import DOZZ.GFF.LogPairing
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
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
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import DOZZ.GFF.Potential
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open Real Set MeasureTheory MeasureTheory.Measure
open scoped Interval

namespace DOZZ

/-- A triangular radial profile concentrated in a shrinking annulus about the unit circle. -/
@[expose] def annularProfile (n : ℕ) (r : ℝ) : ℝ :=
  max 0 (1 - ((n : ℝ) + 2) * |r - 1|)

variable (n : ℕ) {z : ℂ} (r : ℝ)

theorem annularProfile_nonneg : 0 ≤ annularProfile n r :=
  le_max_left _ _

/-- The unnormalized radial annular density on the plane. -/
@[expose] def annularProfileOnPlane (n : ℕ) (z : ℂ) : ℝ :=
  annularProfile n ‖z‖

theorem continuous_annularProfileOnPlane :
    Continuous (annularProfileOnPlane n) :=
  (show Continuous _ by
      unfold annularProfile
      fun_prop).comp continuous_norm

theorem hasCompactSupport_annularProfileOnPlane :
    HasCompactSupport (annularProfileOnPlane n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2)
    (by
      intro z hz
      have hval  := lt_of_le_of_ne (annularProfile_nonneg ..) (Ne.symm (by assumption))
      have hprofile : 0 < 1 - (n + 2) * |‖z‖ - 1| := by
        grind [annularProfile]
      have hdist : |‖z‖ - 1| < 1 / (n + 2) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hn : 2 ≤ (n : ℝ) + 2 := by
        linarith
      have hfrac : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        gcongr
      have hnorm : ‖z‖ ≤ 2 := by
        grind
      simp_all)

/-- The total mass of the unnormalized annular profile. -/
@[expose] def annularProfileMass (n : ℕ) : ℝ :=
  ∫ z : ℂ, annularProfileOnPlane n z

theorem integrable_annularProfileOnPlane :
    Integrable (annularProfileOnPlane n) volume :=
  (continuous_annularProfileOnPlane n).integrable_of_hasCompactSupport
    (hasCompactSupport_annularProfileOnPlane n)

theorem annularProfileMass_pos : 0 < annularProfileMass n := by
  have hvalue : annularProfileOnPlane n 1 = 1 := by
    simp [annularProfileOnPlane, annularProfile]
  exact integral_pos_of_integrable_nonneg_nonzero
    (continuous_annularProfileOnPlane n)
    (integrable_annularProfileOnPlane n)
    (fun z => annularProfile_nonneg ..)
    (by rw [hvalue]; norm_num)

/-- A continuous compactly supported probability density in a shrinking annulus about the
unit circle. -/
@[expose] def annularProbabilityDensity (n : ℕ) (z : ℂ) : ℝ :=
  (annularProfileMass n)⁻¹ * annularProfileOnPlane n z

theorem continuous_annularProbabilityDensity :
    Continuous (annularProbabilityDensity n) := continuous_const.mul (continuous_annularProfileOnPlane n)

theorem hasCompactSupport_annularProbabilityDensity :
    HasCompactSupport (annularProbabilityDensity n) := by
  rw [show annularProbabilityDensity n =
      (fun _ : ℂ => (annularProfileMass n)⁻¹) • annularProfileOnPlane n by rfl]
  exact (hasCompactSupport_annularProfileOnPlane n).smul_left

theorem integrable_annularProbabilityDensity :
    Integrable (annularProbabilityDensity n) volume :=
  (continuous_annularProbabilityDensity n).integrable_of_hasCompactSupport
    (hasCompactSupport_annularProbabilityDensity n)

theorem integral_annularProbabilityDensity :
    ∫ z , annularProbabilityDensity n z = 1 := by
  change ∫ z , _ * _ = 1
  rw [integral_const_mul, annularProfileMass]
  exact inv_mul_cancel₀ (ne_of_gt (annularProfileMass_pos n))

/-- The normalized radial profile as a function of radius. -/
@[expose] def annularProbabilityRadial (n : ℕ) (r : ℝ) : ℝ :=
  (annularProfileMass n)⁻¹ * annularProfile n r

theorem annularProbabilityDensity_eq_radial :
    annularProbabilityDensity n z = annularProbabilityRadial n ‖z‖ := rfl

/-- Every point in the support of the annular density has radius close to one. -/
theorem annularProbabilityDensity_radius_bound (hz : annularProbabilityDensity n z ≠ 0) :
    |‖z‖ - 1| < 1 / (n + 2) := by
  have hpos  :=
    lt_of_le_of_ne (annularProfile_nonneg n ‖z‖) (Ne.symm (by
      grind [annularProbabilityDensity, annularProfileOnPlane]))
  have hinner : 0 < 1 - (n + 2) * |‖z‖ - 1| := by
    grind [annularProfile]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Polar integration of a radial function on the complex plane. -/
theorem integral_radial_function (h : ℝ → ℝ) :
    ∫ z : ℂ, h ‖z‖ = 2 * Real.pi * ∫ r in Ioi 0, r * h r := by
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * h p.1 := ((Complex.integral_comp_polarCoord_symm
          fun z  => h ‖z‖).symm.trans (by rfl)).trans (by
          apply setIntegral_congr_fun  Complex.polarCoord.open_target.measurableSet 
          intro p hp
          simp [abs_of_pos hp.1])
    _ = (∫ r in Ioi (0 : ℝ), r * h r) *
          ∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
            grind [setIntegral_prod_mul, volume_eq_prod]
    _ = _ := by
      simp_rw [integral_const, measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter, volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi)
          (by linarith [Real.pi_pos]), sub_neg_eq_add, ← two_mul, smul_eq_mul,
        mul_one, mul_comm]

/-- Polar normalization of the radial density. -/
theorem integral_annularProbabilityRadial :
    ∫ r in Ioi 0, r * annularProbabilityRadial n r =
      (2 * Real.pi)⁻¹ := by
  have hpolar := integral_radial_function (annularProbabilityRadial n)
  have hmass :
      ∫ z , annularProbabilityRadial .. = 1 := Eq.trans (by rfl) (integral_annularProbabilityDensity n)
  grind

/-- The radial density induced by the planar annular probability density. -/
@[expose] def annularRadiusLaw (n : ℕ) (r : ℝ) : ℝ :=
  2 * Real.pi * r * annularProbabilityRadial n r

/-- The radial law of the annular probability density has total mass one. -/
theorem integral_annularRadiusLaw :
    ∫ r in Ioi 0, annularRadiusLaw n r = 1 := (Eq.trans (by
                                            apply setIntegral_congr_fun measurableSet_Ioi
                                            intro r hr
                                            simp only [annularRadiusLaw]
                                            ring) (integral_const_mul (2 * Real.pi)
                                            fun r : ℝ => r * annularProbabilityRadial n r)).trans (by
                                                      rw [integral_annularProbabilityRadial]
                                                      field_simp)

/-- Any nonzero value of the triangular annular profile lies in its defining radial window. -/
theorem annularProfile_radius_bound (hr : annularProfile n r ≠ 0) :
    |r - 1| < 1 / (n + 2) := by
  have harg : 0 < 1 - (n + 2) * |r - 1| := by
    simp_all [annularProfile] 
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- The radial law is continuous. -/
theorem continuous_annularRadiusLaw : Continuous (annularRadiusLaw n) := by
  unfold annularRadiusLaw annularProbabilityRadial annularProfile
  fun_prop

/-- The radial law vanishes outside a fixed compact interval around radius one. -/
theorem support_annularRadiusLaw_subset :
    Function.support (annularRadiusLaw n) ⊆ Set.Icc (1 / 2) (3 / 2) := by
  intro r hr
  have hnonzero : annularRadiusLaw n r ≠ 0 := by
    assumption
  have hradial : annularProbabilityRadial n r ≠ 0 := by
    grind [annularRadiusLaw]
  have hnear := annularProfile_radius_bound n r (by
      grind [annularProbabilityRadial])
  have hδ : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  grind

/-- The radial law is compactly supported and integrable on the line. -/
theorem hasCompactSupport_annularRadiusLaw :
    HasCompactSupport (annularRadiusLaw n) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_annularRadiusLaw_subset n)

theorem integrable_annularRadiusLawOn :
    Integrable (annularRadiusLaw n)
      (volume.restrict (Ioi 0)) :=
  ((continuous_annularRadiusLaw n).integrable_of_hasCompactSupport
     (hasCompactSupport_annularRadiusLaw n)).restrict

/-- The logarithmic potential of uniform arclength on a circle of positive radius. -/
theorem circleAverage_log_distance_eq_log_max (x : ℂ) (hr : 0 < r) :
    Real.circleAverage (fun z  => Real.log ‖z - x‖) 0 r =
      Real.log (max r ‖x‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (ne_of_gt hr), Real.posLog_eq_log_max_one (by positivity), show ‖(0 : ℂ) - x‖ = ‖x‖ by simp, ← Real.log_mul (ne_of_gt hr) (by positivity)]
  congr 1
  rw [mul_max_of_nonneg 1 _ hr.le]
  field_simp

/-- The integral of a circle-parametrized function over the polar angle interval is its circle
average multiplied by the angle length. -/
theorem integral_circleAngle_eq_twoPi_mul_circleAverage (f : ℂ → ℝ) :
     ∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ)  =
      2 * Real.pi * Real.circleAverage f 0 r := by
  let g (θ : ℝ) := f (circleMap 0 r θ)
  have hshift :  ∫ θ in (0 : ℝ)..2 * Real.pi, g (θ + -Real.pi)  =
      ∫ θ in -Real.pi..Real.pi, g θ := by
    rw [intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi)
        (f := g) _]
    ring_nf
  have havg : Real.circleAverage f 0 r =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, g θ := by
    calc
      _ =
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g (θ + -Real.pi) := by
            rw [Real.circleAverage_eq_integral_add    (-Real.pi),
              smul_eq_mul]
      _ = _ := by grind
  grind [setIntegral_congr_set, Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le, Real.pi_pos]

/-- The integrand after polar change of variables in the second coordinate. -/
@[expose] def polarSecondIntegrand (F : ℂ × ℂ → ℝ)
    (p : ℂ × (ℝ × ℝ)) : ℝ :=
  p.2.1 * F (p.1, Complex.polarCoord.symm p.2)

/-- A product-integrable function remains integrable after polar change of variables in its
second complex coordinate, including the radial Jacobian. -/
theorem integrable_polarSecondIntegrand {F : ℂ × ℂ → ℝ} (hFmeas : Measurable F) (hF : Integrable F (volume.prod volume)) :
    Integrable (polarSecondIntegrand F)
      (volume.prod
        (volume.restrict Complex.polarCoord.target)) := by
  have hmeas : Measurable (polarSecondIntegrand F) := by
    change Measurable fun p : ℂ ×  _  =>
     p.2.1 * F (p.1, Complex.polarCoord.symm p.2)
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hsection x :
      ∫⁻ p, ‖polarSecondIntegrand F (x, p)‖ₑ
          ∂ volume.restrict Complex.polarCoord.target  =
    ∫⁻ y , ‖F (x, y)‖ₑ := Eq.trans (by
                            apply lintegral_congr_ae
                            filter_upwards [ae_restrict_mem Complex.polarCoord.open_target.measurableSet]
                              with p hp
                            simp [polarSecondIntegrand, Real.enorm_eq_ofReal hp.1.le]) (Complex.lintegral_comp_polarCoord_symm
                      _)
  exact ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_enorm).2 (by
      rw [lintegral_prod _  hmeas.enorm.aemeasurable ]
      calc
        _ =
          ∫⁻ x , ∫⁻ y , ‖F (x, y)‖ₑ ∂volume
            ∂volume := by
              simp_all
        _ < ⊤ := Eq.trans_lt (by rw [lintegral_prod _  hFmeas.enorm.aemeasurable ]) hF.hasFiniteIntegral)⟩

/-- Integrating a compact density against the logarithmic kernel of an annular radial density
reduces to the one-dimensional logarithmic potential of its radii. -/
theorem integral_logKernel_annular {u : ℂ → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) :
    Integrable (fun x  => u x *
         ∫ r in Ioi 0,
          annularRadiusLaw n r * Real.log (max r ‖x‖) )
        volume ∧
       ∫ q ,
      u q.1 * annularProbabilityDensity n q.2 *  -Real.log ‖q.1 - q.2‖ 
      ∂ volume.prod volume   =
      -∫ x , u x *
        (∫ r in Ioi 0, annularRadiusLaw n r * Real.log (max r ‖x‖))
        ∂volume := by
  let F (q : ℂ × ℂ) := u q.1 * annularProbabilityDensity n q.2 * (-Real.log ‖q.1 - q.2‖)
  have hF : Integrable F (volume.prod volume) := integrable_logKernelPair hu (continuous_annularProbabilityDensity n) huc
    (hasCompactSupport_annularProbabilityDensity n)
  have hpolar := integrable_polarSecondIntegrand (by
      have hρmeas  :=
        (continuous_annularProbabilityDensity n).measurable
      fun_prop) hF
  have hinner {x : ℂ}
      (hx : Integrable (fun p  => polarSecondIntegrand F (x, p))
        (volume.restrict Complex.polarCoord.target)) :
      (∫ p , polarSecondIntegrand F (x, p)
        ∂(volume.restrict Complex.polarCoord.target)) =
        -u x * ∫ r in Ioi (0 : ℝ),
          annularRadiusLaw n r * Real.log (max r ‖x‖) := by
    have htarget :
        volume.restrict Complex.polarCoord.target =
          (volume.restrict (Ioi (0 : ℝ))).prod
            (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [Complex.polarCoord_target, Measure.prod_restrict, volume_eq_prod]
    rw [htarget] at hx ⊢
    rw [integral_prod _ hx]
    calc
      _ = ∫ r in Ioi (0 : ℝ),
            -u x * (2 * Real.pi * r * annularProbabilityRadial n r) *
              Real.log (max r ‖x‖) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            calc
              _ = ∫ θ in Ioo (-Real.pi) Real.pi,
                    -(u x * (r * annularProbabilityRadial n r)) *
                      Real.log ‖x - Complex.polarCoord.symm (r, θ)‖ := by
                    grind [polarSecondIntegrand, annularProbabilityDensity_eq_radial, Complex.norm_polarCoord_symm]
              _ = -(u x * (r * annularProbabilityRadial n r)) *
                    ∫ θ in Ioo (-Real.pi) Real.pi,
                      Real.log ‖x - Complex.polarCoord.symm (r, θ)‖ := by
                    rw [integral_const_mul]
              _ = -u x * (2 * Real.pi * r * annularProbabilityRadial n r) *
                    Real.log (max r ‖x‖) := by
                    rw [show (∫ θ in Ioo (-Real.pi) Real.pi, Real.log ‖x - Complex.polarCoord.symm (r, θ)‖) = 2 * Real.pi * Real.log (max r ‖x‖) by
                        have hpolar θ : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
                          simp [circleMap_zero, Complex.exp_mul_I]
                        exact Eq.trans (by
                                grind [norm_sub_rev]) ((integral_circleAngle_eq_twoPi_mul_circleAverage r fun z  => Real.log ‖z - x‖).trans (by grind [circleAverage_log_distance_eq_log_max]))]
                    ring
      _ = ∫ r in Ioi (0 : ℝ),
            (-u x) * (annularRadiusLaw n r * Real.log (max r ‖x‖)) := by
            grind [annularRadiusLaw]
      _ = -u x * ∫ r in Ioi (0 : ℝ),
            annularRadiusLaw n r * Real.log (max r ‖x‖) := by
            rw [integral_const_mul]
  have houterEq :
      (fun x  => ∫ p , polarSecondIntegrand F (x, p)
        ∂(volume.restrict Complex.polarCoord.target)) =ᵐ[
          volume]
        (fun x => -(u x *
          ∫ r in Ioi (0 : ℝ),
            annularRadiusLaw n r * Real.log (max r ‖x‖))) := by
    filter_upwards [hpolar.prod_right_ae] with x hx
    grind
  exact ⟨by
      simpa using (hpolar.integral_prod_left.congr houterEq).neg, (show (∫ q , polarSecondIntegrand F q ∂(volume.prod (volume.restrict Complex.polarCoord.target))) = ∫ q , F q ∂(volume.prod volume) by
      exact ((integral_prod _ (by fun_prop)).trans (by
 congr 1
 funext x
 convert Complex.integral_comp_polarCoord_symm
    fun y  => F (x, y)  using 1
 rfl)).trans (integral_prod _ hF).symm).symm.trans ((integral_prod _ hpolar).trans (by
             grind [integral_neg, integral_congr_ae]))⟩

end DOZZ

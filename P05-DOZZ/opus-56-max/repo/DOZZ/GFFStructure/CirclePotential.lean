module

public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GFF.RadialEnergy
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal Interval

namespace DOZZ.Proofs

variable (x : ℂ) {f : ℂ → ℝ} (r : ℝ) (z : ℂ) (hr : 0 ≤ r) {s : ℝ} (n : ℕ) (hf : Measurable f)

/-- Circle measure has no atoms: every angular fiber is countable. -/
theorem circleMeasure_noAtoms (x : ℂ) {r : ℝ} : NullSingletonClass (circleMeasure x r) := by
  constructor
  intro z
  rw [circleMeasure, Measure.smul_apply, Measure.map_apply
    (by fun_prop) (measurableSet_singleton z), ((Set.countable_singleton z).preimage_circleMap x (Real.exp_ne_zero _)).measure_zero, smul_zero]

/-- Normalized arclength has total mass one, at every center and logarithmic radius. -/
theorem circleMeasure_isProbability :
    IsProbabilityMeasure (circleMeasure x r) := by
  refine ⟨?_⟩
  rw [circleMeasure, Measure.smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity)]
  simp

include hf

/-- Bochner integration against `DOZZ.circleMeasure` agrees with the real circle average. -/
theorem integral_circleMeasure_eq_circleAverage :
     ∫ z, f z ∂circleMeasure x r  = Real.circleAverage f x (Real.exp (-r)) := by
  rw [circleMeasure, integral_smul_measure,
    integral_map (by fun_prop) hf.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (by positivity), Real.circleAverage_def]

/-- Circle integrability transfers to the normalized measure `DOZZ.circleMeasure`. -/
theorem integrable_circleMeasure_of_circleIntegrable (hcircle : CircleIntegrable f x (Real.exp (-r))) :
    Integrable f (circleMeasure x r) := by
  rw [circleMeasure]
  exact (show Integrable f
      _ by
      rw [integrable_map_measure hf.aestronglyMeasurable
        (by fun_prop)]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hcircle).smul_measure (by simp)

omit hf

/-- A logarithmic pole on the support of a circle is still integrable. -/
theorem integrable_log_norm_sub_circleMeasure :
    Integrable (fun w  => Real.log ‖w - z‖) (circleMeasure x r) :=
  integrable_circleMeasure_of_circleIntegrable x r (by fun_prop)
    (circleIntegrable_log_norm_sub_const _)

/-- The scalar logarithmic potential of one circle, at an arbitrary pole. -/
theorem integral_log_norm_sub_circleMeasure :
     ∫ w, Real.log ‖w - z‖ ∂circleMeasure x r  =
      Real.log (max (Real.exp (-r)) ‖x - z‖) := by
  rw [integral_circleMeasure_eq_circleAverage x r (by fun_prop),
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (Real.exp_ne_zero _),
    Real.posLog_eq_log_max_one (by positivity), ← Real.log_mul (Real.exp_ne_zero _) (by positivity)]
  congr 1
  rw [mul_max_of_nonneg _ _ (by positivity)]
  simp

/-- Reversing the pole subtraction leaves the logarithmic potential unchanged. -/
theorem integral_log_norm_rev_sub_circleMeasure :
     ∫ w, Real.log ‖z - w‖ ∂circleMeasure x r  =
      Real.log (max (Real.exp (-r)) ‖x - z‖) := by
  grind [norm_sub_rev, integral_log_norm_sub_circleMeasure]

/-- The measure `DOZZ.circleMeasure` is supported on its geometric circle. -/
theorem ae_mem_sphere_circleMeasure :
    ∀ᵐ z ∂circleMeasure x r, z ∈ sphere x (Real.exp (-r)) := by
  rw [circleMeasure]
  apply Measure.ae_smul_measure
  rw [ae_map_iff (by fun_prop)]
  · simp
  measurability

/-- On a circle, every concentric distance is constant. -/
theorem ae_norm_sub_center_circleMeasure :
    (fun z => ‖z - x‖) =ᵐ[circleMeasure x r] fun _ => Real.exp (-r) := by
  filter_upwards [ae_mem_sphere_circleMeasure ..] with z hz
  exact mem_sphere_iff_norm.mp hz

/-- The average logarithmic distance between two concentric circles. -/
theorem integral_integral_log_norm_concentric :
     ∫ z, ∫ w, Real.log ‖z - w‖ ∂circleMeasure x s ∂circleMeasure x r  =
      Real.log (max (Real.exp (-r)) (Real.exp (-s))) := by
  let _ := circleMeasure_isProbability x r
  simp_rw [integral_log_norm_rev_sub_circleMeasure]
  rw [integral_congr_ae (by
      filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
      rw [norm_sub_rev .., hz]), integral_const, probReal_univ, one_smul, max_comm]

/-- In logarithmic-radius coordinates the concentric log interaction is `-min r s`. -/
theorem integral_integral_log_norm_concentric_eq_neg_min :
     ∫ z, ∫ w, Real.log ‖z - w‖ ∂circleMeasure x s ∂circleMeasure x r  =
      -min r s := by
  rw [integral_integral_log_norm_concentric]
  rcases le_total r s with h | h
  · simp_all
  simp_all

/-- The source closed circle potential agrees with the concentric deterministic value. -/
theorem circleLogPotential_zero (a b : {r : ℝ // 0 < r}) :
    circleLogPotential 0 a b = Real.log (max a b) := by
  simp [circleLogPotential]

/-- The source closed circle potential for a circle contained inside the averaging radius. -/
theorem circleLogPotential_of_add_le {d : ℝ≥0} (a b : {r : ℝ // 0 < r})
    (h : (d : ℝ) + a ≤ b) : circleLogPotential d a b = Real.log b := by
  by_cases hd : (d : ℝ) = 0
  · have hab : (a : ℝ) ≤ b := by linarith
    simp [circleLogPotential, hd, max_eq_right hab]
  simp [circleLogPotential, hd, h]

/-- The potential `DOZZ.circleLogPotential` away from intersecting circles reduces to `log max`. -/
theorem circleLogPotential_of_le_abs_sub {d : ℝ≥0} (a b : {r : ℝ // 0 < r})
    (hd : (d : ℝ) ≠ 0) (hb : b ≤ |(d : ℝ) - a|)
    (hout : ¬ (d : ℝ) + a ≤ b) :
    circleLogPotential d a b = Real.log (max d a) := by
  simp [circleLogPotential, hd, hout, hb]

/-- The equator pinning potential is continuous on the plane. -/
theorem continuous_log_normPlus : Continuous  fun z  => Real.log (normPlus z)  := (continuous_const.max continuous_norm).log fun z =>
                                                                                 ne_of_gt (by positivity)

/-- The regular pinning term is integrable on every circle. -/
theorem integrable_log_normPlus_circleMeasure :
    Integrable (fun z  => Real.log (normPlus z)) (circleMeasure x r) :=
  integrable_circleMeasure_of_circleIntegrable x r continuous_log_normPlus.measurable
    continuous_log_normPlus.continuousOn.circleIntegrable'

/-- The pinning potential is constant along each origin-centered circle. -/
theorem ae_log_normPlus_circleMeasure_origin :
    (fun z => Real.log (normPlus z)) =ᵐ[circleMeasure 0 r]
      fun _ => Real.log (max 1 (Real.exp (-r))) := by
  filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
  simp at hz
  simp [normPlus, hz]

/-- Average of the regular pinning term on an origin-centered circle. -/
theorem integral_log_normPlus_circleMeasure_origin :
     ∫ z, Real.log (normPlus z) ∂circleMeasure 0 r  =
      Real.log (max 1 (Real.exp (-r))) := by
  let _ := circleMeasure_isProbability 0 r
  simp [integral_congr_ae (ae_log_normPlus_circleMeasure_origin r)]

/-- Origin circle pinning potential in logarithmic-radius coordinates. -/
theorem integral_log_normPlus_circleMeasure_origin_eq_max :
     ∫ z, Real.log (normPlus z) ∂circleMeasure 0 r  = max 0 (-r) := by
  rw [integral_log_normPlus_circleMeasure_origin]
  rcases le_total 0 r with h | h
  · simp_all
  simp_all

/-- Every section of the equator kernel is integrable against every circle. -/
theorem integrable_gffKernel_circleMeasure :
    Integrable (fun w => gffKernel z w) (circleMeasure x r) := by
  let _ := circleMeasure_isProbability x r
  exact ((show Integrable _ _ by simpa only [norm_sub_rev z] using integrable_log_norm_sub_circleMeasure ..).neg.add (integrable_const _)).add (integrable_log_normPlus_circleMeasure ..)

/-- A single circle average of the pinned kernel reduces to the scalar log potential. -/
theorem integral_gffKernel_circleMeasure :
     ∫ w, gffKernel z w ∂circleMeasure x r  =
      -Real.log (max (Real.exp (-r)) ‖x - z‖) + Real.log (normPlus z) +
         ∫ w, Real.log (normPlus w) ∂circleMeasure x r  := by
  let _ := circleMeasure_isProbability x r
  have hlog : Integrable (fun w => Real.log ‖z - w‖) (circleMeasure x r) := by
    simpa only [norm_sub_rev z] using integrable_log_norm_sub_circleMeasure ..
  have hc : Integrable (fun _ : ℂ => Real.log (normPlus z)) (circleMeasure x r) :=
    integrable_const _
  change (∫ w, _ + _
    ∂_) = _
  have houter := integral_add (hlog.neg.add hc) (integrable_log_normPlus_circleMeasure ..)
  have hinner := integral_add hlog.neg hc
  simp_all [integral_neg, integral_log_norm_rev_sub_circleMeasure]

/-- The full deterministic covariance of two origin-centered circles. -/
theorem integral_integral_gffKernel_origin :
     ∫ z, ∫ w, gffKernel z w ∂circleMeasure 0 s ∂circleMeasure 0 r  =
      min r s + max 0 (-r) + max 0 (-s) := by
  let _ := circleMeasure_isProbability 0 r
  simp_rw [integral_gffKernel_circleMeasure]
  have hconst : (fun z  => -Real.log (max (Real.exp (-s)) ‖(0 : ℂ) - z‖) +
      Real.log (normPlus z) + ∫ w, Real.log (normPlus w) ∂circleMeasure 0 s)
      =ᵐ[circleMeasure 0 r] fun _ =>
        -Real.log (max (Real.exp (-s)) (Real.exp (-r))) +
        Real.log (max 1 (Real.exp (-r))) + ∫ w, Real.log (normPlus w) ∂circleMeasure 0 s := by
    filter_upwards [ae_norm_sub_center_circleMeasure .., ae_log_normPlus_circleMeasure_origin r]
      with z hz hp
    simp_all
  rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]
  have hmax : Real.log (max (Real.exp (-s)) (Real.exp (-r))) = -min r s := by
    grind [integral_integral_log_norm_concentric, integral_integral_log_norm_concentric_eq_neg_min]
  grind [integral_log_normPlus_circleMeasure_origin_eq_max, integral_log_normPlus_circleMeasure_origin]

include hr in
/-- Nonnegative origin times have the Brownian minimum covariance. -/
theorem integral_integral_gffKernel_origin_nonneg (hs : 0 ≤ s) :
     ∫ z, ∫ w, gffKernel z w ∂circleMeasure 0 s ∂circleMeasure 0 r  = min r s := by
  simp [integral_integral_gffKernel_origin, max_eq_left (neg_nonpos.mpr hr), max_eq_left (neg_nonpos.mpr hs)]

/-- The regular pinning circle average outside the unit disk, including tangency. -/
theorem integral_log_normPlus_circleMeasure_exterior (hout : 1 + Real.exp (-r) ≤ ‖x‖) :
     ∫ z, Real.log (normPlus z) ∂circleMeasure x r  = Real.log ‖x‖ := by
  have heq : (fun z => Real.log _) =ᵐ[_]
      fun z => Real.log _ := (show  normPlus  =ᵐ[circleMeasure ..] fun z => ‖z‖ by
      filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
      have htri  := norm_le_norm_add_norm_sub z x
      exact max_eq_right (by linarith)).fun_comp Real.log
  rw [integral_congr_ae heq]
  have hmax  := le_trans (le_add_of_nonneg_left zero_le_one) hout
  have hpotential := integral_log_norm_sub_circleMeasure x r 0
  simp_all

/-- The concentric source closed potential in logarithmic-radius coordinates. -/
theorem circleLogPotential_concentric :
    circleLogPotential 0 ⟨Real.exp (-r), Real.exp_pos _⟩
      ⟨Real.exp (-s), Real.exp_pos _⟩ = -min r s := by
  rw [circleLogPotential_zero]
  exact (integral_integral_log_norm_concentric  0 r).symm.trans
    (integral_integral_log_norm_concentric_eq_neg_min  ..)

/-- Separated circles are in the elementary branch of the source closed potential. -/
theorem circleLogPotential_of_radii_le_distance {d : ℝ≥0} {a b : {r : ℝ // 0 < r}} (hsep : (a : ℝ) + b ≤ d) :
    circleLogPotential d a b = Real.log d := by
  rw [circleLogPotential_of_le_abs_sub a b (lt_of_lt_of_le (add_pos a.2 b.2) hsep).ne' (by grind) (by grind), max_eq_left (le_trans (le_add_of_nonneg_right b.2.le) hsep)]

include hr in
/-- The radii used at nonnegative logarithmic times never exceed one. -/
theorem exp_neg_le_one : Real.exp (-r) ≤ 1 := by
  simp_all

/-- The origin formula has variance `|r|` at every real logarithmic radius. -/
theorem origin_circle_variance_algebra :
    min r r + max 0 (-r) + max 0 (-r) = |r| := by
  grind

/-- Continuous functions with fixed compact support have smooth test approximants with
controlled support and a uniform error bound. -/
theorem exists_testFn_uniform_approx (hf : Continuous f) {R ε : ℝ} (hR : 0 < R) (hs : tsupport f ⊆ closedBall 0 R) (hε : 0 < ε) :
    ∃ g : TestFn, tsupport g ⊆ closedBall 0 (R + 1) ∧
      ∀ z, |g z - f z| < ε := by
  have hcompact : HasCompactSupport f := (isCompact_closedBall ..).of_isClosed_subset isClosed_closure hs
  obtain ⟨g, hg, he⟩ := (hcompact.uniformContinuous_of_continuous hf).exists_contDiff_dist_le hε
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  refine ⟨⟨fun z => b z * g z, b.contDiff.mul hg,
b.hasCompactSupport.mul_right, subset_univ _⟩, Subset.trans  tsupport_mul_subset_left  b.tsupport_eq.subset, fun z => ?_⟩
  change |_ * _ - _| < ε
  rw [← show b z * f z = f z by
      by_cases hz : z ∈ tsupport f
      · simp [b.one_of_mem_closedBall (hs hz)]
      simp [image_eq_zero_of_notMem_tsupport hz], ← mul_sub, abs_mul, abs_of_nonneg b.nonneg]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) b.le_one)
    (he z)

/-- Translated and scaled continuous annular probability density around a circle. -/
@[expose] def circleAnnularDensity (x : ℂ) (r : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  (Real.exp (-r))⁻¹ ^ 2 * DOZZ.annularProbabilityDensity n ((Real.exp (-r))⁻¹ • (z - x))

/-- The scaled annular approximant is continuous. -/
theorem continuous_circleAnnularDensity :
    Continuous (circleAnnularDensity x r n) :=
  by
  unfold circleAnnularDensity
  have h := DOZZ.continuous_annularProbabilityDensity n
  fun_prop

/-- All annular widths have a common compact support bound. -/
theorem support_circleAnnularDensity_subset :
    Function.support (circleAnnularDensity x r n) ⊆ closedBall 0 (‖x‖ + 2 * Real.exp (-r)) := by
  intro z hz
  have hρ : DOZZ.annularProbabilityDensity n ((Real.exp (-r))⁻¹ • (z - x)) ≠ 0 := fun hzero => hz (by grind [circleAnnularDensity])
  have hscale : ‖(Real.exp (-r))⁻¹ • (z - x)‖ ≤ 2 := by
    have hb := DOZZ.annularProbabilityDensity_radius_bound n hρ
    have hn : (1 : ℝ) ≤ n + 2 := by linarith
    have hi  :=
      (one_div_le_one_div_of_le (by positivity) hn).trans_eq  one_div_one 
    grind
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos _))] at hscale
  have hdist : ‖z - x‖ ≤ 2 * Real.exp (-r) := by
    have hmul := mul_le_mul_of_nonneg_left hscale (Real.exp_pos (-r)).le
    grind [mul_assoc, Real.exp_ne_zero]
  have hn := norm_le_norm_add_norm_sub x z
  grind [mem_closedBall, dist_zero_right, norm_sub_rev]

/-- The continuous circle approximant has compact support. -/
theorem hasCompactSupport_circleAnnularDensity :
    HasCompactSupport (circleAnnularDensity x r n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (support_circleAnnularDensity_subset x r n)

/-- The common radius bound also contains the closed support. -/
theorem tsupport_circleAnnularDensity_subset :
    tsupport (circleAnnularDensity x r n) ⊆ closedBall 0 (‖x‖ + 2 * Real.exp (-r)) :=
  closure_minimal (support_circleAnnularDensity_subset x r n) isClosed_closedBall

end DOZZ.Proofs

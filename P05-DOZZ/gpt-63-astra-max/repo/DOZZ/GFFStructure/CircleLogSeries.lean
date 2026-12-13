/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.CovarianceAlgebra
public import DOZZ.GFFStructure.KolmogorovCover
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory _root_.Metric _root_.Set
open scoped _root_.ENNReal Interval _root_.NNReal

/-!
# Deterministic circle potentials

The circle measures `DOZZ.circleMeasure` are normalized probability measures. Their logarithmic
sections are integrable even when the pole is on the circle, and have the closed `log max`
potential.
-/

/-- Normalized arclength has total mass one, at every center and logarithmic radius. -/
theorem circleMeasure_isProbability (x : ℂ) (r : ℝ) :
    IsProbabilityMeasure (circleMeasure x r) := by
  refine ⟨?_⟩
  rw [circleMeasure, Measure.smul_apply,
    Measure.map_apply (measurable_circleMap x (Real.exp (-r))) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0)]
  exact ENNReal.ofReal_one

/-- Bochner integration against `DOZZ.circleMeasure` agrees with the real circle average. -/
theorem integral_circleMeasure_eq_circleAverage (x : ℂ) (r : ℝ)
    (f : ℂ → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂circleMeasure x r) = Real.circleAverage f x (Real.exp (-r)) := by
  rw [circleMeasure, integral_smul_measure,
    integral_map (measurable_circleMap x (Real.exp (-r))).aemeasurable hf.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi)⁻¹), Real.circleAverage_def]

/-- Circle integrability transfers to the normalized measure `DOZZ.circleMeasure`. -/
theorem integrable_circleMeasure_of_circleIntegrable (x : ℂ) (r : ℝ) {f : ℂ → ℝ}
    (hf : Measurable f) (hcircle : CircleIntegrable f x (Real.exp (-r))) :
    Integrable f (circleMeasure x r) := by
  rw [circleMeasure]
  refine Integrable.smul_measure ?_ (by finiteness)
  rw [integrable_map_measure hf.aestronglyMeasurable
    (measurable_circleMap x (Real.exp (-r))).aemeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hcircle

/-- A logarithmic pole on the support of a circle is still integrable. -/
theorem integrable_log_norm_sub_circleMeasure (x z : ℂ) (r : ℝ) :
    Integrable (Real.log ‖· - z‖) (circleMeasure x r) :=
  integrable_circleMeasure_of_circleIntegrable x r (by fun_prop)
    (circleIntegrable_log_norm_sub_const _)

/-- The scalar logarithmic potential of one circle, at an arbitrary pole. -/
theorem integral_log_norm_sub_circleMeasure (x z : ℂ) (r : ℝ) :
    (∫ w, Real.log ‖w - z‖ ∂circleMeasure x r) =
      Real.log (max (Real.exp (-r)) ‖x - z‖) := by
  rw [integral_circleMeasure_eq_circleAverage x r _ (by fun_prop),
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (Real.exp_ne_zero _),
    Real.posLog_eq_log_max_one (by positivity), ← Real.log_mul (Real.exp_ne_zero _) (by positivity :
      max 1 ((Real.exp (-r))⁻¹ * ‖x - z‖) ≠ 0)]
  congr 1
  simp [mul_max_of_nonneg _ _ (Real.exp_pos _).le]

/-- Reversing the pole subtraction leaves the logarithmic potential unchanged. -/
theorem integral_log_norm_rev_sub_circleMeasure (x z : ℂ) (r : ℝ) :
    (∫ w, Real.log ‖z - w‖ ∂circleMeasure x r) =
      Real.log (max (Real.exp (-r)) ‖x - z‖) := by
  simp_rw [norm_sub_rev z]
  exact integral_log_norm_sub_circleMeasure x z r

/-- The measure `DOZZ.circleMeasure` is supported on its geometric circle. -/
theorem ae_mem_sphere_circleMeasure (x : ℂ) (r : ℝ) :
    ∀ᵐ z ∂circleMeasure x r, z ∈ sphere x (Real.exp (-r)) := by
  apply Measure.ae_smul_measure
  rw [ae_map_iff (measurable_circleMap x (Real.exp (-r))).aemeasurable]
  · simp
  · exact isClosed_sphere.measurableSet

/-- On a circle, every concentric distance is constant. -/
theorem ae_norm_sub_center_circleMeasure (x : ℂ) (r : ℝ) :
    (‖· - x‖) =ᵐ[circleMeasure x r] fun _ => Real.exp (-r) := by
  filter_upwards [ae_mem_sphere_circleMeasure x r] with z hz
  exact mem_sphere_iff_norm.mp hz

/-- The average logarithmic distance between two concentric circles. -/
theorem integral_integral_log_norm_concentric (x : ℂ) (r s : ℝ) :
    (∫ z, ∫ w, Real.log ‖z - w‖ ∂circleMeasure x s ∂circleMeasure x r) =
      Real.log (max (Real.exp (-r)) (Real.exp (-s))) := by
  let _ := circleMeasure_isProbability x r
  simp_rw [integral_log_norm_rev_sub_circleMeasure]
  rw [integral_congr_ae (by
    filter_upwards [ae_norm_sub_center_circleMeasure x r] with z hz
    rw [norm_sub_rev, hz]), integral_const, probReal_univ, one_smul, max_comm]

/-- In logarithmic-radius coordinates the concentric log interaction is `-min r s`. -/
theorem integral_integral_log_norm_concentric_eq_neg_min (x : ℂ) (r s : ℝ) :
    (∫ z, ∫ w, Real.log ‖z - w‖ ∂circleMeasure x s ∂circleMeasure x r) =
      -min r s := by
  rw [integral_integral_log_norm_concentric]
  rcases le_total r s with h | h
  · rw [max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h)), Real.log_exp, min_eq_left h]
  · rw [max_eq_right (Real.exp_le_exp.mpr (neg_le_neg h)), Real.log_exp, min_eq_right h]

/-- The source closed circle potential agrees with the concentric deterministic value. -/
theorem circleLogPotential_zero (a b : {r : ℝ // 0 < r}) :
    circleLogPotential 0 a b = Real.log (max a b) := by
  simp [circleLogPotential, NNReal.coe_zero, ↓reduceIte]

/-- The source closed circle potential for a circle contained inside the averaging radius. -/
theorem circleLogPotential_of_add_le {d : ℝ≥0} (a b : {r : ℝ // 0 < r})
    (h : (d : ℝ) + a ≤ b) : circleLogPotential d a b = Real.log b := by
  by_cases hd : (d : ℝ) = 0
  · have hab : (a : ℝ) ≤ b := by linarith
    simp [circleLogPotential, hd, ↓reduceIte, max_eq_right hab]
  · simp [circleLogPotential, hd, h, ↓reduceIte]

/-- The potential `DOZZ.circleLogPotential` away from intersecting circles reduces to `log max`. -/
theorem circleLogPotential_of_le_abs_sub {d : ℝ≥0} (a b : {r : ℝ // 0 < r})
    (hd : (d : ℝ) ≠ 0) (hb : b ≤ |(d : ℝ) - a|)
    (hout : ¬ (d : ℝ) + a ≤ b) :
    circleLogPotential d a b = Real.log (max d a) := by
  simp [circleLogPotential, hd, hout, hb, ↓reduceIte]

/-- The equator pinning potential is continuous on the plane. -/
theorem continuous_log_normPlus : Continuous (fun z => Real.log (normPlus z)) := by
  exact (continuous_const.max continuous_norm).log fun z =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- The regular pinning term is integrable on every circle. -/
theorem integrable_log_normPlus_circleMeasure (x : ℂ) (r : ℝ) :
    Integrable (fun z => Real.log (normPlus z)) (circleMeasure x r) :=
  integrable_circleMeasure_of_circleIntegrable x r continuous_log_normPlus.measurable
    continuous_log_normPlus.continuousOn.circleIntegrable'

/-- The pinning potential is constant along each origin-centered circle. -/
theorem ae_log_normPlus_circleMeasure_origin (r : ℝ) :
    (fun z => Real.log (normPlus z)) =ᵐ[circleMeasure 0 r]
      fun _ => Real.log (max 1 (Real.exp (-r))) := by
  filter_upwards [ae_norm_sub_center_circleMeasure 0 r] with z hz
  simp only [sub_zero] at hz
  simp [normPlus, hz]

/-- Average of the regular pinning term on an origin-centered circle. -/
theorem integral_log_normPlus_circleMeasure_origin (r : ℝ) :
    (∫ z, Real.log (normPlus z) ∂circleMeasure 0 r) =
      Real.log (max 1 (Real.exp (-r))) := by
  let _ := circleMeasure_isProbability 0 r
  rw [integral_congr_ae (ae_log_normPlus_circleMeasure_origin r),
    integral_const, probReal_univ, one_smul]

/-- Origin circle pinning potential in logarithmic-radius coordinates. -/
theorem integral_log_normPlus_circleMeasure_origin_eq_max (r : ℝ) :
    (∫ z, Real.log (normPlus z) ∂circleMeasure 0 r) = max 0 (-r) := by
  rw [integral_log_normPlus_circleMeasure_origin]
  rcases le_total 0 r with h | h
  · simp_all
  · simp_all

/-- Every section of the equator kernel is integrable against every circle. -/
theorem integrable_gffKernel_circleMeasure (x z : ℂ) (r : ℝ) :
    Integrable (gffKernel z) (circleMeasure x r) := by
  let _ := circleMeasure_isProbability x r
  have hlog := integrable_log_norm_sub_circleMeasure x z r
  simp [norm_sub_rev] at hlog
  exact (hlog.neg.add (integrable_const _)).add (integrable_log_normPlus_circleMeasure x r)

/-- A single circle average of the pinned kernel reduces to the scalar log potential. -/
theorem integral_gffKernel_circleMeasure (x z : ℂ) (r : ℝ) :
    (∫ w, gffKernel z w ∂circleMeasure x r) =
      -Real.log (max (Real.exp (-r)) ‖x - z‖) + Real.log (normPlus z) +
        (∫ w, Real.log (normPlus w) ∂circleMeasure x r) := by
  let _ := circleMeasure_isProbability x r
  have hlog := integrable_log_norm_sub_circleMeasure x z r
  simp [norm_sub_rev] at hlog
  have hc : Integrable (fun _ => Real.log (normPlus z)) (circleMeasure x r) :=
    integrable_const _
  change (∫ w, -Real.log ‖z - w‖ + Real.log (normPlus z) + Real.log (normPlus w)
    ∂circleMeasure x r) = _
  have houter := integral_add (hlog.neg.add hc) (integrable_log_normPlus_circleMeasure x r)
  have hinner := integral_add hlog.neg hc
  simp only [Pi.add_apply, Pi.neg_apply] at houter hinner
  rw [houter, hinner, integral_neg, integral_log_norm_rev_sub_circleMeasure,
    integral_const, probReal_univ, one_smul]

/-- The full deterministic covariance of two origin-centered circles. -/
theorem integral_integral_gffKernel_origin (r s : ℝ) :
    (∫ z, ∫ w, gffKernel z w ∂circleMeasure 0 s ∂circleMeasure 0 r) =
      min r s + max 0 (-r) + max 0 (-s) := by
  let _ := circleMeasure_isProbability 0 r
  simp_rw [integral_gffKernel_circleMeasure]
  rw [integral_congr_ae (by
    filter_upwards [ae_norm_sub_center_circleMeasure 0 r, ae_log_normPlus_circleMeasure_origin r]
      with z hz hp
    rw [norm_sub_rev, hz, hp]), integral_const, probReal_univ, one_smul]
  have hp := integral_log_normPlus_circleMeasure_origin_eq_max r
  rw [integral_log_normPlus_circleMeasure_origin] at hp
  rw [← integral_integral_log_norm_concentric 0 s r,
    integral_integral_log_norm_concentric_eq_neg_min, min_comm, hp,
    integral_log_normPlus_circleMeasure_origin_eq_max, neg_neg]

/-- Nonnegative origin times have the Brownian minimum covariance. -/
theorem integral_integral_gffKernel_origin_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∫ z, ∫ w, gffKernel z w ∂circleMeasure 0 s ∂circleMeasure 0 r) = min r s := by
  rw [integral_integral_gffKernel_origin, max_eq_left (neg_nonpos.mpr hr),
    max_eq_left (neg_nonpos.mpr hs), add_zero, add_zero]

/-- The regular pinning circle average outside the unit disk, including tangency. -/
theorem integral_log_normPlus_circleMeasure_exterior {x : ℂ} {r : ℝ}
    (hout : 1 + Real.exp (-r) ≤ ‖x‖) :
    (∫ z, Real.log (normPlus z) ∂circleMeasure x r) = Real.log ‖x‖ := by
  /- On a circle that stays outside the unit disk, the pinning term equals `log norm`. -/
  have ae_normPlus_eq_norm_circleMeasure : normPlus =ᵐ[circleMeasure x r] (‖·‖) := by
    filter_upwards [ae_norm_sub_center_circleMeasure x r] with z hz
    have htri := norm_le_norm_add_norm_sub z x
    apply max_eq_right
    linarith
  have heq : (fun z => Real.log (normPlus z)) =ᵐ[circleMeasure x r]
      (Real.log ‖·‖) := (ae_normPlus_eq_norm_circleMeasure).fun_comp Real.log
  rw [integral_congr_ae heq]
  simpa [sub_zero, max_eq_right (le_trans (le_add_of_nonneg_left zero_le_one) hout)] using integral_log_norm_sub_circleMeasure x 0 r

/-- The concentric source closed potential in logarithmic-radius coordinates. -/
theorem circleLogPotential_concentric (r s : ℝ) :
    circleLogPotential 0 ⟨Real.exp (-r), Real.exp_pos _⟩
      ⟨Real.exp (-s), Real.exp_pos _⟩ = -min r s := by
  rw [circleLogPotential_zero]
  exact (integral_integral_log_norm_concentric 0 r s).symm.trans
    (integral_integral_log_norm_concentric_eq_neg_min 0 r s)

/-- Separated circles are in the elementary branch of the source closed potential. -/
theorem circleLogPotential_of_radii_le_distance {d : ℝ≥0}
    (a b : {r : ℝ // 0 < r}) (hsep : (a : ℝ) + b ≤ d) :
    circleLogPotential d a b = Real.log d := by
  have ha := le_trans (le_add_of_nonneg_right b.2.le) hsep
  rw [circleLogPotential_of_le_abs_sub a b (lt_of_lt_of_le (add_pos a.2 b.2) hsep).ne' (by
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith only [hsep]) (by
    intro h
    linarith only [hsep, h, a.2]), max_eq_left ha]

/-- The radii used at nonnegative logarithmic times never exceed one. -/
theorem exp_neg_le_one {r : ℝ} (hr : 0 ≤ r) : Real.exp (-r) ≤ 1 := by
  simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hr)

/-- The origin formula has variance `|r|` at every real logarithmic radius. -/
theorem origin_circle_variance_algebra (r : ℝ) :
    min r r + max 0 (-r) + max 0 (-r) = |r| := by
  grind

/-- Continuous functions with fixed compact support have smooth test approximants with
controlled support and a uniform error bound. -/
theorem exists_testFn_uniform_approx {f : ℂ → ℝ} (hf : Continuous f)
    {R ε : ℝ} (hR : 0 < R) (hs : tsupport f ⊆ closedBall 0 R) (hε : 0 < ε) :
    ∃ g : TestFn, tsupport g ⊆ closedBall 0 (R + 1) ∧
      ∀ z, |g z - f z| < ε := by
  have hcompact : HasCompactSupport f := (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure hs
  obtain ⟨g, hg, he⟩ := (hcompact.uniformContinuous_of_continuous hf).exists_contDiff_dist_le hε
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  refine ⟨⟨fun z => b z * g z, b.contDiff.mul hg,
    b.hasCompactSupport.mul_right, subset_univ _⟩, (by
    apply Subset.trans (tsupport_mul_subset_left (f := fun z => b z))
    exact b.tsupport_eq.subset), fun z => ?_⟩
  erw [← show b z * f z = f z by
    by_cases hz : z ∈ tsupport f
    · rw [b.one_of_mem_closedBall (hs hz), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero],
    ← mul_sub, abs_mul, abs_of_nonneg b.nonneg]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) b.le_one)
    (he z)

/-- Translated and scaled continuous annular probability density around a circle. -/
def circleAnnularDensity (x : ℂ) (r : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  (Real.exp (-r))⁻¹ ^ 2 * DOZZ.annularProbabilityDensity n ((Real.exp (-r))⁻¹ • (z - x))
/-- The scaled annular approximant is continuous. -/
theorem continuous_circleAnnularDensity (x : ℂ) (r : ℝ) (n : ℕ) :
    Continuous (circleAnnularDensity x r n) :=
  by
  unfold circleAnnularDensity
  have h := DOZZ.continuous_annularProbabilityDensity n
  fun_prop
/-- All annular widths have a common compact support bound. -/
theorem support_circleAnnularDensity_subset (x : ℂ) (r : ℝ) (n : ℕ) :
    Function.support (circleAnnularDensity x r n) ⊆ closedBall 0 (‖x‖ + 2 * Real.exp (-r)) := by
  intro z hz
  have hρ : DOZZ.annularProbabilityDensity n ((Real.exp (-r))⁻¹ • (z - x)) ≠ 0 := by
    intro hzero
    exact hz (by simp only [circleAnnularDensity, hzero, mul_zero])
  have hscale : ‖(Real.exp (-r))⁻¹ • (z - x)‖ ≤ 2 := by
    have hn : (1 : ℝ) ≤ n + 2 := by linarith
    linarith only [(abs_lt.mp (DOZZ.annularProbabilityDensity_radius_bound n _ hρ)).2, ((one_div_le_one_div_of_le (by norm_num) hn).trans_eq one_div_one)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos _))] at hscale
  have hdist : ‖z - x‖ ≤ 2 * Real.exp (-r) := by
    have hmul := mul_le_mul_of_nonneg_left hscale (Real.exp_pos (-r)).le
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul] at hmul
    simpa only [mul_comm] using hmul
  have hn := norm_le_norm_add_norm_sub x z
  rw [mem_closedBall, dist_zero_right]
  have hd' : ‖x - z‖ ≤ 2 * Real.exp (-r) := by rwa [norm_sub_rev]
  bound
/-- The continuous circle approximant has compact support. -/
theorem hasCompactSupport_circleAnnularDensity (x : ℂ) (r : ℝ) (n : ℕ) :
    HasCompactSupport (circleAnnularDensity x r n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (support_circleAnnularDensity_subset x r n)
/-- The common radius bound also contains the closed support. -/
theorem tsupport_circleAnnularDensity_subset (x : ℂ) (r : ℝ) (n : ℕ) :
    tsupport (circleAnnularDensity x r n) ⊆ closedBall 0 (‖x‖ + 2 * Real.exp (-r)) :=
  closure_minimal (support_circleAnnularDensity_subset x r n) isClosed_closedBall
/-- Smooth test approximants to the translated annuli, with a common compact support and
arbitrary positive prescribed uniform errors. No log-energy convergence is asserted here. -/
theorem exists_testFn_circleAnnular_approx (x : ℂ) (r : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) :
    ∃ f : ℕ → TestFn, ∀ n,
      tsupport (f n) ⊆ closedBall 0 (‖x‖ + 2 * Real.exp (-r) + 1) ∧
      ∀ z, |f n z - circleAnnularDensity x r n z| < ε n := by
  have hn n := exists_testFn_uniform_approx (continuous_circleAnnularDensity x r n) (add_pos_of_nonneg_of_pos (norm_nonneg _) (mul_pos zero_lt_two (Real.exp_pos _)))
    (tsupport_circleAnnularDensity_subset x r n) (hε n)
  choose f hf using hn
  exact ⟨f, hf⟩

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set
open scoped Interval Topology

/-!
# Integrated logarithmic circle series

The quadratic Fourier majorant is uniform up to unit radius ratio. Complex Taylor expansion,
termwise arc integration and continuous extension give the exact clipped intersection formula,
including equal center distance and radius. All computations use the series coefficients of
`DOZZ.circleLogPotential`.
-/

/-- Fourier coefficient in the clipped circle potential `DOZZ.circleLogPotential`. -/
def circleLogSeriesTerm (u θ : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * u^(k+1) * Real.sin ((k+1 : ℕ)*θ) / ((k+1 : ℕ) : ℝ)^2

/-- Endpoint-uniform quadratic decay of the integrated Fourier coefficients. -/
theorem norm_circleLogSeriesTerm_le {u : ℝ} (hu : u ∈ Icc 0 1) (θ : ℝ) (k : ℕ) :
    ‖circleLogSeriesTerm u θ k‖ ≤ 1 / ((k+1 : ℕ) : ℝ)^2 := by
  have hp : |u|^(k+1) ≤ 1 :=
    pow_le_one₀ (abs_nonneg u) (by rw [abs_of_nonneg hu.1]; exact hu.2)
  have hs := Real.abs_sin_le_one ((k+1 : ℕ)*θ)
  simp only [circleLogSeriesTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (k+1) : 0 ≤ ((k+1 : ℕ) : ℝ))]
  bound

/-- Joint continuity of the integrated Fourier series up to the unit-radius endpoint. -/
theorem continuous_circleLogSeries :
    Continuous (fun p : Icc (0 : ℝ) 1 × ℝ => ∑' k, circleLogSeriesTerm p.1.val p.2 k) := by
  apply continuous_tsum (fun k => by unfold circleLogSeriesTerm; fun_prop)
    ((summable_nat_add_iff (f := fun n => 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num)))
  intro k p
  exact norm_circleLogSeriesTerm_le p.1.property _ k

/-- Integration of the k-th cosine yields the denominator squared in the series of
`DOZZ.circleLogPotential`. -/
theorem integral_circleLogCosine (u θ : ℝ) (k : ℕ) :
    (∫ t in 0..θ, (-1 : ℝ)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) /
      ((k+1 : ℕ) : ℝ)) = circleLogSeriesTerm u θ k := by
  conv_lhs => arg 1; equals (fun t => ((-1 : ℝ)^k * u^(k+1) /
    ((k+1 : ℕ) : ℝ)) * Real.cos (((k+1 : ℕ) : ℝ)*t)) =>
    funext t; ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ (by positivity),
    integral_cos]
  simp only [mul_zero, Real.sin_zero, sub_zero, circleLogSeriesTerm]
  ring

/-- The real part of one complex Taylor coefficient is the circle cosine coefficient. -/
theorem re_circleLogTaylorTerm (u t : ℝ) (k : ℕ) :
    ((-1)^(k+1+1) * (u * Complex.exp (t*Complex.I))^(k+1) /
      (k+1 : ℕ)).re =
      (-1 : ℝ)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) / ((k+1 : ℕ) : ℝ) := by
  have hexp : Complex.exp (t*Complex.I)^(k+1) =
      Complex.exp (((k+1 : ℕ)*t : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsign : (-1)^(k+1+1) = ((-1 : ℝ)^k : ℂ) := by
    simp only [pow_add, pow_one, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  simp only [hsign, mul_pow, hexp, ← Complex.ofReal_pow]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  erw [Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- A geometric majorant for the nonintegrated logarithmic cosine expansion. -/
theorem norm_circleLogCosine_le {u : ℝ} (hu : u ∈ Icc 0 1) (t : ℝ) (k : ℕ) :
    ‖(-1 : ℝ)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) / ((k+1 : ℕ) : ℝ)‖ ≤ u^k := by
  have hn : 1 ≤ ((k+1 : ℕ) : ℝ) := by norm_cast; omega
  have hp : 0 ≤ u^(k+1) := pow_nonneg hu.1 _
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg hu.1,
    abs_of_nonneg (Nat.cast_nonneg (k+1) : 0 ≤ ((k+1 : ℕ) : ℝ))]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hp (Real.abs_cos_le_one _)) (by positivity)) ?_
  refine le_trans (div_le_self hp hn) ?_
  exact mul_le_of_le_one_right (pow_nonneg hu.1 _) hu.2

/-- Termwise integration of the logarithmic Fourier expansion in the open disk. -/
theorem hasSum_integral_circleLogCosine {u : ℝ} (hu : u ∈ Ico 0 1) (θ : ℝ) :
    HasSum (circleLogSeriesTerm u θ)
      (∫ t in 0..θ, Real.log ‖1 + u * Complex.exp (t*Complex.I)‖) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    _
    (fun k => (show Continuous (fun t : ℝ =>
      (-1 : ℝ)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) /
        ((k+1 : ℕ) : ℝ)) from by fun_prop).aestronglyMeasurable)
    (fun k => Eventually.of_forall (fun t _ => norm_circleLogCosine_le ⟨hu.1, hu.2.le⟩ t k))
    (Eventually.of_forall (fun _ _ => summable_geometric_of_lt_one hu.1 hu.2))
    (intervalIntegrable_const (a := 0) (b := θ))
    (Eventually.of_forall (fun t _ => by
        let z : ℂ := u * Complex.exp (t*Complex.I)
        have hz : ‖z‖ < 1 := by
          simpa only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_exp_ofReal_mul_I, mul_one] using (by rw [abs_of_nonneg hu.1]; exact hu.2)
        have h0 := Complex.hasSum_taylorSeries_log hz
        have h := Complex.hasSum_re ((hasSum_nat_add_iff 1 (f := fun n => (-1)^(n+1) * z^n / n)).mpr
          (by simpa using h0))
        rw [Complex.log_re] at h
        exact h.congr_fun (fun k => (re_circleLogTaylorTerm u t k).symm)))
  simpa only [integral_circleLogCosine] using h

/-- The logarithmic arc section has no pole before the antipodal angle, including u = 1. -/
theorem circleLogSection_ne_zero {u t : ℝ} (hu : u ∈ Icc 0 1) (ht : t ∈ Ico 0 Real.pi) :
    1 + u * Complex.exp (t*Complex.I) ≠ 0 := by
  have hc : -1 < Real.cos t := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi ht.1 le_rfl ht.2
  have hp : 0 < 1 + u * Real.cos t := by
    by_cases hcos : 0 ≤ Real.cos t
    · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.1 hcos)
    · have hm := mul_le_mul_of_nonpos_right hu.2 (le_of_not_ge hcos)
      linarith
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hr
  linarith

/-- The arc integral is continuous in the radius ratio all the way to the endpoint. -/
theorem continuous_circleLogArc {θ : ℝ} (hθ : θ ∈ Ico 0 Real.pi) :
    Continuous (fun u : Icc (0 : ℝ) 1 =>
      ∫ t in 0..θ, Real.log ‖1 + (u.val : ℂ) * Complex.exp ((t : ℂ)*Complex.I)‖) := by
  let clip : ℝ → ℝ := fun t => max 0 (min θ t)
  have hclip (t : ℝ) : clip t ∈ Ico 0 Real.pi := by
    grind
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun u : Icc (0 : ℝ) 1 => fun t : ℝ =>
      Real.log ‖1 + (u.val : ℂ) * Complex.exp ((clip t : ℂ)*Complex.I)‖) (by
        apply Continuous.log (by fun_prop)
        intro p
        exact norm_ne_zero_iff.mpr (circleLogSection_ne_zero p.1.property (hclip _))) 0 θ
  apply hi.congr
  intro u
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hθ.1] at ht
  grind

/-- The arc Fourier formula holds at unit radius ratio by continuous extension. -/
theorem integral_circleLog_eq_tsum_closed {u θ : ℝ} (hu : u ∈ Icc 0 1)
    (hθ : θ ∈ Ico 0 Real.pi) :
    (∫ t in 0..θ, Real.log ‖1 + u * Complex.exp (t*Complex.I)‖) =
      ∑' k, circleLogSeriesTerm u θ k := by
  have heq : EqOn (fun u =>
      ∫ t in 0..θ, Real.log ‖1 + u.val*Complex.exp (t*Complex.I)‖)
      (fun u : Icc (0 : ℝ) 1 => ∑' k, circleLogSeriesTerm u.val θ k)
      {u : Icc (0 : ℝ) 1 | u.val < 1} := by
    intro v hv
    /- The integrated Fourier series is the logarithmic arc potential for strict radius ratio. -/
    exact (hasSum_integral_circleLogCosine ⟨v.property.1, hv⟩ θ).tsum_eq.symm
  apply heq.closure (continuous_circleLogArc hθ) (continuous_circleLogSeries.comp (continuous_id.prodMk continuous_const)) (x := ⟨u, hu⟩)
  rw [closure_subtype]
  conv_lhs => rhs; equals Ico (0 : ℝ) 1 =>
    ext v
    constructor
    · grind
    · intro hv
      exact ⟨⟨v, hv.1, hv.2.le⟩, hv.2, rfl⟩
  rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
  exact hu

/-- Squared geometric circle distance in cosine coordinates. -/
theorem norm_circleLogSection_sq (d a t : ℝ) :
    ‖d + a * Complex.exp (t*Complex.I)‖^2 =
      d^2 + a^2 + 2*d*a*Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_add]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq t

/-- Swapping the center distance and circle radius preserves the geometric section norm. -/
theorem norm_circleLogSection_swap (d a t : ℝ) :
    ‖d + a * Complex.exp (t*Complex.I)‖ =
      ‖a + d * Complex.exp (t*Complex.I)‖ := by
  have h1 := norm_circleLogSection_sq d a t
  have h2 := norm_circleLogSection_sq a d t
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by grind)

/-- Normalize a circle section by the larger of its radius and center distance. -/
theorem norm_circleLogSection_factor {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (t : ℝ) :
    ‖d + a*Complex.exp (t*Complex.I)‖ =
      max d a * ‖1 + ((min d a / max d a : ℝ) : ℂ)*Complex.exp (t*Complex.I)‖ := by
  have hfactor (c b : ℝ) (hc : 0 < c) :
      ‖c + b*Complex.exp (t*Complex.I)‖ =
        c * ‖1 + ((b/c : ℝ) : ℂ)*Complex.exp (t*Complex.I)‖ := by
    conv_lhs => arg 1; equals c*(1 + ((b/c : ℝ) : ℂ)*Complex.exp (t*Complex.I)) =>
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  rcases le_total a d with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact hfactor d a hd
  · rw [max_eq_right h, min_eq_left h, norm_circleLogSection_swap]
    exact hfactor a d ha

/-- Interior intersection produces an arccos argument strictly between minus one and one. -/
theorem circleLog_intersection_argument {d a b : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (hupper : b < d+a) (hlower : |d-a| < b) :
    (b^2-d^2-a^2)/(2*d*a) ∈ Ioo (-1) 1 := by
  have hden : 0 < 2*d*a := by positivity
  constructor
  · apply (lt_div_iff₀ hden).mpr
    have hs : (d-a)^2 < b^2 := by
      simpa only [sq_abs, ← sq] using mul_self_lt_mul_self (abs_nonneg _) hlower
    linarith
  · apply (div_lt_iff₀ hden).mpr
    have hs := mul_self_lt_mul_self hb.le hupper
    linarith

/-- Logarithmic sections are interval integrable on every arc strictly before the pole. -/
theorem intervalIntegrable_circleLogSection {u θ : ℝ} (hu : u ∈ Icc 0 1)
    (hθ : θ ∈ Ico 0 Real.pi) :
    IntervalIntegrable (fun t => Real.log
      ‖1+u*Complex.exp (t*Complex.I)‖) volume 0 θ := by
  have hc : ContinuousOn (fun t : ℝ => Real.log
      ‖1+u*Complex.exp (t*Complex.I)‖) (uIcc 0 θ) := by
    apply ContinuousOn.log (by fun_prop)
    intro t ht
    rw [uIcc_of_le hθ.1] at ht
    exact norm_ne_zero_iff.mpr (circleLogSection_ne_zero hu ⟨ht.1, ht.2.trans_lt hθ.2⟩)
  exact hc.intervalIntegrable

/-- Arc integration of the unnormalized section gives the quadratic Fourier series
`circleLogSeriesTerm`. -/
theorem integral_geometric_circleLog_arc {d a θ : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hθ : θ ∈ Ico 0 Real.pi) :
    (∫ t in 0..θ, Real.log ‖d+a*Complex.exp (t*Complex.I)‖) =
      θ*Real.log (max d a) + ∑' k, circleLogSeriesTerm (min d a / max d a) θ k := by
  /- The smaller-to-larger radius ratio lies in the closed unit interval. -/
  have hu : min d a / max d a ∈ Icc 0 1 := by
    have hc : 0 < max d a := hd.trans_le (le_max_left _ _)
    exact ⟨div_nonneg (le_min hd.le ha.le) hc.le,
      (div_le_one hc).mpr (le_trans (min_le_left _ _) (le_max_left _ _))⟩
  have heq : EqOn (fun t : ℝ => Real.log
      ‖d+a*Complex.exp (t*Complex.I)‖)
      (fun t => Real.log (max d a) + Real.log
        ‖1+(min d a/max d a : ℝ)*Complex.exp (t*Complex.I)‖) (uIcc 0 θ) := by
    intro t ht
    rw [uIcc_of_le hθ.1] at ht
    dsimp only
    rw [norm_circleLogSection_factor hd ha t, Real.log_mul (hd.trans_le (le_max_left _ _)).ne'
      (norm_ne_zero_iff.mpr (circleLogSection_ne_zero hu ⟨ht.1, ht.2.trans_lt hθ.2⟩))]
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_circleLogSection hu hθ),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_circleLog_eq_tsum_closed hu hθ]

/-- The clipped upper-semicircle potential has the exact intersecting-circle series of
`DOZZ.circleLogPotential`. -/
theorem clipped_circleLog_integral_intersection {d a b : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (hupper : b < d+a) (hlower : |d-a| < b) :
    (1/Real.pi) * (∫ t in 0..Real.pi,
      Real.log (max b ‖d+a*Complex.exp (t*Complex.I)‖)) =
      let θ := Real.arccos ((b^2-d^2-a^2)/(2*d*a))
      let c := max d a
      let u := min d a/c
      Real.log b + θ/Real.pi*Real.log (c/b) +
        (1/Real.pi)*(∑' k, circleLogSeriesTerm u θ k) := by
  let θ := Real.arccos ((b^2-d^2-a^2)/(2*d*a))
  let f : ℝ → ℝ := fun t => Real.log
    (max b ‖d+a*Complex.exp (t*Complex.I)‖)
  /- The angular cutoff of `DOZZ.circleLogPotential` is strictly before the antipodal singularity. -/
  have hθ : Real.arccos ((b^2-d^2-a^2)/(2*d*a)) ∈ Ioo 0 Real.pi := by
    have h := circleLog_intersection_argument hd ha hb hupper hlower
    exact ⟨Real.arccos_pos.mpr h.2, Real.arccos_lt_pi.mpr h.1⟩
  have hf : Continuous f := by
    apply Continuous.log (by fun_prop)
    intro t
    exact (hb.trans_le (le_max_left _ _)).ne'
  /- The arccos cutoff is exactly where the circle section crosses the clipping radius. -/
  have hcut :
      ‖d+a*Complex.exp
        ((Real.arccos ((b^2-d^2-a^2)/(2*d*a)) : ℂ)*Complex.I)‖ = b := by
    have hk := circleLog_intersection_argument hd ha hb hupper hlower
    have hnorm := norm_circleLogSection_sq d a (Real.arccos ((b^2-d^2-a^2)/(2*d*a)))
    rw [Real.cos_arccos hk.1.le hk.2.le, mul_div_cancel₀ _ (by positivity)] at hnorm
    exact (pow_left_inj₀ (norm_nonneg _) hb.le two_ne_zero).1 (by rw [hnorm]; ring)
  /- The geometric circle section decreases in angle on the upper semicircle. -/
  have hmono :
      AntitoneOn (fun t : ℝ => ‖d+a*Complex.exp (t*Complex.I)‖)
        (Icc 0 Real.pi) := by
    intro t ht s hs hts
    have hm := mul_le_mul_of_nonneg_left (Real.antitoneOn_cos ht hs hts) (show 0 ≤ 2*d*a by positivity)
    have h1 := norm_circleLogSection_sq d a t
    have h2 := norm_circleLogSection_sq d a s
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hleft : (∫ t in 0..θ, f t) =
      ∫ t in 0..θ, Real.log ‖d+a*Complex.exp (t*Complex.I)‖ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hθ.1.le] at ht
    have hbound := hmono ⟨ht.1, ht.2.trans hθ.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ ht.2
    dsimp only at hbound
    rw [hcut] at hbound
    simp [f, max_eq_right hbound]
  have hright : (∫ t in θ..Real.pi, f t) = (Real.pi-θ)*Real.log b := by
    trans ∫ _t in θ..Real.pi, Real.log b
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hθ.2.le] at ht
      have hbound := hmono ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht.1, ht.2⟩ ht.1
      grind
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 θ)
      (hf.intervalIntegrable θ Real.pi), hleft, hright,
    integral_geometric_circleLog_arc hd ha ⟨hθ.1.le, hθ.2⟩]
  change (1/Real.pi)*(θ*Real.log (max d a) +
    (∑' k, circleLogSeriesTerm (min d a/max d a) θ k) +
    (Real.pi-θ)*Real.log b) = Real.log b + θ/Real.pi*Real.log (max d a/b) +
    (1/Real.pi)*(∑' k, circleLogSeriesTerm (min d a/max d a) θ k)
  rw [Real.log_div (hd.trans_le (le_max_left d a)).ne' hb.ne']
  field_simp; ring

end DOZZ.Proofs

section

/-!
# Finite-set Kolmogorov increment estimates

Adapted from the finite-pair reduction of the Brownian-motion formalization of Rémy Degenne and
collaborators (github.com/RemyDegenne/brownian-motion). The bounds quantify finite families and
depend only on their covering exponent and the supplied Kolmogorov moment constants.
-/

open MeasureTheory _root_.ProbabilityTheory _root_.Metric _root_.Finset
open scoped _root_.ENNReal _root_.NNReal _root_.Finset

namespace DOZZ.Proofs

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E}

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

lemma lintegral_sup_cover_eq_of_lt_iInf_dist {C : Set T} {ε : ℝ≥0}
    (hX : IsAEKolmogorovProcess X P p q M)
    (hJ : J.Finite) (hC : IsCover ε J C) (hC_subset : C ⊆ J)
    (hε_lt : ε < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t) :
    ∫⁻ ω, ⨆ (s : C) (t : { t : C // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P
      = ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P := by
  have h_le_iff {s t : T} (hs : s ∈ J) (ht : t ∈ J) : edist s t ≤ ε ↔ edist s t = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra h_ne_zero
    have h_pos : 0 < edist s t := by positivity
    refine lt_irrefl (ε : ℝ≥0∞) (hε_lt.trans_le ?_)
    refine (iInf_le _ ⟨s, hs⟩).trans <| (iInf_le _ ⟨t, ht⟩).trans ?_
    simp [h_pos, h]
  have hC_zero : IsCover 0 J C := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hC hs
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, Set.mem_ofPred_eq] at hst ⊢
    rw [h_le_iff hs (hC_subset ht)] at hst
    exact ⟨t, ht, hst⟩
  apply le_antisymm
  · gcongr with ω
    refine iSup_le fun s ↦ iSup_le fun t ↦ ?_
    exact le_iSup_of_le ⟨s.1, hC_subset s.2⟩ <| le_iSup_of_le ⟨⟨t.1, hC_subset t.1.2⟩, t.2⟩ le_rfl
  · choose f' hf'C hf'_edist using hC_zero
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, Set.mem_ofPred_eq] at hf'_edist
    let f : J → C := fun s ↦ ⟨f' s.2, hf'C _⟩
    have hf_edist (s : J) : edist s.1 (f s).1 = 0 := hf'_edist _
    have hfX_edist (s : J) := hX.edist_eq_zero (hf_edist s)
    let g : (s : J) → { t : J // edist s t ≤ δ } → { t : C // edist (f s) t ≤ δ } := by
      refine fun s t ↦ ⟨⟨f' t.1.2, hf'C t.1.2⟩, ?_⟩
      let t' : C := ⟨f' t.1.2, hf'C _⟩
      suffices edist (f s).1 t'.1 ≤ δ from this
      calc edist (f s).1 t'.1
      _ ≤ edist (f s).1 s.1 + edist s t.1 + edist t.1.1 t' := edist_triangle4 _ _ _ _
      _ ≤ δ := by
        rw [edist_comm]
        simpa [hf_edist, hf'_edist, t'] using t.2
    have hg_edist (s : J) (t : { t : J // edist s t ≤ δ }) : edist t.1.1 (g s t).1 = 0 :=
      hf'_edist _
    have hgX_edist (s : J) (t : { t : J // edist s t ≤ δ }) := hX.edist_eq_zero (hg_edist s t)
    have h_edist_le (s : J) (t : { t : J // edist s t ≤ δ }) :
        ∀ᵐ ω ∂P, edist (X s ω) (X t ω) ≤ edist (X (f s) ω) (X (g s t) ω) := by
      filter_upwards [hfX_edist s, hgX_edist s t] with ω h₁ h₂
      calc edist (X s ω) (X t ω)
      _ ≤ edist (X s ω) (X (f s) ω) + edist (X (f s) ω) (X (g s t) ω)
          + edist (X (g s t) ω) (X t ω) := edist_triangle4 _ _ _ _
      _ ≤ edist (X (f s) ω) (X (g s t) ω) := by
        simp [edist_comm (X (g s t) ω), h₁, h₂]
    calc ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P
    _ ≤ ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }),
        edist (X (f s) ω) (X (g s t) ω) ^ p ∂P := by
      have : Countable J := by simp [hJ.countable]
      have (s : J) : Countable { t : J // edist s t ≤ δ } := Subtype.countable
      simp_rw [← ae_all_iff] at h_edist_le
      refine lintegral_mono_ae ?_
      filter_upwards [h_edist_le] with ω h_edist_le
      gcongr with s t
      · exact hX.p_pos.le
      · exact h_edist_le s t
    _ ≤ ∫⁻ ω, ⨆ (s : C) (t : { t : C // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P := by
      gcongr with ω
      refine iSup_le fun s ↦ iSup_le fun t ↦ ?_
      exact le_iSup_of_le (f s) <| le_iSup_of_le _ le_rfl

open Filter in
open scoped Topology in
lemma exists_nat_pow_lt_iInf (hJ : Metric.ediam J < ∞) (hJ_finite : J.Finite)
    (hJ_nonempty : J.Nonempty) :
    ∃ k : ℕ, Metric.ediam J * 2⁻¹ ^ k < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t := by
  let ε₀ := Metric.ediam J
  suffices 0 < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t by
    suffices ∀ᶠ k in atTop,
        ε₀ * 2⁻¹ ^ k < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t from this.exists
    have h_tendsto : Tendsto (ε₀ * 2⁻¹ ^ ·) atTop (𝓝 0) := by
      rw [← mul_zero (ε₀ : ℝ≥0∞)]
      change Tendsto ((fun p ↦ p.1 * p.2) ∘ (fun n ↦ (ε₀, 2⁻¹ ^ n))) atTop
        (𝓝 (ε₀ * 0))
      refine (ENNReal.tendsto_mul (a := ε₀) (b := 0) (by simp) (.inr hJ.ne)).comp ?_
      refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
      exact ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr (by simp)
    exact h_tendsto.eventually_lt_const this
  -- `⊢ 0 < ⨅ s, ⨅ t, ⨅ (_ : 0 < edist s t), edist s t`, since `J` is nonempty and finite
  rw [iInf_subtype]
  change 0 < ⨅ s ∈ J, ⨅ (t : J) (_h : 0 < edist s t), edist s t
  rw [DOZZ.Proofs.Set.Finite.lt_iInf_iff hJ_nonempty hJ_finite]
  intro s hsJ
  rw [iInf_subtype]
  change 0 < ⨅ t ∈ J, ⨅ (_h : 0 < edist s t), edist s t
  rw [DOZZ.Proofs.Set.Finite.lt_iInf_iff hJ_nonempty hJ_finite]
  intro t htJ
  by_cases hst : 0 < edist s t <;> simp [hst]

lemma scale_change_lintegral_iSup
    {C : ℕ → Finset T}
    (hX : IsAEKolmogorovProcess X P p q M) (δ : ℝ≥0∞) (m k : ℕ) :
    ∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ}), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ p * ∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
          edist (X (chainingSequence C s k m) ω) (X (chainingSequence C t k m) ω) ^ p ∂P
        + 4 ^ p * ∫⁻ ω, ⨆ (s : C k), edist (X s ω) (X (chainingSequence C s k m) ω) ^ p ∂P := by
  rw [← lintegral_const_mul'', ← lintegral_const_mul'', ← lintegral_add_left']
  rotate_left
  · refine (AEMeasurable.iSup fun s ↦ AEMeasurable.iSup fun t ↦ ?_).const_mul _
    exact hX.aemeasurable_edist.pow_const _
  · exact AEMeasurable.iSup fun t ↦ hX.aemeasurable_edist.pow_const _
  · exact AEMeasurable.iSup fun s ↦ AEMeasurable.iSup fun t ↦ hX.aemeasurable_edist.pow_const _
  gcongr with ω
  refine hX.p_pos.le.lt_or_eq'.elim (fun hp' => ?_) (by rintro rfl; simp)
  simp only [← (ENNReal.monotone_rpow_of_nonneg hX.p_pos.le).map_iSup_of_continuousAt
    ENNReal.continuous_rpow_const.continuousAt (by simp [hp'])]
  refine (ENNReal.monotone_rpow_of_nonneg hX.p_pos.le (scale_change m (X · ω) δ)).trans ?_
  refine (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hX.p_pos.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hX.p_pos.le, mul_add, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ 2 hX.p_pos.le,
    (by norm_num : (2 : ℝ≥0∞) * 2 = 4)]

lemma finite_set_bound_of_edist_le_of_diam_le (hJ : HasBoundedCoveringNumber J c d)
    (hJ_finite : J.Finite) (hX : IsAEKolmogorovProcess X P p q M)
    (hd_pos : 0 < d) (hdq_lt : d < q) (hδ_le : Metric.ediam J ≤ δ / 4) :
    ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ}), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 4 ^ p * 2 ^ q * M * c * δ ^ (q - d) * Cp d p q := by
  rcases isEmpty_or_nonempty J with hJ_empty | hJ_nonempty
  · simp
  -- keep the `Nonempty ↥J` instance: `simp` below otherwise fails this search repeatedly
  have : Nonempty J := hJ_nonempty
  replace hJ_nonempty : J.Nonempty := Set.nonempty_coe_sort.mp hJ_nonempty
  have hε' : Metric.ediam J < ∞ := hJ.ediam_lt_top
  let ε₀ := (Metric.ediam J).toNNReal
  rcases eq_zero_or_pos ε₀ with hε₀_eq_zero | hε₀_pos
  · simp only [ENNReal.toNNReal_eq_zero_iff, hε'.ne, or_false, ε₀] at hε₀_eq_zero
    suffices ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P = 0
      by simp [this]
    refine DOZZ.Proofs.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero' hX hJ_finite.countable ?_
    refine fun s t ↦ le_antisymm ?_ zero_le
    calc edist s t
    _ ≤ Metric.ediam J := Metric.edist_le_ediam_of_mem s.2 t.1.2
    _ = 0 := hε₀_eq_zero
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (ε₀ : ℝ≥0∞) * 2⁻¹ ^ k <
      ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t := by
    have := exists_nat_pow_lt_iInf hε' hJ_finite hJ_nonempty
    convert this
    simp [ε₀, ENNReal.coe_toNNReal hε'.ne]
  have hε₀_mul_pos n : 0 < ε₀ * 2⁻¹ ^ n := by positivity
  let C' : ℕ → Set T := fun n ↦ minimalCover (ε₀ * 2⁻¹ ^ n) J
  have hC'_subset n : C' n ⊆ J := minimalCover_subset
  have hC'_fin n : (C' n).Finite := finite_minimalCover
  have hC'_card n : (C' n).encard = coveringNumber (ε₀ * 2⁻¹ ^ n) J :=
    encard_minimalCover (DOZZ.Proofs.TotallyBounded.coveringNumber_ne_top hJ_finite.totallyBounded (by positivity))
  have hC' n : IsCover (ε₀ * 2⁻¹ ^ n) J (C' n) :=
    isCover_minimalCover (DOZZ.Proofs.TotallyBounded.coveringNumber_ne_top hJ_finite.totallyBounded (by positivity))
  let C : ℕ → Finset T := fun n ↦ (hC'_fin n).toFinset
  have hC_subset n : (C n : Set T) ⊆ J := by simpa [C] using hC'_subset n
  have hC_card n : #(C n) = coveringNumber (ε₀ * 2⁻¹ ^ n) J := by
    simp only [← hC'_card n, C, ← Set.Finite.encard_eq_coe_toFinset_card]
  have hC n : IsCover (ε₀ * 2⁻¹ ^ n) J (C n) := by simpa [C] using hC' n
  -- change the supremum over `J` to a supremum over `C k`
  have hX.q_pos_pos := hd_pos.trans hdq_lt
  rw [← lintegral_sup_cover_eq_of_lt_iInf_dist hX hJ_finite (hC k) (hC_subset k) (δ := δ)]
  swap; · simpa [ENNReal.inv_pow] using hk
  -- change the scale: go to `C 0`.
  refine (scale_change_lintegral_iSup hX δ 0 k).trans ?_
  -- the first term of the sum is zero because `C 0` is a singleton
  have hC_zero : #(C 0) ≤ 1 := by
    suffices (#(C 0) : ℕ∞) = 1 by norm_cast at this; simp [this]
    simp only [hC_card, pow_zero, mul_one, ε₀]
    exact coveringNumber_eq_one_of_ediam_le hJ_nonempty (by rw [ENNReal.coe_toNNReal hε'.ne])
  have h_first_eq_zero :
      ∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
          edist (X (chainingSequence C s k 0) ω) (X (chainingSequence C t k 0) ω) ^ p ∂P
        = 0 := by
    refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun ω ↦ ?_)
    · refine AEMeasurable.iSup fun s ↦ AEMeasurable.iSup fun t ↦ ?_
      exact hX.aemeasurable_edist.pow_const _
    simp only [Pi.zero_apply, ENNReal.iSup_eq_zero, ENNReal.rpow_eq_zero_iff]
    intro s t
    suffices chainingSequence C s k 0 = chainingSequence C t k 0 by simp [this, hX.p_pos]
    rw [Finset.card_le_one_iff] at hC_zero
    exact hC_zero (chainingSequence_mem hC hJ_nonempty s.2 0 zero_le)
      (chainingSequence_mem hC hJ_nonempty t.1.2 0 zero_le)
  simp only [h_first_eq_zero, mul_zero, zero_add]
  -- the second term is bounded by the result we want
  simp_rw [mul_assoc]
  gcongr
  simp_rw [← mul_assoc]
  refine (second_term_bound hX ?_ hC hC_subset hC_card hdq_lt hJ zero_le).trans ?_
  · simp [ε₀, ENNReal.coe_toNNReal hε'.ne]
  simp only [pow_zero, mul_one]
  have hδ_le' : Metric.ediam J ≤ δ := by
    refine hδ_le.trans ?_
    rw [ENNReal.div_le_iff (by simp) (by simp)]
    conv_lhs => rw [← mul_one δ, ENNReal.coe_mul]
    gcongr
    norm_cast
  simp only [ε₀, ENNReal.coe_toNNReal hε'.ne]
  grw [hδ_le']
  swap; · positivity
  refine le_of_eq ?_
  calc 2 ^ d * M * c * (2 * δ) ^ (q - d) * Cp d p q
  _ = 2 ^ d * 2 ^ (q - d) * M * c * δ ^ (q - d) * Cp d p q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by bound)]
    ring
  _ = 2 ^ q * M * c * δ ^ (q - d) * Cp d p q := by
    rw [← ENNReal.rpow_add _ _ (by simp) (by simp)]
    ring_nf

lemma finite_set_bound_of_edist_le_of_le_diam (hJ : HasBoundedCoveringNumber J c d)
    (hJ_finite : J.Finite) (hX : IsAEKolmogorovProcess X P p q M)
    (hd_pos : 0 < d) (hdq_lt : d < q)
    (hδ : δ ≠ 0) (hδ_le : δ / 4 ≤ Metric.ediam J) :
    ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ (2 * p + 4 * q + 1) * M * δ ^ (q - d)
        * (δ ^ d * (Nat.log2 (coveringNumber (δ / 4) J).toNat) ^ q
              * coveringNumber (δ / 4) J
            + c * Cp d p q) := by
  rcases isEmpty_or_nonempty J with hJ_empty | hJ_nonempty
  · simp
  -- keep the `Nonempty ↥J` instance: `simp` below otherwise fails this search repeatedly
  have : Nonempty J := hJ_nonempty
  replace hJ_nonempty : J.Nonempty := Set.nonempty_coe_sort.mp hJ_nonempty
  have hε' : Metric.ediam J < ∞ := hJ.ediam_lt_top
  let ε₀ := (Metric.ediam J).toNNReal
  rcases eq_zero_or_pos ε₀ with hε₀_eq_zero | hε₀_pos
  · simp only [ENNReal.toNNReal_eq_zero_iff, hε'.ne, or_false, ε₀] at hε₀_eq_zero
    suffices ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P = 0
      by simp [this]
    refine DOZZ.Proofs.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero' hX hJ_finite.countable ?_
    refine fun s t ↦ le_antisymm ?_ zero_le
    calc edist s t
    _ ≤ Metric.ediam J := Metric.edist_le_ediam_of_mem s.2 t.1.2
    _ = 0 := hε₀_eq_zero
  have hδ_le_mul : δ ≤ ε₀ * 4 := by
    rw [← ENNReal.coe_toNNReal hε'.ne, ENNReal.div_le_iff (by simp) (by simp)] at hδ_le
    norm_cast at hδ_le
  have hδ_div_pos : 0 < (δ / (ε₀ * 4)) := by
    positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (ε₀ : ℝ≥0∞) * 2⁻¹ ^ k <
      ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t := by
    have := exists_nat_pow_lt_iInf hε' hJ_finite hJ_nonempty
    convert this
    simp [ε₀, ENNReal.coe_toNNReal hε'.ne]
  -- introduce covers
  have hε₀_mul_pos n : 0 < ε₀ * 2⁻¹ ^ n := by positivity
  let C' : ℕ → Set T := fun n ↦ minimalCover (ε₀ * 2⁻¹ ^ n) J
  have hC'_subset n : C' n ⊆ J := minimalCover_subset
  have hC'_fin n : (C' n).Finite := finite_minimalCover
  have hC'_card n : (C' n).encard = coveringNumber (ε₀ * 2⁻¹ ^ n) J :=
    encard_minimalCover (DOZZ.Proofs.TotallyBounded.coveringNumber_ne_top hJ_finite.totallyBounded (by positivity))
  have hC' n : IsCover (ε₀ * 2⁻¹ ^ n) J (C' n) :=
    isCover_minimalCover (DOZZ.Proofs.TotallyBounded.coveringNumber_ne_top hJ_finite.totallyBounded (by positivity))
  let C : ℕ → Finset T := fun n ↦ (hC'_fin n).toFinset
  have hC_subset n : (C n : Set T) ⊆ J := by simpa [C] using hC'_subset n
  have hC_card n : #(C n) = coveringNumber (ε₀ * 2⁻¹ ^ n) J := by
    simp only [← hC'_card n, C, ← Set.Finite.encard_eq_coe_toFinset_card]
  have hC n : IsCover (ε₀ * 2⁻¹ ^ n) J (C n) := by simpa [C] using hC' n
  -- change the supremum over `J` to a supremum over `C k`
  rw [← lintegral_sup_cover_eq_of_lt_iInf_dist hX hJ_finite (hC k) (hC_subset k) (δ := δ)]
  swap; · simpa [ENNReal.inv_pow] using hk
  -- deal with the possibility that `δ < ε₀ * 2⁻¹ ^ k` (the l.h.s. is zero in this case)
  rcases lt_or_ge δ (ε₀ * 2⁻¹ ^ k) with hδ_lt | hδ_ge
  · suffices ∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P = 0
      by simp [this]
    refine DOZZ.Proofs.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero' hX ?_ ?_
    · exact (hJ_finite.subset (hC_subset k)).countable
    intro s t
    by_contra! h_pos
    replace h_pos := h_pos.bot_lt
    rw [bot_eq_zero] at h_pos
    have hδ_lt_st : δ < edist s t := by
      refine (lt_trans ?_ hk).trans_le ?_
      · have hδ_lt'' : δ <((ε₀ * 2⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := mod_cast hδ_lt
        simpa [ENNReal.inv_pow] using hδ_lt''
      refine (iInf_le _ ⟨s, hC_subset k s.2⟩).trans ?_
      exact (iInf_le _ ⟨t.1, hC_subset k t.1.2⟩).trans (iInf_le _ h_pos)
    exact not_le.mpr hδ_lt_st t.2
  -- introduce `m` such that `ε₀ * 2⁻¹ ^ m ≤ δ ≤ ε₀ * 4 * 2⁻¹ ^ m` and `m ≤ k`
  let m := min k ⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊
  have hmk : m ≤ k := min_le_left _ _
  have hm' : m ≤ ⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊ := min_le_right _ _
  have hδ_eq_logb : δ = ε₀ * 4 * 2⁻¹ ^ Real.logb 2⁻¹ (δ / (ε₀ * 4)) := by
    symm
    ext -- go to ℝ
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, NNReal.coe_inv]
    rw [mul_assoc, Real.rpow_logb (by simp) (by simp) (by positivity)]
    field
  have hmδ : ε₀ * 2⁻¹ ^ m ≤ δ := by
    unfold m
    rcases le_total k ⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊ with hk | hk
    · rwa [min_eq_left hk]
    · rw [min_eq_right hk]
      calc ε₀ * 2⁻¹ ^ ⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊
      _ = ε₀ * 4 * 2⁻¹ ^ ((⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊ : ℝ) + 2) := by
        rw [mul_assoc]
        congr
        rw [NNReal.rpow_add (by simp), mul_comm 4, mul_assoc]
        norm_num
      _ ≤ ε₀ * 4 * 2⁻¹ ^ Real.logb 2⁻¹ (δ / (ε₀ * 4)) := by
        gcongr _ * ?_
        refine NNReal.rpow_le_rpow_of_exponent_ge (by simp) (by simp) ?_
        refine le_trans (Nat.le_ceil _) ?_
        norm_cast
        exact (Nat.ceil_le_floor_add_one _).trans (by simp)
      _ = δ := hδ_eq_logb.symm
  have hmδ₂ : δ ≤ ε₀ * 4 * 2⁻¹ ^ m := by
    calc δ
    _ = ε₀ * 4 * 2⁻¹ ^ Real.logb 2⁻¹ (δ / (ε₀ * 4)) := hδ_eq_logb
    _ ≤ ε₀ * 4 * 2⁻¹ ^ (⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊ : ℝ) := by
      gcongr _ * ?_
      refine NNReal.rpow_le_rpow_of_exponent_ge (by simp) (by simp) ?_
      exact Nat.floor_le (by
        refine Real.logb_nonneg_of_base_lt_one (by simp) (by norm_num) hδ_div_pos ?_
        norm_cast
        field_simp
        exact hδ_le_mul)
    _ = ε₀ * 4 * 2⁻¹ ^ ⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊ := by simp
    _ ≤ ε₀ * 4 * 2⁻¹ ^ m := by
      bound
  -- change the scale: go to `C m`
  refine (scale_change_lintegral_iSup hX δ m k).trans ?_
  -- cut into two terms and apply previous lemmas
  simp_rw [mul_add]
  gcongr ?_ + ?_
  · have h_fst := lintegral_sup_rpow_edist_cover_rescale hX hJ_finite
        hC hC_subset hC_card (by positivity) hδ_le_mul hmδ hmδ₂ (m := m) (min_le_left _ _)
    grw [h_fst]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hX.q_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hX.q_pos.le]
    simp_rw [← mul_assoc]
    conv_lhs => lhs; lhs; lhs; equals 2 ^ (2 * p + 4 * q + 1) * M =>
      calc ((2 : ℝ≥0∞) ^ p * 2 ^ (p + 1)) * M * 16 ^ q
      _ = (2 ^ (2 * p) * 2) * M * 2 ^ (4 * q) := by
        rw [ENNReal.rpow_add _ _ (by simp) (by simp), ENNReal.rpow_one, ← mul_assoc,
          ← ENNReal.rpow_add _ _ (by simp) (by simp), ← two_mul,
          ENNReal.rpow_mul, ENNReal.rpow_mul]
        norm_cast
      _ = (2 ^ (2 * p) * 2 ^ (4 * q) * 2) * M := by ring
      _ = 2 ^ (2 * p + 4 * q + 1) * M := by
        rw [mul_comm, mul_assoc, mul_comm,
          ENNReal.rpow_add _ _ (by simp) (by simp), ENNReal.rpow_add _ _ (by simp) (by simp),
          ENNReal.rpow_one]
        ac_rfl
    refine le_of_eq ?_
    calc 2 ^ (2 * p + 4 * q + 1) * (M : ℝ≥0∞) * δ ^ q * (coveringNumber (δ / 4) J).toNat.log2 ^ q
        * coveringNumber (δ / 4) J
    _ = 2 ^ (2 * p + 4 * q + 1) * M * (δ ^ (q - d) * δ ^ d)
        * (coveringNumber (δ / 4) J).toNat.log2 ^ q * coveringNumber (δ / 4) J := by
      rw [← ENNReal.rpow_add _ _ (mod_cast hδ) (by simp)]
      ring_nf
    _ = _ := by ring
  · -- massage it a bit and apply `second_term_bound`
    simp_rw [add_assoc]
    rw [ENNReal.rpow_add _ _ (by positivity) (by simp)]
    simp_rw [mul_assoc]
    rw [ENNReal.rpow_mul]
    norm_num
    gcongr _ * ?_
    simp_rw [← mul_assoc]
    refine (second_term_bound hX ?_ hC hC_subset hC_card hdq_lt hJ hmk).trans ?_
    · simp [ε₀, ENNReal.coe_toNNReal hε'.ne]
    -- now use `ε₀ * 2⁻¹ ^ m ≤ δ` to get the result
    rw [mul_assoc _ (ε₀ : ℝ≥0∞)]
    have hmδ' : (ε₀ : ℝ≥0∞) * 2⁻¹ ^ m ≤ δ := by
      have hmδ'' : ((ε₀ * 2⁻¹ ^ m : ℝ≥0) : ℝ≥0∞) ≤ δ := mod_cast hmδ
      simpa [ENNReal.inv_pow] using hmδ''
    grw [hmδ']
    swap; · positivity
    gcongr ?_ * _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by bound)]
    calc 2 ^ d * M * c * (2 ^ (q - d) * δ ^ (q - d))
    _ = 2 ^ d * 2 ^ (q - d) * M * δ ^ (q - d) * c := by ring
    _ = 2 ^ q * M * δ ^ (q - d) * c := by
      rw [← ENNReal.rpow_add _ _ (by simp) (by simp)]
      ring_nf
    _ ≤ 2 ^ (4 * q + 1) * M * δ ^ (q - d) * c := by
      gcongr
      · norm_cast
      linarith

theorem finite_set_bound_of_edist_le (hJ : HasBoundedCoveringNumber J c d)
    (hJ_finite : J.Finite) (hX : IsAEKolmogorovProcess X P p q M) (hc : c ≠ ∞)
    (hd_pos : 0 < d) (hdq_lt : d < q) (hδ : δ ≠ 0) :
    ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ (2 * p + 4 * q + 1) * M * c * δ ^ (q - d)
        * (4 ^ d * ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d)) ^ q
            + Cp d p q) := by
  by_cases hδ_le : δ / 4 ≤ Metric.ediam J
  · have h_diam_lt_top := hJ.ediam_lt_top
    refine (finite_set_bound_of_edist_le_of_le_diam hJ hJ_finite hX hd_pos hdq_lt hδ
      hδ_le).trans ?_
    simp_rw [mul_assoc]
    gcongr _ * (_ * ?_)
    simp_rw [mul_add, ← mul_assoc]
    gcongr ?_ + ?_
    · rw [mul_comm c]
      simp_rw [mul_assoc]
      gcongr _ * ?_
      simp_rw [← mul_assoc]
      have hJ' : coveringNumber (δ / 4) J ≤ c * 4 ^ d * δ⁻¹ ^ d := by
        refine (hJ.coveringNumber_le _ (by simpa)).trans_eq ?_
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_div, ENNReal.coe_ofNat]
        rw [ENNReal.inv_div, ENNReal.div_rpow_of_nonneg, div_eq_mul_inv, ENNReal.coe_inv hδ,
          ENNReal.inv_rpow]
        · ring
        · exact hd_pos.le
        · simp
        · exact .inr <| mod_cast hδ
      have hJ'' : Nat.log2 (coveringNumber (δ / 4) J).toNat
          ≤ ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d)) := by
        by_cases h0 : Nat.log2 (coveringNumber (δ / 4) J).toNat = 0
        · simp [h0]
        refine (ENNReal.natCast_le_ofReal h0).mpr ?_
        calc (Nat.log2 (coveringNumber (δ / 4) J).toNat : ℝ)
        _ ≤ Real.logb 2 (coveringNumber (δ / 4) J).toNat := Real.log2_le_logb _
        _ ≤ Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d) := by
          have h_ne_top : coveringNumber (δ / 4) J ≠ ⊤ := by
            refine (hJ.coveringNumber_lt_top ?_ hc hd_pos.le).ne
            simp [hδ]
          gcongr
          · simp
          · by_contra h_eq
            simp only [Nat.cast_pos, not_lt, nonpos_iff_eq_zero, ENat.toNat_eq_zero, h_ne_top,
              or_false] at h_eq
            simp [h_eq] at h0
          conv_rhs => equals (c * 4 ^ d * δ⁻¹ ^ d).toReal =>
            simp [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
          rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
          · refine le_trans (le_of_eq ?_) hJ'
            norm_cast
            simp [h_ne_top]
          · finiteness
      have hX.q_pos_pos : 0 < q := hd_pos.trans hdq_lt
      calc (δ : ℝ≥0∞) ^ d * (Nat.log2 (coveringNumber (δ / 4) J).toNat) ^ q
          * (coveringNumber (δ / 4) J)
      _ ≤ δ ^ d * ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d)) ^ q
          * (c * 4 ^ d * δ⁻¹ ^ d) := by gcongr
      _ = c * 4 ^ d * ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d)) ^ q := by
        rw [ENNReal.coe_inv hδ, ENNReal.inv_rpow]
        simp_rw [mul_assoc]
        rw [mul_comm]
        simp_rw [← mul_assoc, mul_assoc]
        rw [ENNReal.inv_mul_cancel]
        · ring
        · simp [hδ]
        · finiteness
    · exact le_of_eq (by ring)
  refine (finite_set_bound_of_edist_le_of_diam_le hJ hJ_finite hX hd_pos hdq_lt ?_).trans ?_
  · exact (not_le.mp hδ_le).le
  calc 4 ^ p * 2 ^ q * ↑M * c * δ ^ (q - d) * Cp d p q
  _ ≤ 2 ^ (2 * p + 4 * q + 1) * ↑M * c * δ ^ (q - d) * Cp d p q := by
    gcongr
    rw [ENNReal.rpow_add _ _ (by positivity) (by simp),
      ENNReal.rpow_add _ _ (by positivity) (by simp), mul_assoc, ENNReal.rpow_one, ENNReal.rpow_mul]
    gcongr
    · exact hX.p_pos.le
    · norm_num
    calc (2 : ℝ≥0∞) ^ q
    _ ≤ 2 ^ (4 * q + 1) := by
      gcongr
      · norm_cast
      · linarith
    _ = 2 ^ (4 * q) * 2 := by
      rw [ENNReal.rpow_add _ _ (by positivity) (by simp), ENNReal.rpow_one]
  _ ≤ 2 ^ (2 * p + 4 * q + 1) * ↑M * c * δ ^ (q - d) *
      (4 ^ d * ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d)) ^ q
      + Cp d p q) := by
    rw [mul_add]
    exact le_add_self

end Together

end DOZZ.Proofs

end

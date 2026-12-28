module

public import DOZZ.GFF.LogPairing
public import DOZZ.GFFStructure.AnnularCircleEnergy
import Mathlib.Analysis.Convolution
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFF.Potential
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
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import DOZZ.GFF.RadialEnergy
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal Interval

namespace DOZZ.Proofs

/-- Integrable planar functions remain integrable after the polar Jacobian is included. -/
theorem integrable_polarJacobian {f : ℂ → ℝ} (hf : Measurable f) (hi : Integrable f) :
    Integrable (fun p  => p.1 * f (Complex.polarCoord.symm p))
      (volume.restrict Complex.polarCoord.target) := by
  refine ⟨(show Measurable _ by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop).aestronglyMeasurable, (hasFiniteIntegral_iff_enorm).mpr ?_⟩
  exact Eq.trans_lt (by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem Complex.polarCoord.open_target.measurableSet] with p hp
          simp [Real.enorm_eq_ofReal hp.1.le]) ((Complex.lintegral_comp_polarCoord_symm _).trans_lt hi.hasFiniteIntegral)

variable (x : ℂ) (f : TestFn) {h : ℂ → ℝ} (r : ℝ) (hh : Continuous h) {M : ℝ}

include hh in
/-- The annular integral is a mixture of circle averages with the radial law
`DOZZ.annularRadiusLaw`. -/
theorem integral_annular_mul_eq_radial_average {n : ℕ} :
     ∫ z, DOZZ.annularProbabilityDensity n z * h z  =
      ∫ t in Ioi 0, DOZZ.annularRadiusLaw n t * Real.circleAverage h 0 t := by
  let F (z : ℂ) := DOZZ.annularProbabilityDensity n z * h z
  have hFc : Continuous F := (DOZZ.continuous_annularProbabilityDensity n).mul hh
  have hp := integrable_polarJacobian hFc.measurable (hFc.integrable_of_hasCompactSupport
                             (DOZZ.hasCompactSupport_annularProbabilityDensity n).mul_right)
  have ht : (volume : Measure _).restrict Complex.polarCoord.target =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Complex.polarCoord_target, Measure.prod_restrict, Measure.volume_eq_prod]
  change  ∫ z, F z  = _
  rw [← Complex.integral_comp_polarCoord_symm F]
  simp only [smul_eq_mul]
  rw [ht] at hp
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htpos
  have hpolar θ : Complex.polarCoord.symm (t, θ) = circleMap 0 t θ := by
    simp [circleMap, Complex.exp_mul_I]
  calc
    _ = ∫ θ in Ioo (-Real.pi) Real.pi,
         t * DOZZ.annularProbabilityRadial n t  * h (circleMap 0 t θ) := by
      grind [DOZZ.annularProbabilityDensity_eq_radial, norm_circleMap_zero]
    _ =  t * DOZZ.annularProbabilityRadial n t  *
        (2 * Real.pi * Real.circleAverage h 0 t) := by
      rw [integral_const_mul, DOZZ.integral_circleAngle_eq_twoPi_mul_circleAverage]
    _ = _ := by unfold DOZZ.annularRadiusLaw; ring

/-- The radial annular probability laws concentrate at radius one. -/
theorem tendsto_integral_annularRadiusLaw_mul (a : ℝ → ℝ) (ha : Continuous a) :
    Tendsto (fun n => ∫ t in Ioi 0, DOZZ.annularRadiusLaw n t * a t)
      atTop (𝓝 (a 1)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨η, hη, hηbound⟩ := Metric.continuousAt_iff.mp (ha.continuousAt (x := 1)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (eventually_atTop.mp ((show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop _ by
      convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (tendsto_add_atTop_nat 2) using 1
      grind).eventually (gt_mem_nhds hη)))
  refine ⟨N, fun n hn => ?_⟩
  have hρi := DOZZ.integrable_annularRadiusLawOn n
  have hai : Integrable (fun t => _ * a t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((DOZZ.continuous_annularRadiusLaw n).mul ha).integrable_of_hasCompactSupport
      (DOZZ.hasCompactSupport_annularRadiusLaw n).mul_right).restrict
  have herror : |(∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t * a t) - a 1| ≤ ε / 2 := by
    rw [show (∫ t in Ioi _, DOZZ.annularRadiusLaw .. * a t) - a 1 =
        ∫ t in Ioi _, DOZZ.annularRadiusLaw .. * (a t - a 1) by
        have hconst : (∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t * a 1) = a 1 := by
          simp [integral_mul_const, DOZZ.integral_annularRadiusLaw]
        calc
          _ = (∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t * a t) -
              (∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t * a 1) := by grind
          _ = _ := by
            rw [← integral_sub hai (hρi.mul_const _)]
            field_simp]
    exact (abs_integral_le_integral_abs.trans (by
       apply integral_mono_ae (show Integrable (fun t => DOZZ.annularRadiusLaw .. * (a t - a 1))
           _ by
           convert hai.sub (hρi.mul_const (a 1)) using 1
           ext t
           simp
           ring).norm (hρi.const_mul (ε / 2))
       filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
       by_cases hz : DOZZ.annularRadiusLaw n t = 0
       · simp [hz]
       · rw [Real.norm_eq_abs, abs_mul,
           abs_of_nonneg (DOZZ.annularRadiusLaw_nonneg n ht)]
         exact (mul_le_mul_of_nonneg_left ((hηbound (by
               rw [Real.dist_eq]
               exact (DOZZ.annularProfile_radius_bound n t (by
                   grind [DOZZ.annularRadiusLaw, DOZZ.annularProbabilityRadial])).trans (hN n hn))).le) (DOZZ.annularRadiusLaw_nonneg n ht)).trans_eq
           (mul_comm ..))).trans_eq (by simp [integral_const_mul, DOZZ.integral_annularRadiusLaw])
  rw [Real.dist_eq]
  linarith

include hh

/-- Continuous bounded functions converge under the unit-annulus approximations to arclength. -/
theorem tendsto_integral_annular_mul (hb : ∀ z, ‖h z‖ ≤ M) :
    Tendsto (fun n => ∫ z, DOZZ.annularProbabilityDensity n z * h z)
      atTop (𝓝 (Real.circleAverage h 0 1)) := by
  simp_rw [integral_annular_mul_eq_radial_average hh]
  apply tendsto_integral_annularRadiusLaw_mul <;> fun_prop

/-- Translated and scaled annuli converge to their circle for bounded continuous functions. -/
theorem tendsto_integral_circleAnnular_mul_bounded (hb : ∀ z, ‖h z‖ ≤ M) :
    Tendsto (fun n => ∫ z, circleAnnularDensity x r n z * h z)
      atTop (𝓝 (∫ z, h z ∂circleMeasure x r)) := by
  simp_rw [integral_circleAnnularDensity_mul]
  rw [integral_circleMeasure_eq_circleAverage x r hh.measurable,
    ← show Real.circleAverage (fun z => h (Real.exp (-r) • z + x)) 0 1 = Real.circleAverage h .. by
      unfold Real.circleAverage
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]
      ring_nf]
  apply tendsto_integral_annular_mul (by fun_prop) fun z => hb _

/-- A common compact cutoff removes the global boundedness premise. Every continuous
potential therefore converges under the transported annular densities. -/
theorem tendsto_integral_circleAnnular_mul :
    Tendsto (fun n => ∫ z, circleAnnularDensity x r n z * h z)
      atTop (𝓝 (∫ z, h z ∂circleMeasure x r)) := by
  let R := ‖x‖ + 2 * Real.exp (-r)
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, by positivity, lt_add_one R⟩
  let g (z : ℂ) := b z * h z
  have hg : Continuous g := b.continuous.mul hh
  obtain ⟨M, hM⟩ := b.hasCompactSupport.mul_right.exists_bound_of_continuous hg
  have heq n : (fun z => circleAnnularDensity x r n z * g z) =
      fun z => circleAnnularDensity x r n z * h z := by
    funext z
    by_cases hz : circleAnnularDensity x r n z = 0
    · grind
    · simp only [g, b.one_of_mem_closedBall (support_circleAnnularDensity_subset x r n hz), one_mul]
  have hae : g =ᵐ[circleMeasure x r] h := by
    filter_upwards [ show ∀ᵐ z ∂circleMeasure .., z ∈ closedBall (0 : ℂ) (‖x‖ + 2 * Real.exp (-r)) by
        filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
        rw [mem_closedBall, dist_zero_right]
        calc
          _ = ‖ z - x  + x‖ := by simp
          _ ≤ _ := (norm_add_le ..).trans (by grind [Real.exp_pos]) ] with z hz
    simp [g, b.one_of_mem_closedBall hz]
  simpa only [heq, integral_congr_ae hae] using  tendsto_integral_circleAnnular_mul_bounded x r hg hM

omit hh

/-- A common-support uniform approximation preserves weak convergence to the circle,
regardless of the heights of the continuous annular probability densities. -/
theorem tendsto_integral_testFn_mul_of_circleAnnular_approx (f : ℕ → TestFn) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hεlim : Tendsto ε atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) (hs : ∀ n, Function.support (f n) ⊆ closedBall 0 R) (hρs : ∀ n, Function.support (circleAnnularDensity x r n) ⊆ closedBall 0 R) (he : ∀ n z, |f n z - circleAnnularDensity x r n z| ≤ ε n) {k : ℂ → ℝ} (hk : Continuous k) :
    Tendsto (fun n => ∫ z, f n z * k z) atTop (𝓝 (∫ z, k z ∂circleMeasure x r)) := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  let D  := ∫ z, |b z * k z|
  have hfi n : Integrable (fun z => f n z * _) :=
    ((f n).continuous.mul hk).integrable_of_hasCompactSupport (f n).hasCompactSupport.mul_right
  have hρi n : Integrable (fun z => _ * k z) :=
    ((continuous_circleAnnularDensity x r n).mul hk).integrable_of_hasCompactSupport
      (hasCompactSupport_circleAnnularDensity ..).mul_right
  have hbound n : |(∫ z, f n z * k z) - (∫ z, circleAnnularDensity x r n z * k z)| ≤ ε n * D := by
    let e (z : ℂ) := f n z - circleAnnularDensity x r n z
    have hb := abs_integral_weighted_le volume (fun _ => b.nonneg) e k _ (by
        convert (hfi n).sub (hρi n) using 1
        grind [Pi.sub_apply]) ((b.continuous.mul hk).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right) (abs_le_bump_of_support hR (hε n) e (by
        intro z hz
        by_contra h
        have hf0 : f n z = 0 := by
          by_contra hne
          exact h (hs n hne)
        have hρ0 : circleAnnularDensity x r n z = 0 := by
          by_contra hne
          exact h (hρs n hne)
        exact hz (by grind)) (he n))
    have hval : (∫ z, f n z * k z) - (∫ z, circleAnnularDensity x r n z * k z) =
        ∫ z, e z * k z := by
      rw [← integral_sub (hfi n) (hρi n)]
      congr 1
      grind
    grind
  have hsum := (show Tendsto
      (fun n => (∫ z, f n z * k z) - (∫ z, circleAnnularDensity x r n z * k z))
      atTop _ by
      have hlim : Tendsto (fun n => ε n * D) atTop (𝓝 0) := by
        simpa using hεlim.mul_const D
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim
      · intro n
        grind
      · intro n
        grind).add (tendsto_integral_circleAnnular_mul x r hk)
  grind

/-- Actual smooth energy approximants also converge against every continuous potential. -/
theorem exists_testFn_circleEnergyGap_and_integral_tendsto :
    ∃ f : ℕ → TestFn,
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) ∧
      ∀ k , Continuous k → Tendsto (fun n => ∫ z, f n z * k z) atTop
        (𝓝 (∫ z, k z ∂circleMeasure x r)) := by
  obtain ⟨f, hs, he, hg⟩ := exists_testFn_circleEnergyGap_tendsto_zero x r
  refine ⟨f, hg, ?_⟩
  intro k hk
  exact tendsto_integral_testFn_mul_of_circleAnnular_approx x r f (fun n => by positivity) (by
      convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (tendsto_add_atTop_nat 2) using 1
      grind) (by positivity) (fun n => (subset_tsupport _).trans (hs n)) (fun n => (support_circleAnnularDensity_subset ..).trans
      (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))) (fun n z => (he ..).le) hk

/-- The same smooth tests simultaneously approximate every mixed circle pairing. -/
theorem exists_testFn_circleEnergyGap_and_cross_tendsto :
    ∃ f : ℕ → TestFn,
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) ∧
      ∀ y s, Tendsto (fun n => circleCross y s (f n)) atTop
        (𝓝 (∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure x r)) := by
  obtain ⟨f, hg, hw⟩ := exists_testFn_circleEnergyGap_and_integral_tendsto x r
  exact ⟨f, hg, fun y s => hw _ (continuous_circleKernelPotential ..)⟩

/-- The planar logarithmic singularity is locally integrable, from the stronger local
square-integrability estimate `DOZZ.integrable_log_norm_sq_on_ball`. -/
theorem locallyIntegrable_logNorm :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨R, _, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  let _ := (isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) R)))
  have hm : MemLp (fun z  => Real.log ‖z‖) 2
      (volume.restrict (ball (0 : ℂ) R)) :=
    DOZZ.memLp_two_of_integrable_norm_sq
      (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
      (by simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using DOZZ.integrable_log_norm_sq_on_ball R)
  have hi : IntegrableOn _ _ volume :=
    hm.integrable (by norm_num)
  exact hi.mono_set (fun z hz => by
simp_all)

/-- The potential of a smooth compact test is continuous despite the logarithmic singularity. -/
theorem continuous_testKernelPotential :
    Continuous  fun z  => ∫ w, gffKernel z w * f w  := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hraw z : Integrable  fun w => f w *  -Real.log ‖z - w‖   :=
    f.hasCompactSupport.convolutionExists_left (L := L) f.continuous locallyIntegrable_logNorm.neg z
  have hfi : Integrable f (volume : _) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have heq z :  ∫ w, gffKernel z w * f w  =
      (∫ w, f w *  -Real.log ‖z - w‖ ) +
        Real.log (normPlus z) * (∫ w, f w) +  ∫ w, f w * Real.log (normPlus w)  := by
    have hpoint w : gffKernel z w * f w =
         f w *  -Real.log ‖z - w‖  + Real.log (normPlus z) * f w  +
          f w * Real.log (normPlus w) := by
      unfold gffKernel
      ring
    simp_rw [hpoint]
    have hfirst := integral_add (hraw z) (hfi.const_mul (Real.log (normPlus z)))
    have hsecond := integral_add ((hraw z).add (hfi.const_mul (Real.log (normPlus z)))) ((f.continuous.mul continuous_log_normPlus).integrable_of_hasCompactSupport
                                                                                           f.hasCompactSupport.mul_right)
    simp_all [integral_const_mul]
  simp_rw [heq]
  exact ((f.hasCompactSupport.continuous_convolution_left
(L := L) f.continuous locallyIntegrable_logNorm.neg).add (continuous_log_normPlus.mul_const _)).add continuous_const

/-- Every section of the pinned kernel weighted by a smooth compact test is integrable. -/
theorem integrable_testKernel_section (z : ℂ) :
    Integrable  fun w => gffKernel z w * f w  := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hloc := locallyIntegrable_logNorm.neg
  have hraw : Integrable  fun w => f w *  -Real.log ‖z - w‖   :=
    f.hasCompactSupport.convolutionExists_left (L := L) f.continuous hloc z
  have hfi : Integrable f (volume : _) := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hpin : Integrable  fun w => f w * _  :=
    (f.continuous.mul continuous_log_normPlus).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  convert  (hraw.add (hfi.const_mul (Real.log (normPlus z)))).add hpin  using 1
  grind [gffKernel, Pi.add_apply]

end DOZZ.Proofs

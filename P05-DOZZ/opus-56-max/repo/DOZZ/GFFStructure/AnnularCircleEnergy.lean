module

public import DOZZ.GFF.LogPairing
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFF.Potential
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
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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
public import DOZZ.GFF.AnnularEnergyConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import DOZZ.GFF.RadialEnergy
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import DOZZ.GFF.EnergyPositivity
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace DOZZ.Proofs

/-- The pinned bilinear energy also makes sense for continuous compactly supported densities. -/
def densityEnergy (f g : ℂ → ℝ) : ℝ :=
  ∫ p : ℂ × ℂ, f p.1 * gffKernel p.1 p.2 * g p.2

variable {α : Type*} {f : ℂ → ℝ} (x : ℂ) [MeasurableSpace α] (μ : Measure α) {g : ℂ → ℝ} {R : ℝ}
  (r : ℝ) {M : ℝ} {b : α → ℝ} (hf : Continuous f) (n : ℕ) {z : ℂ} (hR : 0 < R) (hM : 0 ≤ M)
  (hg : Continuous g) (hsf : HasCompactSupport f) {k : ℕ} (hbn : ∀ a, 0 ≤ b a)
  (hsg : HasCompactSupport g)

include hf hg hsf hsg in
/-- Continuous compactly supported densities have an integrable pinned pairing. -/
theorem integrable_densityEnergy :
    Integrable (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2 * g p.2)
      volume := by
  have hfint : Integrable f (volume : _) := hf.integrable_of_hasCompactSupport hsf
  have hgint : Integrable g (volume : _) := hg.integrable_of_hasCompactSupport hsg
  have hfp : Integrable  fun z => _ * Real.log (normPlus z)  :=
    (hf.mul continuous_log_normPlus).integrable_of_hasCompactSupport hsf.mul_right
  have hgp : Integrable  fun z => _ * Real.log (normPlus z)  :=
    (hg.mul continuous_log_normPlus).integrable_of_hasCompactSupport hsg.mul_right
  convert ((DOZZ.integrable_logKernelPair hf hg hsf hsg).add (hfp.mul_prod hgint)).add (hfint.mul_prod hgp) using 1
  grind [gffKernel, Pi.add_apply]

/-- On smooth tests the extended bilinear energy is exactly the covariance `DOZZ.gffCov`. -/
theorem densityEnergy_testFn (f g : TestFn) : densityEnergy f g = gffCov f g :=
  (DOZZ.gffCov_eq_integral_gffKernel f g).1.symm

include hbn in
/-- Weighted dominated convergence, with a bound on the density rather than on the kernel. -/
theorem tendsto_integral_weighted (u : ℕ → α → ℝ) (v k : α → ℝ) (hu : ∀ n, Measurable (u n)) (hk : Measurable k) (hb : Integrable (fun a => b a * k a) μ) (hbound : ∀ n a, |u n a| ≤ M * b a) (hlim : ∀ a, Tendsto (fun n => u n a) atTop (𝓝 (v a))) :
    Tendsto (fun n => ∫ a, u n a * k a ∂μ) atTop (𝓝 (∫ a, v a * k a ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun a => M * |b a * k a|) (fun n => ((hu n).mul hk).aestronglyMeasurable)
    (hb.norm.const_mul M) (fun n => ?_) ?_
  · filter_upwards with a
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hbound ..) (abs_nonneg _)).trans_eq (by grind [abs_of_nonneg])
  · filter_upwards with a
    exact (hlim a).mul_const _

/-- A common compact cutoff bounds every function supported in its inner ball. -/
theorem abs_le_bump_of_support {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (f : ℂ → ℝ) (hs : Function.support f ⊆ closedBall 0 R)
    (hf : ∀ z, |f z| ≤ M) (z : ℂ) :
    |f z| ≤ M * (⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)) z := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  by_cases hz : z ∈ Function.support f
  · rw [b.one_of_mem_closedBall (hs hz), mul_one]
    grind
  · rw [show f z = 0 by simp_all, abs_zero]
    exact mul_nonneg hM b.nonneg

include hR hM in
/-- Pointwise convergence of uniformly bounded densities on a common compact support
implies convergence of their full pinned energies, including the diagonal singularity. -/
theorem tendsto_densityEnergy_of_common_support {f : ℕ → ℂ → ℝ} (hf : ∀ n, Measurable (f n)) (hs : ∀ n, Function.support (f n) ⊆ closedBall 0 R) (hb : ∀ n z, |f n z| ≤ M) (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => densityEnergy (f n) (f n)) atTop (𝓝 (densityEnergy g g)) := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  convert (tendsto_integral_weighted (b := (fun p : ℂ × ℂ => b p.1 * b p.2)) (M := M * M) volume (fun p => mul_nonneg b.nonneg b.nonneg) (fun (n : ℕ) p => f n p.1 * f n p.2) _ (fun p  => gffKernel p.1 p.2) (fun n => ((hf n).comp measurable_fst).mul (by fun_prop)) (by fun_prop [gffKernel, normPlus]) (by
    convert (integrable_densityEnergy b.continuous b.continuous
   b.hasCompactSupport b.hasCompactSupport) using 1
    grind) (by
    intro n p
    rw [abs_mul]
    exact (mul_le_mul (abs_le_bump_of_support hR hM (f n) (hs n) (hb n) p.1)
            (abs_le_bump_of_support hR hM (f n) (hs n) (hb n) p.2)
            (abs_nonneg _) (mul_nonneg hM b.nonneg)).trans_eq (by ring)) fun p => (hl p.1).mul (hl p.2)) using 1 <;> simp only [densityEnergy, mul_comm, mul_left_comm]

/-- The potential of a nondegenerate circle is continuous, including at points of the circle. -/
theorem continuous_circleKernelPotential :
    Continuous  fun z => ∫ w, gffKernel z w ∂circleMeasure x r  := by
  simp_rw [integral_gffKernel_circleMeasure]
  exact (((continuous_const.max (by fun_prop)).log
            fun z => ne_of_gt (by positivity)).neg.add continuous_log_normPlus).add continuous_const

/-- The energy gap extended to continuous compactly supported planar densities. -/
def densityCircleGap (x : ℂ) (r : ℝ) (f : ℂ → ℝ) : ℝ :=
  densityEnergy f f - 2 * (∫ z, f z * ∫ w, gffKernel z w ∂circleMeasure x r) +
    circleSelfEnergy x r

/-- The extension agrees with the energy gap `DOZZ.circleEnergyGap` on tests. -/
theorem densityCircleGap_testFn (f : TestFn) :
    densityCircleGap x r f = circleEnergyGap x r f := by
  rw [densityCircleGap, densityEnergy_testFn]
  rfl

include hR hM in
/-- Common-support convergence also controls the mixed circle energy, whose integrated
potential is continuous even though the original logarithmic kernel is singular. -/
theorem tendsto_densityCircleGap_of_common_support {f : ℕ → ℂ → ℝ} (hf : ∀ n, Measurable (f n)) (hs : ∀ n, Function.support (f n) ⊆ closedBall 0 R) (hb : ∀ n z, |f n z| ≤ M) (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => densityCircleGap x r (f n)) atTop (𝓝 (densityCircleGap x r g)) := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  have hp := continuous_circleKernelPotential x r
  exact ((tendsto_densityEnergy_of_common_support hR hM hf hs hb hl).sub
    ((tendsto_integral_weighted  volume (fun _ => b.nonneg) f g _ hf hp.measurable ((b.continuous.mul hp).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right) (fun n => abs_le_bump_of_support hR hM _ (hs n) (hb n)) hl).const_mul 2)).add_const _

include hg hR in
/-- Every continuous compactly supported density can be approximated by smooth tests in
circle energy. The support is enlarged once and then remains fixed throughout the limit. -/
theorem exists_testFn_tendsto_densityCircleGap (hs : tsupport g ⊆ closedBall 0 R) :
    ∃ f : ℕ → TestFn,
      (∀ n, tsupport (f n) ⊆ closedBall 0 (R + 1)) ∧
      (∀ n z, |f n z - g z| < 1 / (n + 2)) ∧
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 (densityCircleGap x r g)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 2)
  have hε n : 0 < ε n := by positivity
  have hex n := exists_testFn_uniform_approx hg hR hs (hε n)
  choose f hf using hex
  have hcompact : HasCompactSupport g :=
    (isCompact_closedBall ..).of_isClosed_subset isClosed_closure hs
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuous hg
  have hM0  := (norm_nonneg _).trans (hM 0)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    grind
  have hbound n z : |f n z| ≤ M + 1 := by
    have hεle : ε n ≤ 1 := by
      bound
    have hgM : |g z| ≤ M := by bound
    grind
  have hl z : Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hεlim)
      (by simpa using tendsto_const_nhds.add hεlim)
    · intro n
      grind
    · intro n
      grind
  refine ⟨f, fun n => (hf n).1, fun n => (hf n).2, ?_⟩
  simp_rw [← densityCircleGap_testFn]
  exact tendsto_densityCircleGap_of_common_support x r (by linarith) (by linarith) (fun n => (f n).continuous.measurable) (fun n => (subset_tsupport _).trans (hf n).1) hbound hl

/-- Raw logarithmic energy, before the equator pinning potentials are added. -/
def rawDensityEnergy (f g : ℂ → ℝ) : ℝ :=
  ∫ p : ℂ × ℂ, f p.1 * g p.2 * (-Real.log ‖p.1 - p.2‖)

include hf hg hsf hsg in
/-- The extended pinned pairing expands bilinearly into the raw logarithmic energy and the two
pinning terms. -/
theorem densityEnergy_eq_raw :
    densityEnergy f g = rawDensityEnergy f g +
      (∫ z, f z * Real.log (normPlus z)) * (∫ z, g z) +
      (∫ z, f z) *  ∫ z, g z * Real.log (normPlus z)  := by
  have hr := (DOZZ.integrable_logKernelPair hf hg hsf hsg)
  have hgi : Integrable g (volume : _) := hg.integrable_of_hasCompactSupport hsg
  have hfp : Integrable (fun z => _ * Real.log (normPlus z)) :=
    (hf.mul continuous_log_normPlus).integrable_of_hasCompactSupport hsf.mul_right
  have hgp : Integrable (fun z => _ * Real.log (normPlus z)) :=
    (hg.mul continuous_log_normPlus).integrable_of_hasCompactSupport hsg.mul_right
  have heq (p : ℂ × ℂ) : f p.1 * gffKernel p.1 p.2 * g p.2 =
      (f p.1 * g p.2 * (-Real.log ‖p.1 - p.2‖) +
        (f p.1 * Real.log (normPlus p.1)) * g p.2) +
          f p.1 * (g p.2 * Real.log (normPlus p.2)) := by
    simp only [gffKernel]
    ring
  unfold densityEnergy rawDensityEnergy
  simp_rw [heq]
  rw [Measure.volume_eq_prod]
  have hsum := integral_add (hr.add (hfp.mul_prod hgi)) ((hf.integrable_of_hasCompactSupport hsf).mul_prod hgp)
  simp only [Pi.add_apply] at hsum
  rw [hsum, integral_add hr (hfp.mul_prod hgi),
    integral_prod_mul (fun z => f z * Real.log (normPlus z)) g,
    integral_prod_mul f fun z => g z * Real.log (normPlus z)]

/-- Integration of a transported annular density is integration against the original annulus. -/
theorem integral_circleAnnularDensity_mul {h : ℂ → ℝ} :
     ∫ z, circleAnnularDensity x r n z * h z  =
      ∫ u, DOZZ.annularProbabilityDensity n u * h (Real.exp (-r) • u + x) := by
  let R := Real.exp (-r)
  let H (u : ℂ) := DOZZ.annularProbabilityDensity n u * h (R • u + x)
  have hR : R ≠ 0 := Real.exp_ne_zero _
  have heq z : circleAnnularDensity x r n z * h z =
      R⁻¹ ^ 2 * H (R⁻¹ • (z - x)) := by
    grind [circleAnnularDensity, smul_smul, one_smul]
  simp_rw [heq]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun z  => H (R⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℂ)) H
      (by positivity), Complex.finrank_real_complex, smul_eq_mul]
  grind

/-- The corresponding change of variables for the bilinear density on the product plane. -/
theorem integral_circleAnnularDensity_pair (h : ℂ × ℂ → ℝ) :
     ∫ p , circleAnnularDensity x r n p.1 *
      circleAnnularDensity x r k p.2 * h p  =
      ∫ p , DOZZ.annularProbabilityDensity n p.1 *
        DOZZ.annularProbabilityDensity k p.2 *
          h (Real.exp (-r) • p + (x, x)) := by
  let _ : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let _ : (volume : Measure (ℂ × ℂ)).IsAddRightInvariant := by
    infer_instance
  let R := Real.exp (-r)
  let H (p : ℂ × ℂ) := DOZZ.annularProbabilityDensity n p.1 *
DOZZ.annularProbabilityDensity k p.2 * h (R • p + (x, x))
  have hR : R ≠ 0 := Real.exp_ne_zero _
  have heq p : circleAnnularDensity x r n p.1 *
      circleAnnularDensity x r k p.2 * h p = R⁻¹ ^ 4 * H (R⁻¹ • (p - (x, x))) := by
    simp only [circleAnnularDensity, H, R, smul_smul, mul_inv_cancel₀ hR, one_smul,
      sub_add_cancel, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun p  => H (R⁻¹ • p)) _,
    Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure _)) H
      (by positivity), Module.finrank_prod, Complex.finrank_real_complex,
      smul_eq_mul]
  grind

/-- A dilation adds only the total-mass logarithm to the unit-annulus mixed raw energy
`DOZZ.annularMixedEnergy`. -/
theorem rawDensityEnergy_circleAnnular :
    rawDensityEnergy (circleAnnularDensity x r n) (circleAnnularDensity x r k) =
      r + DOZZ.annularMixedEnergy n k := by
  unfold rawDensityEnergy
  rw [integral_circleAnnularDensity_pair]
  have hae : ∀ᵐ p : ℂ × ℂ ∂volume, p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (by measurability)]
    filter_upwards with u
    filter_upwards [Measure.ae_ne volume u] with v hv
    grind
  have heq : (fun p : ℂ × ℂ => DOZZ.annularProbabilityDensity n p.1 *
      DOZZ.annularProbabilityDensity k p.2 *
         -Real.log ‖(Real.exp (-r) • p + (x, x)).1 -
          (Real.exp (-r) • p + (x, x)).2‖ ) =ᵐ[volume]
      fun p => r * (DOZZ.annularProbabilityDensity n p.1 *
        DOZZ.annularProbabilityDensity k p.2) +
          DOZZ.annularProbabilityDensity n p.1 * DOZZ.annularProbabilityDensity k p.2 *
             -Real.log ‖p.1 - p.2‖  := by
    filter_upwards [hae] with p hp
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_mul (Real.exp_ne_zero _)
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)), Real.log_exp]
    ring
  rw [integral_congr_ae heq, Measure.volume_eq_prod, integral_add
    (((DOZZ.integrable_annularProbabilityDensity n).mul_prod
      (DOZZ.integrable_annularProbabilityDensity k)).const_mul r)
     (DOZZ.integrable_logKernelPair (continuous_annularProbabilityDensity n) (continuous_annularProbabilityDensity k) (hasCompactSupport_annularProbabilityDensity n) (hasCompactSupport_annularProbabilityDensity k)) , integral_const_mul,
    integral_prod_mul, DOZZ.integral_annularProbabilityDensity,
    DOZZ.integral_annularProbabilityDensity]
  simp [DOZZ.annularMixedEnergy]

/-- The self-energy of any circle is its raw self-energy plus twice its pinning potential. -/
theorem circleSelfEnergy_eq :
    circleSelfEnergy x r = r + 2 *  ∫ z, Real.log (normPlus z) ∂circleMeasure x r  := by
  let _ := circleMeasure_isProbability x r
  unfold circleSelfEnergy
  simp_rw [integral_gffKernel_circleMeasure]
  rw [integral_congr_ae (by
      filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
      rw [norm_sub_rev, hz, max_self, Real.log_exp, neg_neg])]
  have hpin := integrable_log_normPlus_circleMeasure x r
  have hfirst := integral_add (integrable_const r) hpin
  have hsecond := integral_add ((integrable_const r).add hpin)
    (integrable_const (∫ w, Real.log (normPlus w) ∂circleMeasure x r))
  simp only [Pi.add_apply] at hfirst hsecond
  rw [hsecond, hfirst, integral_const, integral_const, probReal_univ, one_smul, one_smul]
  ring

/-- Transport of the bounded circle potential to the unit annulus. -/
theorem integral_circleAnnular_logmax :
     ∫ z, circleAnnularDensity x r n z *
      Real.log (max (Real.exp (-r)) ‖x - z‖)  =
      -r + ∫ u, DOZZ.annularProbabilityDensity n u * Real.log (normPlus u) := by
  rw [integral_circleAnnularDensity_mul]
  have heq u : Real.log (max (Real.exp (-r))
      ‖x - (Real.exp (-r) • u + x)‖) = -r + Real.log (normPlus u) := by
    rw [show x - (Real.exp _ • u + x) = -(Real.exp _ • u) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), show max .. =
      Real.exp _ * max 1 ‖u‖ by rw [mul_max_of_nonneg _ _ (by positivity), mul_one], Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    rfl
  simp_rw [heq, mul_add]
  have hpin : Integrable  fun u : ℂ => _ *
      Real.log _  :=
    ((DOZZ.continuous_annularProbabilityDensity n).mul continuous_log_normPlus).integrable_of_hasCompactSupport (DOZZ.hasCompactSupport_annularProbabilityDensity n).mul_right
  rw [integral_add ((DOZZ.integrable_annularProbabilityDensity n).mul_const _) hpin,
    integral_mul_const, DOZZ.integral_annularProbabilityDensity, one_mul]

/-- The pinning terms cancel exactly in a unit-mass density's circle-energy gap. -/
theorem densityCircleGap_circleAnnular_eq :
    densityCircleGap x r (circleAnnularDensity x r n) =
      DOZZ.annularMixedEnergy n n +
        2 *  ∫ u, DOZZ.annularProbabilityDensity n u * Real.log (normPlus u)  := by
  let ρ := circleAnnularDensity x r n
  let J := ∫ w, Real.log (normPlus w) ∂circleMeasure x r
  have hc := continuous_circleAnnularDensity x r n
  have hs := hasCompactSupport_circleAnnularDensity x r n
  have hm : (∫ z, circleAnnularDensity x r n z) = 1 := by
      unfold circleAnnularDensity
      rw [integral_const_mul, integral_sub_right_eq_self 
             (fun z  => DOZZ.annularProbabilityDensity ..) x, Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℂ))
        _ (by positivity),
        Complex.finrank_real_complex, smul_eq_mul, DOZZ.integral_annularProbabilityDensity,
        mul_one]
      field_simp
  have hlog : Integrable (fun z => ρ z * Real.log (max (Real.exp (-r)) ‖x - z‖)) :=
    (hc.mul ((continuous_const.max (by fun_prop)).log
               fun z => ne_of_gt (by positivity))).integrable_of_hasCompactSupport hs.mul_right
  have hpin : Integrable (fun z => ρ z * _) :=
    (hc.mul continuous_log_normPlus).integrable_of_hasCompactSupport hs.mul_right
  have heq z : ρ z * (∫ w, gffKernel z w ∂circleMeasure x r) =
      (-ρ z * Real.log (max (Real.exp (-r)) ‖x - z‖) +
        ρ z * Real.log (normPlus z)) + ρ z * J := by
    rw [integral_gffKernel_circleMeasure]
    ring
  unfold densityCircleGap
  rw [densityEnergy_eq_raw hc hc hs hs, hm, mul_one, one_mul,
    rawDensityEnergy_circleAnnular, show (∫ z, ρ z * ∫ w, gffKernel z w ∂circleMeasure x r) =
      r - (∫ u, DOZZ.annularProbabilityDensity n u * Real.log _) +
        (∫ z, ρ z * Real.log (normPlus z)) + J by
      simp_rw [heq]
      have hadd := integral_add (hlog.neg.add hpin) (((continuous_circleAnnularDensity x r n).integrable_of_hasCompactSupport
                                                        (hasCompactSupport_circleAnnularDensity ..)).mul_const J)
      have hsub := integral_add hlog.neg hpin
      simp at hadd hsub
      simp at ⊢
      rw [hadd, hsub, integral_neg, integral_circleAnnular_logmax,
        integral_mul_const, hm, one_mul]
      ring, circleSelfEnergy_eq]
  ring

/-- The unit-annulus mixed-energy estimate gives an all-center, all-radius gap estimate; its
constant is independent of the center and radius because the mass-one potentials cancel. -/
theorem abs_densityCircleGap_circleAnnular_le :
    |densityCircleGap x r (circleAnnularDensity x r n)| ≤ 5 / (n + 2) := by
  rw [densityCircleGap_circleAnnular_eq]
  have hraw := DOZZ.abs_annularMixedEnergy_le n n
  have hpin : |∫ u, DOZZ.annularProbabilityDensity n u * Real.log (normPlus u)| ≤ 1 / ((n : ℝ) + 2) := by
      let δ := 1 / ((n : ℝ) + 2)
      have hi : Integrable  fun u : ℂ => _ *
          Real.log _  :=
        ((DOZZ.continuous_annularProbabilityDensity n).mul continuous_log_normPlus).integrable_of_hasCompactSupport (DOZZ.hasCompactSupport_annularProbabilityDensity n).mul_right
      calc
        _ ≤ _ := abs_integral_le_integral_abs.trans (by
              apply integral_mono_ae hi.norm ((DOZZ.integrable_annularProbabilityDensity n).const_mul δ)
              filter_upwards with u
              by_cases hu : DOZZ.annularProbabilityDensity n u = 0
              · simp [hu]
              · have hb := DOZZ.abs_logPlus_of_annularDensity_ne_zero n u hu
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (DOZZ.annularProbabilityDensity_nonneg ..)]
                exact (mul_le_mul_of_nonneg_left hb (DOZZ.annularProbabilityDensity_nonneg ..)).trans_eq
                  (by ring))
        _ = δ := by simp [integral_const_mul, DOZZ.integral_annularProbabilityDensity]
  grind

/-- Actual smooth tests approximate every circle in its logarithmic energy gap.
The construction first uses the annular estimate `abs_densityCircleGap_circleAnnular_le`, then
selects a sufficiently accurate smooth approximation for each annular width using common-support
continuity. -/
theorem exists_testFn_circleEnergyGap_tendsto_zero :
    ∃ f : ℕ → TestFn,
      (∀ n, tsupport (f n) ⊆ closedBall 0 (‖x‖ + 2 * Real.exp (-r) + 1)) ∧
      (∀ n z, |f n z - circleAnnularDensity x r n z| < 1 / (n + 2)) ∧
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) := by
  have hex n := exists_testFn_tendsto_densityCircleGap x r (by positivity) (continuous_circleAnnularDensity x r n) (tsupport_circleAnnularDensity_subset ..)
  choose F hF using hex
  have hchoose n : ∃ m , n ≤ m ∧
      |circleEnergyGap x r (F n m) - densityCircleGap x r (circleAnnularDensity x r n)| <
        1 / ((n : ℝ) + 2) := by
    have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
    obtain ⟨N, hN⟩ :=  (Metric.tendsto_atTop.mp (hF n).2.2) _ hp 
    refine ⟨max N n, by simp, ?_⟩
    bound
  choose m hm using hchoose
  let f (n : ℕ) := F n (m n)
  have hεlim : Tendsto (fun n : ℕ => 6 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    grind
  have hbound n : |circleEnergyGap x r (f n)| ≤ 6 / ((n : ℝ) + 2) := by
    grind [abs_densityCircleGap_circleAnnular_le]
  refine ⟨f, fun n => (hF n).1 _, ?_, ?_⟩
  · intro n z
    exact lt_of_lt_of_le ((hF n).2.1 _ z)
      (one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr (hm n).1) le_rfl))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hεlim.neg) hεlim
    · intro n
      grind
    · intro n
      grind

include hbn in
/-- A weighted supremum estimate turns kernel integrability into a quantitative pairing bound. -/
theorem abs_integral_weighted_le (u k : α → ℝ) (C : ℝ) (hui : Integrable (fun a => u a * k a) μ) (hbi : Integrable (fun a => b a * k a) μ) (hb : ∀ a, |u a| ≤ C * b a) :
    |∫ a, u a * k a ∂μ| ≤ C * (∫ a, |b a * k a| ∂μ) := (abs_integral_le_integral_abs.trans (by
                                               apply integral_mono_ae hui.norm (hbi.norm.const_mul C)
                                               filter_upwards with a
                                               simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbn a)]
                                               exact (mul_le_mul_of_nonneg_right (hb a) (abs_nonneg _)).trans_eq (by ring))).trans_eq (integral_const_mul _ _)

include hf hg hM in
/-- The linear circle-potential error has a width-independent compact-support bound. -/
theorem abs_densityCircleGap_sub_le {ε : ℝ} (hε : 0 ≤ ε) (hsf : Function.support f ⊆ closedBall 0 R) (hsg : Function.support g ⊆ closedBall 0 R) (hbound : ∀ z, |g z| ≤ M) (he : ∀ z, |f z - g z| ≤ ε) :
    |densityCircleGap x r f - densityCircleGap x r g| ≤
      ε * (2 * M + ε) * (∫ p : ℂ × ℂ,
        |(⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)) p.1 *
          gffKernel p.1 p.2 *
          (⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)) p.2|) +
      2 * ε *  ∫ z,
        |(⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)) z *
          (∫ w, gffKernel z w ∂circleMeasure x r)|  := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  let k (z : ℂ) := ∫ w, gffKernel z w ∂circleMeasure x r
  have hk := continuous_circleKernelPotential x r
  have hfi : Integrable (fun z => _ * k z) := (hf.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hsf).mul_right
  have hgi : Integrable (fun z => _ * k z) := (hg.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hsg).mul_right
  have hc := abs_integral_weighted_le volume (fun _ => b.nonneg) _ k ε (by
      convert hfi.sub hgi using 1
      ext z
      simp
      ring) ((b.continuous.mul hk).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right) fun z => abs_le_bump_of_support hR hε _ (by
      intro z hz
      by_contra h
      have hf0 : f z = 0 := by
        by_contra hne
        simp_all
      simp_all) he z
  rw [← show (∫ z, f z * k z) - (∫ z, g z * k z) = ∫ z, (f z - g z) * k z by
      rw [← integral_sub hfi hgi]
      congr 1
      grind] at hc
  rw [show densityCircleGap .. - densityCircleGap .. =
      (densityEnergy .. - densityEnergy g g) -
        2 * ((∫ z, f z * k z) - (∫ z, g z * k z)) by
      unfold densityCircleGap
      ring]
  have htri := abs_sub (densityEnergy f f - densityEnergy g g)
    (2 * ((∫ z, f z * k z) - (∫ z, g z * k z)))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  have he' : |densityEnergy f f - densityEnergy g g| ≤ ε * (2 * M + ε) * (∫ p : ℂ × ℂ, |(⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)) p.1 * gffKernel p.1 p.2 * (⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)) p.2|) := by
      let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
      have hfc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hsf
      have hgc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hsg
      have hfi := integrable_densityEnergy hf hf hfc hfc
      have hgi := integrable_densityEnergy hg hg hgc hgc
      let u (p : ℂ × ℂ) := f p.1 * f p.2 - g p.1 * g p.2
      let k (p : ℂ × ℂ) := gffKernel p.1 p.2
      have hes : Function.support (fun z => f z - g z) ⊆ closedBall (0 : ℂ) R := by
        intro z hz
        by_contra h
        have hf0 : f z = 0 := by
          by_contra hne
          simp_all
        simp_all
      have hfbound z : |f z| ≤ M + ε := by
        grind
      have hup p : |u p| ≤ (ε * (2 * M + ε)) * (b p.1 * b p.2) := by
        rw [show u p = (f p.1 - g p.1) * f p.2 + g p.1 * (f p.2 - g p.2) by ring]
        calc
          _ ≤ (ε * b p.1) * ((M + ε) * b p.2) + (M * b p.1) * (ε * b p.2) := (abs_add_le _ _).trans (by
                simp
                grind [add_le_add, mul_le_mul, abs_le_bump_of_support])
          _ = _ := by ring
      have hi := abs_integral_weighted_le volume (fun _ => mul_nonneg b.nonneg b.nonneg) u k _ (by
          convert hfi.sub hgi using 1
          grind [Pi.sub_apply]) (by
          convert (integrable_densityEnergy b.continuous b.continuous
         b.hasCompactSupport b.hasCompactSupport) using 1
          grind) hup
      have hval : densityEnergy f f - densityEnergy g g = ∫ p, u p * k p := by
        rw [densityEnergy, densityEnergy, ← integral_sub hfi hgi]
        congr 1
        grind
      grind
  linarith

/-- A uniform quadratic bound on the annular density, obtained without computing its mass. -/
theorem annularProbabilityDensity_le_quadratic :
    |DOZZ.annularProbabilityDensity n z| ≤  8 / Real.pi  * (n + 2) ^ 2 := by
  have hm : Real.pi / (8 * ((n : ℝ) + 2) ^ 2) ≤ DOZZ.annularProfileMass n := by
      let δ  := 1 / (2 * ((n : ℝ) + 2))
      have hb : ∀ z ∈ ball (1 : ℂ) δ, (1 / 2 : ℝ) ≤ DOZZ.annularProfileOnPlane n z := by
        intro z hz
        have hn := abs_norm_sub_norm_le z (1 : ℂ)
        rw [norm_one] at hn
        have hnear := mul_le_mul_of_nonneg_left (hn.trans (show ‖z - 1‖ < δ by grind [mem_ball, dist_eq_norm]).le) (by positivity : 0 ≤ (n : ℝ) + 2)
        rw [show ((n : ℝ) + 2) * δ = 1 / 2 by grind] at hnear
        unfold DOZZ.annularProfileOnPlane DOZZ.annularProfile
        grind
      have hloc : (volume (ball (1 : ℂ) δ)).toReal * (1 / 2) ≤
          ∫ z in ball (1 : ℂ) δ, DOZZ.annularProfileOnPlane n z := by
        change volume.real _ • (1 / 2 : ℝ) ≤ _
        rw [← setIntegral_const]
        apply integral_mono_ae (integrableOn_const (μ := volume) (s := ball _ δ) (C := (1 / 2 : ℝ)) measure_ball_lt_top.ne)
          (DOZZ.integrable_annularProfileOnPlane n).integrableOn
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        grind
      have hfull :  ∫ z in ball (1 : ℂ) δ, DOZZ.annularProfileOnPlane n z  ≤
          DOZZ.annularProfileMass n := by
        apply integral_mono_measure Measure.restrict_le_self ?_
          (DOZZ.integrable_annularProfileOnPlane n)
        filter_upwards with z
        exact DOZZ.annularProfile_nonneg ..
      have hvol : (volume (ball (1 : ℂ) δ)).toReal * (1 / 2) =
          Real.pi / (8 * ((n : ℝ) + 2) ^ 2) := by
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
        grind
      linarith
  rw [abs_of_nonneg (DOZZ.annularProbabilityDensity_nonneg ..)]
  calc
    _ ≤ (Real.pi / (8 * (n + 2) ^ 2))⁻¹ := (mul_le_of_le_one_right (inv_nonneg.mpr (DOZZ.annularProfileMass_pos n).le) (by
        apply max_le (by norm_num)
        have hnon : 0 ≤ (n + 2) * |‖z‖ - 1| := by positivity
        linarith)).trans (by gcongr)
    _ = _ := by field_simp

/-- The originally attempted energy-gap lemma, now proved for every common-support test
sequence with the prescribed cubic uniform error. -/
theorem tendsto_circleEnergyGap_of_cubic_approx {f : ℕ → TestFn} (hs : ∀ n, tsupport (f n) ⊆ closedBall 0 (‖x‖ + 2 * Real.exp (-r) + 1)) (he : ∀ n z, |f n z - circleAnnularDensity x r n z| < 1 / (n + 2) ^ 3) :
    Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) := by
  let R := ‖x‖ + 2 * Real.exp (-r) + 1
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, (by positivity), lt_add_one R⟩
  let A  := ∫ p : ℂ × ℂ, |b p.1 * gffKernel p.1 p.2 * b p.2|
  let B  := ∫ z, |b z * (∫ w, gffKernel z w ∂circleMeasure x r)|
  let C := (Real.exp (-r))⁻¹ ^ 2 * (8 / Real.pi)
  let δ : ℕ → ℝ := fun n => 1 / (n + 2)
  let bound : ℕ → ℝ := fun n =>
    5 * δ n + (2 * C * δ n + (δ n) ^ 6) * A + 2 * (δ n) ^ 3 * B
  have hδ : Tendsto δ atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    grind
  have hlim : Tendsto bound atTop (𝓝 0) := by
    simpa using (hδ.const_mul 5).add
      (((hδ.const_mul _).add (hδ.pow 6)).mul_const A) |>.add
        (((hδ.pow 3).const_mul 2).mul_const B)
  have hbound n : |circleEnergyGap x r (f n)| ≤ bound n := by
    have herror z : |f n z - circleAnnularDensity x r n z| ≤ (δ n) ^ 3 := by
      simpa only [δ, div_pow, one_pow] using (he ..).le
    have hq := abs_densityCircleGap_sub_le x r (by fun_prop) (by positivity) (by positivity) (continuous_circleAnnularDensity ..) (by positivity) ((subset_tsupport _).trans (hs n)) ((support_circleAnnularDensity_subset ..).trans
                                            (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))) (fun z => (show |circleAnnularDensity ..| ≤ ((Real.exp _)⁻¹ ^ 2 * (8 / Real.pi)) * (n + 2) ^ 2 by
        rw [circleAnnularDensity, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (annularProbabilityDensity_le_quadratic n)
          (sq_nonneg _)).trans_eq (by ring))) herror
    rw [show (δ n) ^ 3 * (2 * (C * (n + 2) ^ 2) + (δ n) ^ 3) =
        2 * C * δ n + (δ n) ^ 6 by grind, densityCircleGap_testFn] at hq
    grind [abs_densityCircleGap_circleAnnular_le]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim
  · intro n
    grind
  · intro n
    grind

end DOZZ.Proofs

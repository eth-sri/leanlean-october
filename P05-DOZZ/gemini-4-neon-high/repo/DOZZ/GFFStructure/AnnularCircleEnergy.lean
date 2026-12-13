/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFF.LocalSchur
public import DOZZ.GFF.AnnularEnergyConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Annular cancellation for arbitrary circles -/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace DOZZ.Proofs

/-- The pinned bilinear energy also makes sense for continuous compactly supported densities. -/
noncomputable def densityEnergy (f g : ℂ → ℝ) : ℝ :=
  ∫ p : ℂ × ℂ, f p.1 * gffKernel p.1 p.2 * g p.2

/-- Continuous compactly supported densities have an integrable pinned pairing. -/
theorem integrable_densityEnergy {f g : ℂ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) :
    Integrable (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2 * g p.2)
      (volume : Measure (ℂ × ℂ)) := by
  have hfp : Integrable (fun z => f z * Real.log (normPlus z)) :=
    (hf.mul continuous_log_normPlus).integrable_of_hasCompactSupport hsf.mul_right
  have hgp : Integrable (fun z => g z * Real.log (normPlus z)) :=
    (hg.mul continuous_log_normPlus).integrable_of_hasCompactSupport hsg.mul_right
  convert ((DOZZ.integral_complexLogKernelPair_eq_vec f g hf hg hsf hsg).1.add
    (hfp.mul_prod (hg.integrable_of_hasCompactSupport hsg))).add
    ((hf.integrable_of_hasCompactSupport hsf).mul_prod hgp) using 1
  ext p; simp only [gffKernel, Pi.add_apply]; ring

/-- On smooth tests the extended bilinear energy is exactly the covariance `DOZZ.gffCov`. -/
theorem densityEnergy_testFn (f g : TestFn) : densityEnergy f g = gffCov f g :=
  (DOZZ.gffCov_eq_integral_gffKernel f g).symm

private lemma tendsto_integral_weighted {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : ℕ → α → ℝ) (v b k : α → ℝ) (M : ℝ)
    (hu : ∀ n, Measurable (u n)) (hk : Measurable k) (hbn : ∀ a, 0 ≤ b a)
    (hb : Integrable (fun a => b a * k a) μ) (hbound : ∀ n a, |u n a| ≤ M * b a)
    (hlim : ∀ a, Tendsto (fun n => u n a) atTop (𝓝 (v a))) :
    Tendsto (fun n => ∫ a, u n a * k a ∂μ) atTop (𝓝 (∫ a, v a * k a ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun a => M * |b a * k a|)
    (fun n => ((hu n).mul hk).aestronglyMeasurable) (hb.norm.const_mul M)
    (fun n => ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hbn a), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbound n a) (abs_nonneg _))
    (ae_of_all _ fun a => (hlim a).mul_const (k a))

/-- A common compact cutoff bounds every function supported in its inner ball. -/
theorem abs_le_bump_of_support {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (f : ℂ → ℝ) (hs : Function.support f ⊆ closedBall (0 : ℂ) R)
    (hf : ∀ z, |f z| ≤ M) (z : ℂ) :
    |f z| ≤ M * (⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)) z := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  by_cases hz : z ∈ Function.support f
  · rw [b.one_of_mem_closedBall (hs hz), mul_one]; exact hf z
  · rw [Function.notMem_support.mp hz, abs_zero]; exact mul_nonneg hM b.nonneg

/-- Pointwise convergence of uniformly bounded densities on a common compact support
implies convergence of their full pinned energies, including the diagonal singularity. -/
theorem tendsto_densityEnergy_of_common_support
    (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf : ∀ n, Measurable (f n)) (hs : ∀ n, Function.support (f n) ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ n z, |f n z| ≤ M) (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => densityEnergy (f n) (f n)) atTop (𝓝 (densityEnergy g g)) := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  have hbi : Integrable (fun p : ℂ × ℂ => (b p.1 * b p.2) * gffKernel p.1 p.2) := by
    convert integrable_densityEnergy b.continuous b.continuous b.hasCompactSupport b.hasCompactSupport using 1
    ext p; ring
  have ht := tendsto_integral_weighted volume
    (fun n (p : ℂ × ℂ) => f n p.1 * f n p.2) (fun p => g p.1 * g p.2)
    (fun p => b p.1 * b p.2) (fun p => gffKernel p.1 p.2) (M * M)
    (fun n => ((hf n).comp measurable_fst).mul ((hf n).comp measurable_snd))
    (by fun_prop [gffKernel, normPlus]) (fun _ => mul_nonneg b.nonneg b.nonneg) hbi
    (fun n p => by
      rw [abs_mul, show M * M * (b p.1 * b p.2) = (M * b p.1) * (M * b p.2) by ring]
      exact mul_le_mul (abs_le_bump_of_support hR hM (f n) (hs n) (hb n) p.1)
        (abs_le_bump_of_support hR hM (f n) (hs n) (hb n) p.2) (abs_nonneg _) (mul_nonneg hM b.nonneg))
    (fun p => (hl p.1).mul (hl p.2))
  convert ht using 1 <;> simp only [densityEnergy, mul_comm, mul_left_comm]

/-- The potential of a nondegenerate circle is continuous, including at points of the circle. -/
theorem continuous_circleKernelPotential (x : ℂ) (r : ℝ) :
    Continuous (fun z => ∫ w, gffKernel z w ∂circleMeasure x r) := by
  simp_rw [integral_gffKernel_circleMeasure]
  exact (((continuous_const.max (continuous_const.sub continuous_id).norm).log
    fun _ => ((Real.exp_pos _).trans_le (le_max_left _ _)).ne').neg.add
    continuous_log_normPlus).add continuous_const

/-- The energy gap extended to continuous compactly supported planar densities. -/
noncomputable def densityCircleGap (x : ℂ) (r : ℝ) (f : ℂ → ℝ) : ℝ :=
  densityEnergy f f - 2 * (∫ z, f z * ∫ w, gffKernel z w ∂circleMeasure x r) + circleSelfEnergy x r

/-- The extension agrees with the energy gap `DOZZ.circleEnergyGap` on tests. -/
theorem densityCircleGap_testFn (x : ℂ) (r : ℝ) (f : TestFn) :
    densityCircleGap x r f = circleEnergyGap x r f := by
  rw [densityCircleGap, densityEnergy_testFn]; rfl

/-- Common-support convergence also controls the mixed circle energy. -/
theorem tendsto_densityCircleGap_of_common_support
    (x : ℂ) (r : ℝ) (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf : ∀ n, Measurable (f n)) (hs : ∀ n, Function.support (f n) ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ n z, |f n z| ≤ M) (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => densityCircleGap x r (f n)) atTop (𝓝 (densityCircleGap x r g)) := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  have hp := continuous_circleKernelPotential x r
  have hcross := tendsto_integral_weighted volume f g b (fun z => ∫ w, gffKernel z w ∂circleMeasure x r) M
    hf hp.measurable (fun _ => b.nonneg)
    ((b.continuous.mul hp).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right)
    (fun n z => abs_le_bump_of_support hR hM (f n) (hs n) (hb n) z) hl
  exact ((tendsto_densityEnergy_of_common_support f g hR hM hf hs hb hl).sub
    (hcross.const_mul 2)).add_const (circleSelfEnergy x r)

private lemma tendsto_const_div_add_two (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  convert (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 2) using 1
  ext n; simp [Nat.cast_add]

/-- Every continuous compactly supported density can be approximated by smooth tests in
circle energy. -/
theorem exists_testFn_tendsto_densityCircleGap (x : ℂ) (r : ℝ)
    (g : ℂ → ℝ) (hg : Continuous g) {R : ℝ} (hR : 0 < R)
    (hs : tsupport g ⊆ closedBall (0 : ℂ) R) :
    ∃ f : ℕ → TestFn,
      (∀ n, tsupport (f n) ⊆ closedBall (0 : ℂ) (R + 1)) ∧
      (∀ n z, |f n z - g z| < 1 / ((n : ℝ) + 2)) ∧
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 (densityCircleGap x r g)) := by
  choose f hf using fun n : ℕ => exists_testFn_uniform_approx hg hR hs (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))
  have hcomp : HasCompactSupport g := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hs
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuous hg
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hεlim := tendsto_const_div_add_two 1
  refine ⟨f, fun n => (hf n).1, fun n z => (hf n).2 z, ?_⟩
  simp_rw [← densityCircleGap_testFn]
  refine tendsto_densityCircleGap_of_common_support x r (fun n => f n) g (R := R + 1) (M := M + 1)
    (by linarith) (by linarith) (fun n => (f n).continuous.measurable)
    (fun n => (subset_tsupport _).trans (hf n).1) (fun n z => ?_) (fun z => ?_)
  · have hε1 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hab : |f n z| ≤ |f n z - g z| + |g z| := by simpa using abs_add_le (f n z - g z) (g z)
    linarith [(hf n).2 z, show |g z| ≤ M by simpa only [Real.norm_eq_abs] using hM z]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hεlim)
      (by simpa using tendsto_const_nhds.add hεlim)
      (fun n => by dsimp only; have h := (abs_lt.mp ((hf n).2 z)).1; rw [one_div] at h; linarith)
      (fun n => by dsimp only; have h := (abs_lt.mp ((hf n).2 z)).2; rw [one_div] at h; linarith)

/-- Raw logarithmic energy, before the equator pinning potentials are added. -/
noncomputable def rawDensityEnergy (f g : ℂ → ℝ) : ℝ :=
  ∫ p : ℂ × ℂ, f p.1 * g p.2 * (-Real.log ‖p.1 - p.2‖)

/-- The extended pinned pairing expands bilinearly into the raw logarithmic energy and the two
pinning terms. -/
theorem densityEnergy_eq_raw {f g : ℂ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) :
    densityEnergy f g = rawDensityEnergy f g +
      (∫ z, f z * Real.log (normPlus z)) * (∫ z, g z) +
      (∫ z, f z) * (∫ z, g z * Real.log (normPlus z)) := by
  have hr := (DOZZ.integral_complexLogKernelPair_eq_vec f g hf hg hsf hsg).1
  have hfi : Integrable f (volume : Measure ℂ) := hf.integrable_of_hasCompactSupport hsf
  have hgi : Integrable g (volume : Measure ℂ) := hg.integrable_of_hasCompactSupport hsg
  have hfp : Integrable (fun z => f z * Real.log (normPlus z)) :=
    (hf.mul continuous_log_normPlus).integrable_of_hasCompactSupport hsf.mul_right
  have hgp : Integrable (fun z => g z * Real.log (normPlus z)) :=
    (hg.mul continuous_log_normPlus).integrable_of_hasCompactSupport hsg.mul_right
  unfold densityEnergy rawDensityEnergy
  rw [show (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2 * g p.2) = fun p =>
      (f p.1 * g p.2 * (-Real.log ‖p.1 - p.2‖) + (f p.1 * Real.log (normPlus p.1)) * g p.2) +
        f p.1 * (g p.2 * Real.log (normPlus p.2)) from funext fun p => by simp only [gffKernel]; ring,
    Measure.volume_eq_prod]
  have h1 := integral_add (hr.add (hfp.mul_prod hgi)) (hfi.mul_prod hgp)
  simp only [Pi.add_apply] at h1
  rw [h1, integral_add hr (hfp.mul_prod hgi),
    integral_prod_mul (fun z => f z * Real.log (normPlus z)) g,
    integral_prod_mul f (fun z => g z * Real.log (normPlus z))]

/-- Integration of a transported annular density is integration against the original annulus. -/
theorem integral_circleAnnularDensity_mul (x : ℂ) (r : ℝ) (n : ℕ) (h : ℂ → ℝ) :
    (∫ z, circleAnnularDensity x r n z * h z) =
      ∫ u, DOZZ.annularProbabilityDensity n u * h (Real.exp (-r) • u + x) := by
  set R := Real.exp (-r); have hR : R ≠ 0 := Real.exp_ne_zero _
  let H : ℂ → ℝ := fun u => DOZZ.annularProbabilityDensity n u * h (R • u + x)
  rw [show (fun z => circleAnnularDensity x r n z * h z) = fun z => R⁻¹ ^ 2 * H (R⁻¹ • (z - x)) from
      funext fun z => by simp only [circleAnnularDensity, H, R, smul_smul, mul_inv_cancel₀ hR, one_smul, sub_add_cancel]; ring,
    integral_const_mul, integral_sub_right_eq_self (fun z : ℂ => H (R⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℂ)) H (Real.exp_pos _).le,
    Complex.finrank_real_complex, smul_eq_mul]
  change R⁻¹ ^ 2 * (R ^ 2 * ∫ u, H u) = ∫ u, H u; field_simp

/-- The self-energy of any circle is its raw self-energy plus twice its pinning potential. -/
theorem circleSelfEnergy_eq (x : ℂ) (r : ℝ) :
    circleSelfEnergy x r = r + 2 * (∫ z, Real.log (normPlus z) ∂circleMeasure x r) := by
  let _ := circleMeasure_isProbability x r
  unfold circleSelfEnergy; simp_rw [integral_gffKernel_circleMeasure]
  have heq : (fun z : ℂ => -Real.log (max (Real.exp (-r)) ‖x - z‖) + Real.log (normPlus z) +
      (∫ w, Real.log (normPlus w) ∂circleMeasure x r)) =ᵐ[circleMeasure x r]
      fun z => r + Real.log (normPlus z) + (∫ w, Real.log (normPlus w) ∂circleMeasure x r) :=
    (ae_norm_sub_center_circleMeasure x r).mono fun z hz => by
      dsimp only at hz ⊢; rw [norm_sub_rev, hz, max_self, Real.log_exp, neg_neg]
  have hpin := integrable_log_normPlus_circleMeasure x r
  have h1 := integral_add (integrable_const r) hpin
  have h2 := integral_add ((integrable_const r).add hpin)
    (integrable_const (∫ w, Real.log (normPlus w) ∂circleMeasure x r))
  simp only [Pi.add_apply] at h1 h2
  rw [integral_congr_ae heq, h2, h1, integral_const, integral_const, probReal_univ, one_smul, one_smul]
  ring

private lemma abs_densityCircleGap_circleAnnular_le (x : ℂ) (r : ℝ) (n : ℕ) :
    |densityCircleGap x r (circleAnnularDensity x r n)| ≤ 5 / ((n : ℝ) + 2) := by
  -- Step 1: raw energy of transported annulus = r + annularMixedEnergy n n
  have hraw : rawDensityEnergy (circleAnnularDensity x r n) (circleAnnularDensity x r n) =
      r + DOZZ.annularMixedEnergy n n := by
    let _ : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
    let _ : (volume : Measure (ℂ × ℂ)).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod]; infer_instance
    set R := Real.exp (-r); have hR : R ≠ 0 := Real.exp_ne_zero _
    let H : ℂ × ℂ → ℝ := fun p => DOZZ.annularProbabilityDensity n p.1 *
      DOZZ.annularProbabilityDensity n p.2 * (-Real.log ‖(R • p + (x, x)).1 - (R • p + (x, x)).2‖)
    have hch : rawDensityEnergy (circleAnnularDensity x r n) (circleAnnularDensity x r n) = ∫ p, H p := by
      unfold rawDensityEnergy
      rw [show (fun p : ℂ × ℂ => circleAnnularDensity x r n p.1 * circleAnnularDensity x r n p.2 *
          (-Real.log ‖p.1 - p.2‖)) = fun p => R⁻¹ ^ 4 * H (R⁻¹ • (p - (x, x))) from funext fun p => by
          simp only [circleAnnularDensity, H, R, smul_smul, mul_inv_cancel₀ hR, one_smul,
            sub_add_cancel, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]; ring,
        integral_const_mul, integral_sub_right_eq_self (fun p : ℂ × ℂ => H (R⁻¹ • p)) (x, x),
        Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (ℂ × ℂ))) H (Real.exp_pos _).le,
        Module.finrank_prod, Complex.finrank_real_complex, smul_eq_mul]
      change R⁻¹ ^ 4 * (R ^ 4 * ∫ p, H p) = ∫ p, H p; field_simp
    have hae : ∀ᵐ p : ℂ × ℂ ∂volume, p.1 ≠ p.2 := by
      rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (by measurability)]
      filter_upwards with u; exact (Measure.ae_ne volume u).mono fun _ h => h.symm
    have heq : H =ᵐ[volume] fun p => r * (DOZZ.annularProbabilityDensity n p.1 * DOZZ.annularProbabilityDensity n p.2) +
        DOZZ.annularProbabilityDensity n p.1 * DOZZ.annularProbabilityDensity n p.2 * (-Real.log ‖p.1 - p.2‖) :=
      hae.mono fun p hp => by
        simp only [H, R, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)), Real.log_exp]; ring
    rw [hch, integral_congr_ae heq, Measure.volume_eq_prod, integral_add
      (((DOZZ.integrable_annularProbabilityDensity n).mul_prod (DOZZ.integrable_annularProbabilityDensity n)).const_mul r)
      (DOZZ.integrable_annularMixedEnergyIntegrand n n),
      integral_const_mul, integral_prod_mul, DOZZ.integral_annularProbabilityDensity]
    simp only [mul_one, DOZZ.annularMixedEnergy]
  -- Step 2: cross term and exact cancellation
  have hpin_int : Integrable (fun u : ℂ => DOZZ.annularProbabilityDensity n u * Real.log (normPlus u)) :=
    ((DOZZ.continuous_annularProbabilityDensity n).mul continuous_log_normPlus).integrable_of_hasCompactSupport
      (DOZZ.hasCompactSupport_annularProbabilityDensity n).mul_right
  have hlogmax : (∫ z, circleAnnularDensity x r n z * Real.log (max (Real.exp (-r)) ‖x - z‖)) =
      -r + ∫ u, DOZZ.annularProbabilityDensity n u * Real.log (normPlus u) := by
    rw [integral_circleAnnularDensity_mul]
    have heq : ∀ u : ℂ, Real.log (max (Real.exp (-r)) ‖x - (Real.exp (-r) • u + x)‖) = -r + Real.log (normPlus u) :=
      fun u => by
        rw [show x - (Real.exp (-r) • u + x) = -(Real.exp (-r) • u) by abel, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          show max (Real.exp (-r)) (Real.exp (-r) * ‖u‖) = Real.exp (-r) * max 1 ‖u‖ by
            rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one],
          Real.log_mul (Real.exp_ne_zero _) (zero_lt_one.trans_le (le_max_left _ _)).ne', Real.log_exp]; rfl
    simp_rw [heq, mul_add]
    rw [integral_add ((DOZZ.integrable_annularProbabilityDensity n).mul_const (-r)) hpin_int,
      integral_mul_const, DOZZ.integral_annularProbabilityDensity, one_mul]
  let ρ := circleAnnularDensity x r n
  let J := ∫ w, Real.log (normPlus w) ∂circleMeasure x r
  have hc := continuous_circleAnnularDensity x r n; have hs := hasCompactSupport_circleAnnularDensity x r n
  have hlog : Integrable (fun z => ρ z * Real.log (max (Real.exp (-r)) ‖x - z‖)) :=
    (hc.mul ((continuous_const.max (continuous_const.sub continuous_id).norm).log
      fun _ => ((Real.exp_pos _).trans_le (le_max_left _ _)).ne')).integrable_of_hasCompactSupport hs.mul_right
  have hpin : Integrable (fun z => ρ z * Real.log (normPlus z)) :=
    (hc.mul continuous_log_normPlus).integrable_of_hasCompactSupport hs.mul_right
  have hcross : (∫ z, ρ z * ∫ w, gffKernel z w ∂circleMeasure x r) =
      r - (∫ u, DOZZ.annularProbabilityDensity n u * Real.log (normPlus u)) +
        (∫ z, ρ z * Real.log (normPlus z)) + J := by
    rw [show (fun z => ρ z * ∫ w, gffKernel z w ∂circleMeasure x r) = fun z =>
        (-ρ z * Real.log (max (Real.exp (-r)) ‖x - z‖) + ρ z * Real.log (normPlus z)) + ρ z * J from
      funext fun z => by rw [integral_gffKernel_circleMeasure]; dsimp [J]; ring]
    have h1 := integral_add (hlog.neg.add hpin) ((integrable_circleAnnularDensity x r n).mul_const J)
    have h2 := integral_add hlog.neg hpin
    simp only [Pi.add_apply, Pi.neg_apply, neg_mul] at h1 h2 ⊢
    rw [h1, h2, integral_neg, hlogmax, integral_mul_const, integral_circleAnnularDensity, one_mul]; ring
  have hgap : densityCircleGap x r ρ = DOZZ.annularMixedEnergy n n +
      2 * (∫ u, DOZZ.annularProbabilityDensity n u * Real.log (normPlus u)) := by
    unfold densityCircleGap
    rw [densityEnergy_eq_raw hc hc hs hs, integral_circleAnnularDensity, mul_one, one_mul,
      hraw, hcross, circleSelfEnergy_eq]; dsimp [J, ρ]; ring
  -- Step 3: bound pinning integral by 1/(n+2) and conclude
  have hpin_le : |∫ u, DOZZ.annularProbabilityDensity n u * Real.log (normPlus u)| ≤ 1 / ((n : ℝ) + 2) := by
    calc _ ≤ ∫ u, |DOZZ.annularProbabilityDensity n u * Real.log (normPlus u)| := abs_integral_le_integral_abs
      _ ≤ ∫ u, (1 / ((n : ℝ) + 2)) * DOZZ.annularProbabilityDensity n u :=
          integral_mono_ae hpin_int.norm ((DOZZ.integrable_annularProbabilityDensity n).const_mul _) <|
            ae_of_all _ fun u => by
              by_cases hu : DOZZ.annularProbabilityDensity n u = 0
              · simp [hu]
              · dsimp only
                rw [abs_mul, abs_of_nonneg (DOZZ.annularProbabilityDensity_nonneg n u)]
                exact (mul_le_mul_of_nonneg_left (DOZZ.abs_logPlus_of_annularDensity_ne_zero n u hu)
                  (DOZZ.annularProbabilityDensity_nonneg n u)).trans_eq (mul_comm _ _)
      _ = 1 / ((n : ℝ) + 2) := by rw [integral_const_mul, DOZZ.integral_annularProbabilityDensity, mul_one]
  rw [hgap]
  have htri := abs_add_le (DOZZ.annularMixedEnergy n n)
    (2 * ∫ u, DOZZ.annularProbabilityDensity n u * Real.log (normPlus u))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  have hrm := DOZZ.abs_annularMixedEnergy_le n n
  simp only [div_eq_mul_inv] at hrm hpin_le ⊢; linarith

/-- The continuous annular densities converge in the exact circle-energy gap. -/
theorem tendsto_densityCircleGap_circleAnnular (x : ℂ) (r : ℝ) :
    Tendsto (fun n => densityCircleGap x r (circleAnnularDensity x r n)) atTop (𝓝 0) :=
  have hb := tendsto_const_div_add_two 5
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hb.neg) hb
    (fun n => (abs_le.mp (abs_densityCircleGap_circleAnnular_le x r n)).1)
    (fun n => (abs_le.mp (abs_densityCircleGap_circleAnnular_le x r n)).2)

/-- Actual smooth tests approximate every circle in its logarithmic energy gap. -/
theorem exists_testFn_circleEnergyGap_tendsto_zero (x : ℂ) (r : ℝ) :
    ∃ f : ℕ → TestFn,
      (∀ n, tsupport (f n) ⊆ closedBall (0 : ℂ) (‖x‖ + 2 * Real.exp (-r) + 1)) ∧
      (∀ n z, |f n z - circleAnnularDensity x r n z| < 1 / ((n : ℝ) + 2)) ∧
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) := by
  have hR : 0 < ‖x‖ + 2 * Real.exp (-r) :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) (mul_pos zero_lt_two (Real.exp_pos _))
  choose F hF using fun n => exists_testFn_tendsto_densityCircleGap x r (circleAnnularDensity x r n)
    (continuous_circleAnnularDensity x r n) hR (tsupport_circleAnnularDensity_subset x r n)
  choose m hm using fun n : ℕ => show ∃ m, n ≤ m ∧
      |circleEnergyGap x r (F n m) - densityCircleGap x r (circleAnnularDensity x r n)| <
        1 / ((n : ℝ) + 2) from by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hF n).2.2) (1 / ((n : ℝ) + 2)) (by positivity)
    exact ⟨max N n, le_max_right _ _, by simpa only [Real.dist_eq] using hN (max N n) (le_max_left _ _)⟩
  have hbound : ∀ n, |circleEnergyGap x r (F n (m n))| ≤ 6 / ((n : ℝ) + 2) := fun n => by
    have htri := abs_add_le
      (circleEnergyGap x r (F n (m n)) - densityCircleGap x r (circleAnnularDensity x r n))
      (densityCircleGap x r (circleAnnularDensity x r n))
    rw [sub_add_cancel] at htri
    have h1 := (hm n).2.le; have h2 := abs_densityCircleGap_circleAnnular_le x r n
    simp only [div_eq_mul_inv] at h1 h2 ⊢; linarith
  have hε := tendsto_const_div_add_two 6
  refine ⟨fun n => F n (m n), fun n => (hF n).1 (m n), fun n z =>
    lt_of_lt_of_le ((hF n).2.1 (m n) z) (one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr (hm n).1) le_rfl)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hε.neg) hε
      (fun n => (abs_le.mp (hbound n)).1) (fun n => (abs_le.mp (hbound n)).2)⟩

/-- A weighted supremum estimate turns kernel integrability into a quantitative pairing bound. -/
theorem abs_integral_weighted_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u b k : α → ℝ) (C : ℝ)
    (hui : Integrable (fun a => u a * k a) μ) (hbi : Integrable (fun a => b a * k a) μ)
    (hbn : ∀ a, 0 ≤ b a) (hb : ∀ a, |u a| ≤ C * b a) :
    |∫ a, u a * k a ∂μ| ≤ C * (∫ a, |b a * k a| ∂μ) :=
  abs_integral_le_integral_abs.trans <| (integral_mono_ae hui.norm (hbi.norm.const_mul C) <|
    ae_of_all _ fun a => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbn a)]
      exact (mul_le_mul_of_nonneg_right (hb a) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)).trans_eq
    (integral_const_mul _ _)

/-- The originally attempted energy-gap lemma, now proved for every common-support test
sequence with the prescribed cubic uniform error. -/
theorem tendsto_circleEnergyGap_of_cubic_approx (x : ℂ) (r : ℝ) (f : ℕ → TestFn)
    (hs : ∀ n, tsupport (f n) ⊆ closedBall (0 : ℂ) (‖x‖ + 2 * Real.exp (-r) + 1))
    (he : ∀ n z, |f n z - circleAnnularDensity x r n z| < 1 / ((n : ℝ) + 2) ^ 3) :
    Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) := by
  set R := ‖x‖ + 2 * Real.exp (-r) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  let A : ℝ := ∫ p : ℂ × ℂ, |b p.1 * gffKernel p.1 p.2 * b p.2|
  let B : ℝ := ∫ z, |b z * (∫ w, gffKernel z w ∂circleMeasure x r)|
  let C := (Real.exp (-r))⁻¹ ^ 2 * (8 / Real.pi)
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  -- Lower bound on annularProfileMass n via a ball of radius 1/(2(n+2)) around 1
  have hquad : ∀ n z, |circleAnnularDensity x r n z| ≤ C * ((n : ℝ) + 2) ^ 2 := fun n z => by
    set d : ℝ := 1 / (2 * ((n : ℝ) + 2))
    have hd : 0 < d := by dsimp [d]; positivity
    have hmass : Real.pi / (8 * ((n : ℝ) + 2) ^ 2) ≤ DOZZ.annularProfileMass n := by
      have hloc : (volume (ball (1 : ℂ) d)).toReal * (1 / 2) ≤
          ∫ w in ball (1 : ℂ) d, DOZZ.annularProfileOnPlane n w := by
        change volume.real (ball (1 : ℂ) d) • (1 / 2 : ℝ) ≤ _
        rw [← setIntegral_const]
        refine integral_mono_ae (integrableOn_const (μ := volume) (s := ball (1 : ℂ) d)
            measure_ball_lt_top.ne) (DOZZ.integrable_annularProfileOnPlane n).integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        have hnw : |‖w‖ - 1| ≤ ‖w - 1‖ := by simpa using abs_norm_sub_norm_le w (1 : ℂ)
        have hball : ‖w - 1‖ < d := by simpa [mem_ball, dist_eq_norm] using hw
        have h1 : |‖w‖ - 1| ≤ d := hnw.trans hball.le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
        rw [show ((n : ℝ) + 2) * d = 1 / 2 by dsimp [d]; field_simp] at h2
        exact le_trans (by linarith) (le_max_right _ _)
      have hvol : (volume (ball (1 : ℂ) d)).toReal * (1 / 2) = Real.pi / (8 * ((n : ℝ) + 2) ^ 2) := by
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hd.le,
          ENNReal.coe_toReal, NNReal.coe_real_pi]; dsimp [d]; field_simp; ring
      rw [← hvol]
      exact hloc.trans (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun w => DOZZ.annularProfile_nonneg n ‖w‖) (DOZZ.integrable_annularProfileOnPlane n))
    rw [circleAnnularDensity, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (DOZZ.annularProbabilityDensity_nonneg n _)]
    have hp : DOZZ.annularProfile n ‖(Real.exp (-r))⁻¹ • (z - x)‖ ≤ 1 :=
      max_le (by norm_num) (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2) (abs_nonneg (‖(Real.exp (-r))⁻¹ • (z - x)‖ - 1))])
    have hdens : DOZZ.annularProbabilityDensity n ((Real.exp (-r))⁻¹ • (z - x)) ≤
        (8 / Real.pi) * ((n : ℝ) + 2) ^ 2 := by
      unfold DOZZ.annularProbabilityDensity DOZZ.annularProfileOnPlane
      refine (mul_le_of_le_one_right (inv_nonneg.mpr (DOZZ.annularProfileMass_pos n).le) hp).trans ?_
      have hinv : (DOZZ.annularProfileMass n)⁻¹ ≤ (Real.pi / (8 * ((n : ℝ) + 2) ^ 2))⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hmass
      exact hinv.trans_eq (by field_simp)
    exact (mul_le_mul_of_nonneg_left hdens (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  -- Quantitative gap difference bound for each n
  have hbound : ∀ n, |circleEnergyGap x r (f n)| ≤
      5 * δ n + (2 * C * δ n + (δ n) ^ 6) * A + 2 * (δ n) ^ 3 * B := fun n => by
    let g := circleAnnularDensity x r n
    set M := C * ((n : ℝ) + 2) ^ 2; set ε := (δ n) ^ 3
    have hM0 : 0 ≤ M := by positivity
    have hε0 : 0 ≤ ε := by dsimp [ε, δ]; positivity
    have hsf : Function.support (f n) ⊆ closedBall (0 : ℂ) R := (subset_tsupport _).trans (hs n)
    have hsg : Function.support g ⊆ closedBall (0 : ℂ) R :=
      (support_circleAnnularDensity_subset x r n).trans (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))
    have hes : Function.support (fun z => f n z - g z) ⊆ closedBall (0 : ℂ) R := fun z hz => by
      by_contra h
      exact hz (by simp [Function.notMem_support.mp (fun h' => h (hsf h')),
        Function.notMem_support.mp (fun h' => h (hsg h'))])
    have herr : ∀ z, |f n z - g z| ≤ ε := fun z => by simpa only [ε, δ, div_pow, one_pow] using (he n z).le
    have hfc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsf
    have hgc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsg
    have hfi := integrable_densityEnergy (f n).continuous (f n).continuous hfc hfc
    have hgi := integrable_densityEnergy (continuous_circleAnnularDensity x r n)
      (continuous_circleAnnularDensity x r n) hgc hgc
    have hbi' : Integrable (fun p : ℂ × ℂ => (b p.1 * b p.2) * gffKernel p.1 p.2) := by
      convert integrable_densityEnergy b.continuous b.continuous b.hasCompactSupport b.hasCompactSupport using 1
      ext p; ring
    have hui : Integrable (fun p : ℂ × ℂ => (f n p.1 * f n p.2 - g p.1 * g p.2) * gffKernel p.1 p.2) := by
      convert hfi.sub hgi using 1; ext p; simp only [Pi.sub_apply]; ring
    have hEsub : |densityEnergy (f n) (f n) - densityEnergy g g| ≤ ε * (2 * M + ε) * A := by
      rw [show densityEnergy (f n) (f n) - densityEnergy g g =
          ∫ p : ℂ × ℂ, (f n p.1 * f n p.2 - g p.1 * g p.2) * gffKernel p.1 p.2 by
        rw [densityEnergy, densityEnergy, ← integral_sub hfi hgi]; congr 1; funext p; ring]
      have hhi := abs_integral_weighted_le volume (fun p : ℂ × ℂ => f n p.1 * f n p.2 - g p.1 * g p.2)
        (fun p => b p.1 * b p.2) (fun p => gffKernel p.1 p.2) (ε * (2 * M + ε)) hui hbi'
        (fun _ => mul_nonneg b.nonneg b.nonneg) fun p => by
          have hfbd : ∀ z, |f n z| ≤ M + ε := fun z => by
            have := abs_add_le (f n z - g z) (g z); rw [sub_add_cancel] at this; linarith [herr z, hquad n z]
          rw [show f n p.1 * f n p.2 - g p.1 * g p.2 = (f n p.1 - g p.1) * f n p.2 + g p.1 * (f n p.2 - g p.2) by ring]
          calc _ ≤ |(f n p.1 - g p.1) * f n p.2| + |g p.1 * (f n p.2 - g p.2)| := abs_add_le _ _
            _ ≤ (ε * b p.1) * ((M + ε) * b p.2) + (M * b p.1) * (ε * b p.2) := by
              simp only [abs_mul]
              exact add_le_add
                (mul_le_mul (abs_le_bump_of_support hR hε0 _ hes herr p.1)
                  (abs_le_bump_of_support hR (add_nonneg hM0 hε0) _ hsf hfbd p.2) (abs_nonneg _) (mul_nonneg hε0 b.nonneg))
                (mul_le_mul (abs_le_bump_of_support hR hM0 _ hsg (hquad n) p.1)
                  (abs_le_bump_of_support hR hε0 _ hes herr p.2) (abs_nonneg _) (mul_nonneg hM0 b.nonneg))
            _ = _ := by ring
      refine hhi.trans_eq ?_
      congr 1; exact integral_congr_ae (ae_of_all _ fun p => by ring)
    let k : ℂ → ℝ := fun z => ∫ w, gffKernel z w ∂circleMeasure x r
    have hk := continuous_circleKernelPotential x r
    have hfk : Integrable (fun z => f n z * k z) := ((f n).continuous.mul hk).integrable_of_hasCompactSupport hfc.mul_right
    have hgk : Integrable (fun z => g z * k z) := ((continuous_circleAnnularDensity x r n).mul hk).integrable_of_hasCompactSupport hgc.mul_right
    have hCsub : |(∫ z, f n z * k z) - (∫ z, g z * k z)| ≤ ε * B := by
      rw [show (∫ z, f n z * k z) - (∫ z, g z * k z) = ∫ z, (f n z - g z) * k z by
        rw [← integral_sub hfk hgk]; congr 1; funext z; ring]
      exact abs_integral_weighted_le volume (fun z => f n z - g z) b k ε
        (by convert hfk.sub hgk using 1; ext z; simp only [Pi.sub_apply]; ring)
        ((b.continuous.mul hk).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right)
        (fun _ => b.nonneg) (fun z => abs_le_bump_of_support hR hε0 _ hes herr z)
    have hgapSub : |circleEnergyGap x r (f n) - densityCircleGap x r g| ≤
        (2 * C * δ n + (δ n) ^ 6) * A + 2 * (δ n) ^ 3 * B := by
      rw [← densityCircleGap_testFn, show densityCircleGap x r (f n) - densityCircleGap x r g =
        (densityEnergy (f n) (f n) - densityEnergy g g) - 2 * ((∫ z, f n z * k z) - (∫ z, g z * k z)) by
        unfold densityCircleGap; dsimp [k]; ring]
      have htri := abs_sub (densityEnergy (f n) (f n) - densityEnergy g g)
        (2 * ((∫ z, f n z * k z) - (∫ z, g z * k z)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      have hpoly : ε * (2 * M + ε) = 2 * C * δ n + (δ n) ^ 6 := by
        dsimp [ε, M, δ]; have : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [hpoly] at hEsub; linarith
    have htri := abs_add_le (circleEnergyGap x r (f n) - densityCircleGap x r g) (densityCircleGap x r g)
    rw [sub_add_cancel] at htri
    have hc := abs_densityCircleGap_circleAnnular_le x r n
    dsimp [ε, δ] at *; simp only [div_eq_mul_inv] at hgapSub hc htri ⊢; linarith
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_const_div_add_two 1
  have hlim : Tendsto (fun n => 5 * δ n + (2 * C * δ n + (δ n) ^ 6) * A + 2 * (δ n) ^ 3 * B) atTop (𝓝 0) := by
    simpa [δ] using ((hδ.const_mul 5).add (((hδ.const_mul (2 * C)).add (hδ.pow 6)).mul_const A)).add
      (((hδ.pow 3).const_mul 2).mul_const B)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim
    (fun n => (abs_le.mp (hbound n)).1) (fun n => (abs_le.mp (hbound n)).2)

end DOZZ.Proofs

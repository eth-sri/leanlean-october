module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.InitialBound

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Asymptotics MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField Set

open scoped Topology FourierTransform ContDiff

namespace CubicReflectionKernel

def paperScale  := (2 * Real.pi) ^ 4 / 27

theorem paperScale_pos : 0 < paperScale := by
  unfold paperScale
  positivity

def paperKernel (V) (x)  :=
  mellinInv 0 (fun t => mellin V (-t) * gammaMultiplier t) (paperScale * x)

def logSchwartz (V : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hsupp : Function.support V ⊆ Set.Icc a b) (hV : ContDiff ℝ ∞ V) :
    SchwartzMap ℝ ℂ :=
  (show HasCompactSupport (fun u : ℝ => V (Real.exp u)) by
      apply HasCompactSupport.of_support_subset_isCompact
        (K := Set.Icc (Real.log a) (Real.log b)) isCompact_Icc
      intro u hu
      have hm := hsupp hu
      constructor
      · simpa  using Real.log_le_log ha hm.1
      · simpa  using Real.log_le_log (Real.exp_pos u) hm.2).toSchwartzMap (hV.comp Real.contDiff_exp)

section
variable (V : ℝ → ℂ)

section
variable (a b : ℝ) (ha : 0 < a) (hsupp : Function.support V ⊆ Set.Icc a b) (hV : ContDiff ℝ ∞ V)
include a b ha hsupp hV

@[simp] theorem logSchwartz_apply (u : ℝ) :
    logSchwartz V a b ha hsupp hV u = V (Real.exp u) := rfl

theorem compact_source_mellin_convergent
    (s) : MellinConvergent V s := mellinConvergent_of_isBigO_rpow (hV.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) (show V =O[atTop] fun y => y ^ (-(s.re + 1)) from (show V =ᶠ[atTop] fun _ => 0 by
      filter_upwards [eventually_gt_atTop b] with y hy
      by_contra hn
      exact (not_le_of_gt hy) (hsupp hn).2).isBigO.trans (isBigO_zero _ _)) (by linarith)
    (show V =O[𝓝[>] 0] fun y => y ^ (-(s.re - 1)) from (show V =ᶠ[𝓝[>] 0] fun _ => 0 by
        filter_upwards [Ioo_mem_nhdsGT ha] with y hy
        by_contra hn
        exact (not_le_of_gt hy.2) (hsupp hn).1).isBigO.trans (isBigO_zero _ _)) (by linarith)

end

section
variable (logSource : SchwartzMap ℝ ℂ) (hL : ∀ u, logSource u = V (Real.exp u))
include hL

theorem mellin_axis_eq_fourier (u) :
    mellin V (-((2 * Real.pi * u : ℝ) * Complex.I)) = (𝓕 logSource) u := by
  rw [mellin_eq_fourier, show (-((2 * Real.pi * u : ℝ) * Complex.I) : ℂ).im / (2 * Real.pi) = -u by
      simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
      field_simp, show (fun v => Real.exp (-(-((2 * Real.pi * u : ℝ) * Complex.I)).re * v) • V _) = logSource ∘ LinearIsometryEquiv.neg ℝ by
      funext v
      simp [hL], Real.fourier_comp_linearIsometry]
  simp
  rfl

theorem paperKernel_eq_logFourier (x) (hx : 0 < x) :
    paperKernel V x = reflectedLogProfile logSource (Real.log (paperScale * x)) := by
  unfold paperKernel
  rw [mellinInv_eq_fourierInv 0 _ (mul_pos paperScale_pos hx)]
  simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, one_smul]
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, show (fun y : ℝ => mellin V (-(0 + 2 * Real.pi * y * Complex.I)) * gammaMultiplier (0 + 2 * Real.pi * y * Complex.I)) = spectralProfile logSource by
      funext y
      rw [show 0 + 2 * Real.pi * y * Complex.I = (2 * Real.pi * y : ℝ) * Complex.I by
          push_cast
          ring, mellin_axis_eq_fourier V logSource hL]
      exact mul_comm _ _]
  rfl

end

section
variable (a b : ℝ) (ha : 0 < a) (hsupp : Function.support V ⊆ Set.Icc a b) (hV : ContDiff ℝ ∞ V)
include a b ha hsupp hV

theorem paperKernel_compact_source_smooth :
    ContDiffOn ℝ ∞ (paperKernel V) (Set.Ioi 0) :=
  by
      apply (show ContDiffOn ℝ ∞ (fun x => reflectedLogProfile (logSchwartz V a b ha hsupp hV) (Real.log (paperScale * x))) (Set.Ioi 0) by
          intro x hx
          apply (Real.contDiff_fourier (fun j _ => spectralProfile_moment_integrable (logSchwartz V a b ha hsupp hV) j)).contDiffAt.comp_contDiffWithinAt x
          exact ((contDiffAt_const.mul contDiffAt_id).log
            (ne_of_gt (mul_pos paperScale_pos hx))).contDiffWithinAt).congr
      intro x hx
      exact paperKernel_eq_logFourier V (logSchwartz V a b ha hsupp hV) (by simp) x hx

theorem compact_source_mellin_differentiable :
    Differentiable ℂ (mellin V) :=
  fun s => ((mellin_hasDerivAt_of_isBigO_rpow (hV.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) (show V =O[atTop] fun y => y ^ (-(s.re + 1)) from (show V =ᶠ[atTop] fun _ => 0 by
        filter_upwards [eventually_gt_atTop b] with y hy
        by_contra hn
        exact (not_le_of_gt hy) (hsupp hn).2).isBigO.trans (isBigO_zero _ _)) (by linarith)
      (show V =O[𝓝[>] 0] fun y => y ^ (-(s.re - 1)) from (show V =ᶠ[𝓝[>] 0] fun _ => 0 by
          filter_upwards [Ioo_mem_nhdsGT ha] with y hy
          by_contra hn
          exact (not_le_of_gt hy.2) (hsupp hn).1).isBigO.trans (isBigO_zero _ _)) (by linarith)).2).differentiableAt

end

end

theorem Gamma_differentiableAt_of_re_pos (z) (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro m hm
  have hr := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hr
  grind

theorem kernelMellinIntegrand_differentiableAt
    (V) (a b) (ha : 0 < a)
    (hsupp : Function.support V ⊆ Set.Icc a b) (hV : ContDiff ℝ ∞ V)
    (s) (hs : -(5 / 6) < s.re) :
    DifferentiableAt ℂ (fun t => mellin V (-t) * gammaMultiplier t) s := ((compact_source_mellin_differentiable V a b ha hsupp hV _).comp s
    differentiableAt_id.neg).mul (by
        convert (((Gamma_differentiableAt_of_re_pos (7 / 6 + s) (by
              norm_num [Complex.add_re, Complex.div_re]
              linarith)).comp s (differentiableAt_const _ |>.add differentiableAt_id)).mul ((Gamma_differentiableAt_of_re_pos (5 / 6 + s) (by
              norm_num [Complex.add_re, Complex.div_re]
              linarith)).comp s (differentiableAt_const _ |>.add differentiableAt_id))).mul (((Complex.differentiable_one_div_Gamma (7 / 6 - s)).comp s
              (differentiableAt_const _ |>.sub differentiableAt_id)).mul ((Complex.differentiable_one_div_Gamma (5 / 6 - s)).comp s
              (differentiableAt_const _ |>.sub differentiableAt_id))) using 1
        ext z
        simp only [gammaMultiplier, Function.comp_def, div_eq_mul_inv, mul_inv_rev, Pi.mul_apply]
        ring)

end CubicReflectionKernel

namespace DescentWeightedCauchy

section
variable {ι : Type*} (s : Finset ι) (w U V : ι → ℂ)

theorem weighted_cauchy_sq :
    ‖∑ i ∈ s, w i * U i * star (V i)‖ ^ 2 ≤
      (∑ i ∈ s, ‖w i‖ * ‖U i‖ ^ 2) *
      ∑ i ∈ s, ‖w i‖ * ‖V i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖w i‖ * ‖U i‖ * ‖V i‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun i _ => by positivity)) |>.mpr (by
          simpa  using
            norm_sum_le s (fun i => w i * U i * star (V i)))
    _ ≤ _ := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i _ => by positivity) (fun i _ => by positivity)
      (fun i _ => by linarith)

theorem weighted_cauchy :
    ‖∑ i ∈ s, w i * U i * star (V i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖w i‖ * ‖U i‖ ^ 2) *
      Real.sqrt (∑ i ∈ s, ‖w i‖ * ‖V i‖ ^ 2) := by
  have he1 := Real.sq_sqrt (show 0 ≤ ∑ i ∈ s, ‖w i‖ * ‖U i‖ ^ 2 by positivity)
  have he2 := Real.sq_sqrt (show 0 ≤ ∑ i ∈ s, ‖w i‖ * ‖V i‖ ^ 2 by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (show (Real.sqrt (∑ i ∈ s, ‖w i‖ * ‖U i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖w i‖ * ‖V i‖ ^ 2)) ^ 2 = (∑ i ∈ s, ‖w i‖ * ‖U i‖ ^ 2) * ∑ i ∈ s, ‖w i‖ * ‖V i‖ ^ 2 by grind ▸ weighted_cauchy_sq s w U V)

end

theorem weighted_energy_pushforward {ι κ } [DecidableEq κ]
    (s) (t) (f : ι → κ) (w : ι → ℂ)
    (P : κ → ℂ) (B : κ → ℝ)
    (hmap : ∀ i ∈ s, f i ∈ t)
    (hfib : ∀ y ∈ t, ∑ i ∈ s with f i = y, ‖w i‖ ≤ B y) :
    ∑ i ∈ s, ‖w i‖ * ‖P (f i)‖ ^ 2 ≤
      ∑ y ∈ t, B y * ‖P y‖ ^ 2 := by
  calc
    _ = _ := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmap _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      grind
    _ ≤ _ := Finset.sum_le_sum (fun y hy =>
      mul_le_mul_of_nonneg_right (hfib y hy) (sq_nonneg _))

abbrev O := ActualEisensteinCubic.O

def firstElementRowMap (e) (x : Ideal O × O)  :=
  x.2 * ConcretePrimeRowBridge.idealGenerator x.1 ^ 2 * e

/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.GreenKernel
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.InnerProductSpace _root_.NNReal Topology

/-!
# Uniform angular energy limits for Poisson collars

The radial distance identity gives one integrable unit-circle logarithmic majorant.
Dominated convergence proves the weighted boundary-energy limit. The integral of the
absolute log error controls every bounded angular weight, so Poisson log energies converge
uniformly on compact inner disks. The Poisson angular weights are measurable, integrable
and have mass one. The conversion of literal Cartesian collars to these angular energies
is a separate step.
-/

/-- Circle measure has no atoms: every angular fiber is countable. -/
theorem circleMeasure_noAtoms (x : ℂ) (r : ℝ) : NullSingletonClass (circleMeasure x r) := by
  constructor
  intro z
  rw [circleMeasure, Measure.smul_apply, Measure.map_apply
      (measurable_circleMap x (Real.exp (-r))) (measurableSet_singleton z),
    ((Set.countable_singleton z).preimage_circleMap x (Real.exp_ne_zero _)).measure_zero,
    smul_zero]

/-- Radial collar logarithms admit an angular majorant uniform over both radii. -/
theorem abs_log_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) (ρ B r s : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ r) (hs : ρ ≤ s) (hrB : r ≤ B) (hsB : s ≤ B) :
    |Real.log ‖r • u-s • v‖| ≤
      |Real.log (2*B)|+|Real.log ρ|+|Real.log ‖u-v‖| := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  /- Every collar distance dominates the boundary distance times the inner radius. -/
  have hlow : ρ*‖u-v‖ ≤ ‖r • u-s • v‖ := by
    have hi : ‖r • u-s • v‖^2 = (r-s)^2+r*s*‖u-v‖^2 := by
      simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hu, hv, one_pow, mul_one]
      ring
    have hmul : ρ^2 ≤ r*s := by nlinarith
    apply (sq_le_sq₀ (mul_nonneg hρ.le (norm_nonneg _)) (norm_nonneg _)).mp
    have h := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖u-v‖)
    nlinarith [sq_nonneg (r-s)]
  have hup : ‖r • u-s • v‖ ≤ 2*B := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (hρ.trans_le hr), abs_of_pos (hρ.trans_le hs)]
    linarith
  have hloglow := Real.log_le_log (mul_pos hρ hd) hlow
  rw [Real.log_mul hρ.ne' hd.ne'] at hloglow
  have hlogup := Real.log_le_log ((mul_pos hρ hd).trans_le hlow) hup
  grind

/-- The unit-circle angular logarithm is product integrable, including its diagonal convention. -/
theorem integrable_unitCircle_log_distance :
    Integrable (fun p => Real.log ‖p.1-p.2‖)
      ((circleMeasure 0 0).prod (circleMeasure 0 0)) := by
  let _ := circleMeasure_isProbability 0 0
  have hm : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖) := by fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all (circleMeasure 0 0) (fun u => by simpa [norm_sub_rev] using integrable_log_norm_sub_circleMeasure 0 u 0), ?_⟩
  apply (integrable_const (2*Real.log 2)).mono' hm.norm.aestronglyMeasurable.integral_prod_right'
  filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with u hu
  have hn : ‖u‖ = 1 := by simpa using hu
  have h := integral_abs_log_circle_le 0 u 0 1 hn.le
  simp only [Real.norm_eq_abs, norm_zero, neg_zero, Real.exp_zero, one_add_one_eq_two,
    max_eq_right (by norm_num : (1 : ℝ) ≤ 2), add_zero] at h ⊢
  rw [abs_of_nonneg (integral_nonneg (fun v => abs_nonneg (Real.log ‖u-v‖)))]
  exact h

/-- The circle product diagonal is null. -/
theorem ae_unitCircle_pair_ne :
    ∀ᵐ p : ℂ × ℂ ∂(circleMeasure 0 0).prod (circleMeasure 0 0), p.1 ≠ p.2 := by
  let _ := circleMeasure_noAtoms 0 0
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  apply ae_of_all
  intro u
  filter_upwards [(circleMeasure 0 0).ae_ne u] with v hv
  exact hv.symm

/-- Unit-circle pairs satisfy the simultaneous norm and off-diagonal conditions. -/
theorem ae_unitCircle_pair_spec :
    ∀ᵐ p : ℂ × ℂ ∂(circleMeasure 0 0).prod (circleMeasure 0 0),
      ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.1 ≠ p.2 := by
  let μ := circleMeasure 0 0
  have hnorm : ∀ᵐ u ∂μ, ‖u‖ = 1 := by
    filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with u hu
    simpa only [sub_zero, neg_zero, Real.exp_zero] using hu
  have hpair : ∀ᵐ p : ℂ × ℂ ∂μ.prod μ, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 := by
    apply (Measure.ae_prod_iff_ae_ae (((measurableSet_eq_fun measurable_fst.norm measurable_const).inter (measurableSet_eq_fun measurable_snd.norm measurable_const)) : MeasurableSet {p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1})).mpr
    filter_upwards [hnorm] with u hu
    exact hnorm.mono (fun v hv => ⟨hu, hv⟩)
  filter_upwards [hpair, ae_unitCircle_pair_ne] with p hn hne
  grind

/-- A bounded angular weight preserves collar log-integrability and supplies a common majorant. -/
theorem integrable_weighted_radial_circleLog (F : ℂ × ℂ → ℝ) (hF : Measurable F)
    (M ρ B r s : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hr : ρ ≤ r) (hs : ρ ≤ s)
    (hrB : r ≤ B) (hsB : s ≤ B)
    (hbound : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → |F (u,v)| ≤ M) :
    Integrable (fun p => F p*Real.log ‖r • p.1-s • p.2‖)
      ((circleMeasure 0 0).prod (circleMeasure 0 0)) := by
  let _ := circleMeasure_isProbability 0 0
  apply (((integrable_const _).add integrable_unitCircle_log_distance.norm).const_mul M).mono' (hF.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_unitCircle_pair_spec] with p hp
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbound _ _ hp.1 hp.2.1)
    (abs_log_norm_smul_sub_le _ _ hp.1 hp.2.1 hp.2.2 ρ B r s hρ hr hs hrB hsB)
    (abs_nonneg _) hM

/-- The angular absolute log error vanishes within any fixed radial collar square.
This removes the angular weight from the domination and later gives uniform parameter limits. -/
theorem tendsto_radial_circleLog_error (ρ B : ℝ) (hρ : 0 < ρ) :
    Tendsto (fun a : ℝ × ℝ => ∫ p : ℂ × ℂ,
      |Real.log ‖a.1 • p.1-a.2 • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
      (𝓝[Set.Icc ρ B ×ˢ Set.Icc ρ B] (ρ,ρ)) (𝓝 0) := by
  let _ := circleMeasure_isProbability (0 : ℂ) 0
  let bound (p : ℂ × ℂ) :=
    2*(|Real.log (2*B)|+|Real.log ρ|+|Real.log ‖p.1-p.2‖|)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (circleMeasure 0 0).prod (circleMeasure 0 0))
    (f := fun _ : ℂ × ℂ => (0 : ℝ)) bound
    (Filter.Eventually.of_forall (fun a : ℝ × ℝ => (show Measurable (fun p : ℂ × ℂ =>
        |Real.log ‖a.1 • p.1-a.2 • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|) by
          fun_prop).aestronglyMeasurable))
    (l := 𝓝[Set.Icc ρ B ×ˢ Set.Icc ρ B] (ρ,ρ))
  have hbound : ∀ᶠ a : ℝ × ℝ in 𝓝[Set.Icc ρ B ×ˢ Set.Icc ρ B] (ρ,ρ),
      ∀ᵐ p : ℂ × ℂ ∂(circleMeasure 0 0).prod (circleMeasure 0 0),
        ‖|Real.log ‖a.1 • p.1-a.2 • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|‖ ≤ bound p := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_unitCircle_pair_spec] with p hp
    have hfirst := abs_log_norm_smul_sub_le p.1 p.2 hp.1 hp.2.1 hp.2.2
      ρ B a.1 a.2 hρ ha.1.1 ha.2.1 ha.1.2 ha.2.2
    have hsecond := abs_log_norm_smul_sub_le p.1 p.2 hp.1 hp.2.1 hp.2.2
      ρ B ρ ρ hρ le_rfl le_rfl (ha.1.1.trans ha.1.2) (ha.2.1.trans ha.2.2)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith)
  have hpoint : ∀ᵐ p : ℂ × ℂ ∂(circleMeasure 0 0).prod (circleMeasure 0 0),
      Tendsto (fun a : ℝ × ℝ => |Real.log ‖a.1 • p.1-a.2 • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|)
        (𝓝[Set.Icc ρ B ×ˢ Set.Icc ρ B] (ρ,ρ)) (𝓝 0) := by
    filter_upwards [ae_unitCircle_pair_spec] with p hp
    have hraw : Tendsto (fun a : ℝ × ℝ => a.1 • p.1-a.2 • p.2)
        (𝓝[Set.Icc ρ B ×ˢ Set.Icc ρ B] (ρ,ρ)) (𝓝 (ρ • p.1-ρ • p.2)) :=
      (by fun_prop : Continuous (fun a : ℝ × ℝ => a.1 • p.1-a.2 • p.2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, abs_zero] using ((hraw.norm.log (by
      rw [← smul_sub, norm_smul]
      exact mul_ne_zero (norm_ne_zero_iff.mpr hρ.ne')
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.2.2)))).sub (tendsto_const_nhds (x := Real.log ‖ρ • p.1-ρ • p.2‖))).abs

  simpa using hlim hbound (((integrable_const _).add integrable_unitCircle_log_distance.norm).const_mul 2) hpoint

/-- The absolute angular log error is integrable at every pair of collar radii. -/
theorem integrable_radial_circleLog_error (ρ B r s : ℝ) (hρ : 0 < ρ)
    (hr : ρ ≤ r) (hs : ρ ≤ s) (hrB : r ≤ B) (hsB : s ≤ B) :
    Integrable (fun p =>
      |Real.log ‖r • p.1-s • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|)
      ((circleMeasure 0 0).prod (circleMeasure 0 0)) := by
  simpa using ((integrable_weighted_radial_circleLog (fun _ => 1) measurable_const
    1 ρ B r s (by norm_num) hρ hr hs hrB hsB
    (by simp)).sub (integrable_weighted_radial_circleLog (fun _ => 1) measurable_const
    1 ρ B ρ ρ (by norm_num) hρ le_rfl le_rfl (hr.trans hrB) (hs.trans hsB)
    (by simp))).norm

/-- All angular weights with the same bound have the same radial error estimate. -/
theorem abs_weighted_radial_circleLog_sub_le (F : ℂ × ℂ → ℝ) (hF : Measurable F)
    (M ρ B r s : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hr : ρ ≤ r) (hs : ρ ≤ s)
    (hrB : r ≤ B) (hsB : s ≤ B)
    (hbound : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → |F (u,v)| ≤ M) :
    |(∫ p : ℂ × ℂ, F p*Real.log ‖r • p.1-s • p.2‖
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0))-
      (∫ p : ℂ × ℂ, F p*Real.log ‖ρ • p.1-ρ • p.2‖
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0))| ≤
      M*(∫ p : ℂ × ℂ, |Real.log ‖r • p.1-s • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) := by
  have hf := integrable_weighted_radial_circleLog F hF M ρ B r s hM hρ hr hs hrB hsB hbound
  have hg := integrable_weighted_radial_circleLog F hF M ρ B ρ ρ hM hρ le_rfl le_rfl
    (hr.trans hrB) (hs.trans hsB) hbound
  rw [← integral_sub hf hg, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (hf.sub hg).norm ((integrable_radial_circleLog_error ρ B r s hρ hr hs hrB hsB).const_mul M)
  filter_upwards [ae_unitCircle_pair_spec] with p hp
  simp only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul]
  bound

/-- The literal Poisson angular weight written on the unit-circle carrier. -/
def unitPoissonWeight (c : ℂ) (ρ : ℝ) (z u : ℂ) : ℝ :=
  (ρ^2-‖z-c‖^2)/‖c+ρ • u-z‖^2

/-- The angular Poisson weight is Borel measurable even off the circle. -/
theorem measurable_unitPoissonWeight (c z : ℂ) (ρ : ℝ) :
    Measurable (unitPoissonWeight c ρ z) := by
  unfold unitPoissonWeight
  fun_prop

/-- Unit-circle Poisson weights are nonnegative at interior parameters. -/
theorem unitPoissonWeight_nonneg (c z u : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) : 0 ≤ unitPoissonWeight c ρ z u := div_nonneg (poissonNumerator_pos c z ρ hρ hz).le (sq_nonneg _)

/-- The same deterministic Poisson bound holds uniformly on every compact inner disk. -/
theorem unitPoissonWeight_le (c z u : ℂ) (ρ a : ℝ) (hρ : 0 < ρ)
    (haρ : a < ρ) (hz : ‖z-c‖ ≤ a) (hu : ‖u‖ = 1) :
    unitPoissonWeight c ρ z u ≤ ρ^2/(ρ-a)^2 := by
  trans (ρ^2-‖z-c‖^2)/‖c+ρ*((c+u)-c)/‖(c+u)-c‖-z‖^2
  · simp [unitPoissonWeight, add_sub_cancel_left, hu, Complex.ofReal_one, div_one, Complex.real_smul]
  apply poissonBoundaryWeight_le c z _ ρ a hρ haρ hz
  intro h
  have : u = 0 := add_left_cancel (by simpa using h : c+u=c+0)
  rw [this, norm_zero] at hu
  norm_num at hu

/-- Products of two inner-disk Poisson weights have one common angular bound. -/
theorem unitPoissonWeight_pair_abs_le (c z w u v : ℂ) (ρ a : ℝ) (hρ : 0 < ρ)
    (haρ : a < ρ) (hz : ‖z-c‖ ≤ a) (hw : ‖w-c‖ ≤ a)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |unitPoissonWeight c ρ z u*unitPoissonWeight c ρ w v| ≤ (ρ^2/(ρ-a)^2)^2 := by
  have hwD := mem_ball_iff_norm.mpr (hw.trans_lt haρ)
  rw [abs_of_nonneg (mul_nonneg (unitPoissonWeight_nonneg c z u ρ hρ (mem_ball_iff_norm.mpr (hz.trans_lt haρ)))
    (unitPoissonWeight_nonneg c w v ρ hρ hwD)), pow_two]
  exact mul_le_mul (unitPoissonWeight_le c z u ρ a hρ haρ hz hu)
    (unitPoissonWeight_le c w v ρ a hρ haρ hw hv)
    (unitPoissonWeight_nonneg c w v ρ hρ hwD)
    (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The deterministic weighted Poisson boundary covariance exists as a genuine integral. -/
theorem integrable_poisson_radial_circleLog (c z w : ℂ) (ρ a B r s : ℝ) (hρ : 0 < ρ)
    (haρ : a < ρ) (hz : ‖z-c‖ ≤ a) (hw : ‖w-c‖ ≤ a)
    (hr : ρ ≤ r) (hs : ρ ≤ s) (hrB : r ≤ B) (hsB : s ≤ B) :
    Integrable (fun p => unitPoissonWeight c ρ z p.1*
      unitPoissonWeight c ρ w p.2*Real.log ‖r • p.1-s • p.2‖)
      ((circleMeasure 0 0).prod (circleMeasure 0 0)) := by
  apply integrable_weighted_radial_circleLog
    (fun p => unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2)
    ((measurable_unitPoissonWeight c z ρ).comp measurable_fst |>.mul
      ((measurable_unitPoissonWeight c w ρ).comp measurable_snd))
    ((ρ^2/(ρ-a)^2)^2) ρ B r s (sq_nonneg _) hρ hr hs hrB hsB
  exact fun u v => unitPoissonWeight_pair_abs_le c z w u v ρ a hρ haρ hz hw

/-- Uniform covariance error for all pairs of parameters in a compact inner disk. -/
theorem abs_poisson_radial_circleLog_sub_le (c z w : ℂ) (ρ a B r s : ℝ) (hρ : 0 < ρ)
    (haρ : a < ρ) (hz : ‖z-c‖ ≤ a) (hw : ‖w-c‖ ≤ a)
    (hr : ρ ≤ r) (hs : ρ ≤ s) (hrB : r ≤ B) (hsB : s ≤ B) :
    |(∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*
        Real.log ‖r • p.1-s • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))-
      (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*
        Real.log ‖ρ • p.1-ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))| ≤
    (ρ^2/(ρ-a)^2)^2*(∫ p : ℂ × ℂ,
      |Real.log ‖r • p.1-s • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) := abs_weighted_radial_circleLog_sub_le
    _
    ((measurable_unitPoissonWeight c z ρ).comp measurable_fst |>.mul
      ((measurable_unitPoissonWeight c w ρ).comp measurable_snd))
    _ ρ B r s (sq_nonneg _) hρ hr hs hrB hsB
    (fun u v => unitPoissonWeight_pair_abs_le c z w u v ρ a hρ haρ hz hw)

/-- The angular Poisson weight equals Mathlib's kernel on every unit direction. -/
theorem unitPoissonWeight_eq_poissonKernel (c z u : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hu : ‖u‖ = 1) : unitPoissonWeight c ρ z u = poissonKernel c z (c+ρ • u) := by
  simp only [unitPoissonWeight, poissonKernel_def, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hρ, hu, mul_one]
  ring

/-- Unit-circle Poisson weights are integrable with respect to normalized arclength. -/
theorem integrable_unitPoissonWeight (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) : Integrable (unitPoissonWeight c ρ z) (circleMeasure 0 0) := by
  let _ := circleMeasure_isProbability 0 0
  exact (integrable_const _).mono' (measurable_unitPoissonWeight c z ρ).aestronglyMeasurable (by
    filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (unitPoissonWeight_nonneg c z u ρ hρ hz)]
    apply unitPoissonWeight_le c z u ρ _ hρ (mem_ball_iff_norm.mp hz) le_rfl
    simpa using hu)

/-- Angular Poisson probability weights have total mass one. -/
theorem integral_unitPoissonWeight (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) : ∫ u, unitPoissonWeight c ρ z u ∂circleMeasure 0 0 = 1 := by
  simp [integral_circleMeasure_eq_circleAverage _ _ _ (measurable_unitPoissonWeight c z ρ),
    neg_zero, Real.exp_zero]
  refine Eq.trans ?_ (circleAverage_poissonKernel_eq_one c z ρ hz)
  rw [Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [unitPoissonWeight_eq_poissonKernel c z (circleMap 0 1 θ) ρ hρ (by simp)]
  simp [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal Topology

/-!
# Literal collar mass, radial probability laws and mixtures

Polar integration identifies actual collar test integrals with radial mixtures of normalized
Poisson-weighted circles. Every normalized radial density gives a literal mass-one test.
The constructed smooth bump laws are probabilities with the prescribed shrinking support.
Both independently shrinking collar indices preserve the angular log-error limit, and the
corresponding radial product errors are genuine integrable observables. This prepares the
energy Fubini calculation; it does not yet construct random Poisson functionals.
-/

/-- The literal collar Jacobian cancels the polar radius at every positive radius. -/
theorem poissonCollarTest_polar_jacobian (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ioo 0 ε) (u θ : ℝ) (hu : 0 < u) :
    u*poissonCollarTest c z ρ ε hρ hz q hq hqs (c+circleMap 0 u θ) =
      q (u-ρ)/(2*Real.pi)*unitPoissonWeight c ρ z (circleMap 0 1 θ) := by
  simp [poissonCollarTest_apply, circleMap, zero_add, Complex.ofReal_one, one_mul]
  unfold poissonCollarValue unitPoissonWeight
  conv_lhs => rhs; rhs; rhs; lhs; rhs; lhs; rhs; equals ρ*Complex.exp (θ*Complex.I) =>
    rw [norm_poissonPolarPoint_sub c u θ hu.le, add_sub_cancel_left]
    field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
  rw [norm_poissonPolarPoint_sub c u θ hu.le]
  simp only [Complex.real_smul]
  field_simp

/-- Positive radial support removes the lower polar cutoff and translates to the collar variable. -/
theorem integral_shifted_poissonDensity_mul (ρ ε : ℝ) (hρ : 0 < ρ)
    (q : ℝ → ℝ) (hqs : tsupport q ⊆ Ioo 0 ε) (A : ℝ → ℝ) :
    (∫ u in Ioi 0, q (u-ρ)*A u) = ∫ t, q t*A (ρ+t) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa using (integral_add_left_eq_self (fun u => q (u-ρ)*A u) ρ).symm
  · intro u hu
    conv_lhs => arg 1; equals 0 =>
      by_contra hn
      have hu' := le_of_not_gt hu
      linarith [(hqs (subset_tsupport q (by assumption))).1]
    rw [zero_mul]

/-- Actual collars are probability mixtures of normalized Poisson-weighted circles. -/
theorem integral_poissonCollarTest_mul_eq_mixture (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ioo 0 ε) (h : ℂ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun w => poissonCollarTest c z ρ ε hρ hz q hq hqs w*h w)) :
    (∫ w, poissonCollarTest c z ρ ε hρ hz q hq hqs w*h w) =
      ∫ t, q t*(∫ v, unitPoissonWeight c ρ z v*h (c+(ρ+t) • v) ∂circleMeasure 0 0) := by
  /- Polar coordinates identify the actual collar integral with its weighted circle mixture. -/
  have integral_poissonCollarTest_mul_polar :
      (∫ w, poissonCollarTest c z ρ ε hρ hz q hq hqs w*h w) =
        ∫ u in Ioi 0, q (u-ρ)*
          (∫ v, unitPoissonWeight c ρ z v*h (c+u • v) ∂circleMeasure 0 0) := by
    let p := poissonCollarTest c z ρ ε hρ hz q hq hqs
    let F (w : ℂ) := p (c+w)*h (c+w)
    have hp := integrable_polarJacobian ((p.continuous.measurable.mul hh).comp (by fun_prop)) (hi.comp_add_left c)
    have ht : volume.restrict Complex.polarCoord.target =
        (volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [Complex.polarCoord_target, Measure.prod_restrict, Measure.volume_eq_prod]
    calc
      _ = ∫ w, F w := (integral_add_left_eq_self _ c).symm
      _ = ∫ a in Complex.polarCoord.target, a.1*F (Complex.polarCoord.symm a) := (Complex.integral_comp_polarCoord_symm F).symm
      _ = ∫ u in Ioi 0, ∫ θ in Ioo (-Real.pi) Real.pi,
          u*F (Complex.polarCoord.symm (u,θ)) := by
        rw [ht] at hp ⊢
        exact integral_prod _ hp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hpolar (θ : ℝ) : Complex.polarCoord.symm (u,θ) = circleMap 0 u θ := by
          simp only [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
          push_cast
          ring
        have hscale (θ : ℝ) : circleMap 0 u θ = u • circleMap 0 1 θ := by
          simp [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]
        trans (q (u-ρ)/(2*Real.pi))*(2*Real.pi*Real.circleAverage
          (fun v => unitPoissonWeight c ρ z v*h (c+u • v)) 0 1)
        · rw [← DOZZ.integral_circleAngle_eq_twoPi_mul_circleAverage, ← integral_const_mul]
          apply setIntegral_congr_fun measurableSet_Ioo
          intro θ _
          dsimp only [F]
          rw [hpolar, ← mul_assoc, poissonCollarTest_polar_jacobian c z ρ ε hρ hz q hq hqs u θ hu,
            hscale]
          ring
        rw [integral_circleMeasure_eq_circleAverage 0 0
          (fun v => unitPoissonWeight c ρ z v*h (c+u • v))
          ((measurable_unitPoissonWeight c z ρ).mul (hh.comp (by fun_prop)))]
        simp only [neg_zero, Real.exp_zero]
        field_simp
  exact integral_poissonCollarTest_mul_polar ▸ integral_shifted_poissonDensity_mul ρ ε hρ q hqs _

/-- Every normalized smooth radial collar gives an actual test of total mass one. -/
theorem integral_poissonCollarTest (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ioo 0 ε) (hqone : (∫ t : ℝ, q t) = 1) :
    (∫ w, poissonCollarTest c z ρ ε hρ hz q hq hqs w) = 1 := by
  have hi : Integrable (poissonCollarTest c z ρ ε hρ hz q hq hqs) := (poissonCollarTest c z ρ ε hρ hz q hq hqs).continuous.integrable_of_hasCompactSupport
    (poissonCollarTest c z ρ ε hρ hz q hq hqs).hasCompactSupport
  have hm := integral_poissonCollarTest_mul_eq_mixture c z ρ ε hρ hz q hq hqs
    (fun _ => (1 : ℝ)) measurable_const (by fun_prop)
  simpa [mul_one, integral_unitPoissonWeight c z ρ hρ hz, hqone] using hm

/-- A bounded continuous potential has Poisson-weighted circle means continuous in radius. -/
theorem continuous_poissonCircleMean_radius (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (h : ℂ → ℝ) (hh : Continuous h)
    (M : ℝ) (hb : ∀ w, ‖h w‖ ≤ M) :
    Continuous (fun r : ℝ => ∫ v, unitPoissonWeight c ρ z v*h (c+r • v) ∂circleMeasure 0 0) := by
  apply continuous_of_dominated
    (fun r => ((measurable_unitPoissonWeight c z ρ).mul (hh.measurable.comp (by fun_prop))).aestronglyMeasurable)
    (fun r => ?_)
    ((integrable_unitPoissonWeight c z ρ hρ hz).const_mul M)
  · filter_upwards with v
    fun_prop
  · filter_upwards with v
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (unitPoissonWeight_nonneg c z v ρ hρ hz)]
    exact (mul_le_mul_of_nonneg_left (hb _)
      (unitPoissonWeight_nonneg c z v ρ hρ hz)).trans_eq (mul_comm _ _)

/-- Normalized smooth collar densities are integrable. -/
theorem integrable_poissonCollarDensity (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    Integrable (poissonCollarDensity ε hε k) :=
  (poissonCollarDensity_contDiff ε hε k).continuous.integrable_of_hasCompactSupport
    (poissonCollarDensity_hasCompactSupport ε hε k)

/-- A continuous radial observable converges under the actual normalized shrinking bumps. -/
theorem tendsto_integral_poissonCollarDensity_mul (ε ρ : ℝ) (hε : 0 < ε)
    (A : ℝ → ℝ) (hA : Continuous A) :
    Tendsto (fun k => ∫ t, poissonCollarDensity ε hε k t*A (ρ+t)) atTop (𝓝 (A ρ)) := by
  have hwidth := tendsto_poissonCollarWidth ε
  apply Metric.tendsto_atTop.mpr
  intro η hη
  obtain ⟨d, hd, hAd⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x := ρ)) (η/2) (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hwidth.eventually (gt_mem_nhds hd))
  refine ⟨N, fun k hk => ?_⟩
  have hq := integrable_poissonCollarDensity ε hε k
  have hi : Integrable (fun t => poissonCollarDensity ε hε k t*A (ρ+t)) :=
    ((poissonCollarDensity_contDiff ε hε k).continuous.mul (hA.comp (by fun_prop))).integrable_of_hasCompactSupport
      (poissonCollarDensity_hasCompactSupport ε hε k).mul_right
  have herror : |(∫ t, poissonCollarDensity ε hε k t*A (ρ+t))-A ρ| ≤ η/2 := by
    rw [← show (∫ t, poissonCollarDensity ε hε k t*A ρ) = A ρ by
      rw [integral_mul_const, integral_poissonCollarDensity, one_mul],
      ← integral_sub hi (hq.mul_const (A ρ))]
    apply abs_integral_le_integral_abs.trans
    have hb : ∀ t, |poissonCollarDensity ε hε k t*A (ρ+t)-poissonCollarDensity ε hε k t*A ρ| ≤
        (η/2)*poissonCollarDensity ε hε k t := by
      intro t
      by_cases ht : poissonCollarDensity ε hε k t = 0
      · simp [ht, zero_mul, sub_self, abs_zero, mul_zero]
      · have hs := tsupport_poissonCollarDensity_subset ε hε k
          (subset_tsupport _ (by assumption))
        have hdist : dist (ρ+t) ρ < d := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs.1]
          exact hs.2.trans (hN k hk)
        rw [← mul_sub, abs_mul, abs_of_nonneg (poissonCollarDensity_nonneg ε hε k t)]
        exact (mul_le_mul_of_nonneg_left (LT.lt.le (hAd hdist)) (poissonCollarDensity_nonneg ε hε k t)).trans_eq (mul_comm _ _)
    refine le_of_le_of_eq (integral_mono_ae (hi.sub (hq.mul_const _)).norm (hq.const_mul _)
      (ae_of_all _ (fun t => hb t))) ?_
    rw [integral_const_mul, integral_poissonCollarDensity, mul_one]
  rw [Real.dist_eq]
  bound

/-- The literal radial bump defines a probability measure on the collar displacement. -/
def poissonCollarRadiusMeasure (ε : ℝ) (hε : 0 < ε) (k : ℕ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (poissonCollarDensity ε hε k t))

/-- The normalized radial collar measure is a probability measure. -/
theorem poissonCollarRadiusMeasure_isProbability (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    IsProbabilityMeasure (poissonCollarRadiusMeasure ε hε k) := by
  constructor
  rw [poissonCollarRadiusMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonCollarDensity ε hε k)
      (ae_of_all _ (poissonCollarDensity_nonneg ε hε k)), integral_poissonCollarDensity,
    ENNReal.ofReal_one]

/-- The radial probability is concentrated in its literal shrinking support interval. -/
theorem ae_poissonCollarRadiusMeasure_mem (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∀ᵐ t ∂poissonCollarRadiusMeasure ε hε k, t ∈ Ioo 0 (ε/(k+1)) := by
  rw [poissonCollarRadiusMeasure, ae_withDensity_iff
    ((poissonCollarDensity_contDiff ε hε k).continuous.measurable.ennreal_ofReal)]
  apply ae_of_all
  intro t ht
  apply tsupport_poissonCollarDensity_subset ε hε k
  apply subset_tsupport
  intro hz
  apply ht
  rw [hz, ENNReal.ofReal_zero]

/-- Bochner integration against the radial law is the actual weighted radial integral. -/
theorem integral_poissonCollarRadiusMeasure (ε : ℝ) (hε : 0 < ε) (k : ℕ) (A : ℝ → ℝ) :
    (∫ t, A t ∂poissonCollarRadiusMeasure ε hε k) =
      ∫ t, poissonCollarDensity ε hε k t*A t := by
  rw [poissonCollarRadiusMeasure, integral_withDensity_eq_integral_toReal_smul
    ((poissonCollarDensity_contDiff ε hε k).continuous.measurable.ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal (poissonCollarDensity_nonneg ε hε k _), smul_eq_mul]

/-- Two independent radial collar variables satisfy both literal support bounds. -/
theorem ae_poissonCollarRadiusMeasure_pair_mem (ε : ℝ) (hε : 0 < ε) (k l : ℕ) :
    ∀ᵐ t : ℝ × ℝ ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l),
      t ∈ Ioo 0 (ε/(k+1)) ×ˢ Ioo 0 (ε/(l+1)) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
  filter_upwards [ae_poissonCollarRadiusMeasure_mem ε hε k] with t ht
  filter_upwards [ae_poissonCollarRadiusMeasure_mem ε hε l] with s hs
  exact ⟨ht, hs⟩

/-- Every continuous zero-valued observable has uniformly small double-collar integrals.
The two indices may approach infinity independently. -/
theorem eventually_abs_integral_poissonCollarRadiusMeasure_pair_le (ε : ℝ) (hε : 0 < ε)
    (A : ℝ × ℝ → ℝ) (hA : ContinuousWithinAt A (Icc 0 ε ×ˢ Icc 0 ε) (0,0))
    (hAzero : A (0,0) = 0) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
      |∫ t : ℝ × ℝ, A t
        ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)| ≤ η := by
  obtain ⟨d, hd, hAd⟩ := Metric.continuousWithinAt_iff.mp hA η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_poissonCollarWidth ε).eventually (gt_mem_nhds hd))
  refine ⟨N, fun k l hk hl => ?_⟩
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  have hsmall : ∀ᵐ t : ℝ × ℝ ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l),
      ‖A t‖ ≤ η := by
    filter_upwards [ae_poissonCollarRadiusMeasure_pair_mem ε hε k l] with t ht
    have hbound (m : ℕ) : ε/(m+1) ≤ ε := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    simpa only [hAzero, dist_zero_right] using (hAd ⟨⟨ht.1.1.le, ht.1.2.le.trans (hbound k)⟩, ⟨ht.2.1.le, ht.2.2.le.trans (hbound l)⟩⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos ht.1.1, abs_of_pos ht.2.1, max_lt_iff]
      exact ⟨ht.1.2.trans (hN k hk), ht.2.2.trans (hN l hl)⟩)).le
  simpa using norm_integral_le_of_norm_le_const hsmall

/-- The radial product law is exactly the density tensor on the plane of displacements. -/
theorem poissonCollarRadiusMeasure_pair_eq_withDensity (ε : ℝ) (hε : 0 < ε) (k l : ℕ) :
    (poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l) =
      volume.withDensity (fun t =>
        ENNReal.ofReal (poissonCollarDensity ε hε k t.1*poissonCollarDensity ε hε l t.2)) := by
  rw [poissonCollarRadiusMeasure, poissonCollarRadiusMeasure, prod_withDensity
    (poissonCollarDensity_contDiff ε hε k).continuous.measurable.ennreal_ofReal
    (poissonCollarDensity_contDiff ε hε l).continuous.measurable.ennreal_ofReal,
    Measure.volume_eq_prod]
  congr 1
  funext t
  exact (ENNReal.ofReal_mul (poissonCollarDensity_nonneg ε hε k _)).symm

/-- Radial product integration is the literal density tensor integral. -/
theorem integral_poissonCollarRadiusMeasure_pair (ε : ℝ) (hε : 0 < ε) (k l : ℕ)
    (A : ℝ × ℝ → ℝ) :
    (∫ t : ℝ × ℝ, A t
      ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) =
      ∫ t : ℝ × ℝ, poissonCollarDensity ε hε k t.1*poissonCollarDensity ε hε l t.2*A t := by
  rw [poissonCollarRadiusMeasure_pair_eq_withDensity, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (mul_nonneg (poissonCollarDensity_nonneg ε hε k _)
      (poissonCollarDensity_nonneg ε hε l _)), smul_eq_mul]
  · exact (((poissonCollarDensity_contDiff ε hε k).continuous.measurable.comp measurable_fst).mul
      ((poissonCollarDensity_contDiff ε hε l).continuous.measurable.comp measurable_snd)).ennreal_ofReal
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

/-- Translating collar displacements transfers the angular error continuity to zero. -/
theorem continuousWithinAt_poisson_radial_circleLog_error (ρ ε : ℝ) (hρ : 0 < ρ) :
    ContinuousWithinAt (fun t => ∫ p : ℂ × ℂ,
      |Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) (Icc 0 ε ×ˢ Icc 0 ε) (0,0) := by
  have hshift : Tendsto (fun t => (ρ+t.1,ρ+t.2))
      (𝓝[Icc 0 ε ×ˢ Icc 0 ε] (0,0)) (𝓝[Icc ρ (ρ+ε) ×ˢ Icc ρ (ρ+ε)] (ρ,ρ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [add_zero] using
        (by fun_prop : Continuous (fun t : ℝ × ℝ => (ρ+t.1,ρ+t.2))).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0,0)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨⟨le_add_of_nonneg_right ht.1.1, add_le_add le_rfl ht.1.2⟩,
        ⟨le_add_of_nonneg_right ht.2.1, add_le_add le_rfl ht.2.2⟩⟩
  simpa [ContinuousWithinAt, Function.comp_def, add_zero, sub_self, abs_zero, integral_zero] using (tendsto_radial_circleLog_error ρ _ hρ).comp hshift

/-- Integrating the absolute angular error against two independently shrinking bump laws
still tends to zero, uniformly once both indices are sufficiently large. -/
theorem eventually_poissonCollar_angularLog_error_le (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
      |∫ t : ℝ × ℝ, poissonCollarDensity ε hε k t.1*poissonCollarDensity ε hε l t.2*
        (∫ p : ℂ × ℂ,
          |Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
          ∂(circleMeasure 0 0).prod (circleMeasure 0 0))| ≤ η := by
  obtain ⟨N,hN⟩ := eventually_abs_integral_poissonCollarRadiusMeasure_pair_le ε hε _
    (continuousWithinAt_poisson_radial_circleLog_error ρ ε hρ)
    (by simp) η hη
  refine ⟨N, fun k l hk hl => ?_⟩
  simpa [integral_poissonCollarRadiusMeasure_pair] using hN k l hk hl

/-- The common angular log majorant gives a finite deterministic error bound on every collar square. -/
theorem integral_radial_circleLog_error_le (ρ B r s : ℝ) (hρ : 0 < ρ)
    (hr : ρ ≤ r) (hs : ρ ≤ s) (hrB : r ≤ B) (hsB : s ≤ B) :
    (∫ p : ℂ × ℂ, |Real.log ‖r • p.1-s • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) ≤
      2*(|Real.log (2*B)|+|Real.log ρ|+
        ∫ p : ℂ × ℂ, |Real.log ‖p.1-p.2‖| ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) := by
  let _ := circleMeasure_isProbability 0 0
  have he := integrable_radial_circleLog_error ρ B r s hρ hr hs hrB hsB
  have hb : Integrable (fun p =>
      2*(|Real.log (2*B)|+|Real.log ρ|+|Real.log ‖p.1-p.2‖|))
      ((circleMeasure 0 0).prod (circleMeasure 0 0)) :=
    ((integrable_const _).add integrable_unitCircle_log_distance.norm).const_mul 2
  have hmono : (∫ p : ℂ × ℂ, |Real.log ‖r • p.1-s • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) ≤
      (∫ p : ℂ × ℂ, 2*(|Real.log (2*B)|+|Real.log ρ|+|Real.log ‖p.1-p.2‖|)
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) := by
    apply integral_mono_ae he hb
    filter_upwards [ae_unitCircle_pair_spec] with p hp
    have h1 := abs_log_norm_smul_sub_le _ _ hp.1 hp.2.1 hp.2.2 ρ B r s hρ hr hs hrB hsB
    have h2 := abs_log_norm_smul_sub_le _ _ hp.1 hp.2.1 hp.2.2 ρ B ρ ρ hρ le_rfl le_rfl
      (hr.trans hrB) (hs.trans hsB)
    exact (abs_sub _ _).trans (by linarith)
  convert hmono using 1
  have habs : Integrable (fun p => |Real.log ‖p.1-p.2‖|)
      ((circleMeasure 0 0).prod (circleMeasure 0 0)) := by
    exact integrable_unitCircle_log_distance.norm
  simp [integral_const_mul,
    integral_add (integrable_const (|Real.log (2*B)|+|Real.log ρ|)) habs]

/-- Actual radial collar mixtures of the angular error are integrable, including their diagonal. -/
theorem integrable_poissonCollar_angularLog_error (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (k l : ℕ) :
    Integrable (fun t : ℝ × ℝ => ∫ p : ℂ × ℂ,
      |Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
      ((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  have hm : StronglyMeasurable (fun a : (ℝ × ℝ) × (ℂ × ℂ) =>
      |Real.log ‖(ρ+a.1.1) • a.2.1-(ρ+a.1.2) • a.2.2‖-Real.log ‖ρ • a.2.1-ρ • a.2.2‖|) :=
    (by fun_prop : Measurable _).stronglyMeasurable
  apply (integrable_const (2*(|Real.log (2*(ρ+ε))|+|Real.log ρ|+
    ∫ p : ℂ × ℂ, |Real.log ‖p.1-p.2‖| ∂(circleMeasure 0 0).prod (circleMeasure 0 0)))).mono'
      hm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_poissonCollarRadiusMeasure_pair_mem ε hε k l] with t ht
  have hbound (m : ℕ) : ε/(m+1) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact integral_radial_circleLog_error_le ρ _ _ _ hρ
    (le_add_of_nonneg_right ht.1.1.le) (le_add_of_nonneg_right ht.2.1.le)
    (add_le_add le_rfl (ht.1.2.le.trans (hbound k)))
    (add_le_add le_rfl (ht.2.2.le.trans (hbound l)))

/-- The canonical literal collar test with its normalized smooth bump. -/
def canonicalPoissonCollarTest (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) : TestFn :=
  poissonCollarTest c z ρ (ε/((k : ℝ)+1)) hρ hz
    (poissonCollarDensity ε hε k) (poissonCollarDensity_contDiff ε hε k)
    (tsupport_poissonCollarDensity_subset ε hε k)

/-- The canonical literal collar density is nonnegative. -/
theorem canonicalPoissonCollarTest_nonneg (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) (w : ℂ) :
    0 ≤ canonicalPoissonCollarTest c z ρ ε hρ hε hz k w :=
  by
  /- A nonnegative radial density gives a nonnegative Cartesian Poisson collar. -/
  apply div_nonneg
  · exact mul_nonneg ((poissonCollarDensity_nonneg ε hε k) _) (poissonNumerator_pos c z ρ hρ hz).le
  · positivity

/-- Canonical collar tests have literal total mass one. -/
theorem integral_canonicalPoissonCollarTest (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) :
    (∫ w, canonicalPoissonCollarTest c z ρ ε hρ hε hz k w) = 1 :=
  integral_poissonCollarTest c z ρ _ hρ hz _ _ _ (integral_poissonCollarDensity ε hε k)

/-- The literal collar density as a planar probability law. -/
def canonicalPoissonCollarMeasure (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) : Measure ℂ :=
  volume.withDensity (fun w => ENNReal.ofReal (canonicalPoissonCollarTest c z ρ ε hρ hε hz k w))

/-- Integration against the collar law is actual integration of its test density. -/
theorem integral_canonicalPoissonCollarMeasure (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) (f : ℂ → ℝ) :
    (∫ w, f w ∂canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k) =
      ∫ w, canonicalPoissonCollarTest c z ρ ε hρ hε hz k w*f w := by
  rw [canonicalPoissonCollarMeasure, integral_withDensity_eq_integral_toReal_smul
    (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hz k _),
    smul_eq_mul]

/-- The unit-angle Poisson probability measure. -/
def unitPoissonMeasure (c : ℂ) (ρ : ℝ) (z : ℂ) : Measure ℂ :=
  (circleMeasure 0 0).withDensity (fun u => ENNReal.ofReal (unitPoissonWeight c ρ z u))

/-- The angular Poisson law is a probability at every interior parameter. -/
theorem unitPoissonMeasure_isProbability (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) : IsProbabilityMeasure (unitPoissonMeasure c ρ z) := by
  constructor
  rw [unitPoissonMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_unitPoissonWeight c z ρ hρ hz)
      (ae_of_all _ (unitPoissonWeight_nonneg c z · ρ hρ hz)),
    integral_unitPoissonWeight c z ρ hρ hz, ENNReal.ofReal_one]

/-- Unit-angle Poisson integration is the actual angular weighted integral. -/
theorem integral_unitPoissonMeasure (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (f : ℂ → ℝ) :
    (∫ u, f u ∂unitPoissonMeasure c ρ z) =
      ∫ u, unitPoissonWeight c ρ z u*f u ∂circleMeasure 0 0 := by
  rw [unitPoissonMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_unitPoissonWeight c z ρ).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal (unitPoissonWeight_nonneg c z _ ρ hρ hz), smul_eq_mul]

/-- The literal Cartesian collar law equals its mapped radial and angular probability mixture. -/
theorem canonicalPoissonCollarMeasure_eq_map (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) :
    canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k =
      ((poissonCollarRadiusMeasure ε hε k).prod (unitPoissonMeasure c ρ z)).map
        (fun a => c+(ρ+a.1) • a.2) := by
  /- The literal collar law is a probability measure. -/
  let _ : IsProbabilityMeasure (canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k) := by
    constructor
    rw [canonicalPoissonCollarMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous.integrable_of_hasCompactSupport
          (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).hasCompactSupport)]
    · rw [integral_canonicalPoissonCollarTest, ENNReal.ofReal_one]
    · exact ae_of_all _ (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hz k)
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := unitPoissonMeasure_isProbability c z ρ hρ hz
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hmap : Measurable (fun a : ℝ × ℂ => c+(ρ+a.1) • a.2) := by fun_prop
  have hi : Integrable (fun a => f (c+(ρ+a.1) • a.2))
      ((poissonCollarRadiusMeasure ε hε k).prod (unitPoissonMeasure c ρ z)) :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hmap).aestronglyMeasurable
      (ae_of_all _ (fun a => f.norm_coe_le_norm _))
  rw [integral_canonicalPoissonCollarMeasure, integral_map_of_stronglyMeasurable hmap f.continuous.measurable.stronglyMeasurable,
    integral_prod _ hi, integral_poissonCollarRadiusMeasure]
  change (∫ w, poissonCollarTest c z ρ _ hρ hz _ _ _ w*f w) = _
  rw [integral_poissonCollarTest_mul_eq_mixture c z ρ _ hρ hz
    _ _
    _ f f.continuous.measurable
    (((canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).hasCompactSupport.mul_right)]
  apply integral_congr_ae
  filter_upwards with t
  rw [integral_unitPoissonMeasure c z ρ hρ hz]

/-- Regroup four product variables into the two radial and the two angular coordinates. -/
def poissonQuadSwap (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) where
  toEquiv := Equiv.prodProdProdComm α β γ δ
  measurable_toFun := by
    change Measurable (fun a : (α × β) × (γ × δ) => ((a.1.1,a.2.1),(a.1.2,a.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun a : (α × γ) × (β × δ) => ((a.1.1,a.2.1),(a.1.2,a.2.2)))
    fun_prop

/-- Regrouping product coordinates preserves the corresponding four-fold product law. -/
theorem measurePreserving_poissonQuadSwap {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β)
    (μc : Measure γ) (μd : Measure δ) [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (poissonQuadSwap α β γ δ)
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μa μc (μb.prod μd))).comp (((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)).comp (((MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))).comp (((MeasurePreserving.id μa).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μb μc μd))).comp (measurePreserving_prodAssoc μa μb (μc.prod μd)))))

/-- Product Poisson integration is actual integration of both boundary weights. -/
theorem integral_unitPoissonMeasure_pair (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (F : ℂ × ℂ → ℝ) :
    (∫ p : ℂ × ℂ, F p ∂(unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w)) =
      ∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*F p
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0) := by
  rw [show (unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w) =
      ((circleMeasure 0 0).prod (circleMeasure 0 0)).withDensity
        (fun p => ENNReal.ofReal (unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2)) by
      rw [unitPoissonMeasure, unitPoissonMeasure, prod_withDensity
        (measurable_unitPoissonWeight c z ρ).ennreal_ofReal
        (measurable_unitPoissonWeight c w ρ).ennreal_ofReal]
      congr 1
      funext p
      exact (ENNReal.ofReal_mul (unitPoissonWeight_nonneg c z _ ρ hρ hz)).symm, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (mul_nonneg (unitPoissonWeight_nonneg c z _ ρ hρ hz)
      (unitPoissonWeight_nonneg c w _ ρ hρ hw)), smul_eq_mul]
  · exact (((measurable_unitPoissonWeight c z ρ).comp measurable_fst).mul
      ((measurable_unitPoissonWeight c w ρ).comp measurable_snd)).ennreal_ofReal
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

/-- The literal two-collar law is the mapped product of both radial laws and both angular laws. -/
theorem canonicalPoissonCollarMeasure_pair_eq_map (c z w : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (k l : ℕ) :
    (canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k).prod
      (canonicalPoissonCollarMeasure c w ρ ε hρ hε hw l) =
      (((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)).prod
        ((unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w))).map
          (fun a => (c+(ρ+a.1.1) • a.2.1,c+(ρ+a.1.2) • a.2.2)) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  let _ := unitPoissonMeasure_isProbability c z ρ hρ hz
  let _ := unitPoissonMeasure_isProbability c w ρ hρ hw
  have h1 : Measurable (fun a : ℝ × ℂ => c+(ρ+a.1) • a.2) := by fun_prop
  rw [canonicalPoissonCollarMeasure_eq_map, canonicalPoissonCollarMeasure_eq_map,
    Measure.map_prod_map _ _ h1 h1, ← (measurePreserving_poissonQuadSwap _
      (unitPoissonMeasure c ρ z) _ _).map_eq,
    Measure.map_map (by fun_prop) (poissonQuadSwap ℝ ℂ ℝ ℂ).measurable]
  rfl

end DOZZ.Proofs

section

/-!
# Off-center radial orthogonality and the correlated pin

The literal lateral family is Gaussian and independent of the full radial Brownian path. Its
radial-origin pairing retains the correlated equator pin. The lateral covariance is expanded into
the radial projection and two separable pin terms; evaluating the remaining projection integral as
the logarithmic lateral kernel of `DOZZ.circleAverage_offCenter_decomposition` is the final assembly
step.
-/

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set _root_.Metric
open scoped Topology _root_.ENNReal _root_.NNReal
namespace DOZZ.Proofs
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A truncated logarithm converts directly into Brownian radial time. -/
theorem neg_log_max_exp_eq_min {a t : ℝ} (ha : 0 < a) :
    -Real.log (max (Real.exp (-t)) a) = min t (-Real.log a) := by
  rcases le_total (Real.exp (-t)) a with h | h
  · have ht := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at ht
    grind
  · have ht := Real.log_le_log ha h
    rw [Real.log_exp] at ht
    rw [max_eq_left h, Real.log_exp, neg_neg, min_eq_left (by linarith)]

omit [IsProbabilityMeasure P] in
/-- The off-center radial origin has the exact variance. -/
theorem offCenter_origin_variance (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (z : ℂ) (hz : 2 ≤ ‖z‖) :
    covariance (Xc · z 0) (Xc · z 0) P = 2 * Real.log ‖z‖ := by
  /- The elementary exterior-center covariance is valid for the actual witness. -/
  have circleAverage_covariance_exterior :
      covariance (Xc · z (0)) (Xc · z (0)) P = min (0) (0) + 2 * Real.log ‖z‖ := by
    let _ := circleMeasure_isProbability z (0)
    rw [circleAverage_covariance_integral P X Xc hX hc]
    simp_rw [integral_gffKernel_circleMeasure, integral_log_normPlus_circleMeasure_exterior
      ((add_le_add le_rfl (exp_neg_le_one le_rfl)).trans (by linarith))]
    rw [integral_congr_ae (by
      filter_upwards [ae_norm_sub_center_circleMeasure z (0)] with z hz
      rw [norm_sub_rev, hz])]
    have hpin := integrable_log_normPlus_circleMeasure z (0)
    have hfirst := integral_add (integrable_const (-Real.log (max (Real.exp (-(0))) (Real.exp (-(0)))))) hpin
    have hsecond := integral_add
      ((integrable_const (-Real.log (max (Real.exp (-(0))) (Real.exp (-(0)))))).add hpin)
      (integrable_const (Real.log ‖z‖))
    simp only [Pi.add_apply] at hfirst hsecond
    rw [hsecond, hfirst, integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_log_normPlus_circleMeasure_exterior
      ((add_le_add le_rfl (exp_neg_le_one le_rfl)).trans (by linarith))]
    have hraw := integral_integral_log_norm_concentric_eq_neg_min z (0) (0)
    rw [integral_integral_log_norm_concentric, min_comm] at hraw
    rw [hraw]
    ring
  simpa only [min_self, zero_add] using
    circleAverage_covariance_exterior

omit [IsProbabilityMeasure P] in
/-- Concentric Brownian times correspond to the logarithm of the larger geometric radius. -/
theorem min_neg_log_eq_neg_log_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (-Real.log a) (-Real.log b) = -Real.log (max a b) := by
  rcases le_total a b with h | h
  · have hl := Real.log_le_log ha h
    grind
  · have hl := Real.log_le_log hb h
    grind

end DOZZ.Proofs

end

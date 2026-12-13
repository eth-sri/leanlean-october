module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularEquationTestIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.OriginExtensionContinuous
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BarrierRegularization
open Real
open Filter
open scoped Topology
open HypoellipticAleksandrov MeasureTheory Set

variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}

/-- Gauge below one implies product norm at most one, using both kinetic weights. -/
theorem barrier_small_gauge_norm {q : ℝ × ℝ} (hq : bellmanGauge q < 1) : ‖q‖ ≤ 1 := by
  obtain ⟨hX, hv⟩ := bellmanGauge_coordinate_bounds q
  rw [Prod.norm_def, max_le_iff, norm_eq_abs, norm_eq_abs]
  have hpow : bellmanGauge q ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (bellmanGauge_nonneg q) hq.le 3
  exact ⟨hX.trans hpow, hv.trans hq.le⟩

/-- A reference-scale axis increment is controlled either by distant jets or a compact ball. -/
theorem barrier_reference_axis_increment (Phi : (ℝ × ℝ) → ℝ)
    (axis : ℝ → ℝ × ℝ)
    (haxisdist : ∀ t u, ‖axis t - axis u‖ ≤ |t - u|)
    (D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hball : ∀ q, ‖q‖ ≤ 2 → |Phi q| ≤ B)
    (hderiv : ∀ t, 1 ≤ bellmanGauge (axis t) →
      ∃ g : ℝ, HasDerivAt (Phi ∘ axis) g t ∧ |g| ≤ D)
    (x y : ℝ) (hxy : |y - x| ≤ 1) : |Phi (axis y) - Phi (axis x)| ≤ D + 2 * B := by
  by_cases hfar : ∀ t ∈ uIcc x y, 1 ≤ bellmanGauge (axis t)
  · have hd (t : ℝ) (ht : t ∈ uIcc x y) := hderiv t (hfar t ht)
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).choose_spec.1.differentiableAt)
      (fun t ht => by
        rw [(hd t ht).choose_spec.1.deriv, norm_eq_abs]
        exact (hd t ht).choose_spec.2)
      (convex_uIcc x y) (left_mem_uIcc) (right_mem_uIcc)
    rw [norm_eq_abs, norm_eq_abs] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left hxy hD)).trans
      (by simpa only [mul_one] using le_add_of_nonneg_right (mul_nonneg (by norm_num) hB))
  · push Not at hfar
    obtain ⟨t, ht, htg⟩ := hfar
    have htq := barrier_small_gauge_norm htg
    have hx : ‖axis x‖ ≤ 2 := by
      have hdist := (haxisdist x t).trans
        (by simpa only [abs_sub_comm] using (abs_sub_left_of_mem_uIcc ht).trans hxy)
      have hh := norm_le_norm_add_norm_sub' (axis x) (axis t)
      linarith only [hdist, hh, htq]
    have hy : ‖axis y‖ ≤ 2 := by
      have hdist := (haxisdist y t).trans ((abs_sub_right_of_mem_uIcc ht).trans hxy)
      have hh := norm_le_norm_add_norm_sub' (axis y) (axis t)
      linarith only [hdist, hh, htq]
    exact (abs_sub _ _).trans (by linarith only [hball _ hx, hball _ hy, hD])

/-- Off the origin the extension has the original local germ. -/
theorem barrierExtension_eventuallyEq (phi : (ℝ × ℝ) → ℝ) {q : ℝ × ℝ}
    (hq : q ≠ (0, 0)) : bellmanOriginExtension phi =ᶠ[𝓝 q] phi := by
  filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
  exact bellmanOriginExtension_eqOn phi hz

/-- A gauge at least one excludes the origin. -/
theorem barrier_gauge_one_ne_zero {q : ℝ × ℝ} (hq : 1 ≤ bellmanGauge q) : q ≠ (0, 0) := by
  intro he
  subst q
  norm_num [bellmanGauge, bellmanGaugePower] at hq

/-- The continuous extension satisfies the same homogeneity including at the origin. -/
theorem barrierExtension_scaling
    (h : IsBellmanHomogeneous alpha phi) (r : ℝ) (hr : 0 < r) (q : ℝ × ℝ) :
    bellmanOriginExtension phi (bellmanPlaneDilation r q) =
      r ^ alpha * bellmanOriginExtension phi q := by
  by_cases hq : q = (0, 0)
  · subst q
    simp only [bellmanPlaneDilation, mul_zero, bellmanOriginExtension_zero]
  · rw [bellmanOriginExtension_eqOn phi (bellmanPlaneDilation_ne_zero r hr q hq),
      bellmanOriginExtension_eqOn phi hq]
    exact h.2 r hr q hq

/-- One constant controls every reference-scale increment in either coordinate. -/
theorem barrier_reference_increments
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y v : ℝ, |y - x| ≤ 1 →
      |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤ D ∧
      |bellmanOriginExtension phi (v, y) - bellmanOriginExtension phi (v, x)| ≤ D := by
  obtain ⟨_, hX, hv, _⟩ := h.origin_jet_bounds
  obtain ⟨CX, hCX, hbX⟩ := hX
  obtain ⟨Cv, hCv, hbv⟩ := hv
  have hψ := h.origin_extension_continuous ha
  obtain ⟨B, hBb⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) 2).exists_bound_of_continuousOn hψ.continuousOn
  let B' := max B 0
  have hB : 0 ≤ B' := le_max_right _ _
  have hball q (hq : ‖q‖ ≤ 2) : |bellmanOriginExtension phi q| ≤ B' :=
    (by
      have hh := hBb q (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq)
      rw [norm_eq_abs] at hh
      exact hh.trans (le_max_left _ _))
  refine ⟨CX + Cv + 2 * B', by positivity, fun x y v hxy => ?_⟩
  constructor
  · have hh := barrier_reference_axis_increment (bellmanOriginExtension phi)
      (fun t => (t, v)) (fun t u => by
        simp only [Prod.mk_sub_mk, sub_self,
        Prod.norm_def, norm_eq_abs, norm_zero]
        exact max_le le_rfl (abs_nonneg (t - u)))
      CX B' hCX hB hball (fun t ht => ?_) x y hxy
    · exact hh.trans (by linarith only [hCv])
    · have hq := barrier_gauge_one_ne_zero ht
      have hd := (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
        (by norm_num)
      have he := (barrierExtension_eventuallyEq phi hq).comp_tendsto
        ((continuous_id.prodMk continuous_const).tendsto t)
      refine ⟨bellmanDx phi (t, v), (bellman_hasDerivAt_first hd).congr_of_eventuallyEq he, ?_⟩
      exact (hbX _ hq).trans (by
        have hh := rpow_le_rpow_of_nonpos zero_lt_one ht (by linarith : alpha - 3 ≤ 0)
        simpa only [one_rpow, mul_one] using mul_le_mul_of_nonneg_left hh hCX)
  · have hh := barrier_reference_axis_increment (bellmanOriginExtension phi)
      (fun t => (v, t)) (fun t u => by
        simp only [Prod.mk_sub_mk, sub_self,
        Prod.norm_def, norm_eq_abs, norm_zero]
        exact max_le (abs_nonneg (t - u)) le_rfl)
      Cv B' hCv hB hball (fun t ht => ?_) x y hxy
    · exact hh.trans (by linarith only [hCX])
    · have hq := barrier_gauge_one_ne_zero ht
      have hd := (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
        (by norm_num)
      have he := (barrierExtension_eventuallyEq phi hq).comp_tendsto
        ((continuous_const.prodMk continuous_id).tendsto t)
      refine ⟨bellmanDv phi (v, t), (bellman_hasDerivAt_second hd).congr_of_eventuallyEq he, ?_⟩
      exact (hbv _ hq).trans (by
        have hh := rpow_le_rpow_of_nonpos zero_lt_one ht (by linarith : alpha - 1 ≤ 0)
        simpa only [one_rpow, mul_one] using mul_le_mul_of_nonneg_left hh hCv)

/-- Recover a point from its positive-radius kinetic normalization. -/
theorem barrier_normalized_point (r : ℝ) (hr : 0 < r) (x v : ℝ) :
    bellmanPlaneDilation r (x / r ^ 3, v / r) = (x, v) := by
  simp only [bellmanPlaneDilation]
  congr 1 <;> field_simp

section
variable (h : IsBellmanHomogeneous alpha phi)
include h

/-- Rescaling a uniform position increment produces its exact alpha/3 power. -/
theorem barrier_position_increment (D : ℝ)
    (hb : ∀ x y v : ℝ, |y - x| ≤ 1 →
      |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤ D)
    (x y v : ℝ) :
    |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤
      D * |y - x| ^ (alpha / 3) := by
  by_cases hxy : y = x
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (le_trans (abs_nonneg _) (hb x x v (by simp)))
      (rpow_nonneg (abs_nonneg _) _)
  let r := |y - x| ^ (1 / 3 : ℝ)
  have hdiff : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hr : 0 < r := rpow_pos_of_pos hdiff _
  have hr3 : r ^ 3 = |y - x| := by
    dsimp only [r]
    rw [← rpow_natCast, ← rpow_mul hdiff.le]
    norm_num
  have hn : |y / r ^ 3 - x / r ^ 3| ≤ 1 := by grind
  have hh := hb (x / r ^ 3) (y / r ^ 3) (v / r) hn
  have hx := barrierExtension_scaling h r hr (x / r ^ 3, v / r)
  have hy := barrierExtension_scaling h r hr (y / r ^ 3, v / r)
  rw [barrier_normalized_point r hr] at hx hy
  rw [hy, hx, ← mul_sub, abs_mul, abs_of_pos (rpow_pos_of_pos hr alpha)]
  have hpower : r ^ alpha = |y - x| ^ (alpha / 3) := by
    dsimp only [r]
    rw [← rpow_mul hdiff.le]
    congr 1
    ring
  exact (mul_le_mul_of_nonneg_left hh (rpow_nonneg hr.le _)).trans_eq
    (by rw [hpower, mul_comm])

/-- Rescaling a uniform velocity increment produces its exact alpha power. -/
theorem barrier_velocity_increment (D : ℝ)
    (hb : ∀ x y X : ℝ, |y - x| ≤ 1 →
      |bellmanOriginExtension phi (X, y) - bellmanOriginExtension phi (X, x)| ≤ D)
    (x y X : ℝ) :
    |bellmanOriginExtension phi (X, y) - bellmanOriginExtension phi (X, x)| ≤
      D * |y - x| ^ alpha := by
  by_cases hxy : y = x
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (le_trans (abs_nonneg _) (hb x x X (by simp)))
      (rpow_nonneg (abs_nonneg _) _)
  let r := |y - x|
  have hr := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hn : |y / r - x / r| ≤ 1 := by grind
  have hh := hb (x / r) (y / r) (X / r ^ 3) hn
  have hx := barrierExtension_scaling h r hr (X / r ^ 3, x / r)
  have hy := barrierExtension_scaling h r hr (X / r ^ 3, y / r)
  rw [barrier_normalized_point r hr] at hx hy
  rw [hy, hx, ← mul_sub, abs_mul, abs_of_pos (rpow_pos_of_pos hr alpha)]
  exact (mul_le_mul_of_nonneg_left hh (rpow_nonneg hr.le _)).trans_eq (mul_comm _ _)

/-- The actual extended Bellman witness has the source modulus without a new analytic premise. -/
theorem barrier_coordinate_modulus (ha : 0 < alpha) (ha1 : alpha < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z w : ℝ × ℝ,
      |bellmanOriginExtension phi z - bellmanOriginExtension phi w| ≤
        D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha) := by
  obtain ⟨D, hD, hb⟩ := barrier_reference_increments h ha ha1
  refine ⟨D, hD, fun z w => ?_⟩
  have hX := barrier_position_increment h D (fun x y v hh => (hb x y v hh).1)
    w.1 z.1 z.2
  have hv := barrier_velocity_increment h D (fun x y X hh => (hb x y X hh).2)
    w.2 z.2 w.1
  have hh := abs_sub_le (bellmanOriginExtension phi z)
    (bellmanOriginExtension phi (w.1, z.2)) (bellmanOriginExtension phi w)
  exact hh.trans (by simpa only [mul_add] using add_le_add hX hv)

end

/-- The position coordinate gives its own cube-root gauge lower bound. -/
theorem barrier_position_gauge_lower (q : ℝ × ℝ) : |q.1| ^ (1 / 3 : ℝ) ≤ bellmanGauge q := by
  have hh := rpow_le_rpow (abs_nonneg q.1) (bellmanGauge_coordinate_bounds q).1
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have he : (bellmanGauge q ^ 3) ^ (1 / 3 : ℝ) = bellmanGauge q := by
    rw [← rpow_natCast_mul (bellmanGauge_nonneg q)]
    norm_num
  rwa [he] at hh

/-- A negative homogeneous gauge bound has a uniform position-fiber power majorant. -/
theorem barrier_position_fiber_bound (beta : ℝ) (hb : beta ≤ 0)
    (f : (ℝ × ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta)
    (X v : ℝ) (hX : X ≠ 0) : |f (X, v)| ≤ C * |X| ^ (beta / 3) := by
  have hq : (X, v) ∈ bellmanPuncturedSet := fun he => hX (congrArg Prod.fst he)
  have hl := barrier_position_gauge_lower (X, v)
  have hh := rpow_le_rpow_of_nonpos
    (rpow_pos_of_pos (abs_pos.mpr hX) _) hl hb
  rw [← rpow_mul (abs_nonneg X)] at hh
  have he : (1 / 3 : ℝ) * beta = beta / 3 := by ring
  rw [he] at hh
  exact (hbound _ hq).trans (mul_le_mul_of_nonneg_left hh hC)

/-- The three jet fibers are integrable on every compact position interval, uniformly in v. -/
theorem barrier_jet_fiber_integrable
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (v a b : ℝ) :
    IntegrableOn (fun X => bellmanDx phi (X, v)) (Icc a b) volume ∧
    IntegrableOn (fun X => bellmanDv phi (X, v)) (Icc a b) volume ∧
    IntegrableOn (fun X => bellmanDvv phi (X, v)) (Icc a b) volume := by
  have hi (beta : ℝ) (hb : -3 < beta) (hb0 : beta ≤ 0)
      (f : (ℝ × ℝ) → ℝ) (hc : ContinuousOn f bellmanPuncturedSet)
      (C : ℝ) (hC : 0 ≤ C)
      (hbound : ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta) :
      IntegrableOn (fun X => f (X, v)) (Icc a b) volume := by
    have hm : Measurable (fun X => f (X, v)) :=
      (measurable_of_continuousOn_compl_singleton (0, 0) hc).comp
        (measurable_id.prodMk measurable_const)
    have hmaj := ((bellman_abs_rpow_locallyIntegrable (beta / 3) (by linarith)).smul C)
      |>.integrableOn_isCompact (isCompact_Icc (a := a) (b := b))
    apply hmaj.mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with X hX
    simpa only [norm_eq_abs, Pi.smul_apply, smul_eq_mul] using
      barrier_position_fiber_bound beta hb0 f C hC hbound X v hX
  obtain ⟨_, hX, hv, hvv⟩ := h.origin_jet_bounds
  obtain ⟨CX, hCX, hbX⟩ := hX
  obtain ⟨Cv, hCv, hbv⟩ := hv
  obtain ⟨Cvv, hCvv, hbvv⟩ := hvv
  refine ⟨?_, ?_, ?_⟩
  · exact hi (alpha - 3) (by linarith) (by linarith) _ h.dx_continuousOn CX hCX hbX
  · exact hi (alpha - 1) (by linarith) (by linarith) _
      (h.directional_contDiffOn (0, 1)).continuousOn Cv hCv hbv
  · exact hi (alpha - 2) (by linarith) (by linarith) _ h.dvv_continuousOn Cvv hCvv hbvv

/-- A continuous function with a locally integrable derivative off zero has no point defect. -/
theorem singular_line_weak_derivative (f g : ℝ → ℝ) (hf : Continuous f)
    (hg : LocallyIntegrable g volume) (hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt f (g x) x)
    (test : ℝ → ℝ) (ht : ContDiff ℝ 1 test) (hs : HasCompactSupport test) :
    (∫ x, f x * deriv test x) = -(∫ x, g x * test x) := by
  have h1 := hg.integrable_smul_right_of_hasCompactSupport ht.continuous hs
  have h2 := (hf.locallyIntegrable (μ := volume)).integrable_smul_right_of_hasCompactSupport
    (ht.continuous_deriv (by norm_num)) hs.deriv
  simp only [smul_eq_mul] at h1 h2
  let H := fun x => f x * test x
  let D := fun x => g x * test x + f x * deriv test x
  have hD : Integrable D volume := h1.add h2
  have hH : Continuous H := hf.mul ht.continuous
  have hHk : HasCompactSupport H := hs.mul_left
  have hdH (x : ℝ) (hx : x ≠ 0) : HasDerivAt H (D x) x :=
    (hd x hx).mul ((ht.differentiable (by norm_num) x).hasDerivAt)
  have hneg := integral_Iic_of_hasDerivAt_of_tendsto
    (hH.continuousAt.continuousWithinAt (x := (0 : ℝ)))
    (fun x hx => hdH x hx.ne) hD.integrableOn
    (hHk.is_zero_at_infty.mono_left atBot_le_cocompact)
  have hpos := integral_Ioi_of_hasDerivAt_of_tendsto
    (hH.continuousAt.continuousWithinAt (x := (0 : ℝ)))
    (fun x hx => hdH x hx.ne') hD.integrableOn
    (hHk.is_zero_at_infty.mono_left atTop_le_cocompact)
  have he := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hD
  rw [compl_Iic, hneg, hpos] at he
  have hz : (∫ x, D x) = 0 := by linarith only [he]
  rw [integral_add h1 h2] at hz
  linarith only [hz]

section
variable (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1) (v : ℝ)
include h ha ha1

/-- Each actual position derivative fiber is locally integrable on the full position line. -/
theorem barrier_dx_fiber_locallyIntegrable :
    LocallyIntegrable (fun X => bellmanDx phi (X, v)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hRb⟩ := hK.isBounded.exists_pos_norm_lt
  apply (barrier_jet_fiber_integrable h ha ha1 v (-R) R).1.mono_set
  intro x hx
  have hh := hRb x hx
  rw [norm_eq_abs] at hh
  exact abs_le.mp hh.le

/-- The actual position convolution moves its derivative onto the source jet even at v=0. -/
theorem barrier_position_fiber_weak_dx (test : ℝ → ℝ) (ht : ContDiff ℝ 1 test) (hs : HasCompactSupport test) :
    (∫ X, bellmanOriginExtension phi (X, v) * deriv test X) =
      -(∫ X, bellmanDx phi (X, v) * test X) := by
  apply singular_line_weak_derivative _ _
    ((h.origin_extension_continuous ha).comp (continuous_id.prodMk continuous_const))
    (barrier_dx_fiber_locallyIntegrable h ha ha1 v) ?_ test ht hs
  intro X hX
  have hq : (X, v) ∈ bellmanPuncturedSet := fun he => hX (congrArg Prod.fst he)
  have hd := (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num)
  exact (bellman_hasDerivAt_first hd).congr_of_eventuallyEq
    ((barrierExtension_eventuallyEq phi hq).comp_tendsto
      ((continuous_id.prodMk continuous_const).tendsto X))

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BarrierRegularization

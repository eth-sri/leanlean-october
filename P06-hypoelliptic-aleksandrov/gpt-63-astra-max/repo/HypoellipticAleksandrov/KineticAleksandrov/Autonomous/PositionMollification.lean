module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusAssembly
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.UniversalBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform reference-scale increments of the actual Bellman extension -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BarrierRegularization

open HypoellipticAleksandrov Set MeasureTheory

/-- A reference-scale axis increment is controlled either by distant jets or a compact ball. -/
theorem barrier_reference_axis_increment Phi
    axis
    (haxisdist : ∀ t u, ‖axis t - axis u‖ ≤ |t - u|)
    D B (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hball : ∀ q, ‖q‖ ≤ 2 → |Phi q| ≤ B)
    (hderiv : ∀ t, 1 ≤ bellmanGauge (axis t) →
      ∃ g : ℝ, HasDerivAt (Phi ∘ axis) g t ∧ |g| ≤ D)
    x y (hxy : |y - x| ≤ 1) : |Phi (axis y) - Phi (axis x)| ≤ D + 2 * B := by
  by_cases hfar : ∀ t ∈ uIcc x y, 1 ≤ bellmanGauge (axis t)
  · have hd t ht := hderiv t (hfar t ht)
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).choose_spec.1.differentiableAt)
      (fun t ht => by
        rw [(hd t ht).choose_spec.1.deriv, Real.norm_eq_abs]
        exact (hd t ht).choose_spec.2)
      (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
    exact (hh.trans (mul_le_mul_of_nonneg_left hxy hD)).trans
      (by bound)
  · push Not at hfar
    obtain ⟨t, ht, htg⟩ := hfar
    have htq : ‖axis t‖ ≤ 1 := by
      obtain ⟨hX, hv⟩ := bellmanGauge_coordinate_bounds (axis t)
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      refine ⟨hX.trans ?_, hv.trans htg.le⟩
      simpa using pow_le_pow_left₀ (bellmanGauge_nonneg (axis t)) htg.le 3
    have hx : ‖axis x‖ ≤ 2 := by
      linarith only [((haxisdist x t).trans
        (by simpa only [abs_sub_comm] using (abs_sub_left_of_mem_uIcc ht).trans hxy)), norm_le_norm_add_norm_sub' (axis x) (axis t), htq]
    have hy : ‖axis y‖ ≤ 2 := by
      linarith only [(haxisdist y t).trans ((abs_sub_right_of_mem_uIcc ht).trans hxy), norm_le_norm_add_norm_sub' (axis y) (axis t), htq]
    exact (abs_sub _ _).trans (by linarith only [hball _ hx, hball _ hy, hD])

open Filter
open scoped Topology

/-! # Reference position and velocity increments from the actual homogeneous jets -/

/-- Off the origin the extension has the original local germ. -/
theorem barrierExtension_eventuallyEq phi {q}
    (hq : q ≠ (0, 0)) : bellmanOriginExtension phi =ᶠ[𝓝 q] phi := by
  filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
  exact bellmanOriginExtension_eqOn phi hz

/-- A gauge at least one excludes the origin. -/
theorem barrier_gauge_one_ne_zero {q} (hq : 1 ≤ bellmanGauge q) : q ≠ (0, 0) := by
  intro he
  subst q
  norm_num [bellmanGauge, bellmanGaugePower] at hq

/-- The continuous extension satisfies the same homogeneity including at the origin. -/
theorem barrierExtension_scaling {alpha} {phi}
    (h : IsBellmanHomogeneous alpha phi) r (hr : 0 < r) q :
    bellmanOriginExtension phi (bellmanPlaneDilation r q) =
      r ^ alpha * bellmanOriginExtension phi q := by
  by_cases hq : q = (0, 0)
  · subst q
    simp [bellmanPlaneDilation, mul_zero, bellmanOriginExtension_zero]
  · rw [bellmanOriginExtension_eqOn phi (bellmanPlaneDilation_ne_zero r hr q hq),
      bellmanOriginExtension_eqOn phi hq]
    exact h.2 r hr q hq

/-- One constant controls every reference-scale increment in either coordinate. -/
theorem barrier_reference_increments {alpha} {phi}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1) :
    ∃ D, 0 ≤ D ∧ ∀ x y v, |y - x| ≤ 1 →
      |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤ D ∧
      |bellmanOriginExtension phi (v, y) - bellmanOriginExtension phi (v, x)| ≤ D := by
  obtain ⟨_, hX, hv, _⟩ := h.origin_jet_bounds
  obtain ⟨CX, hCX, hbX⟩ := hX
  obtain ⟨Cv, hCv, hbv⟩ := hv
  obtain ⟨B, hBb⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) 2).exists_bound_of_continuousOn (h.origin_extension_continuous ha).continuousOn
  let B' := max B 0
  have hB : 0 ≤ B' := le_max_right _ _
  have hball q (hq : ‖q‖ ≤ 2) : |bellmanOriginExtension phi q| ≤ B' :=
    by
      have hh := hBb q (by simpa using hq)
      exact hh.trans (le_max_left _ _)
  refine ⟨CX + Cv + 2 * B', by positivity, fun x y v hxy => ?_⟩
  constructor
  · have hh := barrier_reference_axis_increment (bellmanOriginExtension phi)
      (fun t => (t, v)) (fun t u => by simp)
      CX B' hCX hB hball (fun t ht => ?_) x y hxy
    · linarith
    · have hq := barrier_gauge_one_ne_zero ht
      refine ⟨bellmanDx phi (t, v), (bellman_hasDerivAt_first
        ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
          (by norm_num))).congr_of_eventuallyEq
        ((barrierExtension_eventuallyEq phi hq).comp_tendsto
          ((continuous_id.prodMk continuous_const).tendsto t)), ?_⟩
      exact (hbX _ hq).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos zero_lt_one ht (by linarith : alpha - 3 ≤ 0)) hCX)
  · have hh := barrier_reference_axis_increment (bellmanOriginExtension phi)
      (fun t => (v, t)) (fun t u => by simp)
      Cv B' hCv hB hball (fun t ht => ?_) x y hxy
    · linarith
    · have hq := barrier_gauge_one_ne_zero ht
      refine ⟨bellmanDv phi (v, t), (bellman_hasDerivAt_second
        ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
          (by norm_num))).congr_of_eventuallyEq
        ((barrierExtension_eventuallyEq phi hq).comp_tendsto
          ((continuous_const.prodMk continuous_id).tendsto t)), ?_⟩
      exact (hbv _ hq).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos zero_lt_one ht (by linarith : alpha - 1 ≤ 0)) hCv)

/-! # The source coordinate modulus, derived from actual C² homogeneity -/

/-- Recover a point from its positive-radius kinetic normalization. -/
theorem barrier_normalized_point r (hr : 0 < r) x v :
    bellmanPlaneDilation r (x / r ^ 3, v / r) = (x, v) := by
  simp only [bellmanPlaneDilation]
  congr 1 <;> field_simp

section
variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi)
include h

/-- Rescaling a uniform position increment produces its exact alpha/3 power. -/
theorem barrier_position_increment D
    (hb : ∀ x y v, |y - x| ≤ 1 →
      |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤ D)
    x y v :
    |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤
      D * |y - x| ^ (alpha / 3) := by
  by_cases hxy : y = x
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (le_trans (abs_nonneg _) (hb x x v (by simp)))
      (Real.rpow_nonneg (abs_nonneg _) _)
  let r := |y - x| ^ (1 / 3 : ℝ)
  have hdiff := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hr : 0 < r := Real.rpow_pos_of_pos hdiff _
  have hr3 : r ^ 3 = |y - x| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiff.le]
    norm_num
  have hh := hb (x / r ^ 3) (y / r ^ 3) (v / r) (by
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hr _), hr3, div_self hdiff.ne'])
  have hx := barrierExtension_scaling h r hr (x / r ^ 3, v / r)
  have hy := barrierExtension_scaling h r hr (y / r ^ 3, v / r)
  rw [barrier_normalized_point r hr] at hx hy
  rw [hy, hx, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr alpha)]
  have hpower : r ^ alpha = |y - x| ^ (alpha / 3) := by
    rw [← Real.rpow_mul hdiff.le]
    congr 1
    ring
  exact (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr.le _)).trans_eq
    (by rw [hpower, mul_comm])

/-- Rescaling a uniform velocity increment produces its exact alpha power. -/
theorem barrier_velocity_increment D
    (hb : ∀ x y X, |y - x| ≤ 1 →
      |bellmanOriginExtension phi (X, y) - bellmanOriginExtension phi (X, x)| ≤ D)
    x y X :
    |bellmanOriginExtension phi (X, y) - bellmanOriginExtension phi (X, x)| ≤
      D * |y - x| ^ alpha := by
  by_cases hxy : y = x
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (le_trans (abs_nonneg _) (hb x x X (by simp)))
      (Real.rpow_nonneg (abs_nonneg _) _)
  let r := |y - x|
  have hr := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hh := hb (x / r) (y / r) (X / r ^ 3) (by
    rw [← sub_div, abs_div, abs_of_pos hr]
    exact le_of_eq (div_self hr.ne'))
  have hx := barrierExtension_scaling h r hr (X / r ^ 3, x / r)
  have hy := barrierExtension_scaling h r hr (X / r ^ 3, y / r)
  rw [barrier_normalized_point r hr] at hx hy
  rw [hy, hx, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr alpha)]
  exact (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr.le _)).trans_eq (mul_comm _ _)

/-- The actual extended Bellman witness has the source modulus without a new analytic premise. -/
theorem barrier_coordinate_modulus (ha : 0 < alpha) (ha1 : alpha < 1) :
    ∃ D, 0 ≤ D ∧ ∀ z w,
      |bellmanOriginExtension phi z - bellmanOriginExtension phi w| ≤
        D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha) := by
  obtain ⟨D, hD, hb⟩ := barrier_reference_increments h ha ha1
  refine ⟨D, hD, fun z w => ?_⟩
  have hX := barrier_position_increment h D (fun x y v hh => (hb x y v hh).1)
    w.1 z.1 z.2
  have hv := barrier_velocity_increment h D (fun x y X hh => (hb x y X hh).2)
    w.2 z.2 w.1
  grind

end

/-! # Position-fiber majorants of the actual homogeneous Bellman jets -/

/-- The position coordinate gives its own cube-root gauge lower bound. -/
theorem barrier_position_gauge_lower q : |q.1| ^ (1 / 3 : ℝ) ≤ bellmanGauge q := by
  have hh := Real.rpow_le_rpow (abs_nonneg q.1) (bellmanGauge_coordinate_bounds q).1
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have he : (bellmanGauge q ^ 3) ^ (1 / 3 : ℝ) = bellmanGauge q := by
    rw [← Real.rpow_natCast_mul (bellmanGauge_nonneg q)]
    norm_num
  rwa [he] at hh

/-- A negative homogeneous gauge bound has a uniform position-fiber power majorant. -/
theorem barrier_position_fiber_bound (beta : ℝ) (hb : beta ≤ 0)
    (f : (ℝ × ℝ) → ℝ) C (hC : 0 ≤ C)
    (hbound : ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta)
    X v (hX : X ≠ 0) : |f (X, v)| ≤ C * |X| ^ (beta / 3) := by
  have hh := Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos (abs_pos.mpr hX) _) (barrier_position_gauge_lower (X, v)) hb
  rw [← Real.rpow_mul (abs_nonneg X)] at hh
  have he : (1 / 3) * beta = beta / 3 := by ring
  rw [he] at hh
  exact (hbound _ (fun he => hX (congrArg Prod.fst he))).trans (mul_le_mul_of_nonneg_left hh hC)

/-- The three jet fibers are integrable on every compact position interval, uniformly in v. -/
theorem barrier_jet_fiber_integrable {alpha} {phi}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    v a b :
    IntegrableOn (fun X => bellmanDx phi (X, v)) (Icc a b) volume ∧
    IntegrableOn (fun X => bellmanDv phi (X, v)) (Icc a b) volume ∧
    IntegrableOn (fun X => bellmanDvv phi (X, v)) (Icc a b) volume := by
  have hi (beta : ℝ) (hb : -3 < beta) (hb0 : beta ≤ 0)
      (f : ℝ × ℝ → ℝ) (hc : ContinuousOn f bellmanPuncturedSet)
      (C : ℝ) (hC : 0 ≤ C)
      (hbound : ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta) := by
    apply ((bellman_abs_rpow_locallyIntegrable (beta / 3) (by linarith)).smul C
      |>.integrableOn_isCompact (isCompact_Icc (a := a) (b := b))).mono' ((measurable_of_continuousOn_compl_singleton (0, 0) hc).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with X hX
    exact barrier_position_fiber_bound beta hb0 f C hC hbound X v hX
  obtain ⟨_, hX, hv, hvv⟩ := h.origin_jet_bounds
  obtain ⟨CX, hCX, hbX⟩ := hX
  obtain ⟨Cv, hCv, hbv⟩ := hv
  obtain ⟨Cvv, hCvv, hbvv⟩ := hvv
  refine ⟨?_, ?_, ?_⟩
  · exact hi (alpha - 3) (by linarith) (by linarith) _ h.dx_continuousOn CX hCX hbX
  · exact hi (alpha - 1) (by linarith) (by linarith) _
      (h.directional_contDiffOn (0, 1)).continuousOn Cv hCv hbv
  · exact hi (alpha - 2) (by linarith) (by linarith) _ h.dvv_continuousOn Cvv hCvv hbvv

/-! # Position-fiber integration by parts without a hidden origin mass -/

/-- A continuous function with a locally integrable derivative off zero has no point defect. -/
theorem singular_line_weak_derivative f g (hf : Continuous f)
    (hg : LocallyIntegrable g volume) (hd : ∀ x, x ≠ 0 → HasDerivAt f (g x) x)
    (test : ℝ → ℝ) (ht : ContDiff ℝ 1 test) (hs : HasCompactSupport test) :
    (∫ x, f x * deriv test x) = -(∫ x, g x * test x) := by
  have h1 := hg.integrable_smul_right_of_hasCompactSupport ht.continuous hs
  have h2 := (hf.locallyIntegrable (μ := volume)).integrable_smul_right_of_hasCompactSupport
    (ht.continuous_deriv (by norm_num)) hs.deriv
  simp only [smul_eq_mul] at h1 h2
  let H := fun x => f x * test x
  let D := fun x => g x * test x + f x * deriv test x
  have hD : Integrable D volume := h1.add h2
  have hH := hf.mul ht.continuous
  have hHk : HasCompactSupport H := hs.mul_left
  have hdH x hx :=
    (hd x hx).mul (ht.differentiable (by norm_num) x).hasDerivAt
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
variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha)
  (ha1 : alpha < 1)
include h ha ha1

/-- Each actual position derivative fiber is locally integrable on the full position line. -/
theorem barrier_dx_fiber_locallyIntegrable v :
    LocallyIntegrable (fun X => bellmanDx phi (X, v)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hRb⟩ := hK.isBounded.exists_pos_norm_lt
  apply (barrier_jet_fiber_integrable h ha ha1 v (-R) R).1.mono_set
  intro x hx
  exact abs_le.mp (hRb x hx).le

/-- The actual position convolution moves its derivative onto the source jet even at v=0. -/
theorem barrier_position_fiber_weak_dx
    v test (ht : ContDiff ℝ 1 test) (hs : HasCompactSupport test) :
    (∫ X, bellmanOriginExtension phi (X, v) * deriv test X) =
      -(∫ X, bellmanDx phi (X, v) * test X) := by
  apply singular_line_weak_derivative _ _
    ((h.origin_extension_continuous ha).comp (continuous_id.prodMk continuous_const))
    (barrier_dx_fiber_locallyIntegrable h ha ha1 v) ?_ test ht hs
  intro X hX
  have hq : (X, v) ∈ bellmanPuncturedSet := fun he => hX (congrArg Prod.fst he)
  exact (bellman_hasDerivAt_first
    ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
      (by norm_num))).congr_of_eventuallyEq
    ((barrierExtension_eventuallyEq phi hq).comp_tendsto
      ((continuous_id.prodMk continuous_const).tendsto X))

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BarrierRegularization

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set BarrierRegularization

/-! # The anisotropic modulus of the zero-extended homogeneous barrier -/

/-- The source's selected witness and its modulus are chosen before any coefficient field.
Thus both constants and the witness have only the source parameter dependencies. -/
theorem exists_bellman_barrier_with_modulus lam Lam (hlam : 0 < lam)
    (hLam : lam ≤ Lam) alpha
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) :
    ∃ phi, ∃ c C,
      IsBellmanHomogeneous alpha phi ∧ 0 < c ∧ 0 ≤ C ∧
      (∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
        c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q) ∧
      ∀ z w,
        |bellmanOriginExtension phi z - bellmanOriginExtension phi w| ≤
          C * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha) := by
  obtain ⟨hlo, _, hb⟩ := exists_bellman_barrier lam Lam hlam hLam
  obtain ⟨phi, c, hhom, hc, hbound⟩ := hb alpha ha ha1
  obtain ⟨C, hC, hmod⟩ := barrier_coordinate_modulus hhom (lt_of_le_of_lt (sub_nonneg.mpr hlo) ha) ha1
  exact ⟨phi, c, C, hhom, hc, hC, hbound, hmod⟩

open MeasureTheory
open scoped Convolution

/-! # Position convolution and the Bellman inequality with coefficients held fixed -/

/-- Position-only convolution, leaving the velocity coordinate fixed. -/
def positionConvolution (eta : ℝ → ℝ) (Phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ X, eta (q.1 - X) * Phi (X, q.2)

/-- A compact smooth approximate-identity kernel at any fixed positive scale. -/
def IsNonnegativeUnitSmoothMollifier (eta : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
    (∀ X, 0 ≤ eta X) ∧ (∫ X, eta X) = 1

/-- The convolution is the ordinary scalar convolution of each position fiber. -/
theorem positionConvolution_eq eta Phi q :
    positionConvolution eta Phi q =
      ((fun X => Phi (X, q.2)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] eta) q.1 := by
  unfold positionConvolution convolution
  congr 1
  funext X
  exact mul_comm _ _

/-- Smoothing in position gives C∞ position fibers even on the zero-velocity line. -/
theorem barrier_position_convolution_smooth {alpha} {Phi}
    (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha)
    eta (heta : IsNonnegativeUnitSmoothMollifier eta) v :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun X => positionConvolution eta (bellmanOriginExtension Phi) (X, v)) := by
  have hf : LocallyIntegrable (fun X => bellmanOriginExtension Phi (X, v)) volume :=
    ((h.origin_extension_continuous ha).comp
    (continuous_id.prodMk continuous_const)).locallyIntegrable
  simpa [positionConvolution_eq] using
    heta.2.1.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf heta.1

/-- Any locally integrable fiber can be tested against a translated compact smooth kernel. -/
theorem position_kernel_integrable (eta f : ℝ → ℝ) (heta : Continuous eta)
    (hc : HasCompactSupport eta) (hf : LocallyIntegrable f volume) X :
    Integrable (fun Y => eta (X - Y) * f Y) volume := by
  simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', mul_comm] using
    hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf heta X

/-- All source velocity fibers are locally integrable, including at velocity zero. -/
theorem barrier_velocity_fibers_locallyIntegrable {alpha} {Phi}
    (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha) (ha1 : alpha < 1) v :
    LocallyIntegrable (fun X => bellmanDv Phi (X, v)) volume ∧
      LocallyIntegrable (fun X => bellmanDvv Phi (X, v)) volume := by
  have hi (f : ℝ → ℝ) (hf : ∀ a b, IntegrableOn f (Icc a b) volume) :
      LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_lt
    apply (hf (-R) R).mono_set
    intro x hx
    exact abs_le.mp (hR x hx).le
  exact ⟨hi _ (fun a b => (barrier_jet_fiber_integrable h ha ha1 v a b).2.1),
    hi _ (fun a b => (barrier_jet_fiber_integrable h ha ha1 v a b).2.2)⟩

/-- The convolved source weight is a genuine integrable position fiber. -/
theorem barrier_weight_fiber_locallyIntegrable (alpha : ℝ) (ha : 0 < alpha)
    (ha1 : alpha < 1) v :
    LocallyIntegrable (fun X => bellmanGauge (X, v) ^ (alpha - 2)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hm : Measurable (fun X => bellmanGauge (X, v) ^ (alpha - 2)) :=
    ((bellmanGauge_continuous.comp (continuous_id.prodMk continuous_const)).measurable).pow_const _
  apply ((bellman_abs_rpow_locallyIntegrable ((alpha - 2) / 3)
    (by linarith)).integrableOn_isCompact hK).mono' hm.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_of_ae (volume.ae_ne 0)] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (bellmanGauge_nonneg _) _)]
  have hh := barrier_position_fiber_bound (alpha - 2) (by linarith)
    (bellmanGauge · ^ (alpha - 2)) 1 zero_le_one
    (fun q _ => by rw [abs_of_nonneg (Real.rpow_nonneg (bellmanGauge_nonneg _) _), one_mul])
    X v hX
  simpa [one_mul, abs_of_nonneg (Real.rpow_nonneg (bellmanGauge_nonneg _) _)] using hh

open Filter
open scoped Topology

/-! # Actual velocity derivatives of the position-regularized barrier -/

/-- A dominated source velocity jet passes through the position integral.
The derivative and majorant hypotheses here are discharged by the homogeneous source jets. -/
theorem position_convolution_velocity_hasDerivAt
    eta (heta : IsNonnegativeUnitSmoothMollifier eta)
    f g X v
    (hf : LocallyIntegrable (fun Y => f (Y, v)) volume)
    (hg : Measurable g) (p C : ℝ) (hp : -1 < p)
    (hb : ∀ Y, Y ≠ 0 → ∀ w, |g (Y, w)| ≤ C * |Y| ^ p)
    (hd : ∀ Y, Y ≠ 0 → ∀ w,
      HasDerivAt (fun u => f (Y, u)) (g (Y, w)) w)
    (hfm : ∀ w, Measurable (fun Y => f (Y, w))) :
    HasDerivAt (fun w => positionConvolution eta f (X, w))
      (positionConvolution eta g (X, v)) v := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w Y => eta (X - Y) * f (Y, w))
    (s := univ)
    (by simp) ?_ (position_kernel_integrable eta _ heta.1.continuous heta.2.1 hf X)
    ?_ ?_ ((position_kernel_integrable eta (|·| ^ p)
      heta.1.continuous heta.2.1 (bellman_abs_rpow_locallyIntegrable p hp) X).const_mul C) ?_).2
  · exact Eventually.of_forall (fun w =>
      ((heta.1.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
        (hfm w)).aestronglyMeasurable)
  · exact ((heta.1.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
      (hg.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · filter_upwards [volume.ae_ne 0] with Y hY w _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heta.2.2.1 (X - Y))]
    exact (mul_le_mul_of_nonneg_left (hb Y hY w) (heta.2.2.1 (X - Y))).trans_eq
      (by ring)
  · filter_upwards [volume.ae_ne 0] with Y hY w _
    exact (hd Y hY w).const_mul (eta (X - Y))

/-- A uniformly dominated source velocity fiber has a continuous position integral. -/
theorem position_convolution_velocity_continuous
    eta (heta : IsNonnegativeUnitSmoothMollifier eta)
    g X (hg : Measurable g)
    (p C : ℝ) (hp : -1 < p)
    (hb : ∀ Y, Y ≠ 0 → ∀ w, |g (Y, w)| ≤ C * |Y| ^ p)
    (hc : ∀ Y, Y ≠ 0 → Continuous (fun w => g (Y, w))) :
    Continuous (fun w => positionConvolution eta g (X, w)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply continuousAt_of_dominated (bound := fun Y => C * (eta (X - Y) * |Y| ^ p))
  · exact Eventually.of_forall (fun w =>
      ((heta.1.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
        (hg.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
  · exact Eventually.of_forall (fun w => by
      filter_upwards [volume.ae_ne 0] with Y hY
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heta.2.2.1 (X - Y))]
      exact (mul_le_mul_of_nonneg_left (hb Y hY w) (heta.2.2.1 (X - Y))).trans_eq
        (by ring))
  · exact (position_kernel_integrable eta (|·| ^ p)
    heta.1.continuous heta.2.1 (bellman_abs_rpow_locallyIntegrable p hp) X).const_mul C
  · filter_upwards [volume.ae_ne 0] with Y hY
    exact (continuous_const.mul (hc Y hY)).continuousAt

section
variable {alpha : ℝ} {Phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha)
  (ha1 : alpha < 1)
include h ha ha1

/-- Both actual velocity derivatives commute with position convolution, including at v=0. -/
theorem barrier_position_convolution_velocity_jets
    eta (heta : IsNonnegativeUnitSmoothMollifier eta) X v :
    HasDerivAt (fun w => positionConvolution eta (bellmanOriginExtension Phi) (X, w))
      (positionConvolution eta (bellmanDv Phi) (X, v)) v ∧
    HasDerivAt (fun w => positionConvolution eta (bellmanDv Phi) (X, w))
      (positionConvolution eta (bellmanDvv Phi) (X, v)) v := by
  obtain ⟨_, _, ⟨Cv, hCv, hbv⟩, ⟨Cvv, hCvv, hbvv⟩⟩ := h.origin_jet_bounds
  have hmv := measurable_of_continuousOn_compl_singleton (0, 0)
    (h.directional_contDiffOn (0, 1)).continuousOn
  constructor
  · apply position_convolution_velocity_hasDerivAt eta heta _ _ X v
      ((h.origin_extension_continuous ha).comp
        (continuous_id.prodMk continuous_const)).locallyIntegrable
      hmv ((alpha - 1) / 3) Cv (by linarith)
      (fun Y hY w => barrier_position_fiber_bound (alpha - 1) (by linarith)
        _ Cv hCv hbv Y w hY)
    · intro Y hY w
      have hq : (Y, w) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
      exact (bellman_hasDerivAt_second
        ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
          (by norm_num))).congr_of_eventuallyEq
        ((barrierExtension_eventuallyEq Phi hq).comp_tendsto
          ((continuous_const.prodMk continuous_id).tendsto w))
    · intro w
      exact (h.origin_extension_continuous ha).measurable.comp
        (measurable_id.prodMk measurable_const)
  · apply position_convolution_velocity_hasDerivAt eta heta _ _ X v
      (barrier_velocity_fibers_locallyIntegrable h ha ha1 v).1
      (measurable_of_continuousOn_compl_singleton (0, 0) h.dvv_continuousOn) ((alpha - 2) / 3) Cvv (by linarith)
      (fun Y hY w => barrier_position_fiber_bound (alpha - 2) (by linarith)
        _ Cvv hCvv hbvv Y w hY)
    · intro Y hY w
      exact bellman_hasDerivAt_second (((h.directional_contDiffOn (0, 1)).contDiffAt
        (bellmanPuncturedSet_isOpen.mem_nhds (fun he => hY (congrArg Prod.fst he)))).differentiableAt (by norm_num))
    · intro w
      exact hmv.comp (measurable_id.prodMk measurable_const)

/-- The position-regularized barrier is C² in velocity at every position. -/
theorem barrier_position_convolution_velocity_c2
    eta (heta : IsNonnegativeUnitSmoothMollifier eta) X :
    ContDiff ℝ 2 (fun v => positionConvolution eta (bellmanOriginExtension Phi) (X, v)) := by
  have hj := barrier_position_convolution_velocity_jets h ha ha1 eta heta X
  have he := funext fun v => (hj v).1.deriv
  obtain ⟨_, _, _, ⟨C, hC, hb⟩⟩ := h.origin_jet_bounds
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun v => (hj v).1.differentiableAt, by norm_num, ?_⟩
  rw [he, contDiff_one_iff_deriv, funext fun v => (hj v).2.deriv]
  refine ⟨fun v => (hj v).2.differentiableAt, ?_⟩
  apply position_convolution_velocity_continuous eta heta _ X
    (measurable_of_continuousOn_compl_singleton (0, 0) h.dvv_continuousOn)
    ((alpha - 2) / 3) C (by linarith)
    (fun Y hY w => barrier_position_fiber_bound (alpha - 2) (by linarith) _ C hC hb Y w hY)
  intro Y hY
  exact h.dvv_continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun w he => hY (congrArg Prod.fst he))

end

/-! # The source position regularization theorem

The operator is displayed as its literal scalar slice derivatives, in the source sign convention.
No coefficient derivative, transport error, or analytic bridge premise occurs.
-/

/-- The precise separate regularity asserted for the position-regularized barrier. -/
def IsCInfinityPositionC2Velocity (f : (ℝ × ℝ) → ℝ) : Prop :=
  (∀ v : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun X => f (X, v))) ∧
    ∀ X : ℝ, ContDiff ℝ 2 (fun v => f (X, v))

/-- Regularity and the scalar forward-operator inequality for any actual source barrier.
The conclusion displays `v ∂X + a(X,v) ∂vv` without introducing another PDE interface. -/
theorem barrier_position_regularization_of_positive_degree
    {lam Lam alpha c} {Phi}
    (ha : 0 < alpha) (ha1 : alpha < 1) (h : IsBellmanHomogeneous alpha Phi)
    (hbound : ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
      c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b Phi q)
    eta (heta : IsNonnegativeUnitSmoothMollifier eta) :
    IsCInfinityPositionC2Velocity (positionConvolution eta (bellmanOriginExtension Phi)) ∧
      ∀ (A : SmoothAutonomous lam Lam) Y (q : ℝ × ℝ),
        c * positionConvolution eta (fun w => bellmanGauge w ^ (alpha - 2))
          (q.1 - Y, q.2) ≤
        q.2 * deriv (fun X =>
          positionConvolution eta (bellmanOriginExtension Phi) (X - Y, q.2)) q.1 +
        A.a q.1 q.2 * deriv (deriv (fun v =>
          positionConvolution eta (bellmanOriginExtension Phi) (q.1 - Y, v))) q.2 := by
  refine ⟨⟨barrier_position_convolution_smooth h ha eta heta,
    barrier_position_convolution_velocity_c2 h ha ha1 eta heta⟩, ?_⟩
  intro A Y q
  have barrier_position_convolution_position_jet :
    HasDerivAt (fun w => positionConvolution eta (bellmanOriginExtension Phi) (w, q.2))
    (positionConvolution eta (bellmanDx Phi) (q.1 - Y, q.2)) (q.1 - Y) := by
    let X := q.1 - Y
    have hf : LocallyIntegrable (fun Y => bellmanOriginExtension Phi (Y, q.2)) volume :=
      ((h.origin_extension_continuous ha).comp
        (continuous_id.prodMk continuous_const)).locallyIntegrable
    have hd := HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hf heta.2.1 (heta.1.of_le (by norm_cast)) X
    have ht : ContDiff ℝ 1 (fun Y => eta (X - Y)) :=
      (heta.1.of_le (by norm_cast)).comp (contDiff_const.sub contDiff_id)
    have hw := barrier_position_fiber_weak_dx h ha ha1 q.2 _ ht
      (heta.2.1.comp_homeomorph (Homeomorph.subLeft X))
    simp only [deriv_comp_const_sub, mul_neg, integral_neg] at hw
    have he : positionConvolution (deriv eta) (bellmanOriginExtension Phi) (X, q.2) =
        positionConvolution eta (bellmanDx Phi) (X, q.2) := by
      dsimp [positionConvolution]
      simpa [neg_inj, mul_comm] using hw
    have hefun : ((fun Y => bellmanOriginExtension Phi (Y, q.2))
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] eta) =
        (fun w => positionConvolution eta (bellmanOriginExtension Phi) (w, q.2)) :=
      funext fun w => (positionConvolution_eq eta _ (w, q.2)).symm
    rw [hefun, ← positionConvolution_eq (deriv eta) _ (X, q.2), he] at hd
    exact hd
  have hxshift := (barrier_position_convolution_position_jet).comp q.1 ((hasDerivAt_id q.1).sub_const Y)
  have he := by
    funext v
    exact (barrier_position_convolution_velocity_jets h ha ha1 eta heta (q.1 - Y) v).1.deriv
  rw [he, (barrier_position_convolution_velocity_jets h ha ha1 eta heta
    (q.1 - Y) q.2).2.deriv]
  have hxe := by
    simpa [Function.comp_def, id_eq, mul_one] using hxshift.deriv
  rw [hxe]
  have hiX := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_dx_fiber_locallyIntegrable h ha ha1 q.2) (q.1 - Y)
  have hivv := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_velocity_fibers_locallyIntegrable h ha ha1 q.2).2 (q.1 - Y)
  have hiw := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_weight_fiber_locallyIntegrable alpha ha ha1 q.2) (q.1 - Y)
  have hh := integral_mono_ae (hiw.const_mul c)
    ((hiX.const_mul q.2).add (hivv.const_mul (A.a q.1 q.2))) ?_
  · simpa [positionConvolution, Pi.add_apply,
      integral_add (hiX.const_mul q.2)
      (hivv.const_mul (A.a q.1 q.2)),
      integral_const_mul] using hh
  · filter_upwards [volume.ae_ne 0] with X hX
    have hi := mul_le_mul_of_nonneg_left
      (hbound (X, q.2) (fun he => hX (congrArg Prod.fst he)) (A.a q.1 q.2) (A.bounds q.1 q.2)) (heta.2.2.1 (q.1 - Y - X))
    dsimp only [bellmanOperator] at hi
    simpa [Pi.add_apply, mul_add, mul_left_comm, mul_assoc] using hi

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

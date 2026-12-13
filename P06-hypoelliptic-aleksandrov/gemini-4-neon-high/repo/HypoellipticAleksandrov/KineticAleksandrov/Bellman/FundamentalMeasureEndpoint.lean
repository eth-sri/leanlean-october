module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularEquationTestIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.Geometry
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.HomogeneousTestLift
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LeftRight

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

section
open Set Filter
open scoped Topology
/-- Every positive-position point is the literal angular point of its inverse coordinates. -/
theorem bellmanAngularPoint_inverse (q : ℝ × ℝ) (hq : 0 < q.1) :
    (bellmanAngularPoint (bellmanAngularHomeomorph.symm ⟨q, hq⟩)).val = q := by
  exact congrArg Subtype.val (bellmanAngularHomeomorph.apply_symm_apply ⟨q, hq⟩)

/-- The first velocity formula holds throughout the open positive-position half-plane. -/
theorem bellmanSeparatedExpression_velocity_positive (ζ φ : ℝ → ℝ)
    (hζ : Differentiable ℝ ζ) (hφ : Differentiable ℝ φ)
    (q : ℝ × ℝ) (hq : 0 < q.1) :
    fderiv ℝ (bellmanSeparatedExpression ζ φ) q (0, 1) =
      bellmanSeparatedExpression ζ (deriv φ) q / bellmanTestRadius q := by
  let w := bellmanAngularHomeomorph.symm ⟨q, hq⟩
  have he := bellmanAngularPoint_inverse q hq
  rw [← he, bellmanSeparatedExpression_velocity ζ φ w (hζ _) (hφ _)]
  rw [bellmanSeparatedExpression, bellmanTestRadius_angularPoint,
    bellmanTestAngle_angularPoint]

/-- The second velocity derivative is exactly ζ(s)φ''(y)/s². -/
theorem bellmanSeparatedExpression_velocity_second (ζ φ : ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (w : BellmanPositiveTime × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ (bellmanSeparatedExpression ζ φ) q (0, 1))
      (bellmanAngularPoint w).val (0, 1) =
      ζ w.1.val * deriv (deriv φ) w.2 / w.1.val ^ 2 := by
  have hφd := (contDiff_infty_iff_deriv.mp hφ).2
  have hs := bellmanSeparatedExpression_hasFDerivAt ζ (deriv φ) w
    (hζ.differentiable (by simp) _) (hφd.differentiable (by simp) _)
  have hn : bellmanTestRadius (bellmanAngularPoint w).val ≠ 0 := by
    rw [bellmanTestRadius_angularPoint]
    exact w.1.property.ne'
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt (bellmanAngularPoint w).val
    (bellmanTestRadius_hasFDerivAt w)
  have hd := hs.mul hi
  have he : (fun q => fderiv ℝ (bellmanSeparatedExpression ζ φ) q (0, 1)) =ᶠ[
      𝓝 (bellmanAngularPoint w).val]
      (bellmanSeparatedExpression ζ (deriv φ) * (fun y => y⁻¹) ∘ bellmanTestRadius) := by
    have ho : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hq : (bellmanAngularPoint w).val ∈ {q : ℝ × ℝ | 0 < q.1} :=
      pow_pos w.1.property 3
    filter_upwards [ho.mem_nhds hq] with q hqp
    rw [bellmanSeparatedExpression_velocity_positive ζ φ
      (hζ.differentiable (by simp)) (hφ.differentiable (by simp)) q hqp]
    rfl
  have hactual := hd.congr_of_eventuallyEq he
  rw [hactual.fderiv]
  simp only [bellmanSeparatedExpression, bellmanTestRadius_angularPoint,
    bellmanTestAngle_angularPoint, Function.comp_apply]
  change (ζ w.1.val * deriv φ w.2) *
      (-(w.1.val ^ 2)⁻¹ * (1 / (3 * w.1.val ^ 2) * 0)) +
    w.1.val⁻¹ * ((ζ w.1.val * deriv (deriv φ) w.2) *
      (w.1.val⁻¹ * 1 - w.2 / (3 * w.1.val ^ 3) * 0) +
      (deriv φ w.2 * deriv ζ w.1.val) * (1 / (3 * w.1.val ^ 2) * 0)) = _
  field_simp [w.1.property.ne']
  ring

/-- A separated angular test, extended by zero to nonpositive position. -/
def bellmanAngularTest (ζ φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if 0 < q.1 then bellmanSeparatedExpression ζ φ q else 0

/-- On positive position, the zero extension agrees locally with the separated expression. -/
theorem bellmanAngularTest_eventuallyEq_positive (ζ φ : ℝ → ℝ)
    (q : ℝ × ℝ) (hq : 0 < q.1) :
    bellmanAngularTest ζ φ =ᶠ[𝓝 q] bellmanSeparatedExpression ζ φ := by
  have ho : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  filter_upwards [ho.mem_nhds hq] with z hz
  exact ite_eq_left hz

/-- The separated expression is smooth at every point with positive position. -/
theorem bellmanSeparatedExpression_contDiffAt (ζ φ : ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (q : ℝ × ℝ) (hq : 0 < q.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (bellmanSeparatedExpression ζ φ) q := by
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) bellmanTestRadius q :=
    contDiffAt_fst.rpow_const_of_ne hq.ne'
  have hn : bellmanTestRadius q ≠ 0 :=
    (Real.rpow_pos_of_pos hq _).ne'
  have ha :=
    contDiffAt_snd.div hr hn
  exact (hζ.contDiffAt.comp q hr).mul (hφ.contDiffAt.comp q ha)

/-- The separated test extended by zero is smooth, including on the position axis. -/
theorem bellmanAngularTest_contDiff (ζ φ : ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : tsupport ζ ⊆ Ioi (0 : ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (bellmanAngularTest ζ φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : 0 < q.1
  · exact ContDiffAt.congr_of_eventuallyEq
      (bellmanSeparatedExpression_contDiffAt ζ φ hζ hφ q hq)
      (bellmanAngularTest_eventuallyEq_positive ζ φ q hq)
  · by_cases hn : q.1 = 0
    · have hz : (0 : ℝ) ∉ tsupport ζ := fun h => (lt_irrefl 0) (hs h)
      have he := notMem_tsupport_iff_eventuallyEq.mp hz
      have hr : ContinuousAt bellmanTestRadius q :=
        continuousAt_fst.rpow_const (Or.inr (by norm_num : 0 ≤ (3 : ℝ)⁻¹))
      have hr0 : bellmanTestRadius q = 0 := by simp [bellmanTestRadius, hn]
      have hec : ∀ᶠ z in 𝓝 q, ζ (bellmanTestRadius z) = 0 := by
        have ht : Tendsto bellmanTestRadius (𝓝 q) (𝓝 0) := hr0 ▸ hr
        exact ht.eventually he
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hec] with z hz
      simp only [bellmanAngularTest, bellmanSeparatedExpression, hz, zero_mul, ite_self]
    · have hneg : q.1 < 0 := lt_of_le_of_ne (le_of_not_gt hq) hn
      have ho : IsOpen {q : ℝ × ℝ | q.1 < 0} := isOpen_lt continuous_fst continuous_const
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hneg] with z hz
      exact ite_eq_right (not_lt_of_gt hz)
end

section
open Set
/-- A compact positive radial support times a compact angular support stays away from the
origin. -/
theorem bellmanAngularTest_support_data (ζ φ : ℝ → ℝ)
    (hcζ : HasCompactSupport ζ) (hcφ : HasCompactSupport φ)
    (hs : tsupport ζ ⊆ Ioi (0 : ℝ)) :
    HasCompactSupport (bellmanAngularTest ζ φ) ∧
      tsupport (bellmanAngularTest ζ φ) ⊆ {q : ℝ × ℝ | 0 < q.1} := by
  let K : Set (BellmanPositiveTime × ℝ) :=
    (Subtype.val ⁻¹' tsupport ζ) ×ˢ tsupport φ
  let P : BellmanPositiveTime × ℝ → ℝ × ℝ := fun w => (bellmanAngularPoint w).val
  have hk : IsCompact K := by
    apply IsCompact.prod _ hcφ
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcζ
    intro s hsζ
    exact ⟨⟨s, hs hsζ⟩, rfl⟩
  have hP := continuous_subtype_val.comp continuous_bellmanAngularPoint
  have hPK := hk.image hP
  have hin : Function.support (bellmanAngularTest ζ φ) ⊆ P '' K := by
    intro q hq
    have hx : 0 < q.1 := by
      by_contra hn
      exact hq (ite_eq_right hn)
    let w := bellmanAngularHomeomorph.symm ⟨q, hx⟩
    have he := bellmanAngularPoint_inverse q hx
    have hm : ζ (bellmanTestRadius q) * φ (bellmanTestAngle q) ≠ 0 := by
      change bellmanAngularTest ζ φ q ≠ 0 at hq
      simpa only [bellmanAngularTest, ite_eq_left hx, bellmanSeparatedExpression] using hq
    refine ⟨w, ?_, he⟩
    constructor
    · change w.1.val ∈ tsupport ζ
      have hr : bellmanTestRadius q = w.1.val := by
        rw [← he]
        exact bellmanTestRadius_angularPoint w
      rw [← hr]
      exact subset_tsupport ζ ((mul_ne_zero_iff.mp hm).1)
    · change w.2 ∈ tsupport φ
      have ha : bellmanTestAngle q = w.2 := by
        rw [← he]
        exact bellmanTestAngle_angularPoint w
      rw [← ha]
      exact subset_tsupport φ ((mul_ne_zero_iff.mp hm).2)
  have hts :=
    closure_minimal hin hPK.isClosed
  refine ⟨hPK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans ?_⟩
  rintro q ⟨w, _, rfl⟩
  exact pow_pos w.1.property 3

/-- Compact angular tests with positive radial support satisfy the punctured-test support
rule. -/
theorem bellmanAngularTest_support_punctured (ζ φ : ℝ → ℝ)
    (hcζ : HasCompactSupport ζ) (hcφ : HasCompactSupport φ)
    (hs : tsupport ζ ⊆ Ioi (0 : ℝ)) :
    tsupport (bellmanAngularTest ζ φ) ⊆ {q : ℝ × ℝ | q ≠ (0, 0)} := by
  intro q hq he
  have hx := (bellmanAngularTest_support_data ζ φ hcζ hcφ hs).2 hq
  rw [he] at hx
  change (0 : ℝ) < 0 at hx
  exact lt_irrefl 0 hx
end

section
open MeasureTheory Set
/-- The literal radial integral is the positive Lebesgue integral with s^(3-β). -/
theorem bellmanRadialWeight_integral (β : ℝ) (f : ℝ → ℝ) :
    (∫ s, f s.val ∂bellmanRadialWeight β) =
      ∫ s in Ioi (0 : ℝ), s ^ (3 - β) * f s := by
  have hm : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (3 - β))) := by fun_prop
  rw [bellmanRadialWeight, integral_withDensity_eq_integral_toReal_smul hm]
  · have hw (s : BellmanPositiveTime) :
        (ENNReal.ofReal (s.val ^ (3 - β))).toReal = s.val ^ (3 - β) :=
      ENNReal.toReal_ofReal (Real.rpow_nonneg s.property.le _)
    simp only [hw, smul_eq_mul]
    have hem : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioi
    have he := hem.integral_map
      (fun s : ℝ => s ^ (3 - β) * f s) (μ := bellmanPositiveTimeVolume)
    rw [map_bellmanPositiveTimeVolume_coe] at he
    exact he.symm
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-- A test supported in positive position integrates against precisely that restriction. -/
theorem bellman_integral_positive_restrict (μ : Measure BellmanPuncturedPlane)
    (f : ℝ × ℝ → ℝ) (hs : tsupport f ⊆ {q : ℝ × ℝ | 0 < q.1}) :
    (∫ q, f q.val ∂μ.restrict {q | 0 < q.val.1}) = ∫ q, f q.val ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hq (hs h)

/-- Dividing a radial test by s^n reduces the literal radial exponent by n. -/
theorem bellmanRadialWeight_integral_div (β : ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    (∫ s, ψ s.val / s.val ^ n ∂bellmanRadialWeight β) =
      ∫ s in Ioi (0 : ℝ), s ^ ((3 - β) - n) * ψ s := by
  rw [bellmanRadialWeight_integral β (fun s : ℝ => ψ s / s ^ n)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change s ^ (3 - β) * (ψ s / s ^ n) = s ^ ((3 - β) - n) * ψ s
  rw [Real.rpow_sub hs (3 - β) (n : ℝ), Real.rpow_natCast]
  ring

/-- A positive-position supported integrand has the same positive and full real integral. -/
theorem bellman_positiveIntegral_eq_full {ψ : ℝ → ℝ}
    (hs : Function.support ψ ⊆ Ioi (0 : ℝ)) :
    (∫ s in Ioi (0 : ℝ), ψ s) = ∫ s, ψ s := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hn
  by_contra h
  exact hn (hs h)

/-- The two radial factors satisfy the exact relation required by the angular equation. -/
theorem bellmanRadialWeight_deriv_relation (β a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hs : tsupport ζ ⊆ Ioo a b) :
    (∫ s, deriv ζ s.val / s.val ∂bellmanRadialWeight β) =
      (β - 2) * (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) := by
  have hd := tsupport_deriv_subset.trans hs
  have hs1 : Function.support (fun s : ℝ => s ^ (2 - β) * deriv ζ s) ⊆ Ioc a b := by
    intro s h
    have hz := (mul_ne_zero_iff.mp h).2
    exact ⟨(hd (subset_tsupport _ hz)).1, (hd (subset_tsupport _ hz)).2.le⟩
  have hs2 : Function.support (fun s : ℝ => s ^ (1 - β) * ζ s) ⊆ Ioc a b := by
    intro s h
    have hz := (mul_ne_zero_iff.mp h).2
    exact ⟨(hs (subset_tsupport _ hz)).1, (hs (subset_tsupport _ hz)).2.le⟩
  have hp1 : Function.support (fun s : ℝ => s ^ (2 - β) * deriv ζ s) ⊆ Ioi 0 :=
    fun s h => ha.trans (hs1 h).1
  have hp2 : Function.support (fun s : ℝ => s ^ (1 - β) * ζ s) ⊆ Ioi 0 :=
    fun s h => ha.trans (hs2 h).1
  have h1 := bellmanRadialWeight_integral_div β (deriv ζ) 1
  simp at h1
  rw [h1, bellmanRadialWeight_integral_div β ζ 2]
  norm_num only [Nat.cast_ofNat]
  have he1 : (3 - β) - 1 = 2 - β := by ring
  have he2 : (3 - β) - 2 = 1 - β := by ring
  rw [he1, he2, bellman_positiveIntegral_eq_full hp1,
    bellman_positiveIntegral_eq_full hp2,
    ← intervalIntegral.integral_eq_integral_of_support_subset hs1,
    ← intervalIntegral.integral_eq_integral_of_support_subset hs2]
  have hza := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hs h).1)
  have hzb := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl b) (hs h).2)
  exact bellmanAngularRadial_integrationByParts β a b ha hab ζ hζ hza hzb

/-- An explicit smooth radial test makes the common angular multiplier strictly positive. -/
theorem exists_bellmanAngularRadialTest (β : ℝ) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ Ioo (1 : ℝ) 3 ∧
      0 < (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) ∧
      (∫ s, deriv ζ s.val / s.val ∂bellmanRadialWeight β) =
        (β - 2) * (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) := by
  let ζ : ContDiffBump (2 : ℝ) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hs : tsupport (ζ : ℝ → ℝ) ⊆ Ioo (1 : ℝ) 3 := by
    rw [ζ.tsupport_eq]
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    change |s - 2| ≤ 1 / 2 at hs
    constructor <;> linarith [abs_le.mp hs]
  have hsp : tsupport (ζ : ℝ → ℝ) ⊆ Ioi (0 : ℝ) :=
    fun s hsζ => lt_trans (by norm_num : (0 : ℝ) < 1) (hs hsζ).1
  have hc : HasCompactSupport (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2) := by
    convert! (bellmanRadialTest_compact ζ ζ.hasCompactSupport hsp).mul_right
      (f' := fun s : BellmanPositiveTime => (s.val ^ 2)⁻¹) using 1
  have hcont : Continuous (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2) :=
    (ζ.continuous.comp continuous_subtype_val).div (continuous_subtype_val.pow 2)
      (fun s => pow_ne_zero 2 s.property.ne')
  have hn : ∀ s : BellmanPositiveTime, 0 ≤ ζ s.val / s.val ^ 2 :=
    fun s => div_nonneg ζ.nonneg (sq_nonneg _)
  have hself := ζ.one_of_mem_closedBall (Metric.mem_closedBall_self
    (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hp : 0 < (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) := by
    apply hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn
      (x := ⟨2, by norm_num⟩)
    change ζ (2 : ℝ) / 2 ^ 2 ≠ 0
    rw [hself]
    norm_num
  exact ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, hs, hp,
    bellmanRadialWeight_deriv_relation β 1 3 (by norm_num) (by norm_num) ζ ζ.contDiff hs⟩
end

section
open Filter
open scoped Topology
/-- The zero extension has the exact source transport derivative at every angular point. -/
theorem bellmanAngularTest_transport (ζ φ : ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (w : BellmanPositiveTime × ℝ) :
    (bellmanAngularPoint w).val.2 *
      fderiv ℝ (bellmanAngularTest ζ φ) (bellmanAngularPoint w).val (1, 0) =
      w.2 / (3 * w.1.val) * deriv ζ w.1.val * φ w.2 -
        w.2 ^ 2 / (3 * w.1.val ^ 2) * ζ w.1.val * deriv φ w.2 := by
  have he := bellmanAngularTest_eventuallyEq_positive ζ φ (bellmanAngularPoint w).val
    (pow_pos w.1.property 3)
  rw [he.fderiv_eq]
  exact bellmanSeparatedExpression_transport ζ φ w
    (hζ.differentiable (by simp) _) (hφ.differentiable (by simp) _)

/-- The second velocity derivative of the zero extension is exactly ζ(s)φ''(y)/s². -/
theorem bellmanAngularTest_velocity_second (ζ φ : ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (w : BellmanPositiveTime × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ (bellmanAngularTest ζ φ) q (0, 1))
      (bellmanAngularPoint w).val (0, 1) =
      ζ w.1.val * deriv (deriv φ) w.2 / w.1.val ^ 2 := by
  have he := bellmanAngularTest_eventuallyEq_positive ζ φ (bellmanAngularPoint w).val
    (pow_pos w.1.property 3)
  have hf : (fun q => fderiv ℝ (bellmanAngularTest ζ φ) q (0, 1)) =ᶠ[
      𝓝 (bellmanAngularPoint w).val]
      (fun q => fderiv ℝ (bellmanSeparatedExpression ζ φ) q (0, 1)) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with q hq
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hq
  rw [hf.fderiv_eq]
  exact bellmanSeparatedExpression_velocity_second ζ φ hζ hφ w
end

section
open MeasureTheory Set
/-- The transport integral factors into the two exact radial and angular terms. -/
theorem bellmanAngularRep_transport_integral (β : ℝ) (F : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] (ζ φ : ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcζ : HasCompactSupport ζ) (hcφ : HasCompactSupport φ)
    (hs : tsupport ζ ⊆ Ioi (0 : ℝ)) :
    (∫ q, q.val.2 * fderiv ℝ (bellmanAngularTest ζ φ) q.val (1, 0)
      ∂bellmanAngularRep β F) =
      (1 / 3 : ℝ) * (∫ s, deriv ζ s.val / s.val ∂bellmanRadialWeight β) *
        (∫ y, y * φ y ∂F) -
      (1 / 3 : ℝ) * (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) *
        (∫ y, y ^ 2 * deriv φ y ∂F) := by
  have hζd := (contDiff_infty_iff_deriv.mp hζ).2
  have hφd := (contDiff_infty_iff_deriv.mp hφ).2
  have hr1 : Integrable (fun s : BellmanPositiveTime => deriv ζ s.val / s.val)
      (bellmanRadialWeight β) := by
    simpa only [pow_one] using bellmanRadialTest_integrable β (deriv ζ)
      hζd.continuous hcζ.deriv (tsupport_deriv_subset.trans hs) 1
  have hr2 := bellmanRadialTest_integrable β ζ hζ.continuous hcζ hs 2
  have ha1 : Integrable (fun y => y * φ y) F := by
    simpa only [pow_one] using bellmanAngularTestFactor_integrable F φ
      hφ.continuous hcφ 1
  have ha2 := bellmanAngularTestFactor_integrable F (deriv φ) hφd.continuous hcφ.deriv 2
  rw [bellmanAngularRep,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.integral_map]
  have hfun : (fun w : BellmanPositiveTime × ℝ => (bellmanAngularPoint w).val.2 *
      fderiv ℝ (bellmanAngularTest ζ φ) (bellmanAngularPoint w).val (1, 0)) =
      (fun w : BellmanPositiveTime × ℝ =>
        (1 / 3 : ℝ) * (deriv ζ w.1.val / w.1.val * (w.2 * φ w.2)) -
        (1 / 3 : ℝ) * (ζ w.1.val / w.1.val ^ 2 * (w.2 ^ 2 * deriv φ w.2))) := by
    funext w
    rw [bellmanAngularTest_transport ζ φ hζ hφ w]
    ring
  rw [hfun, integral_sub ((hr1.mul_prod ha1).const_mul (1 / 3 : ℝ))
    ((hr2.mul_prod ha2).const_mul (1 / 3 : ℝ)), integral_const_mul, integral_const_mul,
    integral_prod_mul (fun s : BellmanPositiveTime => deriv ζ s.val / s.val)
      (fun y : ℝ => y * φ y),
    integral_prod_mul (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2)
      (fun y : ℝ => y ^ 2 * deriv φ y)]
  ring

/-- The second velocity integral factors with the same radial multiplier as the angular
equation. -/
theorem bellmanAngularRep_velocity_integral (β : ℝ) (H : Measure ℝ) [SFinite H]
    (ζ φ : ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ q, fderiv ℝ (fun z => fderiv ℝ (bellmanAngularTest ζ φ) z (0, 1))
      q.val (0, 1) ∂bellmanAngularRep β H) =
      (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) *
        (∫ y, deriv (deriv φ) y ∂H) := by
  rw [bellmanAngularRep,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.integral_map]
  have hfun : (fun w : BellmanPositiveTime × ℝ =>
      fderiv ℝ (fun z => fderiv ℝ (bellmanAngularTest ζ φ) z (0, 1))
        (bellmanAngularPoint w).val (0, 1)) =
      (fun w : BellmanPositiveTime × ℝ =>
        (ζ w.1.val / w.1.val ^ 2) * deriv (deriv φ) w.2) := by
    funext w
    rw [bellmanAngularTest_velocity_second ζ φ hζ hφ w]
    ring
  rw [hfun]
  exact integral_prod_mul (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2)
    (deriv (deriv φ))

/-- The degree-dependent radial measure transforms with exponent beta minus four. -/
theorem bellmanRadialWeight_map_scale (β r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanRadialScale r hr) (bellmanRadialWeight β) =
      ENNReal.ofReal (r ^ (β - 4)) • bellmanRadialWeight β := by
  rw [bellmanRadialWeight, bellman_map_withDensity _ _ _ (by fun_prop),
    map_bellmanPositiveTimeVolume_radialScale, withDensity_smul_measure]
  have he : (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (((bellmanRadialScale r hr).symm s).val ^ (3 - β))) =
      ENNReal.ofReal (r ^ (β - 3)) •
        (fun s : BellmanPositiveTime => ENNReal.ofReal (s.val ^ (3 - β))) := by
    funext s
    change ENNReal.ofReal ((r⁻¹ * s.val) ^ (3 - β)) = _
    rw [Real.mul_rpow (inv_nonneg.mpr hr.le) s.property.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)]
    have hp : (r⁻¹) ^ (3 - β) = r ^ (β - 3) := by
      rw [← Real.rpow_neg_eq_inv_rpow]
      congr 1
      ring
    rw [hp]
    rfl
  rw [he, withDensity_smul _ (by fun_prop), smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  have hp : r⁻¹ * r ^ (β - 3) = r ^ (β - 4) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
    congr 1
    ring
  rw [hp]

/-- A radial strip at velocity y has exactly the source tail weight times a fixed positive
mass. -/
theorem bellmanRadialWeight_velocity_strip (β y : ℝ) (hy : 0 < y) :
    bellmanRadialWeight β {s | 1 ≤ y * s.val ∧ y * s.val ≤ 2} =
      ENNReal.ofReal (y ^ (β - 4)) *
        bellmanRadialWeight β {s | 1 ≤ s.val ∧ s.val ≤ 2} := by
  have hm : MeasurableSet {s : BellmanPositiveTime | 1 ≤ s.val ∧ s.val ≤ 2} := by
    measurability
  have he := congrArg (fun μ : Measure BellmanPositiveTime =>
      μ {s | 1 ≤ s.val ∧ s.val ≤ 2}) (bellmanRadialWeight_map_scale β y hy)
  rw [Measure.map_apply (bellmanRadialScale y hy).measurable hm,
    Measure.smul_apply, smul_eq_mul] at he
  exact he

/-- Squared Euclidean distance is positive on the actual punctured plane. -/
theorem bellmanPunctured_sq_pos (q : BellmanPuncturedPlane) :
    0 < q.val.1 ^ 2 + q.val.2 ^ 2 := by
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro h
  apply q.property
  have hx : q.val.1 = 0 := by nlinarith only [h, sq_nonneg q.val.2]
  have hv : q.val.2 = 0 := by nlinarith only [h, sq_nonneg q.val.1]
  exact Prod.ext hx hv

/-- A punctured compact set has a positive uniform squared-distance lower bound. -/
theorem bellmanPunctured_compact_lower_bound (K : Set BellmanPuncturedPlane)
    (hK : IsCompact K) : ∃ a : ℝ, 0 < a ∧ ∀ q ∈ K, a ≤ q.val.1 ^ 2 + q.val.2 ^ 2 := by
  by_cases hne : K.Nonempty
  · have hc : Continuous (fun q : BellmanPuncturedPlane => q.val.1 ^ 2 + q.val.2 ^ 2) := by
      fun_prop
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨_, bellmanPunctured_sq_pos q, fun z hz => hmin hz⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro q hq
    exact (hne ⟨q, hq⟩).elim

/-- Lebesgue measure pulled back to the punctured plane is finite on compact sets. -/
instance bellmanPuncturedVolume_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanPuncturedVolume := by
  apply IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
  exact MeasurableEmbedding.subtype_coe (isOpen_compl_singleton.measurableSet)

/-- The time-integrated fundamental measure is finite on punctured compact sets. -/
instance bellmanFundamentalMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanFundamentalMeasure where
  lt_top_of_isCompact K hK := by
    obtain ⟨a, ha, hbound⟩ := bellmanPunctured_compact_lower_bound K hK
    let C : ENNReal := ∫⁻ t : BellmanPositiveTime,
      ENNReal.ofReal (bellmanTimeMajorant a t.val) ∂bellmanPositiveTimeVolume
    have hC : C ≠ ⊤ := bellmanTimeMajorant_lintegral_ne_top a
    calc
      bellmanFundamentalMeasure K = ∫⁻ q in K, bellmanFundamentalDensity q
          ∂bellmanPuncturedVolume := withDensity_apply _ hK.measurableSet
      _ ≤ ∫⁻ _q in K, C ∂bellmanPuncturedVolume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
        exact bellmanFundamentalDensity_le_majorant a ha q (hbound q hq)
      _ = C * bellmanPuncturedVolume K := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top hC.lt_top hK.measure_lt_top

/-- Inner regularity follows from local finiteness on the locally compact punctured plane. -/
instance bellmanFundamentalMeasure_innerRegular :
    Measure.InnerRegular bellmanFundamentalMeasure := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  infer_instance

/-- Both source Radon requirements hold for the actual time-integrated measure. -/
theorem bellmanFundamentalMeasure_radon : IsBellmanRadon bellmanFundamentalMeasure :=
  ⟨inferInstance, inferInstance⟩
end

section
open MeasureTheory Set Filter
open scoped Topology
/-- The scalar time chart vanishes at the initial endpoint away from the pole. -/
theorem bellmanGaussianTimeChart_tendsto_zero (q : BellmanPuncturedPlane) :
    Tendsto (fun s => bellmanGaussianTimeChart s q.val) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let a := q.val.1 ^ 2 + q.val.2 ^ 2
  let C := 360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)
  have ha := bellmanPunctured_sq_pos q
  have hlim : Tendsto (fun s : ℝ => C * s ^ 4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_id.mono_left inf_le_left).pow 4) :
      Tendsto (fun s : ℝ => C * s ^ 4) (𝓝[>] 0) (𝓝 (C * 0 ^ 4)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (bellmanGaussianKernel_pos ⟨s, hs⟩ q.val).le
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs h1
    exact bellmanGaussianKernel_le_smallTime_four ⟨s, hs⟩ h1.le q.val a ha le_rfl

/-- The scalar time chart vanishes at infinite time. -/
theorem bellmanGaussianTimeChart_tendsto_atTop (q : ℝ × ℝ) :
    Tendsto (fun s => bellmanGaussianTimeChart s q) atTop (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ => Real.sqrt 3 / (2 * Real.pi) * s ^ (-2 : ℝ))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    exact (bellmanGaussianKernel_pos ⟨s, hs⟩ q).le
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hspos := hs
    calc
      bellmanGaussianTimeChart s q = bellmanGaussianKernel ⟨s, hspos⟩ q := rfl
      _ ≤ Real.sqrt 3 / (2 * Real.pi * s ^ 2) := bellmanGaussianKernel_le _ _
      _ = _ := by
        rw [Real.rpow_neg hspos.le, Real.rpow_two]
        ring

section
variable (q : BellmanPuncturedPlane)

/-- At the pole-free initial endpoint, the time chart is right-continuous. -/
theorem bellmanGaussianTimeChart_continuousWithinAt_zero :
    ContinuousWithinAt (fun s => bellmanGaussianTimeChart s q.val) (Ici 0) 0 := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  simpa [ContinuousWithinAt, bellmanGaussianTimeChart] using
    bellmanGaussianTimeChart_tendsto_zero q

/-- The time derivative is integrable for each punctured-plane point. -/
theorem integrable_bellmanGaussianTimeDerivative :
    Integrable (fun t : BellmanPositiveTime =>
      bellmanGaussianTimeCoefficient t.val q.val * bellmanGaussianKernel t q.val)
      bellmanPositiveTimeVolume := by
  have hm : Measurable (fun t : BellmanPositiveTime =>
      bellmanGaussianTimeCoefficient t.val q.val * bellmanGaussianKernel t q.val) := by
    unfold bellmanGaussianTimeCoefficient bellmanGaussianKernel bellmanGaussianExponent
    fun_prop
  refine ((integrable_bellmanDerivativeMajorant (q.val.1 ^ 2 + q.val.2 ^ 2)).const_mul
    (bellmanGaussianTimeWeight q.val)).mono' hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun t => bellmanGaussianTimeDerivative_le_majorant _
    (bellmanPunctured_sq_pos q) q.val le_rfl t

/-- The integrated time derivative of the Gaussian is zero away from its pole. -/
theorem integral_bellmanGaussianTimeDerivative_eq_zero :
    (∫ t : BellmanPositiveTime,
      bellmanGaussianTimeCoefficient t.val q.val * bellmanGaussianKernel t q.val
        ∂bellmanPositiveTimeVolume) = 0 := by
  let f' : ℝ → ℝ := fun s =>
    bellmanGaussianTimeCoefficient s q.val * bellmanGaussianTimeChart s q.val
  have he : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hi : IntegrableOn f' (Ioi 0) := by
    rw [IntegrableOn, ← map_bellmanPositiveTimeVolume_coe, he.integrable_map_iff]
    exact integrable_bellmanGaussianTimeDerivative q
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (bellmanGaussianTimeChart_continuousWithinAt_zero q)
    (fun s hs => hasDerivAt_bellmanGaussianTimeChart ⟨s, hs⟩ q.val) hi
    (bellmanGaussianTimeChart_tendsto_atTop q.val)
  rw [← map_bellmanPositiveTimeVolume_coe, he.integral_map] at h
  simpa [f', bellmanGaussianTimeChart, bellmanGaussianKernel,
    bellmanGaussianExponent] using h
end

end

end HypoellipticAleksandrov.KineticAleksandrov

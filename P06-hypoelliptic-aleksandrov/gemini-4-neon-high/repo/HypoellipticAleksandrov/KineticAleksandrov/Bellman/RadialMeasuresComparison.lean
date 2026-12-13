module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.FundamentalMeasureEndpoint
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDisintegrationLogFactorization
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.HomogeneousTestLift
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularEquationTestIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.MeasureDerivativePrimitive
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

section
open MeasureTheory Set
/-- Punctured Lebesgue measure is sigma-finite on its locally compact carrier. -/
instance bellmanPuncturedVolume_sigmaFinite : SigmaFinite bellmanPuncturedVolume := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  infer_instance

section
variable {f : ℝ × ℝ → ℝ}

/-- A compact test supported away from the origin remains compact on the punctured plane. -/
theorem bellman_test_compact_subtype (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ {q | q ≠ (0, 0)}) :
    HasCompactSupport (fun q : BellmanPuncturedPlane => f q.val) := by
  have hK : IsCompact ((Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) ⁻¹' tsupport f) := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hc
    intro q hq
    exact ⟨⟨q, hs hq⟩, rfl⟩
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset_preimage f continuous_subtype_val)

/-- Compactly supported continuous tests are integrable for the actual fundamental measure. -/
theorem bellman_integrable_fundamental_test (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ {q | q ≠ (0, 0)}) :
    Integrable (fun q : BellmanPuncturedPlane => f q.val) bellmanFundamentalMeasure :=
  (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (bellman_test_compact_subtype hc hs)

/-- Absolute spacetime integrability of the Gaussian against a compact punctured test. -/
theorem bellman_integrable_gaussian_test (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ {q | q ≠ (0, 0)}) :
    Integrable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
      bellmanGaussianKernel w.1 w.2.val * f w.2.val)
      (bellmanPositiveTimeVolume.prod bellmanPuncturedVolume) := by
  have hcp := bellman_test_compact_subtype hc hs
  obtain ⟨a, ha, hb⟩ := bellmanPunctured_compact_lower_bound _ hcp
  have hfi : Integrable (fun q : BellmanPuncturedPlane => |f q.val|)
      bellmanPuncturedVolume :=
    ((hf.comp continuous_subtype_val).integrable_of_hasCompactSupport hcp).abs
  have hm : Measurable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
      bellmanGaussianKernel w.1 w.2.val * f w.2.val) := by
    apply Continuous.measurable
    exact (continuous_bellmanGaussianKernel.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).mul
      (hf.comp (continuous_subtype_val.comp continuous_snd))
  refine ((integrable_bellmanTimeMajorant a).mul_prod hfi).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (bellmanGaussianKernel_pos w.1 w.2.val)]
  by_cases hq : w.2 ∈ tsupport (fun q : BellmanPuncturedPlane => f q.val)
  · exact mul_le_mul_of_nonneg_right
      (bellmanGaussianKernel_le_timeMajorant a ha w.2.val (hb _ hq) w.1) (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hq]

/-- Absolute spacetime integrability of the Gaussian time derivative against a compact test. -/
theorem bellman_integrable_gaussian_timeDerivative_test
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ {q | q ≠ (0, 0)}) :
    Integrable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
      (bellmanGaussianTimeCoefficient w.1.val w.2.val *
        bellmanGaussianKernel w.1 w.2.val) * f w.2.val)
      (bellmanPositiveTimeVolume.prod bellmanPuncturedVolume) := by
  have hcp := bellman_test_compact_subtype hc hs
  obtain ⟨a, ha, hb⟩ := bellmanPunctured_compact_lower_bound _ hcp
  have hweight : Continuous bellmanGaussianTimeWeight := by
    unfold bellmanGaussianTimeWeight
    fun_prop
  have hfi : Integrable (fun q : BellmanPuncturedPlane =>
      bellmanGaussianTimeWeight q.val * |f q.val|) bellmanPuncturedVolume :=
    ((hweight.comp continuous_subtype_val).mul (hf.comp continuous_subtype_val).abs)
      |>.integrable_of_hasCompactSupport hcp.abs.mul_left
  have hm : Measurable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
      (bellmanGaussianTimeCoefficient w.1.val w.2.val *
        bellmanGaussianKernel w.1 w.2.val) * f w.2.val) := by
    have hg : Measurable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
        bellmanGaussianKernel w.1 w.2.val) := (continuous_bellmanGaussianKernel.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).measurable
    apply Measurable.mul (Measurable.mul ?_ hg)
      (hf.measurable.comp (measurable_subtype_coe.comp measurable_snd))
    unfold bellmanGaussianTimeCoefficient
    fun_prop
  refine ((integrable_bellmanDerivativeMajorant a).mul_prod hfi).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs (f w.2.val)]
  by_cases hq : w.2 ∈ tsupport (fun q : BellmanPuncturedPlane => f q.val)
  · have h := mul_le_mul_of_nonneg_right
      (bellmanGaussianTimeDerivative_le_majorant a ha w.2.val (hb _ hq) w.1)
      (abs_nonneg (f w.2.val))
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  · simp [image_eq_zero_of_notMem_tsupport hq]

end

/-- The literal density's real value is the Bochner integral of the positive kernel. -/
theorem bellmanFundamentalDensity_toReal (q : BellmanPuncturedPlane) :
    (bellmanFundamentalDensity q).toReal =
      ∫ t, bellmanGaussianKernel t q.val ∂bellmanPositiveTimeVolume := by
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => (bellmanGaussianKernel_pos t q.val).le)
    (integrable_bellmanGaussianKernel_time q).aestronglyMeasurable).symm

section
variable {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ {q | q ≠ (0, 0)})
include hf hc hs

/-- Fundamental-measure integration is the time integral of the literal Gaussian pairing. -/
theorem bellmanFundamentalMeasure_integral_test :
    (∫ q : BellmanPuncturedPlane, f q.val ∂bellmanFundamentalMeasure) =
      ∫ t : BellmanPositiveTime, (∫ q : ℝ × ℝ, bellmanGaussianKernel t q * f q)
        ∂bellmanPositiveTimeVolume := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  rw [bellmanFundamentalMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_bellmanFundamentalDensity
    (ae_of_all _ fun q => (bellmanFundamentalDensity_ne_top q).lt_top)]
  simp only [smul_eq_mul, bellmanFundamentalDensity_toReal, ← integral_mul_const]
  rw [integral_integral_swap
    (f := fun q : BellmanPuncturedPlane => fun t : BellmanPositiveTime =>
      bellmanGaussianKernel t q.val * f q.val)
    (bellman_integrable_gaussian_test hf hc hs).swap]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [← map_bellmanPuncturedVolume_coe, he.integral_map]

/-- The Gaussian time derivative has zero total spacetime pairing with a punctured test. -/
theorem bellmanGaussianTimeDerivative_integral_test_eq_zero :
    (∫ t : BellmanPositiveTime, (∫ q : ℝ × ℝ,
      (bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q) * f q)
        ∂bellmanPositiveTimeVolume) = 0 := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  have heq (t : BellmanPositiveTime) :
      (∫ q : ℝ × ℝ, (bellmanGaussianTimeCoefficient t.val q *
        bellmanGaussianKernel t q) * f q) =
      ∫ q : BellmanPuncturedPlane, (bellmanGaussianTimeCoefficient t.val q.val *
        bellmanGaussianKernel t q.val) * f q.val ∂bellmanPuncturedVolume := by
    rw [← map_bellmanPuncturedVolume_coe, he.integral_map]
  simp_rw [heq]
  rw [integral_integral_swap (bellman_integrable_gaussian_timeDerivative_test hf hc hs)]
  simp only [integral_mul_const, integral_bellmanGaussianTimeDerivative_eq_zero,
    zero_mul, integral_zero]

end

/-- Ellipticity passes zero off-axis mass from the first measure to the second. -/
theorem bellman_axis_support_comparison (R : ℝ) (μ η : Measure BellmanPuncturedPlane)
    (hhi : η ≤ ENNReal.ofReal R • μ) (haxis : μ {q | q.val.1 ≠ 0} = 0) :
    η {q | q.val.1 ≠ 0} = 0 := by
  have he := hhi {q | q.val.1 ≠ 0}
  rw [Measure.smul_apply, smul_eq_mul, haxis, mul_zero] at he
  exact le_antisymm he bot_le

/-- A normal-factor test isolates the nonnegative velocity-weighted first measure on the axis. -/
theorem bellman_axis_velocity_test_zero (μ η : Measure BellmanPuncturedPlane)
    (hstationary : IsBellmanStationaryAdjointPair μ η)
    (haxisμ : μ {q | q.val.1 ≠ 0} = 0) (haxisη : η {q | q.val.1 ≠ 0} = 0)
    (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {q : ℝ × ℝ | q ≠ (0, 0)}) :
    (∫ q : BellmanPuncturedPlane, q.val.2 ^ 2 * χ q.val ∂μ) = 0 := by
  let g := fun q : ℝ × ℝ => q.2 * χ q
  let φ := fun q : ℝ × ℝ => q.1 * g q
  have hg := contDiff_snd.mul hχ
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_fst.mul hg
  have hcφ : HasCompactSupport φ := (hc.mul_left).mul_left
  have hsφ : tsupport φ ⊆ {q : ℝ × ℝ | q ≠ (0, 0)} :=
    tsupport_mul_subset_right.trans (tsupport_mul_subset_right.trans hs)
  have he := hstationary φ hφ hcφ hsφ
  have haμ : ∀ᵐ q ∂μ, q.val.1 = 0 := by simpa only [ae_iff] using haxisμ
  have haη : ∀ᵐ q ∂η, q.val.1 = 0 := by simpa only [ae_iff] using haxisη
  have h1 : (∫ q : BellmanPuncturedPlane,
      q.val.2 * fderiv ℝ φ q.val (1, 0) ∂μ) =
      ∫ q : BellmanPuncturedPlane, q.val.2 ^ 2 * χ q.val ∂μ := by
    apply integral_congr_ae
    filter_upwards [haμ] with q hq
    change q.val.2 * fderiv ℝ (fun z => z.1 * g z) q.val (1, 0) = _
    rw [bellman_position_mul_fderiv g hg, hq]
    dsimp [g]
    ring
  have h2 : (∫ q : BellmanPuncturedPlane,
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q.val (0, 1) ∂η) = 0 := by
    calc
      _ = ∫ _q : BellmanPuncturedPlane, (0 : ℝ) ∂η := by
        apply integral_congr_ae
        filter_upwards [haη] with q hq
        change fderiv ℝ (fun z => fderiv ℝ (fun w => w.1 * g w) z (0, 1))
          q.val (0, 1) = 0
        rw [bellman_position_mul_second_velocity g hg, hq, zero_mul]
      _ = 0 := integral_zero _ _
  rw [h1, h2, add_zero] at he
  exact he
end

section
open MeasureTheory Set Filter
open scoped Topology
/-- Axis-supported stationarity and ellipticity force both measures to vanish on the punctured
plane. -/
theorem stationary_axis_pair_eq_zero (R : ℝ) (_hR : 1 ≤ R)
    (μ η : Measure BellmanPuncturedPlane) (hμ : IsBellmanRadon μ) (_hη : IsBellmanRadon η)
    (_hlo : μ ≤ η) (hhi : η ≤ ENNReal.ofReal R • μ)
    (heq : IsBellmanStationaryAdjointPair μ η)
    (haxis : μ {q | q.val.1 ≠ 0} = 0) : μ = 0 ∧ η = 0 := by
  let : IsFiniteMeasureOnCompacts μ := hμ.1
  let : Measure.InnerRegular μ := hμ.2
  have hηaxis := bellman_axis_support_comparison R μ η hhi haxis
  have hzero : μ = 0 := by
    apply Measure.support_eq_empty_iff.mp
    rw [eq_empty_iff_forall_notMem]
    intro q
    by_cases hqx : q.val.1 = 0
    · have hqv : q.val.2 ≠ 0 := by
        intro hv
        apply q.property
        exact Prod.ext hqx hv
      have ho : IsOpen {p : ℝ × ℝ | p ≠ (0, 0)} := isClosed_singleton.isOpen_compl
      obtain ⟨χ, hsχ, hcχ, hχ, hrχ, hχq⟩ :=
        exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (ho.mem_nhds q.property)
      let w := fun p : ℝ × ℝ => p.2 ^ 2 * χ p
      have hw : Continuous w := (continuous_snd.pow 2).mul hχ.continuous
      have hcw : HasCompactSupport w := hcχ.mul_left
      have hsw : tsupport w ⊆ {p : ℝ × ℝ | p ≠ (0, 0)} :=
        tsupport_mul_subset_right.trans hsχ
      have hcwP :=
        bellman_test_compact_subtype hcw hsw
      have hi : Integrable (fun p : BellmanPuncturedPlane => w p.val) μ :=
        (hw.comp continuous_subtype_val).integrable_of_hasCompactSupport hcwP
      have hn : ∀ᵐ p : BellmanPuncturedPlane ∂μ, 0 ≤ w p.val := by
        apply ae_of_all
        intro p
        exact mul_nonneg (sq_nonneg p.val.2) (hrχ ⟨p.val, rfl⟩).1
      have hz :=
        bellman_axis_velocity_test_zero μ η heq haxis hηaxis χ hχ hcχ hsχ
      have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
      let U : Set BellmanPuncturedPlane := {p | w p.val ≠ 0}
      have hU : IsOpen U := isOpen_ne_fun (hw.comp continuous_subtype_val) continuous_const
      have hqU : q ∈ U := by
        change q.val.2 ^ 2 * χ q.val ≠ 0
        rw [hχq, mul_one]
        exact pow_ne_zero 2 hqv
      have hμU : μ U = 0 := by
        have ha' := ha
        exact ae_iff.mp ha'
      exact Measure.notMem_support_iff_exists.mpr ⟨U, hU.mem_nhds hqU, hμU⟩
    · have ho : IsOpen {p : BellmanPuncturedPlane | p.val.1 ≠ 0} :=
        isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const
      exact Measure.notMem_support_iff_exists.mpr
        ⟨{p | p.val.1 ≠ 0}, ho.mem_nhds hqx, haxis⟩
  refine ⟨hzero, le_antisymm ?_ bot_le⟩
  simpa only [hzero, smul_zero] using hhi
end

section
open MeasureTheory
section
variable {f g : ℝ × ℝ → ℝ}

/-- A continuous factor times a continuous compactly supported test is integrable. -/
theorem bellman_integrable_mul_test
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun q => f q * g q) :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left

/-- Integration by parts for smooth functions with a compactly supported right factor. -/
theorem bellman_integral_mul_direction
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (v : ℝ × ℝ) :
    (∫ q, f q * fderiv ℝ g q v) = -(∫ q, fderiv ℝ f q v * g q) := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact bellman_integrable_mul_test (bellman_contDiff_direction hf v).continuous
      hg.continuous hc
  · exact bellman_integrable_mul_test hf.continuous
      (bellman_contDiff_direction hg v).continuous (hc.fderiv_apply ℝ v)
  · exact bellman_integrable_mul_test hf.continuous hg.continuous hc
  · exact fun q _ => hf.differentiable (by simp) q
  · exact fun q _ => hg.differentiable (by simp) q

end

/-- Spatial transfer of the Kolmogorov generator from the test to the Gaussian. -/
theorem bellmanGaussianKernel_integral_generator (t : BellmanPositiveTime)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∫ q, bellmanGaussianKernel t q *
      (q.2 * fderiv ℝ φ q (1, 0) +
        fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q (0, 1))) =
    ∫ q, (-q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) +
      fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1)) *
        φ q := by
  have hk := contDiff_bellmanGaussianKernel t
  have hvφ : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.2 * φ q) :=
    contDiff_snd.mul hφ
  have hd (q : ℝ × ℝ) : fderiv ℝ (fun z : ℝ × ℝ => z.2 * φ z) q (1, 0) =
      q.2 * fderiv ℝ φ q (1, 0) := by
    rw [fderiv_fun_mul differentiableAt_snd (hφ.differentiable (by simp) q)]
    simp [fderiv_snd]
  have hx := bellman_integral_mul_direction hk hvφ hc.mul_left (1, 0)
  simp only [hd] at hx
  have hv := bellman_integral_mul_direction hk (bellman_contDiff_direction hφ (0, 1))
    (hc.fderiv_apply ℝ (0, 1)) (0, 1)
  have hv2 := bellman_integral_mul_direction (bellman_contDiff_direction hk (0, 1)) hφ
    hc (0, 1)
  rw [hv2, neg_neg] at hv
  have hiX : Integrable (fun q => bellmanGaussianKernel t q *
      (q.2 * fderiv ℝ φ q (1, 0))) :=
    bellman_integrable_mul_test hk.continuous
      (continuous_snd.mul (bellman_contDiff_direction hφ (1, 0)).continuous)
      (hc.fderiv_apply ℝ (1, 0)).mul_left
  have hiV : Integrable (fun q => bellmanGaussianKernel t q *
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q (0, 1)) :=
    bellman_integrable_mul_test hk.continuous
      (bellman_contDiff_direction (bellman_contDiff_direction hφ (0, 1)) (0, 1)).continuous
      ((hc.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1))
  have hjX : Integrable (fun q => -q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) *
      φ q) := bellman_integrable_mul_test
        (continuous_snd.neg.mul (bellman_contDiff_direction hk (1, 0)).continuous)
        hφ.continuous hc
  have hjV : Integrable (fun q =>
      fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1) * φ q) :=
    bellman_integrable_mul_test
      (bellman_contDiff_direction (bellman_contDiff_direction hk (0, 1)) (0, 1)).continuous
      hφ.continuous hc
  simp only [mul_add, add_mul]
  rw [integral_add hiX hiV, integral_add hjX hjV, hx, hv]
  congr 1
  rw [← integral_neg]
  congr 1
  funext q
  ring
end

section
open MeasureTheory Set
/-- The actual fundamental measure solves the stationary adjoint identity on punctured tests. -/
theorem bellmanFundamentalMeasure_stationary :
    IsBellmanStationaryAdjointPair bellmanFundamentalMeasure bellmanFundamentalMeasure := by
  intro φ hφ hc hs
  let fx : ℝ × ℝ → ℝ := fun q => q.2 * fderiv ℝ φ q (1, 0)
  let fv : ℝ × ℝ → ℝ := fun q =>
    fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q (0, 1)
  have hcx : HasCompactSupport fx := (hc.fderiv_apply ℝ (1, 0)).mul_left
  have hcv : HasCompactSupport fv :=
    (hc.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1)
  have hx : Continuous fx := continuous_snd.mul
    (bellman_contDiff_direction hφ (1, 0)).continuous
  have hv : Continuous fv :=
    (bellman_contDiff_direction (bellman_contDiff_direction hφ (0, 1)) (0, 1)).continuous
  have hsx : tsupport fx ⊆ {q | q ≠ (0, 0)} :=
    tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hs)
  have hsv : tsupport fv ⊆ {q | q ≠ (0, 0)} :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hs)
  have hiX := bellman_integrable_fundamental_test hx hcx hsx
  have hiV := bellman_integrable_fundamental_test hv hcv hsv
  change (∫ q, fx q.val ∂bellmanFundamentalMeasure) +
    (∫ q, fv q.val ∂bellmanFundamentalMeasure) = 0
  rw [← integral_add hiX hiV]
  rw [bellmanFundamentalMeasure_integral_test (f := fun q => fx q + fv q) (hx.add hv) (hcx.add hcv)
    ((tsupport_add fx fv).trans (union_subset hsx hsv))]
  have heq (t : BellmanPositiveTime) (q : ℝ × ℝ) :
      -q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) +
        fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1) =
      bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q := by
    rw [bellmanGaussianKernel_fderiv_position, bellmanGaussianKernel_fderiv_velocity_twice]
    dsimp [bellmanGaussianTimeCoefficient]
    field_simp [ne_of_gt t.property]
    ring
  change (∫ t : BellmanPositiveTime, (∫ q : ℝ × ℝ, bellmanGaussianKernel t q *
    (q.2 * fderiv ℝ φ q (1, 0) +
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q (0, 1)))
    ∂bellmanPositiveTimeVolume) = 0
  simp_rw [bellmanGaussianKernel_integral_generator _ φ hφ hc, heq]
  exact bellmanGaussianTimeDerivative_integral_test_eq_zero hφ.continuous hc hs

/-- The explicit Gaussian fundamental measure supplies the degree-two witness at every ratio. -/
theorem two_mem_bellmanAdmissibleDegrees (R : ℝ) (hR : 1 ≤ R) :
    (2 : ℝ) ∈ bellmanAdmissibleDegrees R := by
  rw [mem_bellmanAdmissibleDegrees_iff]
  refine ⟨bellmanFundamentalMeasure, bellmanFundamentalMeasure,
    bellmanFundamentalMeasure_radon, bellmanFundamentalMeasure_radon,
    Or.inl bellmanFundamentalMeasure_ne_zero, ?_, ?_,
    bellmanFundamentalMeasure_stationary, bellmanFundamentalMeasure_densityDegree,
    bellmanFundamentalMeasure_densityDegree⟩
  · simp
  · calc
      bellmanFundamentalMeasure = (1 : ENNReal) • bellmanFundamentalMeasure := by simp
      _ ≤ ENNReal.ofReal R • bellmanFundamentalMeasure := by
        gcongr
        simpa using ENNReal.ofReal_le_ofReal hR

/-- Radial substitution gives the required function degree of the actual test integral. -/
theorem bellman_lift_scaling (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (s : ℝ) (hs : 0 < s) (q : ℝ × ℝ) :
    lift alpha zeta (bellmanPlaneDilation s q) = s ^ alpha * lift alpha zeta q := by
  let F : BellmanPositiveTime → ℝ := fun r =>
    r.val ^ (-1 - alpha) * zeta (bellmanPlaneDilation r.val q)
  have he (r : BellmanPositiveTime) :
      F (bellmanRadialScale s hs r) = s ^ (-1 - alpha) *
        (r.val ^ (-1 - alpha) *
          zeta (bellmanPlaneDilation r.val (bellmanPlaneDilation s q))) := by
    dsimp [F, bellmanRadialScale]
    rw [Real.mul_rpow hs.le r.property.le, bellmanPlaneDilation_comp, mul_comm r.val s]
    ring
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hs (-1 - alpha)).ne'
  calc
    s ^ (-1 - alpha) * lift alpha zeta (bellmanPlaneDilation s q) =
        ∫ r, F (bellmanRadialScale s hs r) ∂bellmanPositiveTimeVolume := by
      simp_rw [he]
      rw [integral_const_mul]
      rfl
    _ = s⁻¹ * lift alpha zeta q := by
      rw [← (bellmanRadialScale s hs).measurableEmbedding.integral_map,
        map_bellmanPositiveTimeVolume_radialScale, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]
      rfl
    _ = s ^ (-1 - alpha) * (s ^ alpha * lift alpha zeta q) := by
      rw [← mul_assoc, ← Real.rpow_add hs]
      have ha : -1 - alpha + alpha = (-1 : ℝ) := by ring
      rw [ha, Real.rpow_neg_one]
end

section
open Set
/-- The actual radial integral is C² homogeneous with the required operator scaling. -/
theorem bellman_test_lift (alpha : ℝ) (_ha : 0 < alpha) (_ha1 : alpha < 1)
    (zeta : (ℝ × ℝ) → ℝ) (hz : ContDiffOn ℝ 2 zeta bellmanPuncturedSet)
    (hc : HasCompactSupport zeta) (hs : tsupport zeta ⊆ bellmanPuncturedSet) :
    IsBellmanHomogeneous alpha (lift alpha zeta) ∧
      ∀ r : ℝ, 0 < r → ∀ q ∈ bellmanPuncturedSet, ∀ b : ℝ,
        bellmanOperator b (fun z => zeta (bellmanPlaneDilation r z)) q =
          r ^ 2 * bellmanOperator b zeta (bellmanPlaneDilation r q) := by
  refine ⟨⟨bellman_lift_contDiffOn alpha zeta hz hc hs, ?_⟩, ?_⟩
  · intro r hr q _
    exact bellman_lift_scaling alpha zeta r hr q
  · intro r hr q hq b
    exact bellmanOperator_comp_dilation r hr zeta hz q hq b
end

section
open MeasureTheory Set
section
variable {lam Lam : ℝ} (w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam))
include w

/-- Positive radial dilation of a unit-gauge point stays away from the origin. -/
theorem sphereRadialPoint_ne_zero :
    bellmanPlaneDilation w.1.val w.2.1.val ≠ (0, 0) :=
  bellmanPlaneDilation_ne_zero w.1.val w.1.property w.2.1.val w.2.1.ne_zero

/-- The radial projection uses the source's anisotropic dilation. -/
def sphereRadialPoint :
    BellmanPuncturedPlane :=
  ⟨bellmanPlaneDilation w.1.val w.2.1.val, sphereRadialPoint_ne_zero w⟩

end

/-- The radial weight has exponent one minus the homogeneous function degree. -/
def bellmanRadiusWeight (alpha : ℝ) : BellmanPositiveTime → ENNReal :=
  fun r => ENNReal.ofReal (r.val ^ (1 - alpha))

/-- The source's weighted positive radial volume. -/
def bellmanRadiusMeasure (alpha : ℝ) : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (bellmanRadiusWeight alpha)

section
variable {lam Lam : ℝ} (alpha : ℝ) (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam))
include alpha pi

/-- The first radial adjoint measure is the actual radial pushforward. -/
def radialMu :
    Measure BellmanPuncturedPlane :=
  Measure.map sphereRadialPoint ((bellmanRadiusMeasure alpha).prod pi)

/-- The second radial adjoint measure includes the actual diffusion coefficient density. -/
def radialEta :
    Measure BellmanPuncturedPlane :=
  Measure.map sphereRadialPoint (((bellmanRadiusMeasure alpha).prod pi).withDensity
    (fun w => ENNReal.ofReal w.2.2.val))

end

/-- The radial projection is continuous on its actual product carrier. -/
theorem continuous_sphereRadialPoint (lam Lam : ℝ) :
    Continuous (sphereRadialPoint (lam := lam) (Lam := Lam)) := by
  apply Continuous.subtype_mk
  unfold bellmanPlaneDilation
  fun_prop

/-- The radius coordinate is exactly the gauge of the projected point. -/
theorem sphereRadialPoint_gauge {lam Lam : ℝ}
    (w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam)) :
    bellmanGauge (sphereRadialPoint w).val = w.1.val := by
  rw [sphereRadialPoint, bellmanGauge_dilation _ w.1.property, w.2.1.property, mul_one]

/-- The radial weight is a measurable function on strictly positive radii. -/
theorem measurable_bellmanRadiusWeight (alpha : ℝ) :
    Measurable (bellmanRadiusWeight alpha) := by
  unfold bellmanRadiusWeight
  exact (ENNReal.continuous_ofReal.comp
    (continuous_subtype_val.rpow_const (fun r => Or.inl r.property.ne'))).measurable

/-- Continuous radial weights are finite on every compact subset of positive radii. -/
instance bellmanRadiusMeasure_finiteOnCompacts (alpha : ℝ) :
    IsFiniteMeasureOnCompacts (bellmanRadiusMeasure alpha) := by
  have hf : Continuous (fun r : BellmanPositiveTime => r.val ^ (1 - alpha)) :=
    continuous_subtype_val.rpow_const (fun r => Or.inl r.property.ne')
  exact bellman_withDensity_finiteOnCompacts bellmanPositiveTimeVolume _ hf

/-- Positive radial weighted volume is sigma finite on the open radius carrier. -/
instance bellmanRadiusMeasure_sigmaFinite (alpha : ℝ) :
    SigmaFinite (bellmanRadiusMeasure alpha) := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- On the punctured plane the gauge is a continuous positive radius coordinate. -/
def bellmanGaugeRadius (q : BellmanPuncturedPlane) : BellmanPositiveTime :=
  ⟨bellmanGauge q.val, bellmanGauge_pos q.val q.property⟩

/-- The positive gauge radius is continuous. -/
theorem continuous_bellmanGaugeRadius : Continuous bellmanGaugeRadius :=
  (bellmanGauge_continuous.comp continuous_subtype_val).subtype_mk _

/-- The source radial projection is proper because its radius is recovered by the gauge. -/
theorem isProperMap_sphereRadialPoint (lam Lam : ℝ) :
    IsProperMap (sphereRadialPoint (lam := lam) (Lam := Lam)) := by
  apply isProperMap_of_comp_of_t2 (continuous_sphereRadialPoint lam Lam)
    continuous_bellmanGaugeRadius
  have he : bellmanGaugeRadius ∘ (sphereRadialPoint (lam := lam) (Lam := Lam)) =
      Prod.fst := by
    funext w
    exact Subtype.ext (sphereRadialPoint_gauge w)
  rw [he]
  exact isProperMap_fst_of_compactSpace

/-- A proper continuous map preserves finite mass on compact subsets. -/
theorem bellman_proper_map_finiteOnCompacts {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    [BorelSpace A] [BorelSpace B] [T2Space B]
    (f : A → B) (hf : IsProperMap f) (mu : Measure A)
    [IsFiniteMeasureOnCompacts mu] : IsFiniteMeasureOnCompacts (Measure.map f mu) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top

/-- The first radial measure is finite on compact subsets of the punctured plane. -/
instance radialMu_finiteOnCompacts {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsFiniteMeasureOnCompacts (radialMu alpha pi) :=
  bellman_proper_map_finiteOnCompacts _ (isProperMap_sphereRadialPoint lam Lam) _

/-- The coefficient-weighted product is finite on compact subsets before projection. -/
theorem bellmanRadialEtaProduct_finiteOnCompacts {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsFiniteMeasureOnCompacts (((bellmanRadiusMeasure alpha).prod pi).withDensity
      (fun w => ENNReal.ofReal w.2.2.val)) := by
  have hf : Continuous (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => w.2.2.val) := by fun_prop
  exact bellman_withDensity_finiteOnCompacts ((bellmanRadiusMeasure alpha).prod pi) _ hf

/-- The second radial measure is finite on compact subsets of the punctured plane. -/
instance radialEta_finiteOnCompacts {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsFiniteMeasureOnCompacts (radialEta alpha pi) := by
  let := bellmanRadialEtaProduct_finiteOnCompacts alpha pi
  exact bellman_proper_map_finiteOnCompacts _ (isProperMap_sphereRadialPoint lam Lam) _

section
variable {lam Lam : ℝ} (alpha : ℝ) (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam))

/-- Both radial measures have the required Radon regularity on the actual punctured carrier. -/
theorem radial_bellman_measures_radon [IsFiniteMeasure pi] :
    IsBellmanRadon (radialMu alpha pi) ∧ IsBellmanRadon (radialEta alpha pi) := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩

/-- The coefficient interval bounds the two radial measures with the same ellipticity constants. -/
theorem radial_bellman_measures_comparison :
    ENNReal.ofReal lam • radialMu alpha pi ≤ radialEta alpha pi ∧
      radialEta alpha pi ≤ ENNReal.ofReal Lam • radialMu alpha pi := by
  let mu := (bellmanRadiusMeasure alpha).prod pi
  have hlo : ENNReal.ofReal lam • mu ≤
      mu.withDensity (fun w => ENNReal.ofReal w.2.2.val) := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall
      (fun w => ENNReal.ofReal_le_ofReal w.2.2.property.1))
  have hhi : mu.withDensity (fun w => ENNReal.ofReal w.2.2.val) ≤
      ENNReal.ofReal Lam • mu := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall
      (fun w => ENNReal.ofReal_le_ofReal w.2.2.property.2))
  have hf := (continuous_sphereRadialPoint lam Lam).measurable
  have hl := Measure.map_mono hlo hf
  have hh := Measure.map_mono hhi hf
  rw [Measure.map_smul _ hf.aemeasurable] at hl hh
  exact ⟨hl, hh⟩
end

end

end HypoellipticAleksandrov.KineticAleksandrov

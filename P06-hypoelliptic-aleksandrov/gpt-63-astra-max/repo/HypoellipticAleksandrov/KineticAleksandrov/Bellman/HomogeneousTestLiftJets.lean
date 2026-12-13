module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AnnularNormalization
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # Directional chain rules for the literal Bellman dilation -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set Filter Topology

/-- The anisotropic dilation is a genuine continuous linear map of the plane. -/
def bellmanDilationLinear (r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (r ^ 3 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The position chain rule has the anisotropic cubic factor. -/
theorem bellmanDx_comp_dilation r phi q
    (hphi : DifferentiableAt ℝ phi (bellmanPlaneDilation r q)) :
    bellmanDx (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 3 * bellmanDx phi (bellmanPlaneDilation r q) := by
  have hf := hphi.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt
  change HasFDerivAt (fun z => phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDx, hf.fderiv]
  simp [bellmanDilationLinear]
  have he : (r ^ 3, (0 : ℝ)) = r ^ 3 • ((1 : ℝ), (0 : ℝ)) := by simp
  rw [he, map_smul]
  rfl

/-- The velocity chain rule has the linear radial factor. -/
theorem bellmanDv_comp_dilation r phi q
    (hphi : DifferentiableAt ℝ phi (bellmanPlaneDilation r q)) :
    bellmanDv (fun z => phi (bellmanPlaneDilation r z)) q =
      r * bellmanDv phi (bellmanPlaneDilation r q) := by
  have hf := hphi.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt
  change HasFDerivAt (fun z => phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDv, hf.fderiv]
  simp [bellmanDilationLinear]
  have he : ((0 : ℝ), r) = r • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [he, map_smul]
  rfl

/-- The second velocity chain rule has the quadratic radial factor. -/
theorem bellmanDvv_comp_dilation r (hr : 0 < r)
    phi (hp : ContDiffOn ℝ 2 phi bellmanPuncturedSet)
    q (hq : q ∈ bellmanPuncturedSet) :
    bellmanDvv (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 2 * bellmanDvv phi (bellmanPlaneDilation r q) := by
  have hmap z hz :=
    bellmanPlaneDilation_ne_zero r hr z hz
  have hd z hz :=
    ((hp _ (hmap z hz)).contDiffAt
      (bellmanPuncturedSet_isOpen.mem_nhds (hmap z hz))).differentiableAt (by norm_num)
  have hvd : DifferentiableAt ℝ (bellmanDv phi) (bellmanPlaneDilation r q) :=
    ((((hp.fderiv_of_isOpen bellmanPuncturedSet_isOpen (m := 1) (by norm_num)).clm_apply
      contDiffOn_const) _ (hmap q hq)).contDiffAt
      (bellmanPuncturedSet_isOpen.mem_nhds (hmap q hq))).differentiableAt (by norm_num)
  have he : bellmanDv (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q]
      fun z => r * bellmanDv phi (bellmanPlaneDilation r z) := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
    exact bellmanDv_comp_dilation r phi z (hd z hz)
  have hf := (hvd.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt).const_mul r
  change HasFDerivAt (fun z => r * bellmanDv phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDvv, he.fderiv_eq, hf.fderiv]
  simp [bellmanDilationLinear]
  have he0 : ((0 : ℝ), r) = r • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [he0, map_smul]
  change r * (r * bellmanDvv phi (bellmanPlaneDilation r q)) = _
  ring

/-- Both terms in the Bellman operator acquire the same quadratic factor under dilation. -/
theorem bellmanOperator_comp_dilation r (hr : 0 < r)
    phi (hp : ContDiffOn ℝ 2 phi bellmanPuncturedSet)
    q (hq : q ∈ bellmanPuncturedSet) b :
    bellmanOperator b (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 2 * bellmanOperator b phi (bellmanPlaneDilation r q) := by
  have hmap := bellmanPlaneDilation_ne_zero r hr q hq
  rw [bellmanOperator, bellmanDx_comp_dilation r phi q (((hp _ hmap).contDiffAt
    (bellmanPuncturedSet_isOpen.mem_nhds hmap)).differentiableAt (by norm_num)),
    bellmanDvv_comp_dilation r hr phi hp q hq, bellmanOperator]
  simp [bellmanPlaneDilation]
  ring

open MeasureTheory

/-! # The literal radial integral lifting compact tests to homogeneous functions -/

/-- The test lift is the actual positive-radius integral with degree minus one minus alpha. -/
def lift (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ r : BellmanPositiveTime, r.val ^ (-1 - alpha) *
    zeta (bellmanPlaneDilation r.val q) ∂bellmanPositiveTimeVolume

/-- Regularity extends across the zero neighborhood of any test supported away from zero. -/
theorem bellman_compact_test_contDiff_order n (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiffOn ℝ n zeta bellmanPuncturedSet)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) : ContDiff ℝ n zeta := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ bellmanPuncturedSet
  · exact (hz q hq).contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)
  · exact contDiffAt_const.congr_of_eventuallyEq (by
      filter_upwards [(isClosed_tsupport zeta).isOpen_compl.mem_nhds (fun ht => hq (hs ht))] with x hx
      exact image_eq_zero_of_notMem_tsupport hx)

/-! # Uniform positive radial windows for compact tests away from the origin -/

section
variable (zeta : (ℝ × ℝ) → ℝ) (hc : HasCompactSupport zeta)
  (hs : tsupport zeta ⊆ bellmanPuncturedSet)
include hc hs

/-- A compact test away from zero has a positive lower and finite upper gauge bound. -/
theorem bellman_compact_test_gauge_bounds :
    ∃ a b, 0 < a ∧ a ≤ b ∧ ∀ q ∈ tsupport zeta,
      a ≤ bellmanGauge q ∧ bellmanGauge q ≤ b := by
  by_cases hn : (tsupport zeta).Nonempty
  · obtain ⟨q0, hq0, hlo⟩ := hc.exists_isMinOn hn bellmanGauge_continuous.continuousOn
    obtain ⟨q1, hq1, hhi⟩ := hc.exists_isMaxOn hn bellmanGauge_continuous.continuousOn
    exact ⟨bellmanGauge q0, bellmanGauge q1, bellmanGauge_pos q0 (hs hq0),
      hhi hq0, fun q hq => ⟨hlo hq, hhi hq⟩⟩
  · exact ⟨1, 1, by norm_num, le_rfl, fun q hq => (hn ⟨q, hq⟩).elim⟩

/-- Each punctured spatial point has a neighborhood sharing one compact positive radial window. -/
theorem bellman_compact_test_local_radius_window
    q (hq : q ∈ bellmanPuncturedSet) :
    ∃ U, IsOpen U ∧ q ∈ U ∧ U ⊆ bellmanPuncturedSet ∧
      ∃ a b, 0 < a ∧ a ≤ b ∧
        ∀ x ∈ U, ∀ r : BellmanPositiveTime,
          bellmanPlaneDilation r.val x ∈ tsupport zeta → r.val ∈ Icc a b := by
  obtain ⟨a0, b0, ha0, hab0, hbounds⟩ := bellman_compact_test_gauge_bounds zeta hc hs
  have hg := bellmanGauge_pos q hq
  refine ⟨({x : ℝ × ℝ | bellmanGauge q / 2 < bellmanGauge x ∧
    bellmanGauge x < 2 * bellmanGauge q}), (isOpen_lt continuous_const bellmanGauge_continuous).inter
    (isOpen_lt bellmanGauge_continuous continuous_const), ⟨half_lt_self hg, by linarith⟩, by
    intro x hx hz
    have hh := hx.1
    have hzero : bellmanGauge (0, 0) = 0 := by
      norm_num [bellmanGauge, bellmanGaugePower]
    rw [hz, hzero] at hh
    linarith, a0 / (2 * bellmanGauge q),
    2 * b0 / bellmanGauge q, div_pos ha0 (by positivity), ?_, ?_⟩
  · bound
  · intro x hx r hr
    obtain ⟨hlo, hhi⟩ := hbounds _ hr
    rw [bellmanGauge_dilation _ r.property] at hlo hhi
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_pos r.property (sub_pos.mpr hx.2)]
    · apply (le_div_iff₀ hg).mpr
      nlinarith [mul_pos r.property (sub_pos.mpr hx.1)]

end

/-! # Compact positive-radius windows and their literal integral restrictions -/

/-- A closed interval of positive radii is compact on the source radial subtype. -/
theorem bellmanRadiusWindow_isCompact a b (ha : 0 < a) :
    IsCompact {r : BellmanPositiveTime | r.val ∈ Icc a b} := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : (Subtype.val : BellmanPositiveTime → ℝ) '' {r | r.val ∈ Icc a b} =
      Icc a b := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hr
      exact ⟨⟨r, lt_of_lt_of_le ha hr.1⟩, hr, rfl⟩
  rw [he]
  exact isCompact_Icc

/-- Restricting a test to a compact radial window is exactly a subtype integral. -/
theorem bellman_integral_compact_radius_subtype {F} [NormedAddCommGroup F]
    [NormedSpace ℝ F] K (hK : IsCompact K)
    (f : BellmanPositiveTime → F) (hf : ∀ r, r ∉ K → f r = 0) :
    (∫ r, f r ∂bellmanPositiveTimeVolume) =
      ∫ r : K, f r.val ∂Measure.comap Subtype.val bellmanPositiveTimeVolume := by
  rw [← (MeasurableEmbedding.subtype_coe hK.measurableSet).integral_map,
    map_comap_subtype_coe hK.measurableSet]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

/-- Pullback radial volume is finite on a compact radius window. -/
theorem bellman_radius_window_volume_finite K
    (hK : IsCompact K) :
    IsFiniteMeasure (Measure.comap (Subtype.val : K → BellmanPositiveTime)
      bellmanPositiveTimeVolume) := by
  have hm : IsFiniteMeasure (bellmanPositiveTimeVolume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  let := hm
  have he : Measure.comap (Subtype.val : K → BellmanPositiveTime)
      bellmanPositiveTimeVolume = Measure.comap Subtype.val
      (bellmanPositiveTimeVolume.restrict K) := by
    apply (MeasurableEmbedding.subtype_coe hK.measurableSet).map_injective
    rw [map_comap_subtype_coe hK.measurableSet,
      map_comap_subtype_coe hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_self]
  rw [he]
  infer_instance

open scoped Topology

/-! # Exact degrees of the homogeneous Bellman jets -/

section
variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
  {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet)
include h hr hq

/-- Homogeneity is an equality on a neighborhood of every punctured point. -/
theorem IsBellmanHomogeneous.eventually_scaling :
    (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q] fun z => r ^ alpha * phi z := by
  filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
  exact h.2 r hr z hz

/-- The first position jet has homogeneous degree alpha minus three. -/
theorem IsBellmanHomogeneous.dx_scaling :
    bellmanDx phi (bellmanPlaneDilation r q) = r ^ (alpha - 3) * bellmanDx phi q := by
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
    (h.eventually_scaling hr hq).fderiv_eq
  change bellmanDx (fun z => phi (bellmanPlaneDilation r z)) q =
    (fderiv ℝ (r ^ alpha • phi) q) (1, 0) at hh
  rw [bellmanDx_comp_dilation r phi q ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds
    (bellmanPlaneDilation_ne_zero r hr q hq))).differentiableAt (by norm_num))] at hh
  rw [fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ (pow_ne_zero 3 hr.ne')
  calc
    r ^ 3 * bellmanDx phi (bellmanPlaneDilation r q) =
        r ^ alpha * bellmanDx phi q := hh
    _ = r ^ 3 * (r ^ (alpha - 3) * bellmanDx phi q) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      ring

/-- The first velocity jet has homogeneous degree alpha minus one. -/
theorem IsBellmanHomogeneous.dv_scaling :
    bellmanDv phi (bellmanPlaneDilation r q) = r ^ (alpha - 1) * bellmanDv phi q := by
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
    (h.eventually_scaling hr hq).fderiv_eq
  change bellmanDv (fun z => phi (bellmanPlaneDilation r z)) q =
    (fderiv ℝ (r ^ alpha • phi) q) (0, 1) at hh
  rw [bellmanDv_comp_dilation r phi q ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds
    (bellmanPlaneDilation_ne_zero r hr q hq))).differentiableAt (by norm_num))] at hh
  rw [fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ hr.ne'
  calc
    r * bellmanDv phi (bellmanPlaneDilation r q) = r ^ alpha * bellmanDv phi q := hh
    _ = r * (r ^ (alpha - 1) * bellmanDv phi q) := by
      have he : r * r ^ (alpha - 1) = r ^ alpha := by
        calc
          r * r ^ (alpha - 1) = r ^ (1 : ℝ) * r ^ (alpha - 1) := by
            simp
          _ = r ^ (1 + (alpha - 1)) := (Real.rpow_add hr _ _).symm
          _ = r ^ alpha := by congr 1; ring
      rw [← mul_assoc, he]

/-- The second velocity jet has homogeneous degree alpha minus two. -/
theorem IsBellmanHomogeneous.dvv_scaling :
    bellmanDvv phi (bellmanPlaneDilation r q) = r ^ (alpha - 2) * bellmanDvv phi q := by
  have he : bellmanDv (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q]
      (r ^ alpha) • bellmanDv phi := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
    have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
      (h.eventually_scaling hr hz).fderiv_eq
    change _ =
      (fderiv ℝ (r ^ alpha • phi) z) (0, 1) at hh
    rw [fderiv_const_smul_field] at hh
    exact hh
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) he.fderiv_eq
  change bellmanDvv (fun z => phi (bellmanPlaneDilation r z)) q = _ at hh
  rw [bellmanDvv_comp_dilation r hr phi h.1 q hq, fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  calc
    r ^ 2 * bellmanDvv phi (bellmanPlaneDilation r q) =
        r ^ alpha * bellmanDvv phi q := hh
    _ = r ^ 2 * (r ^ (alpha - 2) * bellmanDvv phi q) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      ring

end

/-! # Pointwise anisotropic bounds from the actual homogeneous sphere -/

/-- Normalize a punctured point on the literal kinetic unit sphere. -/
def bellmanUnitPoint (q : ℝ × ℝ) : ℝ × ℝ :=
  bellmanPlaneDilation (bellmanGauge q)⁻¹ q

section
variable {q : ℝ × ℝ} (hq : q ≠ (0, 0))
include hq

/-- Positive radial dilation recovers the original point. -/
theorem bellmanUnitPoint_recover :
    bellmanPlaneDilation (bellmanGauge q) (bellmanUnitPoint q) = q := by
  rw [bellmanUnitPoint, bellmanPlaneDilation_comp,
    mul_inv_cancel₀ (bellmanGauge_pos q hq).ne']
  simp [bellmanPlaneDilation]

end

/-- Every continuous homogeneous scalar function is bounded by its literal gauge degree. -/
theorem bellman_homogeneous_gauge_bound (beta : ℝ) f
    (hc : ContinuousOn f bellmanPuncturedSet)
    (hs : ∀ r, 0 < r → ∀ q ∈ bellmanPuncturedSet,
      f (bellmanPlaneDilation r q) = r ^ beta * f q) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta := by
  have hsU : {q : ℝ × ℝ | bellmanGauge q = 1} ⊆ bellmanPuncturedSet :=
    fun q hq => BellmanSphere.ne_zero ⟨q, hq⟩
  obtain ⟨C, hC⟩ := bellmanSphere_isCompact.bddAbove_image (hc.mono hsU).abs
  refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
  have hz : bellmanGauge (bellmanUnitPoint q) = 1 := by
    rw [bellmanUnitPoint, bellmanGauge_dilation _ (inv_pos.mpr (bellmanGauge_pos q hq))]
    exact inv_mul_cancel₀ (bellmanGauge_pos q hq).ne'
  have he := hs (bellmanGauge q) (bellmanGauge_pos q hq) _ (hsU hz)
  rw [bellmanUnitPoint_recover hq] at he
  rw [he, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (bellmanGauge_pos q hq) beta)]
  exact (mul_le_mul_of_nonneg_left ((hC (mem_image_of_mem _ hz)).trans (le_max_left C 0)) (Real.rpow_nonneg (bellmanGauge_nonneg q) beta)).trans_eq
    (mul_comm _ _)

/-- The actual Bellman function and all three jets have their exact source gauge bounds. -/
theorem IsBellmanHomogeneous.origin_jet_bounds {alpha} {phi}
    (h : IsBellmanHomogeneous alpha phi) :
    (∃ C, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |phi q| ≤ C * bellmanGauge q ^ alpha) ∧
    (∃ C, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDx phi q| ≤ C * bellmanGauge q ^ (alpha - 3)) ∧
    (∃ C, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDv phi q| ≤ C * bellmanGauge q ^ (alpha - 1)) ∧
    (∃ C, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDvv phi q| ≤ C * bellmanGauge q ^ (alpha - 2)) := by
  refine ⟨bellman_homogeneous_gauge_bound alpha phi h.1.continuousOn h.2, ?_, ?_, ?_⟩
  · exact bellman_homogeneous_gauge_bound (alpha - 3) (bellmanDx phi) h.dx_continuousOn
      (fun _ hr _ ↦ h.dx_scaling hr)
  · exact bellman_homogeneous_gauge_bound (alpha - 1) (bellmanDv phi)
      (h.directional_contDiffOn (0, 1)).continuousOn (fun _ hr _ ↦ h.dv_scaling hr)
  · exact bellman_homogeneous_gauge_bound (alpha - 2) (bellmanDvv phi) h.dvv_continuousOn
      (fun _ hr _ ↦ h.dvv_scaling hr)

/-! # The continuous zero extension of a positive-degree Bellman function -/

/-- Extend the punctured homogeneous function by its forced value zero at the origin. -/
def bellmanOriginExtension (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q = (0, 0) then 0 else phi q

/-- The extension has zero origin value. -/
theorem bellmanOriginExtension_zero phi :
    bellmanOriginExtension phi (0, 0) = 0 := ite_eq_left rfl

/-- The extension retains the given punctured function. -/
theorem bellmanOriginExtension_eqOn phi :
    EqOn (bellmanOriginExtension phi) phi bellmanPuncturedSet :=
  fun _ hq => ite_eq_right hq

/-- Positive homogeneous degree forces continuity of the extension at the origin. -/
theorem IsBellmanHomogeneous.origin_extension_continuous {alpha}
    {phi} (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) :
    Continuous (bellmanOriginExtension phi) := by
  obtain ⟨C, hC, hCb⟩ := h.origin_jet_bounds.1
  have hbound q :
      |bellmanOriginExtension phi q| ≤ C * bellmanGauge q ^ alpha := by
    by_cases hq : q = (0, 0)
    · rw [hq, bellmanOriginExtension_zero, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (bellmanGauge_nonneg _) _)
    · rw [bellmanOriginExtension, ite_eq_right hq]
      exact hCb q hq
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q = (0, 0)
  · subst q
    rw [ContinuousAt, bellmanOriginExtension_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (by
      have hc : Continuous (C * bellmanGauge · ^ alpha) :=
        continuous_const.mul ((Real.continuous_rpow_const ha.le).comp bellmanGauge_continuous)
      simpa only [bellmanGauge, bellmanGaugePower, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 6 ≠ 0), zero_add,
        Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0), Real.zero_rpow ha.ne',
        mul_zero] using hc.continuousAt.tendsto (x := (0, 0)))
    exact hbound q
  · have he : bellmanOriginExtension phi =ᶠ[𝓝 q] phi := by
      filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
      exact bellmanOriginExtension_eqOn phi hz
    exact (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).continuousAt.congr he.symm

/-! # Local integrability from the anisotropic dimension four -/

/-- Each coordinate is bounded by its exact gauge weight. -/
theorem bellmanGauge_coordinate_bounds q :
    |q.1| ≤ bellmanGauge q ^ 3 ∧ |q.2| ≤ bellmanGauge q := by
  have hr := bellmanGauge_nonneg q
  have he := bellmanGauge_pow_six q
  unfold bellmanGaugePower at he
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hr 3)).mp
    rw [sq_abs, ← pow_mul]
    norm_num only at *
    nlinarith [show 0 ≤ q.2 ^ 6 by positivity]
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) hr (by decide : 6 ≠ 0)).mp
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ q.2 ^ 6)]
    nlinarith [sq_nonneg q.1]

/-- Absolute real powers of exponent greater than minus one are locally integrable. -/
theorem bellman_abs_rpow_locallyIntegrable (p : ℝ) (hp : -1 < p) :
    LocallyIntegrable (fun x : ℝ => |x| ^ p) volume := by
  apply locallyIntegrable_of_norm_le_rpow (by simp) (C := 1) (α := -p)
  · simpa using show -p < 1 by linarith
  · filter_upwards [] with x
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      neg_neg, one_mul]
    exact le_rfl
  · exact (measurable_of_continuousOn_compl_singleton 0
      (continuous_abs.continuousOn.rpow_const (fun x hx => Or.inl
        (abs_pos.mpr hx).ne'))).aestronglyMeasurable

/-! # Whole-plane integration by parts from regular one-dimensional slices -/

section
variable {f : (ℝ × ℝ) → ℝ} {X v : ℝ} (hf : DifferentiableAt ℝ f (X, v))
include hf

/-- The position slice derivative is the literal position jet. -/
theorem bellman_hasDerivAt_first :
    HasDerivAt (fun Y => f (Y, v)) (bellmanDx f (X, v)) X := by
  exact hf.hasFDerivAt.comp_hasDerivAt X
    ((hasDerivAt_id X).prodMk (hasDerivAt_const X v))

/-- The velocity slice derivative is the literal velocity jet. -/
theorem bellman_hasDerivAt_second :
    HasDerivAt (fun w => f (X, w)) (bellmanDv f (X, v)) v := by
  exact hf.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v X).prodMk (hasDerivAt_id v))

end

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Differentiating an integral with a compact parameter carrier -/

open Set MeasureTheory Filter Topology Metric
namespace HypoellipticAleksandrov.KineticAleksandrov

variable {E F A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A]

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology A] in
/-- A jointly continuous function has integrable parameter slices on a compact finite carrier. -/
theorem bellman_compact_parameter_integrable (mu : Measure A) [IsFiniteMeasure mu]
    {U : Set E} {f : E → A → F} (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    {q : E} (hq : q ∈ U) : Integrable (f q) mu := by
  have hc : Continuous (f q) := continuousOn_univ.mp
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun a _ => ⟨hq, trivial⟩))
  simpa only [IntegrableOn, Measure.restrict_univ] using
    ContinuousOn.integrableOn_compact' (μ := mu) isCompact_univ
      MeasurableSet.univ hc.continuousOn

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] in
/-- Compactness bounds the parameter uniformly on a spatial neighborhood. -/
theorem bellman_compact_parameter_bound {U : Set E} (hU : IsOpen U)
    {f : E → A → F} (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    {q : E} (hq : q ∈ U) : ∃ s ∈ 𝓝 q, s ⊆ U ∧ ∃ C : ℝ,
      ∀ x ∈ s, ∀ a : A, ‖f x a‖ ≤ C := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU q hq
  have hp : 0 < r / 2 := half_pos hr
  have hsmall : closedBall q (r / 2) ⊆ U := by
    intro x hx
    apply hsub
    exact lt_of_le_of_lt hx (half_lt_self hr)
  have hc := (isCompact_closedBall q (r / 2)).prod (isCompact_univ : IsCompact (univ : Set A))
  obtain ⟨C, hC⟩ := hc.bddAbove_image (hf.mono (prod_mono hsmall Subset.rfl)).norm
  exact ⟨closedBall q (r / 2), closedBall_mem_nhds q hp, hsmall, C,
    fun x hx a => hC ⟨(x, a), ⟨hx, trivial⟩, rfl⟩⟩

omit [CompleteSpace F] [SecondCountableTopology A] in
/-- On an open spatial set a compact parameter integral has its expected first derivative. -/
theorem bellman_compact_parameter_hasFDerivAt (mu : Measure A) [IsFiniteMeasure mu]
    {U : Set E} (hU : IsOpen U) (f : E → A → F) (f' : E → A → E →L[ℝ] F)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    (hf' : ContinuousOn (Function.uncurry f') (U ×ˢ univ))
    (hd : ∀ q ∈ U, ∀ a, HasFDerivAt (fun x => f x a) (f' q a) q)
    {q : E} (hq : q ∈ U) :
    HasFDerivAt (fun x => ∫ a, f x a ∂mu) (∫ a, f' q a ∂mu) q := by
  obtain ⟨s, hs, hsub, C, hC⟩ := bellman_compact_parameter_bound hU hf' hq
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le hs
  · filter_upwards [hU.mem_nhds hq] with x hx
    exact (bellman_compact_parameter_integrable mu hf hx).aestronglyMeasurable
  · exact bellman_compact_parameter_integrable mu hf hq
  · exact (bellman_compact_parameter_integrable mu hf' hq).aestronglyMeasurable
  · exact ae_of_all _ (fun a x hx => hC x hx a)
  · exact integrable_const C
  · exact ae_of_all _ (fun a x hx => hd x (hsub hx) a)

omit [NormedSpace ℝ E] [CompleteSpace F] [SecondCountableTopology A] in
/-- Joint continuity on a compact parameter gives continuity of the parameter integral. -/
theorem bellman_compact_parameter_continuousAt (mu : Measure A) [IsFiniteMeasure mu]
    {U : Set E} (hU : IsOpen U) (f : E → A → F)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    {q : E} (hq : q ∈ U) : ContinuousAt (fun x => ∫ a, f x a ∂mu) q := by
  obtain ⟨s, hs, hsub, C, hC⟩ := bellman_compact_parameter_bound hU hf hq
  apply continuousAt_of_dominated
  · filter_upwards [hU.mem_nhds hq] with x hx
    exact (bellman_compact_parameter_integrable mu hf hx).aestronglyMeasurable
  · filter_upwards [hs] with x hx
    exact ae_of_all _ (fun a => hC x hx a)
  · exact integrable_const C
  · apply ae_of_all
    intro a
    have hc : ContinuousOn (fun x => f x a) U :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, trivial⟩)
    exact hc.continuousAt (hU.mem_nhds hq)

omit [CompleteSpace F] [SecondCountableTopology A] in
/-- Two continuous parameter derivatives yield C² regularity of the actual integral. -/
theorem bellman_compact_parameter_contDiffOn_two (mu : Measure A) [IsFiniteMeasure mu]
    {U : Set E} (hU : IsOpen U) (f : E → A → F) (f' : E → A → E →L[ℝ] F)
    (f'' : E → A → E →L[ℝ] (E →L[ℝ] F))
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    (hf' : ContinuousOn (Function.uncurry f') (U ×ˢ univ))
    (hf'' : ContinuousOn (Function.uncurry f'') (U ×ˢ univ))
    (hd : ∀ q ∈ U, ∀ a, HasFDerivAt (fun x => f x a) (f' q a) q)
    (hd' : ∀ q ∈ U, ∀ a, HasFDerivAt (fun x => f' x a) (f'' q a) q) :
    ContDiffOn ℝ 2 (fun x => ∫ a, f x a ∂mu) U := by
  have hc : ContinuousOn (fun x => ∫ a, f'' x a ∂mu) U := by
    intro q hq
    exact (bellman_compact_parameter_continuousAt mu hU f'' hf'' hq).continuousWithinAt
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨fun x => ∫ a, f' x a ∂mu, ⟨U, hU.mem_nhds hq, ?_⟩, ?_⟩
  · intro x hx
    exact bellman_compact_parameter_hasFDerivAt mu hU f f' hf hf' hd hx
  · apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fun x => ∫ a, f'' x a ∂mu, ⟨U, hU.mem_nhds hq, ?_⟩, ?_⟩
    · intro x hx
      exact bellman_compact_parameter_hasFDerivAt mu hU f' f'' hf' hf'' hd' hx
    · exact contDiffAt_zero.mpr ⟨U, hU.mem_nhds hq, hc⟩

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory Filter Topology

/-! # The explicit first derivative of a compact positive-radius parameter integral -/

/-- The spatial derivative of a jointly C¹ integrand passes through its compact radius integral. -/
theorem bellman_joint_integral_fderiv {A}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (mu : Measure A) [IsFiniteMeasure mu] {U} (hU : IsOpen U)
    radius (hr : Continuous radius) (hrp : ∀ a, 0 < radius a)
    (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (U ×ˢ Ioi 0))
    q (hq : q ∈ U) e :
    fderiv ℝ (fun x => ∫ a, f (x, radius a) ∂mu) q e =
      ∫ a, fderiv ℝ f (q, radius a) (e, 0) ∂mu := by
  let J :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) ℝ).flip ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0)
  let g := fun w => J (fderiv ℝ f w)
  have hopen : IsOpen (U ×ˢ Ioi (0 : ℝ)) := hU.prod isOpen_Ioi
  have hmap : MapsTo (fun w => (w.1, radius w.2))
      (U ×ˢ univ) (U ×ˢ Ioi 0) := fun w hw => ⟨hw.1, hrp w.2⟩
  have hcm : Continuous (fun w : (ℝ × ℝ) × A => (w.1, radius w.2)) :=
    continuous_fst.prodMk (hr.comp continuous_snd)
  have hc1 := ((J.contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hopen (m := 0) (by norm_num))).continuousOn).comp hcm.continuousOn hmap
  have ht := bellman_compact_parameter_hasFDerivAt mu hU
    (fun x a => f (x, radius a)) (fun x a => g (x, radius a)) (hf.continuousOn.comp hcm.continuousOn hmap) hc1 (by
      intro x hx a
      exact (((hf (x, radius a) ⟨hx, hrp a⟩).contDiffAt
        (hopen.mem_nhds ⟨hx, hrp a⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (radius a) x))) hq
  rw [ht.fderiv, ContinuousLinearMap.integral_apply
    (bellman_compact_parameter_integrable mu (f := fun x a => g (x, radius a)) hc1 hq)]
  rfl

/-! # C² compact-parameter integrals of jointly C² functions -/

/-- Joint C² regularity gives spatial C² regularity after compact radius integration. -/
theorem bellman_joint_contDiff_integral {E F A}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (mu : Measure A) [IsFiniteMeasure mu] {U} (hU : IsOpen U)
    radius (hr : Continuous radius) (hrp : ∀ a, 0 < radius a)
    (f : E × ℝ → F) (hf : ContDiffOn ℝ 2 f (U ×ˢ Ioi 0)) :
    ContDiffOn ℝ 2 (fun q => ∫ a, f (q, radius a) ∂mu) U := by
  let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  let J :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip L
  let g := fun w => J (fderiv ℝ f w)
  have hopen : IsOpen (U ×ˢ Ioi (0 : ℝ)) := hU.prod isOpen_Ioi
  have hg :=
    J.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hopen (m := 1) (by norm_num))
  -- Pin the first-derivative carrier before elaborating the second derivative.
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let J' :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) (E →L[ℝ] F)).flip L
  let g' := fun w => J' (fderiv ℝ g w)
  have hmap : MapsTo (fun w => (w.1, radius w.2))
      (U ×ˢ univ) (U ×ˢ Ioi 0) := fun w hw => ⟨hw.1, hrp w.2⟩
  have hcm : Continuous (fun w : E × A => (w.1, radius w.2)) :=
    continuous_fst.prodMk (hr.comp continuous_snd)
  refine bellman_compact_parameter_contDiffOn_two mu hU
    (fun q a => f (q, radius a)) (fun q a => g (q, radius a))
    (fun q a => g' (q, radius a)) (hf.continuousOn.comp hcm.continuousOn hmap) (hg.continuousOn.comp hcm.continuousOn hmap) (((J'.contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen hopen (m := 0) (by norm_num))).continuousOn).comp hcm.continuousOn hmap) ?_ (by
        intro q hq a
        have hd := ((hg (q, radius a) ⟨hq, hrp a⟩).contDiffAt
          (hopen.mem_nhds ⟨hq, hrp a⟩)).differentiableAt (by norm_num)
        have hc : HasFDerivAt (fun q => (q, radius a)) L q :=
          (hasFDerivAt_id q).prodMk (hasFDerivAt_const (radius a) q)
        exact hd.hasFDerivAt.comp q hc)
  intro q hq a
  exact (((hf (q, radius a) ⟨hq, hrp a⟩).contDiffAt
    (hopen.mem_nhds ⟨hq, hrp a⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk (hasFDerivAt_const (radius a) q))

/-! # C² regularity of the actual homogeneous test lift -/

/-- The joint lift integrand on the ambient plane and positive real radius. -/
def bellmanLiftIntegrand (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (w : (ℝ × ℝ) × ℝ) : ℝ :=
  w.2 ^ (-1 - alpha) * zeta (bellmanPlaneDilation w.2 w.1)

/-- The test gives joint regularity of the same order wherever the radius is positive. -/
theorem bellmanLiftIntegrand_contDiffOn_order n
    alpha zeta (hz : ContDiff ℝ n zeta) :
    ContDiffOn ℝ n (bellmanLiftIntegrand alpha zeta) (univ ×ˢ Ioi 0) := by
  exact (contDiffOn_snd.rpow_const_of_ne (fun w hw => ne_of_gt hw.2)).mul
    (hz.comp (((contDiff_snd.pow 3).mul contDiff_fst.fst).prodMk
      (contDiff_snd.mul contDiff_fst.snd))).contDiffOn

/-- The compact test gives joint C² regularity wherever the radial variable is positive. -/
theorem bellmanLiftIntegrand_contDiffOn alpha zeta
    (hz : ContDiff ℝ 2 zeta) :
    ContDiffOn ℝ 2 (bellmanLiftIntegrand alpha zeta) (univ ×ˢ Ioi 0) :=
  bellmanLiftIntegrand_contDiffOn_order 2 alpha zeta hz

/-! # Exact homogeneity of the literal radial test integral -/

/-- Radial substitution gives the required function degree of the actual test integral. -/
theorem bellman_lift_scaling alpha zeta
    s (hs : 0 < s) q :
    lift alpha zeta (bellmanPlaneDilation s q) = s ^ alpha * lift alpha zeta q := by
  let F : BellmanPositiveTime → ℝ := fun r =>
    r.val ^ (-1 - alpha) * zeta (bellmanPlaneDilation r.val q)
  have he r :
      F (bellmanRadialScale s hs r) = s ^ (-1 - alpha) *
        (r.val ^ (-1 - alpha) *
          zeta (bellmanPlaneDilation r.val (bellmanPlaneDilation s q))) := by
    dsimp [F, bellmanRadialScale]
    rw [Real.mul_rpow hs.le r.property.le, bellmanPlaneDilation_comp]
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
      have ha : -1 - alpha + alpha = (-1) := by ring
      rw [ha, Real.rpow_neg_one]

/-! # The homogeneous-test-lift node with its literal operator chain rule -/

/-! # The literal spatial derivative of the radial lift integrand -/

/-- The joint derivative in a spatial direction has the literal dilation chain factor. -/
theorem bellmanLiftIntegrand_spatial_fderiv alpha zeta
    (hz : ContDiff ℝ 1 zeta) q r (hr : 0 < r) e :
    fderiv ℝ (bellmanLiftIntegrand alpha zeta) (q, r) (e, 0) =
      r ^ (-1 - alpha) * fderiv ℝ zeta (bellmanPlaneDilation r q)
        (bellmanDilationLinear r e) := by
  have hpair : HasFDerivAt (fun x => (x, r)) ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const r q)
  have hcomp :=
    ((((bellmanLiftIntegrand_contDiffOn_order 1 alpha zeta hz) (q, r) ⟨trivial, hr⟩).contDiffAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hr⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp q hpair
  have hslice := (((hz.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt).comp q
    (bellmanDilationLinear r).hasFDerivAt).const_mul (r ^ (-1 - alpha))
  exact congrArg (· e) (hcomp.unique hslice)

/-! # First derivatives pass through the actual radial lift integral -/

/-- The first derivative is the integral of the actual dilated test derivative. -/
theorem bellman_lift_fderiv alpha zeta
    (hz : ContDiffOn ℝ 1 zeta bellmanPuncturedSet) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet)
    q (hq : q ∈ bellmanPuncturedSet) e :
    fderiv ℝ (lift alpha zeta) q e =
      ∫ r : BellmanPositiveTime, r.val ^ (-1 - alpha) *
        fderiv ℝ zeta (bellmanPlaneDilation r.val q) (bellmanDilationLinear r.val e)
        ∂bellmanPositiveTimeVolume := by
  have hzglobal := bellman_compact_test_contDiff_order 1 zeta hz hs
  obtain ⟨U, hU, hqU, _, a, b, ha, _, hwindow⟩ :=
    bellman_compact_test_local_radius_window zeta hc hs q hq
  let K : Set BellmanPositiveTime := {r | r.val ∈ Icc a b}
  have hK := bellmanRadiusWindow_isCompact a b ha
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let mu : Measure K := Measure.comap Subtype.val bellmanPositiveTimeVolume
  let : IsFiniteMeasure mu := bellman_radius_window_volume_finite K hK
  let radius : K → ℝ := fun r => r.val.val
  have hrp : ∀ r, 0 < radius r := fun r => r.val.property
  have he : lift alpha zeta =ᶠ[𝓝 q]
      fun x => ∫ r : K, bellmanLiftIntegrand alpha zeta (x, radius r) ∂mu := by
    filter_upwards [hU.mem_nhds hqU] with x hx
    apply bellman_integral_compact_radius_subtype K hK
    intro r hrK
    have hzero : zeta (bellmanPlaneDilation r.val x) = 0 := by
      by_contra hn
      exact hrK (hwindow x hx r (subset_tsupport zeta hn))
    simp [hzero]
  rw [he.fderiv_eq]
  rw [bellman_joint_integral_fderiv mu hU radius (continuous_subtype_val.comp continuous_subtype_val) hrp
    (bellmanLiftIntegrand alpha zeta) ((bellmanLiftIntegrand_contDiffOn_order 1 alpha zeta hzglobal).mono (prod_mono (subset_univ U) Subset.rfl))
    q hqU e]
  simp_rw [bellmanLiftIntegrand_spatial_fderiv alpha zeta hzglobal _ _ (hrp _)]
  symm
  apply bellman_integral_compact_radius_subtype K hK
  intro r hrK
  rw [fderiv_of_notMem_tsupport ℝ (fun ht => hrK (hwindow q hqU r ht))]
  simp

/-! # Directional jets of the radial test lift -/

section
variable (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ) (hz : ContDiffOn ℝ 1 zeta bellmanPuncturedSet)
  (hc : HasCompactSupport zeta) (hs : tsupport zeta ⊆ bellmanPuncturedSet) (q : ℝ × ℝ)
  (hq : q ∈ bellmanPuncturedSet)
include hz hc hs hq

/-- The first position derivative is the lift of the first test jet with its shifted weight. -/
theorem bellman_lift_dx :
    bellmanDx (lift alpha zeta) q = lift (alpha - 3) (bellmanDx zeta) q := by
  rw [bellmanDx, bellman_lift_fderiv alpha zeta hz hc hs q hq, lift]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only
  have hv : bellmanDilationLinear r.val (1, 0) = r.val ^ 3 • ((1 : ℝ), 0) := by
    simp [bellmanDilationLinear]
  rw [hv, map_smul, smul_eq_mul, ← mul_assoc]
  have hp : r.val ^ (-1 - alpha) * r.val ^ 3 = r.val ^ (-1 - (alpha - 3)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add r.property]
    congr 1
    ring
  rw [hp]
  rfl

/-- The first velocity derivative is the lift of the first test jet with its shifted weight. -/
theorem bellman_lift_dv :
    bellmanDv (lift alpha zeta) q = lift (alpha - 1) (bellmanDv zeta) q := by
  rw [bellmanDv, bellman_lift_fderiv alpha zeta hz hc hs q hq, lift]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only
  have hv : bellmanDilationLinear r.val (0, 1) = r.val • ((0 : ℝ), 1) := by
    simp [bellmanDilationLinear]
  rw [hv, map_smul, smul_eq_mul, ← mul_assoc]
  have hp : r.val ^ (-1 - alpha) * r.val = r.val ^ (-1 - (alpha - 1)) := by
    nth_rw 2 [← Real.rpow_one r.val]
    rw [← Real.rpow_add r.property]
    congr 1
    ring
  rw [hp]
  rfl

end

end HypoellipticAleksandrov.KineticAleksandrov

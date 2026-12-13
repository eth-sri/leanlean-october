module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.HomogeneousTestLift
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open Real
open Set

variable (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)

section
open MeasureTheory Filter Topology Metric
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
  have hp := half_pos hr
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
  have hc : ContinuousOn (fun x => ∫ a, f'' x a ∂mu) U := fun q hq =>
    (bellman_compact_parameter_continuousAt mu hU f'' hf'' hq).continuousWithinAt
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
end

section
open MeasureTheory Filter Topology
/-- The spatial derivative of a jointly C¹ integrand passes through its compact radius integral. -/
theorem bellman_joint_integral_fderiv {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (mu : Measure A) [IsFiniteMeasure mu] {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (radius : A → ℝ) (hr : Continuous radius) (hrp : ∀ a, 0 < radius a)
    (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (U ×ˢ Ioi 0))
    (q : ℝ × ℝ) (hq : q ∈ U) (e : ℝ × ℝ) :
    fderiv ℝ (fun x => ∫ a, f (x, radius a) ∂mu) q e =
      ∫ a, fderiv ℝ f (q, radius a) (e, 0) ∂mu := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0
  let J : (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) ℝ).flip L
  let g : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun w => J (fderiv ℝ f w)
  have hopen : IsOpen (U ×ˢ Ioi (0 : ℝ)) := hU.prod isOpen_Ioi
  have hg : ContinuousOn g (U ×ˢ Ioi 0) :=
    (J.contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hopen (m := 0) (by norm_num))).continuousOn
  have hmap : MapsTo (fun w : (ℝ × ℝ) × A => (w.1, radius w.2))
      (U ×ˢ univ) (U ×ˢ Ioi 0) := fun w hw => ⟨hw.1, hrp w.2⟩
  have hcm : Continuous (fun w : (ℝ × ℝ) × A => (w.1, radius w.2)) :=
    continuous_fst.prodMk (hr.comp continuous_snd)
  have hc0 := hf.continuousOn.comp hcm.continuousOn hmap
  have hc1 := hg.comp hcm.continuousOn hmap
  have hd : ∀ x ∈ U, ∀ a : A,
      HasFDerivAt (fun z => f (z, radius a)) (g (x, radius a)) x := by
    intro x hx a
    have hdf := ((hf (x, radius a) ⟨hx, hrp a⟩).contDiffAt
      (hopen.mem_nhds ⟨hx, hrp a⟩)).differentiableAt (by norm_num)
    have hdc : HasFDerivAt (fun z : ℝ × ℝ => (z, radius a)) L x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const (radius a) x)
    exact hdf.hasFDerivAt.comp x hdc
  have ht := bellman_compact_parameter_hasFDerivAt mu hU
    (fun x a => f (x, radius a)) (fun x a => g (x, radius a)) hc0 hc1 hd hq
  rw [ht.fderiv, ContinuousLinearMap.integral_apply
    (bellman_compact_parameter_integrable mu (f := fun x a => g (x, radius a)) hc1 hq)]
  rfl

/-- Joint C² regularity gives spatial C² regularity after compact radius integration. -/
theorem bellman_joint_contDiff_integral {E F A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (mu : Measure A) [IsFiniteMeasure mu] {U : Set E} (hU : IsOpen U)
    (radius : A → ℝ) (hr : Continuous radius) (hrp : ∀ a, 0 < radius a)
    (f : E × ℝ → F) (hf : ContDiffOn ℝ 2 f (U ×ˢ Ioi 0)) :
    ContDiffOn ℝ 2 (fun q => ∫ a, f (q, radius a) ∂mu) U := by
  let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  let J : ((E × ℝ) →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip L
  let g : E × ℝ → E →L[ℝ] F := fun w => J (fderiv ℝ f w)
  have hopen : IsOpen (U ×ˢ Ioi (0 : ℝ)) := hU.prod isOpen_Ioi
  have hg : ContDiffOn ℝ 1 g (U ×ˢ Ioi 0) :=
    J.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hopen (m := 1) (by norm_num))
  -- Pin the first-derivative carrier before elaborating the second derivative.
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let J' :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) (E →L[ℝ] F)).flip L
  let g' : E × ℝ → E →L[ℝ] (E →L[ℝ] F) := fun w => J' (fderiv ℝ g w)
  have hg' :=
    (J'.contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen hopen (m := 0) (by norm_num))).continuousOn
  have hmap : MapsTo (fun w : E × A => (w.1, radius w.2))
      (U ×ˢ univ) (U ×ˢ Ioi 0) := fun w hw => ⟨hw.1, hrp w.2⟩
  have hcm : Continuous (fun w : E × A => (w.1, radius w.2)) :=
    continuous_fst.prodMk (hr.comp continuous_snd)
  have hc0 := hf.continuousOn.comp hcm.continuousOn hmap
  have hc1 := hg.continuousOn.comp hcm.continuousOn hmap
  have hc2 := hg'.comp hcm.continuousOn hmap
  have hd0 : ∀ q ∈ U, ∀ a : A,
      HasFDerivAt (fun x => f (x, radius a)) (g (q, radius a)) q := by
    intro q hq a
    have hd := ((hf (q, radius a) ⟨hq, hrp a⟩).contDiffAt
      (hopen.mem_nhds ⟨hq, hrp a⟩)).differentiableAt (by norm_num)
    have hc : HasFDerivAt (fun q : E => (q, radius a)) L q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const (radius a) q)
    exact hd.hasFDerivAt.comp q hc
  have hd1 : ∀ q ∈ U, ∀ a : A,
      HasFDerivAt (fun x => g (x, radius a)) (g' (q, radius a)) q := by
    intro q hq a
    have hd := ((hg (q, radius a) ⟨hq, hrp a⟩).contDiffAt
      (hopen.mem_nhds ⟨hq, hrp a⟩)).differentiableAt (by norm_num)
    have hc : HasFDerivAt (fun q : E => (q, radius a)) L q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const (radius a) q)
    exact hd.hasFDerivAt.comp q hc
  exact bellman_compact_parameter_contDiffOn_two mu hU
    (fun q a => f (q, radius a)) (fun q a => g (q, radius a))
    (fun q a => g' (q, radius a)) hc0 hc1 hc2 hd0 hd1
end

section
open Filter Topology MeasureTheory
section
variable (zeta : (ℝ × ℝ) → ℝ) (hc : HasCompactSupport zeta) (hs : tsupport zeta ⊆ bellmanPuncturedSet)
include hc hs

/-- A compact test away from zero has a positive lower and finite upper gauge bound. -/
theorem bellman_compact_test_gauge_bounds :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ q ∈ tsupport zeta,
      a ≤ bellmanGauge q ∧ bellmanGauge q ≤ b := by
  by_cases hn : (tsupport zeta).Nonempty
  · obtain ⟨q0, hq0, hlo⟩ := hc.exists_isMinOn hn bellmanGauge_continuous.continuousOn
    obtain ⟨q1, hq1, hhi⟩ := hc.exists_isMaxOn hn bellmanGauge_continuous.continuousOn
    exact ⟨bellmanGauge q0, bellmanGauge q1, bellmanGauge_pos q0 (hs hq0),
      hhi hq0, fun q hq => ⟨hlo hq, hhi hq⟩⟩
  · exact ⟨1, 1, by norm_num, le_rfl, fun q hq => (hn ⟨q, hq⟩).elim⟩

/-- Each punctured spatial point has a neighborhood sharing one compact positive radial window. -/
theorem bellman_compact_test_local_radius_window
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ q ∈ U ∧ U ⊆ bellmanPuncturedSet ∧
      ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ x ∈ U, ∀ r : BellmanPositiveTime,
          bellmanPlaneDilation r.val x ∈ tsupport zeta → r.val ∈ Icc a b := by
  obtain ⟨a0, b0, ha0, hab0, hbounds⟩ := bellman_compact_test_gauge_bounds zeta hc hs
  have hg := bellmanGauge_pos q hq
  let U := {x : ℝ × ℝ | bellmanGauge q / 2 < bellmanGauge x ∧
    bellmanGauge x < 2 * bellmanGauge q}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const bellmanGauge_continuous).inter
      (isOpen_lt bellmanGauge_continuous continuous_const)
  have hqU : q ∈ U := ⟨half_lt_self hg, by linarith⟩
  have hsub : U ⊆ bellmanPuncturedSet := by
    intro x hx hz
    have hh := hx.1
    have hzero : bellmanGauge (0, 0) = 0 := by
      norm_num [bellmanGauge, bellmanGaugePower]
    rw [hz, hzero] at hh
    linarith
  refine ⟨U, hU, hqU, hsub, a0 / (2 * bellmanGauge q),
    2 * b0 / bellmanGauge q, div_pos ha0 (by positivity), ?_, ?_⟩
  · apply (div_le_div_iff₀ (by positivity) hg).mpr
    nlinarith [mul_pos ha0 hg]
  · intro x hx r hr
    obtain ⟨hlo, hhi⟩ := hbounds _ hr
    rw [bellmanGauge_dilation _ r.property] at hlo hhi
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_pos r.property (sub_pos.mpr hx.2)]
    · apply (le_div_iff₀ hg).mpr
      nlinarith [mul_pos r.property (sub_pos.mpr hx.1)]
end

end

section
open MeasureTheory
/-- A closed interval of positive radii is compact on the source radial subtype. -/
theorem bellmanRadiusWindow_isCompact (a b : ℝ) (ha : 0 < a) :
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
theorem bellman_integral_compact_radius_subtype {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (K : Set BellmanPositiveTime) (hK : IsCompact K)
    (f : BellmanPositiveTime → F) (hf : ∀ r, r ∉ K → f r = 0) :
    (∫ r, f r ∂bellmanPositiveTimeVolume) =
      ∫ r : K, f r.val ∂Measure.comap Subtype.val bellmanPositiveTimeVolume := by
  rw [← (MeasurableEmbedding.subtype_coe hK.measurableSet).integral_map,
    map_comap_subtype_coe hK.measurableSet]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

/-- Pullback radial volume is finite on a compact radius window. -/
theorem bellman_radius_window_volume_finite (K : Set BellmanPositiveTime)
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

/-- The radial integrand has compact support for every fixed punctured spatial point. -/
theorem bellman_lift_integrand_compactSupport
    (hc : HasCompactSupport zeta) (hs : tsupport zeta ⊆ bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) :
    HasCompactSupport (fun r : BellmanPositiveTime => r.val ^ (-1 - alpha) *
      zeta (bellmanPlaneDilation r.val q)) := by
  obtain ⟨U, _, hqU, _, a, b, ha, _, hwindow⟩ :=
    bellman_compact_test_local_radius_window zeta hc hs q hq
  have hK := bellmanRadiusWindow_isCompact a b ha
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal
  · intro r hr
    have hz : zeta (bellmanPlaneDilation r.val q) ≠ 0 := fun he =>
      hr (by simp only [he, mul_zero])
    exact hwindow q hqU r (subset_tsupport zeta hz)
  · exact hK.isClosed

/-- Compact radial support and continuity prove absolute integrability of the lift integrand. -/
theorem bellman_lift_integrand_integrable
    (hz : Continuous zeta) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) :
    Integrable (fun r : BellmanPositiveTime => r.val ^ (-1 - alpha) *
      zeta (bellmanPlaneDilation r.val q)) bellmanPositiveTimeVolume := by
  have hd : Continuous (fun r : BellmanPositiveTime => bellmanPlaneDilation r.val q) := by
    unfold bellmanPlaneDilation
    fun_prop
  have hcont : Continuous (fun r : BellmanPositiveTime =>
      r.val ^ (-1 - alpha) * zeta (bellmanPlaneDilation r.val q)) :=
    (continuous_subtype_val.rpow_const
    (fun r : BellmanPositiveTime => Or.inl r.property.ne')).mul (hz.comp hd)
  exact hcont.integrable_of_hasCompactSupport
    (bellman_lift_integrand_compactSupport alpha zeta hc hs q hq)
end

section
open MeasureTheory Filter Topology
/-- The joint lift integrand on the ambient plane and positive real radius. -/
def bellmanLiftIntegrand (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (w : (ℝ × ℝ) × ℝ) : ℝ :=
  w.2 ^ (-1 - alpha) * zeta (bellmanPlaneDilation w.2 w.1)

/-- The test gives joint regularity of the same order wherever the radius is positive. -/
theorem bellmanLiftIntegrand_contDiffOn_order (n : WithTop ℕ∞)
    (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ) (hz : ContDiff ℝ n zeta) :
    ContDiffOn ℝ n (bellmanLiftIntegrand alpha zeta) (univ ×ˢ Ioi 0) := by
  have hd : ContDiff ℝ n (fun w : (ℝ × ℝ) × ℝ => bellmanPlaneDilation w.2 w.1) :=
    ((contDiff_snd.pow 3).mul (contDiff_fst.fst)).prodMk
      (contDiff_snd.mul (contDiff_fst.snd))
  exact (contDiffOn_snd.rpow_const_of_ne (fun w hw => ne_of_gt hw.2)).mul
    (hz.comp hd).contDiffOn

/-- The compact test gives joint C² regularity wherever the radial variable is positive. -/
theorem bellmanLiftIntegrand_contDiffOn
    (hz : ContDiff ℝ 2 zeta) :
    ContDiffOn ℝ 2 (bellmanLiftIntegrand alpha zeta) (univ ×ˢ Ioi 0) :=
  bellmanLiftIntegrand_contDiffOn_order 2 alpha zeta hz

/-- Compact support makes the radial integral C² on the entire punctured plane. -/
theorem bellman_lift_contDiffOn
    (hz : ContDiffOn ℝ 2 zeta bellmanPuncturedSet) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) :
    ContDiffOn ℝ 2 (lift alpha zeta) bellmanPuncturedSet := by
  have hzglobal := bellman_compact_test_contDiff zeta hz hs
  have hf := bellmanLiftIntegrand_contDiffOn alpha zeta hzglobal
  intro q hq
  obtain ⟨U, hU, hqU, _, a, b, ha, _, hwindow⟩ :=
    bellman_compact_test_local_radius_window zeta hc hs q hq
  let K : Set BellmanPositiveTime := {r | r.val ∈ Icc a b}
  have hK : IsCompact K := bellmanRadiusWindow_isCompact a b ha
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let mu : Measure K := Measure.comap Subtype.val bellmanPositiveTimeVolume
  let : IsFiniteMeasure mu := bellman_radius_window_volume_finite K hK
  let radius : K → ℝ := fun r => r.val.val
  have hr : Continuous radius := continuous_subtype_val.comp continuous_subtype_val
  have hrp : ∀ r : K, 0 < radius r := fun r => r.val.property
  have hI :=
    bellman_joint_contDiff_integral mu hU radius hr hrp
      (bellmanLiftIntegrand alpha zeta) (hf.mono (prod_mono (subset_univ U) Subset.rfl))
  have he : lift alpha zeta =ᶠ[𝓝 q]
      fun x => ∫ r : K, bellmanLiftIntegrand alpha zeta (x, radius r) ∂mu := by
    filter_upwards [hU.mem_nhds hqU] with x hx
    apply bellman_integral_compact_radius_subtype K hK
    intro r hrK
    have hzero : zeta (bellmanPlaneDilation r.val x) = 0 := by
      by_contra hn
      exact hrK (hwindow x hx r (subset_tsupport zeta hn))
    simp only [hzero, mul_zero]
  have hAt :=
    ((hI q hqU).contDiffAt (hU.mem_nhds hqU)).congr_of_eventuallyEq he
  exact hAt.contDiffWithinAt
end

section
open Filter Topology
/-- The joint derivative in a spatial direction has the literal dilation chain factor. -/
theorem bellmanLiftIntegrand_spatial_fderiv
    (hz : ContDiff ℝ 1 zeta) (q : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (e : ℝ × ℝ) :
    fderiv ℝ (bellmanLiftIntegrand alpha zeta) (q, r) (e, 0) =
      r ^ (-1 - alpha) * fderiv ℝ zeta (bellmanPlaneDilation r q)
        (bellmanDilationLinear r e) := by
  have hf := bellmanLiftIntegrand_contDiffOn_order 1 alpha zeta hz
  have hd :=
    ((hf (q, r) ⟨trivial, hr⟩).contDiffAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hr⟩)).differentiableAt (by norm_num)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0
  have hpair : HasFDerivAt (fun x : ℝ × ℝ => (x, r)) L q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const r q)
  have hcomp := hd.hasFDerivAt.comp q hpair
  have hslice := (((hz.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt).comp q
    (bellmanDilationLinear r).hasFDerivAt).const_mul (r ^ (-1 - alpha))
  change HasFDerivAt (fun x => bellmanLiftIntegrand alpha zeta (x, r)) _ q at hslice
  have he := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D e) (hcomp.unique hslice)
  simpa only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, smul_apply, smul_eq_mul,
    show bellmanDilationLinear r q = bellmanPlaneDilation r q from rfl] using he
end

section
open MeasureTheory Filter Topology
section
variable (hz : ContDiffOn ℝ 1 zeta bellmanPuncturedSet) (hc : HasCompactSupport zeta) (hs : tsupport zeta ⊆ bellmanPuncturedSet) (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet)
include hz hc hs hq

/-- The first derivative is the integral of the actual dilated test derivative. -/
theorem bellman_lift_fderiv (e : ℝ × ℝ) :
    fderiv ℝ (lift alpha zeta) q e =
      ∫ r : BellmanPositiveTime, r.val ^ (-1 - alpha) *
        fderiv ℝ zeta (bellmanPlaneDilation r.val q) (bellmanDilationLinear r.val e)
        ∂bellmanPositiveTimeVolume := by
  have hzglobal := bellman_compact_test_contDiff_order 1 zeta hz hs
  have hf := bellmanLiftIntegrand_contDiffOn_order 1 alpha zeta hzglobal
  obtain ⟨U, hU, hqU, _, a, b, ha, _, hwindow⟩ :=
    bellman_compact_test_local_radius_window zeta hc hs q hq
  let K : Set BellmanPositiveTime := {r | r.val ∈ Icc a b}
  have hK : IsCompact K := bellmanRadiusWindow_isCompact a b ha
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let mu : Measure K := Measure.comap Subtype.val bellmanPositiveTimeVolume
  let : IsFiniteMeasure mu := bellman_radius_window_volume_finite K hK
  let radius : K → ℝ := fun r => r.val.val
  have hr : Continuous radius := continuous_subtype_val.comp continuous_subtype_val
  have hrp : ∀ r : K, 0 < radius r := fun r => r.val.property
  have he : lift alpha zeta =ᶠ[𝓝 q]
      fun x => ∫ r : K, bellmanLiftIntegrand alpha zeta (x, radius r) ∂mu := by
    filter_upwards [hU.mem_nhds hqU] with x hx
    apply bellman_integral_compact_radius_subtype K hK
    intro r hrK
    have hzero : zeta (bellmanPlaneDilation r.val x) = 0 := by
      by_contra hn
      exact hrK (hwindow x hx r (subset_tsupport zeta hn))
    simp only [hzero, mul_zero]
  rw [he.fderiv_eq]
  rw [bellman_joint_integral_fderiv mu hU radius hr hrp
    (bellmanLiftIntegrand alpha zeta) (hf.mono (prod_mono (subset_univ U) Subset.rfl))
    q hqU e]
  simp_rw [bellmanLiftIntegrand_spatial_fderiv alpha zeta hzglobal _ _ (hrp _)]
  symm
  apply bellman_integral_compact_radius_subtype K hK
  intro r hrK
  have hn : bellmanPlaneDilation r.val q ∉ tsupport zeta :=
    fun ht => hrK (hwindow q hqU r ht)
  rw [fderiv_of_notMem_tsupport ℝ hn]
  simp only [zero_apply, mul_zero]

/-- The first position derivative is the lift of the first test jet with its shifted weight. -/
theorem bellman_lift_dx :
    bellmanDx (lift alpha zeta) q = lift (alpha - 3) (bellmanDx zeta) q := by
  rw [bellmanDx, bellman_lift_fderiv alpha zeta hz hc hs q hq, lift]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only
  have hv : bellmanDilationLinear r.val ((1 : ℝ), 0) = r.val ^ 3 • ((1 : ℝ), 0) := by
    simp [bellmanDilationLinear, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hv, map_smul, smul_eq_mul, ← mul_assoc]
  have hp : r.val ^ (-1 - alpha) * r.val ^ 3 = r.val ^ (-1 - (alpha - 3)) := by
    rw [← rpow_natCast, ← rpow_add r.property]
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
  have hv : bellmanDilationLinear r.val ((0 : ℝ), 1) = r.val • ((0 : ℝ), 1) := by
    simp [bellmanDilationLinear, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hv, map_smul, smul_eq_mul, ← mul_assoc]
  have hp : r.val ^ (-1 - alpha) * r.val = r.val ^ (-1 - (alpha - 1)) := by
    nth_rw 2 [← rpow_one r.val]
    rw [← rpow_add r.property]
    congr 1
    ring
  rw [hp]
  rfl

end

/-- The second velocity derivative is the lift of the second test jet with its shifted weight. -/
theorem bellman_lift_dvv
    (hz : ContDiffOn ℝ 2 zeta bellmanPuncturedSet) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) (q : ℝ × ℝ)
    (hq : q ∈ bellmanPuncturedSet) :
    bellmanDvv (lift alpha zeta) q = lift (alpha - 2) (bellmanDvv zeta) q := by
  have hv : ContDiffOn ℝ 1 (bellmanDv zeta) bellmanPuncturedSet :=
    (hz.fderiv_of_isOpen bellmanPuncturedSet_isOpen (m := 1) (by norm_num)).clm_apply
      contDiffOn_const
  have he : bellmanDv (lift alpha zeta) =ᶠ[𝓝 q] lift (alpha - 1) (bellmanDv zeta) := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with x hx
    exact bellman_lift_dv alpha zeta (hz.of_le (by norm_num)) hc hs x hx
  change fderiv ℝ (bellmanDv (lift alpha zeta)) q (0, 1) = _
  rw [he.fderiv_eq]
  change bellmanDv (lift (alpha - 1) (bellmanDv zeta)) q = _
  rw [bellman_lift_dv (alpha - 1) (bellmanDv zeta) hv (hc.fderiv_apply ℝ (0, 1))
    ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hs) q hq]
  have heq : alpha - 1 - 1 = alpha - 2 := by ring
  rw [heq]
  rfl
end

section
open MeasureTheory
/-- The oriented interval primitive of a real measure with a continuous scalar weight. -/
def bellmanMeasurePrimitive (μ : Measure ℝ) (g : ℝ → ℝ) (a y : ℝ) : ℝ :=
  ∫ z in a..y, g z ∂μ

/-- A continuous weight is integrable on every finite interval of a locally finite real
measure. -/
theorem bellmanMeasureWeight_intervalIntegrable (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable g μ a b := hg.continuousOn.intervalIntegrable

/-- The interval primitive of an arbitrary locally finite measure is measurable, even with
atoms. -/
theorem bellmanMeasurePrimitive_stronglyMeasurable (μ : Measure ℝ) [SFinite μ]
    (g : ℝ → ℝ) (hg : Measurable g) (a : ℝ) :
    StronglyMeasurable (bellmanMeasurePrimitive μ g a) := by
  let A : Set (ℝ × ℝ) := {w | a < w.2 ∧ w.2 ≤ w.1}
  let B : Set (ℝ × ℝ) := {w | w.1 < w.2 ∧ w.2 ≤ a}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hfa :=
    ((hg.comp measurable_snd).indicator hA).stronglyMeasurable
  have hfb :=
    ((hg.comp measurable_snd).indicator hB).stronglyMeasurable
  have ha := hfa.integral_prod_right' (ν := μ)
  have hb := hfb.integral_prod_right' (ν := μ)
  have he : bellmanMeasurePrimitive μ g a =
      (fun y => ∫ z, A.indicator (fun w : ℝ × ℝ => g w.2) (y, z) ∂μ) -
      (fun y => ∫ z, B.indicator (fun w : ℝ × ℝ => g w.2) (y, z) ∂μ) := by
    funext y
    unfold bellmanMeasurePrimitive intervalIntegral
    have heA : (fun z => A.indicator (fun w : ℝ × ℝ => g w.2) (y, z)) =
        (Ioc a y).indicator g := by
      funext z
      rfl
    have heB : (fun z => B.indicator (fun w : ℝ × ℝ => g w.2) (y, z)) =
        (Ioc y a).indicator g := by
      funext z
      rfl
    simp
    rw [heA, heB, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  rw [he]
  exact ha.sub hb

/-- Oriented measure primitives have the exact additive interval increment. -/
theorem bellmanMeasurePrimitive_sub (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (g : ℝ → ℝ) (hg : Continuous g) (a b y : ℝ) :
    bellmanMeasurePrimitive μ g a y - bellmanMeasurePrimitive μ g a b =
      ∫ z in b..y, g z ∂μ := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (bellmanMeasureWeight_intervalIntegrable μ g hg a b)
    (bellmanMeasureWeight_intervalIntegrable μ g hg b y)
  change (∫ z in a..y, g z ∂μ) - (∫ z in a..b, g z ∂μ) = _
  linarith
end

end HypoellipticAleksandrov.KineticAleksandrov

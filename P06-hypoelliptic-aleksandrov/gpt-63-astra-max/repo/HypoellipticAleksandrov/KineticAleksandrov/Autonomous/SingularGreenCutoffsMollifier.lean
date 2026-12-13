module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionMollification
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! # C² parameter integration with integrable jet bounds and a null exceptional set -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory Filter
open scoped Topology

/-- Dominated C² jets give actual C² regularity of their parameter integral. -/
theorem singular_parameter_integral_contDiffOn_two
    {E F A} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace A] (mu : Measure A)
    {U} (hU : IsOpen U)
    (f : E → A → F) (f' : E → A → E →L[ℝ] F)
    (f'' : E → A → E →L[ℝ] (E →L[ℝ] F))
    b0 b1 b2 (hb0 : Integrable b0 mu) (hb1 : Integrable b1 mu)
    (hb2 : Integrable b2 mu)
    (hm0 : ∀ x ∈ U, AEStronglyMeasurable (f x) mu)
    (hm1 : ∀ x ∈ U, AEStronglyMeasurable (f' x) mu)
    (hm2 : ∀ x ∈ U, AEStronglyMeasurable (f'' x) mu)
    (hn0 : ∀ᵐ a ∂mu, ∀ x ∈ U, ‖f x a‖ ≤ b0 a)
    (hn1 : ∀ᵐ a ∂mu, ∀ x ∈ U, ‖f' x a‖ ≤ b1 a)
    (hn2 : ∀ᵐ a ∂mu, ∀ x ∈ U, ‖f'' x a‖ ≤ b2 a)
    (hd0 : ∀ᵐ a ∂mu, ∀ x ∈ U, HasFDerivAt (fun y => f y a) (f' x a) x)
    (hd1 : ∀ᵐ a ∂mu, ∀ x ∈ U, HasFDerivAt (fun y => f' y a) (f'' x a) x)
    (hc2 : ∀ᵐ a ∂mu, ContinuousOn (fun x => f'' x a) U) :
    ContDiffOn ℝ 2 (fun x => ∫ a, f x a ∂mu) U ∧
      (∀ x ∈ U, HasFDerivAt (fun y => ∫ a, f y a ∂mu) (∫ a, f' x a ∂mu) x) ∧
      (∀ x ∈ U, HasFDerivAt (fun y => ∫ a, f' y a ∂mu) (∫ a, f'' x a ∂mu) x) := by
  have hi0 x hx :=
    hb0.mono' (hm0 x hx) (hn0.mono (fun a ha => ha x hx))
  have hi1 x hx :=
    hb1.mono' (hm1 x hx) (hn1.mono (fun a ha => ha x hx))
  have hd0I x (hx : x ∈ U) :
      HasFDerivAt (∫ a, f · a ∂mu) (∫ a, f' x a ∂mu) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
    · filter_upwards [hU.mem_nhds hx] with y hy
      exact hm0 y hy
    · exact hi0 x hx
    · exact hm1 x hx
    · exact hn1
    · exact hb1
    · exact hd0
  have hd1I x (hx : x ∈ U) :
      HasFDerivAt (∫ a, f' · a ∂mu) (∫ a, f'' x a ∂mu) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
    · filter_upwards [hU.mem_nhds hx] with y hy
      exact hm1 y hy
    · exact hi1 x hx
    · exact hm2 x hx
    · exact hn2
    · exact hb2
    · exact hd1
  refine ⟨?_, hd0I, hd1I⟩
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨fun y => ∫ a, f' y a ∂mu, ⟨U, hU.mem_nhds hx, hd0I⟩, ?_⟩
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨fun y => ∫ a, f'' y a ∂mu, ⟨U, hU.mem_nhds hx, hd1I⟩, ?_⟩
  refine contDiffAt_zero.mpr ⟨U, hU.mem_nhds hx, ?_⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact hm2 y hy
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact hn2.mono (fun a ha => ha y hy)
  · exact hb2
  · exact hc2.mono (fun a ha => ha.continuousAt (hU.mem_nhds hx))

open HypoellipticAleksandrov

/-! # Reference position and velocity increments from the actual homogeneous jets -/

/-! # Position-fiber majorants of the actual homogeneous Bellman jets -/

/-! # Literal first and second parameter jets of position convolution -/

/-- The scalar position projection used by the parameter jets. -/
def barrierPositionProjection : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

/-- The scalar velocity projection used by the parameter jets. -/
def barrierVelocityProjection : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The actual position convolution integrand, with the integration variable fixed. -/
def barrierConvolutionIntegrand (κ : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) (Y : ℝ) : ℝ := κ (q.1 - Y) * bellmanOriginExtension phi (Y, q.2)

/-- The first parameter jet of the actual convolution integrand. -/
def barrierConvolutionJet (κ : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) (Y : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (deriv κ (q.1 - Y) * bellmanOriginExtension phi (Y, q.2)) • barrierPositionProjection +
    (κ (q.1 - Y) * bellmanDv phi (Y, q.2)) • barrierVelocityProjection

/-- The second parameter jet, displaying only position kernel and velocity source derivatives. -/
def barrierConvolutionSecondJet (κ : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) (Y : ℝ) : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  ((deriv (deriv κ) (q.1 - Y) * bellmanOriginExtension phi (Y, q.2)) •
      barrierPositionProjection + (deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2)) •
      barrierVelocityProjection).smulRight barrierPositionProjection +
    ((deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2)) • barrierPositionProjection +
      (κ (q.1 - Y) * bellmanDvv phi (Y, q.2)) • barrierVelocityProjection).smulRight
      barrierVelocityProjection

/-- The extension's velocity slice is differentiable at every nonzero position. -/
theorem barrier_slice_hasFDerivAt
    {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) q Y (hY : Y ≠ 0) :
    HasFDerivAt (fun p => bellmanOriginExtension phi (Y, p.2))
      (bellmanDv phi (Y, q.2) • barrierVelocityProjection) q := by
  have hq : (Y, q.2) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
  exact ((bellman_hasDerivAt_second
    ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
      (by norm_num))).congr_of_eventuallyEq
    ((HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BarrierRegularization.barrierExtension_eventuallyEq phi hq).comp_tendsto
      ((continuous_const.prodMk continuous_id).tendsto q.2))).comp_hasFDerivAt q hasFDerivAt_snd

/-! # Transparent norm bounds for the position-convolution parameter jets -/

/-- A scalar combination of the two coordinate projections has its elementary norm bound. -/
theorem barrier_projection_norm_le a b :
    ‖a • barrierPositionProjection + b • barrierVelocityProjection‖ ≤ |a| + |b| :=
      (norm_add_le _ _).trans_eq (by
        simp [norm_smul, Real.norm_eq_abs, barrierPositionProjection, barrierVelocityProjection,
          ContinuousLinearMap.norm_fst, ContinuousLinearMap.norm_snd, mul_one])

/-- The second convolution jet needs only the locally integrable second velocity majorant. -/
theorem barrierConvolutionSecondJet_norm_le κ phi
    q Y :
    ‖barrierConvolutionSecondJet κ phi q Y‖ ≤
      |deriv (deriv κ) (q.1 - Y)| * |bellmanOriginExtension phi (Y, q.2)| +
        2 * |deriv κ (q.1 - Y)| * |bellmanDv phi (Y, q.2)| +
          |κ (q.1 - Y)| * |bellmanDvv phi (Y, q.2)| := by
  unfold barrierConvolutionSecondJet
  have h1 := barrier_projection_norm_le
    (deriv (deriv κ) (q.1 - Y) * bellmanOriginExtension phi (Y, q.2))
    (deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2))
  have h2 := barrier_projection_norm_le
    (deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2))
    (κ (q.1 - Y) * bellmanDvv phi (Y, q.2))
  have hh := norm_add_le
    ((deriv (deriv κ) (q.1 - Y) * bellmanOriginExtension phi (Y, q.2)) •
      barrierPositionProjection + (deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2)) •
      barrierVelocityProjection |>.smulRight barrierPositionProjection)
    ((deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2)) • barrierPositionProjection +
      (κ (q.1 - Y) * bellmanDvv phi (Y, q.2)) • barrierVelocityProjection
        |>.smulRight barrierVelocityProjection)
  have hX : ‖barrierPositionProjection‖ = 1 := ContinuousLinearMap.norm_fst ℝ ℝ ℝ
  have hv : ‖barrierVelocityProjection‖ = 1 := ContinuousLinearMap.norm_snd ℝ ℝ ℝ
  simp only [ContinuousLinearMap.norm_smulRight_apply, hX, hv, mul_one] at hh
  simp only [abs_mul] at h1 h2
  linarith

/-! # Measurability and regularity of the literal position-convolution jets -/

/-- Both scalar kernel derivatives used in the second parameter jet are continuous. -/
theorem barrier_kernel_derivatives_continuous (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) :
    Continuous (deriv κ) ∧ Continuous (deriv (deriv κ)) := ⟨hκ.continuous_deriv (by norm_num), (hκ.deriv').continuous_deriv_one⟩

/-- Scalar measurable coefficients give a measurable coordinate linear form. -/
theorem barrier_projection_measurable {T} [MeasurableSpace T]
    {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => a x • barrierPositionProjection + b x • barrierVelocityProjection) :=
  (ha.smul measurable_const).add (hb.smul measurable_const)

/-- Scalar continuous coefficients give a continuous coordinate linear form. -/
theorem barrier_projection_continuous {T} [TopologicalSpace T]
    {a b : T → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => a x • barrierPositionProjection + b x • barrierVelocityProjection) :=
  (ha.smul continuous_const).add (hb.smul continuous_const)

section
variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha)
  (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ)
include h ha hκ

/-- Both convolution parameter jets are measurable in the position integration variable. -/
theorem barrierConvolutionJets_measurable q :
    Measurable (barrierConvolutionJet κ phi q) ∧
      Measurable (barrierConvolutionSecondJet κ phi q) := by
  obtain ⟨hk1, hk2⟩ := barrier_kernel_derivatives_continuous κ hκ
  have hm0 : Measurable (fun Y => bellmanOriginExtension phi (Y, q.2)) :=
    (h.origin_extension_continuous ha).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hm1 : Measurable (fun Y => bellmanDv phi (Y, q.2)) :=
    (measurable_of_continuousOn_compl_singleton (0, 0) (h.directional_contDiffOn (0, 1)).continuousOn).comp (measurable_id.prodMk
    measurable_const)
  have hm2 : Measurable (fun Y => bellmanDvv phi (Y, q.2)) :=
    (measurable_of_continuousOn_compl_singleton (0, 0) h.dvv_continuousOn).comp (measurable_id.prodMk
    measurable_const)
  have hk0 : Measurable (fun Y => κ (q.1 - Y)) := hκ.continuous.measurable.comp
    (measurable_const.sub measurable_id)
  have hk1' : Measurable (fun Y => deriv κ (q.1 - Y)) := hk1.measurable.comp
    (measurable_const.sub measurable_id)
  have hk2' : Measurable (fun Y => deriv (deriv κ) (q.1 - Y)) := hk2.measurable.comp
    (measurable_const.sub measurable_id)
  constructor
  · exact barrier_projection_measurable (hk1'.mul hm0) (hk0.mul hm1)
  · let LX := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip
      barrierPositionProjection
    let Lv := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip
      barrierVelocityProjection
    exact (LX.continuous.measurable.comp (barrier_projection_measurable (hk2'.mul hm0) (hk1'.mul hm1))).add (Lv.continuous.measurable.comp
      (barrier_projection_measurable (hk1'.mul hm1) (hk0.mul hm2)))

/-- The second convolution parameter jet is continuous off the null integration position. -/
theorem barrierConvolutionSecondJet_continuous Y (hY : Y ≠ 0) :
    Continuous (fun q => barrierConvolutionSecondJet κ phi q Y) := by
  obtain ⟨hk1, hk2⟩ := barrier_kernel_derivatives_continuous κ hκ
  have hmap : MapsTo (fun q : ℝ × ℝ => (Y, q.2)) univ bellmanPuncturedSet :=
    fun _ _ he => hY (congrArg Prod.fst he)
  have hc : ContinuousOn (fun q : ℝ × ℝ => (Y, q.2)) univ :=
    (continuous_const.prodMk continuous_snd).continuousOn
  have hv := continuousOn_univ.mp ((h.directional_contDiffOn (0, 1)).continuousOn.comp hc hmap)
  have hk1' : Continuous (fun q : ℝ × ℝ => deriv κ (q.1 - Y)) := hk1.comp (continuous_fst.sub
    continuous_const)
  let LX := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip
    barrierPositionProjection
  let Lv := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip
    barrierVelocityProjection
  exact (LX.continuous.comp (barrier_projection_continuous ((hk2.comp
    (continuous_fst.sub continuous_const)).mul
    ((h.origin_extension_continuous ha).comp (continuous_const.prodMk continuous_snd))) (hk1'.mul hv))).add (Lv.continuous.comp
    (barrier_projection_continuous (hk1'.mul hv) ((hκ.continuous.comp (continuous_fst.sub
      continuous_const)).mul
      (continuousOn_univ.mp (h.dvv_continuousOn.comp hc hmap)))))

end

/-! # Compact windows and scalar jet bounds for position convolution -/

/-- Position convolution of the continuous extension, in physical coordinate order. -/
def positionBarrierConvolution (κ : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ Y, barrierConvolutionIntegrand κ phi q Y

/-- Compact scalar kernels and both derivatives have simultaneous finite global bounds. -/
theorem barrier_kernel_uniform_bounds (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ)
    (hs : HasCompactSupport κ) :
    ∃ K0 K1 K2, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧
      (∀ x, |κ x| ≤ K0) ∧ (∀ x, |deriv κ x| ≤ K1) ∧
        ∀ x, |deriv (deriv κ) x| ≤ K2 := by
  obtain ⟨hc1, hc2⟩ := barrier_kernel_derivatives_continuous κ hκ
  obtain ⟨K0, hb0⟩ := hκ.continuous.bounded_above_of_compact_support hs
  obtain ⟨K1, hb1⟩ := hc1.bounded_above_of_compact_support hs.deriv
  obtain ⟨K2, hb2⟩ := hc2.bounded_above_of_compact_support hs.deriv.deriv
  refine ⟨max K0 0, max K1 0, max K2 0, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, ?_, ?_, ?_⟩
  · exact fun x => (hb0 x).trans (le_max_left K0 0)
  · exact fun x => (hb1 x).trans (le_max_left K1 0)
  · exact fun x => (hb2 x).trans (le_max_left K2 0)

/-- Both scalar coordinates of a parameter in the unit ball stay in their unit intervals. -/
theorem barrier_parameter_ball_bounds {q q0 : ℝ × ℝ} (hq : q ∈ Metric.ball q0 1) :
    |q.1 - q0.1| < 1 ∧ |q.2 - q0.2| < 1 := ⟨(norm_fst_le (q -
    q0)).trans_lt hq,
    (norm_snd_le (q -
      q0)).trans_lt hq⟩

/-! # Actual C² regularity of position smoothing, including zero velocity -/

section
variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha)
  (ha1 : alpha < 1) (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) (hs : HasCompactSupport κ)
include h ha ha1 hκ hs

/-- Position smoothing is C² on the entire physical plane, without a regularity premise. -/
theorem positionBarrierConvolution_jet_spec :
    ∀ q0,
      ContDiffAt ℝ 2 (positionBarrierConvolution κ phi) q0 ∧
      HasFDerivAt (positionBarrierConvolution κ phi) (∫ Y, barrierConvolutionJet κ phi q0 Y) q0 ∧
      HasFDerivAt (fun q => ∫ Y, barrierConvolutionJet κ phi q Y)
        (∫ Y, barrierConvolutionSecondJet κ phi q0 Y) q0 := by
  intro q0
  obtain ⟨R, hR, hwindow⟩ :
    ∃ R, 0 < R ∧ ∀ q ∈ Metric.ball q0 1, ∀ Y, Y ∉ Icc (-R) R →
    κ (q.1 - Y) = 0 ∧ deriv κ (q.1 - Y) = 0 ∧ deriv (deriv κ) (q.1 - Y) = 0 := by
    obtain ⟨S, hS, hSb⟩ := hs.isBounded.exists_pos_norm_lt
    let R := |q0.1| + S + 2
    refine ⟨R, by positivity, fun q hq Y hY => ?_⟩
    have hn : q.1 - Y ∉ tsupport κ := by
      intro ht
      have hsmall := hSb (q.1 - Y) ht
      rw [Real.norm_eq_abs] at hsmall
      have hqabs : |q.1| ≤ |q0.1| + |q.1 - q0.1| := by
        grind
      have hYabs : |Y| ≤ |q.1| + |Y - q.1| := by
        grind
      have hYlarge := lt_of_not_ge (fun hh => hY (abs_le.mp hh))
      rw [abs_sub_comm Y q.1] at hYabs
      linarith only [hqabs, ((barrier_parameter_ball_bounds hq).1), hYabs, hsmall, hYlarge]
    exact ⟨image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn,
      deriv_of_notMem_tsupport (fun hh => hn (tsupport_deriv_subset hh))⟩
  let K := Icc (-R) R
  let U := Metric.ball q0 1
  let mu := volume.restrict K
  have hmu : IsFiniteMeasure mu := by
    constructor
    simp
  let := hmu
  obtain ⟨K0, K1, K2, hK0, hK1, hK2, hbκ0, hbκ1, hbκ2⟩ :=
    barrier_kernel_uniform_bounds κ hκ hs
  obtain ⟨_, _, hv, hvv⟩ := h.origin_jet_bounds
  obtain ⟨Cv, hCv, hbv⟩ := hv
  obtain ⟨Cvv, hCvv, hbvv⟩ := hvv
  have hψ := h.origin_extension_continuous ha
  obtain ⟨B0, hB0b⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := q0.2 - 1) (b := q0.2 + 1))).exists_bound_of_continuousOn
      hψ.continuousOn
  let B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hbphi (q : ℝ × ℝ) (hq : q ∈ U) (Y : ℝ) (hY : Y ∈ K) :
      |bellmanOriginExtension phi (Y, q.2)| ≤ B := by
    have hh := hB0b (Y, q.2) ⟨hY, (by
      have hh := abs_lt.mp ((barrier_parameter_ball_bounds hq).2)
      constructor <;> linarith only [hh.1, hh.2])⟩
    exact hh.trans (le_max_left _ _)
  let p1 := (alpha - 1) / 3
  let p2 := (alpha - 2) / 3
  let b0 := fun _ : ℝ => K0 * B
  let b1 := fun Y : ℝ => K1 * B + K0 * Cv * |Y| ^ p1
  let b2 := fun Y : ℝ => K2 * B + 2 * K1 * Cv * |Y| ^ p1 + K0 * Cvv * |Y| ^ p2
  have hi1 : Integrable (fun Y : ℝ => |Y| ^ p1) mu :=
    (bellman_abs_rpow_locallyIntegrable p1 (by dsimp [p1]; linarith))
      |>.integrableOn_isCompact isCompact_Icc
  let : TopologicalSpace.PseudoMetrizableSpace
      ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := by
    let m : PseudoMetricSpace ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := inferInstance
    exact ⟨⟨m.toUniformSpace, rfl, inferInstance⟩⟩
  have hmeas0 (q : ℝ × ℝ) : Measurable (barrierConvolutionIntegrand κ phi q) :=
    (hκ.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
      (hψ.measurable.comp (measurable_id.prodMk measurable_const))
  have hmeas1 q := (barrierConvolutionJets_measurable h ha κ hκ q).1
  have hmeas2 q := (barrierConvolutionJets_measurable h ha κ hκ q).2
  have hae : ∀ᵐ Y ∂mu, Y ∈ K ∧ Y ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with Y hY hn
    exact ⟨hY, hn⟩
  have hs2 : ContDiffOn ℝ 2 (fun q => ∫ Y, barrierConvolutionIntegrand κ phi q Y ∂mu) U ∧
      (∀ q ∈ U, HasFDerivAt (fun p => ∫ Y, barrierConvolutionIntegrand κ phi p Y ∂mu)
        (∫ Y, barrierConvolutionJet κ phi q Y ∂mu) q) ∧
      (∀ q ∈ U, HasFDerivAt (fun p => ∫ Y, barrierConvolutionJet κ phi p Y ∂mu)
        (∫ Y, barrierConvolutionSecondJet κ phi q Y ∂mu) q) := by
    apply singular_parameter_integral_contDiffOn_two mu Metric.isOpen_ball
      (barrierConvolutionIntegrand κ phi) (barrierConvolutionJet κ phi)
      (barrierConvolutionSecondJet κ phi) b0 b1 b2 (integrable_const _)
        ((integrable_const _).add (hi1.const_mul (K0 * Cv))) (((integrable_const _).add
        (hi1.const_mul (2 * K1 * Cv))).add (((bellman_abs_rpow_locallyIntegrable p2 (by dsimp [p2]; linarith))
          |>.integrableOn_isCompact isCompact_Icc).const_mul (K0 * Cvv)))
      (fun q _ => (hmeas0 q).aestronglyMeasurable)
      (fun q _ => (hmeas1 q).aestronglyMeasurable)
      (fun q _ => (hmeas2 q).aestronglyMeasurable)
    · filter_upwards [hae] with Y hY
      intro q hq
      rw [barrierConvolutionIntegrand, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hbκ0 _) (hbphi q hq Y hY.1) (abs_nonneg _) hK0
    · filter_upwards [hae] with Y hY
      intro q hq
      have hvb := HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BarrierRegularization.barrier_position_fiber_bound (alpha - 1) (by linarith) _ Cv hCv hbv
        Y q.2 hY.2
      apply (show ‖barrierConvolutionJet κ phi q Y‖ ≤ |deriv κ (q.1 - Y)| * |bellmanOriginExtension phi (Y, q.2)| + |κ (q.1 - Y)| * |bellmanDv phi (Y, q.2)| from by
          simpa [barrierConvolutionJet] using
            barrier_projection_norm_le
              (deriv κ (q.1 - Y) * bellmanOriginExtension phi (Y, q.2))
              (κ (q.1 - Y) * bellmanDv phi (Y, q.2))).trans
      calc
        _ ≤ K1 * B + K0 * (Cv * |Y| ^ ((alpha - 1) / 3)) := by
          gcongr
          all_goals first
          | exact hbκ1 _
          | exact hbphi q hq Y hY.1
          | exact hbκ0 _
        _ = _ := by ring
    · filter_upwards [hae] with Y hY
      intro q hq
      have hvb := HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BarrierRegularization.barrier_position_fiber_bound (alpha - 1) (by linarith) _ Cv hCv hbv
        Y q.2 hY.2
      have hvvb := HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BarrierRegularization.barrier_position_fiber_bound (alpha - 2) (by linarith) _ Cvv hCvv hbvv
        Y q.2 hY.2
      apply (barrierConvolutionSecondJet_norm_le κ phi q Y).trans
      calc
        _ ≤ K2 * B + 2 * K1 * (Cv * |Y| ^ ((alpha - 1) / 3)) +
            K0 * (Cvv * |Y| ^ ((alpha - 2) / 3)) := by
          gcongr
          all_goals first
          | exact hbκ2 _
          | exact hbphi q hq Y hY.1
          | exact hbκ1 _
          | exact hvb
          | exact hbκ0 _
        _ = _ := by ring
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with Y hY
      intro q _
      have hh := (((hκ.differentiable (by norm_num) (q.1 - Y)).hasDerivAt).comp_hasFDerivAt q
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const Y)).mul (barrier_slice_hasFDerivAt h q Y hY)
      convert hh using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        simp [barrierConvolutionJet, barrierPositionProjection, barrierVelocityProjection]
        ring
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with Y hY
      intro q _
      have hk := ((hκ.differentiable (by norm_num) (q.1 - Y)).hasDerivAt).comp_hasFDerivAt q
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const Y)
      have hk' := ((hκ.differentiable_deriv_two (q.1 - Y)).hasDerivAt).comp_hasFDerivAt q
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const Y)
      have hh := ((hk'.mul (barrier_slice_hasFDerivAt h q Y hY)).smul_const barrierPositionProjection).add
        ((hk.mul (show HasFDerivAt (fun p => bellmanDv phi (Y, p.2)) (bellmanDvv phi (Y, q.2) • barrierVelocityProjection) q from by
            have hq : (Y, q.2) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
            exact (bellman_hasDerivAt_second (((h.directional_contDiffOn (0, 1)).contDiffAt
              (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt (by norm_num))).comp_hasFDerivAt q hasFDerivAt_snd)).smul_const barrierVelocityProjection)
      convert hh using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        apply ContinuousLinearMap.ext
        intro u
        simp [barrierConvolutionSecondJet, barrierPositionProjection, barrierVelocityProjection]
        ring
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with Y hY
      exact (barrierConvolutionSecondJet_continuous h ha κ hκ Y hY).continuousOn
  have he : positionBarrierConvolution κ phi =ᶠ[𝓝 q0]
      fun q => ∫ Y, barrierConvolutionIntegrand κ phi q Y ∂mu := by
    filter_upwards [Metric.ball_mem_nhds q0 (by norm_num : (0 : ℝ) < 1)] with q hq
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) ?_).symm
    intro Y hY
    rw [barrierConvolutionIntegrand, (hwindow q hq Y hY).1, zero_mul]
  have hq0 : q0 ∈ U := Metric.mem_ball_self (by norm_num)
  have he1 : (fun q => ∫ Y, barrierConvolutionJet κ phi q Y) =ᶠ[𝓝 q0]
      fun q => ∫ Y, barrierConvolutionJet κ phi q Y ∂mu := by
    filter_upwards [Metric.ball_mem_nhds q0 (by norm_num : (0 : ℝ) < 1)] with q hq
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) ?_).symm
    intro Y hY
    obtain ⟨h0, h1, _⟩ := hwindow q hq Y hY
    simp [barrierConvolutionJet, h0, h1]
  have he2 : (∫ Y, barrierConvolutionSecondJet κ phi q0 Y) =
      ∫ Y, barrierConvolutionSecondJet κ phi q0 Y ∂mu := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) ?_).symm
    intro Y hY
    obtain ⟨h0, h1, h2⟩ := hwindow q0 hq0 Y hY
    simp only [barrierConvolutionSecondJet, h0, h1, h2, zero_mul, zero_smul, add_zero,
      ContinuousLinearMap.zero_smulRight]
    apply ContinuousLinearMap.ext
    intro w
    apply ContinuousLinearMap.ext
    intro u
    simp only [add_apply, zero_apply, zero_add]
  refine ⟨((hs2.1 q0 hq0).contDiffAt (Metric.ball_mem_nhds q0 (by norm_num))).congr_of_eventuallyEq he, ?_, ?_⟩
  · rw [he1.eq_of_nhds]
    exact (hs2.2.1 q0 hq0).congr_of_eventuallyEq he
  · rw [he2]
    exact (hs2.2.2 q0 hq0).congr_of_eventuallyEq he1

/-- Position smoothing is C² on the entire physical plane, including zero velocity. -/
theorem positionBarrierConvolution_contDiff :
    ContDiff ℝ 2 (positionBarrierConvolution κ phi) := by
  rw [contDiff_iff_contDiffAt]
  exact fun q => (positionBarrierConvolution_jet_spec h ha ha1 κ hκ hs q).1

end

/-! # Joint-plane regularity of the position-regularized barrier -/

/-- Position smoothing has joint C² regularity required by the compact Green API. -/
theorem barrier_position_regularization_joint {alpha} {phi}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    eta (heta : IsNonnegativeUnitSmoothMollifier eta) :
    ContDiff ℝ 2 (positionConvolution eta (bellmanOriginExtension phi)) :=
      positionBarrierConvolution_contDiff h ha ha1 eta
        (heta.1.of_le (by simp)) heta.2.1

/-! # Position convolution preserves the coordinate modulus -/

/-- The position convolution can integrate the mollifier at a fixed displacement. -/
theorem positionConvolution_displacement eta Phi
    q :
    positionConvolution eta Phi q = ∫ Y, eta Y * Phi (q.1 - Y, q.2) := by
  simpa [positionConvolution] using (integral_sub_left_eq_self
    (fun Y => eta (q.1 - Y) * Phi (Y, q.2)) volume q.1).symm

/-- Continuous barrier fibers against a fixed compact mollifier are genuinely integrable. -/
theorem positionConvolution_displacement_integrable eta
    (heta : IsNonnegativeUnitSmoothMollifier eta) Phi
    (hPhi : Continuous Phi) (q : ℝ × ℝ) :
    Integrable (fun Y => eta Y * Phi (q.1 - Y, q.2)) volume := (heta.1.continuous.mul
    (hPhi.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).integrable_of_hasCompactSupport heta.2.1.mul_right

/-- A nonnegative normalized position convolution preserves the same coordinate modulus. -/
theorem positionConvolution_modulus eta
    (heta : IsNonnegativeUnitSmoothMollifier eta) Phi
    (hPhi : Continuous Phi) (alpha D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ z w, |Phi z - Phi w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha)) :
    ∀ z w, |positionConvolution eta Phi z - positionConvolution eta Phi w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha) := by
  intro z w
  let B := D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha)
  have hzi := positionConvolution_displacement_integrable eta heta Phi hPhi z
  have hwi := positionConvolution_displacement_integrable eta heta Phi hPhi w
  have hηi : Integrable eta volume :=
    heta.1.continuous.integrable_of_hasCompactSupport heta.2.1
  have hbd Y : |eta Y * Phi (z.1 - Y, z.2) - eta Y * Phi (w.1 - Y, w.2)| ≤
      eta Y * B := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (heta.2.2.1 Y)]
    apply mul_le_mul_of_nonneg_left _ (heta.2.2.1 Y)
    grind
  rw [positionConvolution_displacement, positionConvolution_displacement,
    ← integral_sub hzi hwi]
  calc
    _ ≤ ∫ Y, |eta Y * Phi (z.1 - Y, z.2) - eta Y * Phi (w.1 - Y, w.2)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ Y, eta Y * B := integral_mono (hzi.sub hwi).abs (hηi.mul_const B) hbd
    _ = B := by rw [integral_mul_const, heta.2.2.2, one_mul]

open scoped Convolution

/-! # Actual shrinking normalized position mollifiers -/

/-- The positive position smoothing radius tends to zero. -/
def barrierMollifierRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Every smoothing radius is strictly positive. -/
theorem barrierMollifierRadius_pos n : 0 < barrierMollifierRadius n := by
  dsimp [barrierMollifierRadius]
  positivity

/-- The source position bump at the actual shrinking radius. -/
def barrierMollifierBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨barrierMollifierRadius n / 2, barrierMollifierRadius n,
    half_pos (barrierMollifierRadius_pos n), half_lt_self (barrierMollifierRadius_pos n)⟩

/-- The actual nonnegative normalized smooth position mollifier. -/
def barrierMollifier (n : ℕ) : ℝ → ℝ := (barrierMollifierBump n).normed volume

/-- Every sequence member satisfies the mollifier conditions. -/
theorem barrierMollifier_spec n : IsNonnegativeUnitSmoothMollifier (barrierMollifier n) :=
  ⟨(barrierMollifierBump n).contDiff_normed,
    (barrierMollifierBump n).hasCompactSupport_normed,
    (barrierMollifierBump n).nonneg_normed, (barrierMollifierBump n).integral_normed⟩

/-- The outer support radii tend to zero. -/
theorem barrierMollifierRadius_tendsto :
    Tendsto barrierMollifierRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The actual position-smoothed continuous barrier converges at every physical point. -/
theorem barrier_position_mollifier_tendsto {alpha} {phi}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) q :
    Tendsto (fun n => positionConvolution (barrierMollifier n)
      (bellmanOriginExtension phi) q) atTop (𝓝 (bellmanOriginExtension phi q)) := by
  simpa [positionConvolution_displacement, barrierMollifier, convolution_def,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
        (φ := barrierMollifierBump) barrierMollifierRadius_tendsto
          ((h.origin_extension_continuous ha).comp (continuous_id.prodMk continuous_const)) q.1

/-! # Uniform actual first velocity jet of a position-smoothed homogeneous barrier -/

/-- Outside a fixed rectangle, every nonzero convolution summand has gauge at least one. -/
theorem barrier_convolution_far_gauge (eta : ℝ → ℝ) S
    (hb : ∀ x ∈ tsupport eta, |x| < S) (q : ℝ × ℝ)
    (hq : S + 1 < |q.1| ∨ 1 ≤ |q.2|) Y (hη : eta (q.1 - Y) ≠ 0) :
    1 ≤ bellmanGauge (Y, q.2) := by
  rcases hq with hx | hv
  · have ht : |q.1| ≤ |q.1 - Y| + |Y| := by
      grind
    refine (Real.one_le_rpow ?_ (by norm_num : 0 ≤ (1 / 3 : ℝ))).trans
      (BarrierRegularization.barrier_position_gauge_lower (Y, q.2))
    linarith only [hx, hb (q.1 - Y) (subset_tsupport eta hη), ht]
  · exact hv.trans (bellmanGauge_coordinate_bounds (Y, q.2)).2

/-- Position regularization has a global bounded actual velocity derivative.
The bound is proved from joint C² regularity on a compact rectangle and homogeneous decay
  outside. -/
theorem barrier_smoothed_velocity_bounded
    {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    eta (heta : IsNonnegativeUnitSmoothMollifier eta) :
    ∃ Bv, 0 ≤ Bv ∧ ∀ q : ℝ × ℝ,
      |deriv (fun v => positionConvolution eta (bellmanOriginExtension phi) (q.1, v)) q.2| ≤ Bv
        := by
  let f := positionConvolution eta (bellmanOriginExtension phi)
  have hf := barrier_position_regularization_joint h ha ha1 eta heta
  have he q :=
    (bellman_hasDerivAt_second (hf.differentiable (by norm_num) q)).deriv
  obtain ⟨S, Cv, hS, hCv, hbfar⟩ :
    ∃ S Cv, 0 < S ∧ 0 ≤ Cv ∧ ∀ q : ℝ × ℝ,
    S + 1 < |q.1| ∨ 1 ≤ |q.2| →
    |deriv (fun v => positionConvolution eta (bellmanOriginExtension phi) (q.1, v)) q.2| ≤ Cv := by
    obtain ⟨S, hS, hbS⟩ := heta.2.1.isBounded.exists_pos_norm_lt
    obtain ⟨_, _, hv, _⟩ := h.origin_jet_bounds
    obtain ⟨Cv, hCv, hbv⟩ := hv
    refine ⟨S, Cv, hS, hCv, fun q hq => ?_⟩
    rw [(barrier_position_convolution_velocity_jets h ha ha1 eta heta q.1 q.2).1.deriv]
    have hi := position_kernel_integrable eta (fun Y => bellmanDv phi (Y, q.2))
      heta.1.continuous heta.2.1
      (barrier_velocity_fibers_locallyIntegrable h ha ha1 q.2).1 q.1
    have hηi : Integrable eta volume :=
      heta.1.continuous.integrable_of_hasCompactSupport heta.2.1
    have hbound Y : |eta (q.1 - Y) * bellmanDv phi (Y, q.2)| ≤
        eta (q.1 - Y) * Cv := by
      by_cases hη : eta (q.1 - Y) = 0
      · simp [hη]
      have hρ := barrier_convolution_far_gauge eta S hbS q hq Y hη
      have hv := (hbv (Y, q.2) (BarrierRegularization.barrier_gauge_one_ne_zero hρ)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith)) hCv)
      rw [mul_one] at hv
      rw [abs_mul, abs_of_nonneg (heta.2.2.1 _)]
      exact mul_le_mul_of_nonneg_left hv (heta.2.2.1 _)
    calc
      _ ≤ ∫ Y, |eta (q.1 - Y) * bellmanDv phi (Y, q.2)| := abs_integral_le_integral_abs
      _ ≤ ∫ Y, eta (q.1 - Y) * Cv :=
        integral_mono hi.abs ((hηi.comp_sub_left q.1).mul_const Cv) hbound
      _ = Cv := by
        rw [integral_mul_const, integral_sub_left_eq_self, heta.2.2.2, one_mul]
  obtain ⟨B, hb⟩ := ((isCompact_Icc (a := -(S + 1)) (b := S + 1)).prod
    (isCompact_Icc)).exists_bound_of_continuousOn
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hf.continuous_fderiv (by norm_num))).continuousOn
  refine ⟨max B Cv, hCv.trans (le_max_right _ _), fun q => ?_⟩
  by_cases hq : q ∈ Icc (-(S + 1)) (S + 1) ×ˢ Icc (-1) 1
  · rw [he]
    exact (hb q hq).trans (le_max_left _ _)
  · grind

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

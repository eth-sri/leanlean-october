module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecificLimits.Basic
public import PDEFoundation.Sobolev.W1p.Cutoff

/-!
# Convex-domain smoothing geometry

This file isolates the affine sampling map used by convex-domain smooth
approximation. Given an internal base
`Metric.closedBall x0 r ⊆ U`—a cube for the inherited supremum metric—the
map samples a function at

`(1 - ε) • x + ε • (x0 - r • z)`.

If `‖z‖ ≤ 1` and `0 ≤ ε ≤ 1`, the second endpoint lies in that base cube,
and convexity keeps the sample point in `U`.
-/

@[expose] public noncomputable section

namespace PDE

/-- A nonempty bounded open convex domain contains a positive-radius closed
ball for the inherited native-vector metric. Since that metric is the
finite-product supremum metric, this is an internal base cube, not a round
Euclidean ball. -/
theorem
    exists_metricClosedBall_subset_of_isOpenBoundedConvexDomain
    {d} {U}
    (hU : IsOpenBoundedConvexDomain U) (hUNonempty : U.Nonempty) :
    ∃ x0 : Vec d, ∃ r,
      0 < r ∧ Metric.closedBall x0 r ⊆ U := by
  rcases hUNonempty with ⟨x0, hx0⟩
  rcases Metric.isOpen_iff.1 hU.isOpen x0 hx0 with
    ⟨δ, hδ, hball⟩
  refine ⟨x0, δ / 2, by positivity, ?_⟩
  exact
    (Metric.closedBall_subset_ball
      (by linarith : δ / 2 < δ)).trans hball

section
variable {d : ℕ}

/-- The affine sample point used by the convex-domain smoothing operator. -/
def convexApproxSample
    (x0 z : Vec d) (r ε : ℝ) (x : Vec d) : Vec d :=
  (1 - ε) • x + ε • (x0 - r • z)

theorem convexApproxSample_eq_segmentBlend
    x0 z r ε (x : Vec d) :
    convexApproxSample x0 z r ε x =
      segmentBlend (x0 - r • z) ε x := by
  rw [convexApproxSample, segmentBlend_eq_smul_add]

theorem sub_smul_mem_of_closedBall_subset
    {U} {x0 z : Vec d} {r}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hz : ‖z‖ ≤ 1) :
    x0 - r • z ∈ U :=
  hball (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : x0 - r • z - x0 = -(r • z) := by
        abel_nf
      rw [hsub, norm_neg, norm_smul]
      calc
        |r| * ‖z‖ ≤ |r| * 1 :=
          mul_le_mul_of_nonneg_left hz (abs_nonneg r)
        _ = r := by
          rw [abs_of_nonneg hr]
          ring)

/-- The base-ball sample point remains in the convex domain. -/
theorem convexApproxSample_mem_of_isOpenBoundedConvexDomain {U}
    (hU : IsOpenBoundedConvexDomain U)
    {x x0 z : Vec d} {r ε} (hx : x ∈ U)
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hz : ‖z‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    convexApproxSample x0 z r ε x ∈ U := by
  rw [convexApproxSample_eq_segmentBlend]
  exact segmentBlend_mem hU.convex (sub_smul_mem_of_closedBall_subset hball hr hz) hx hε0 hε1

/-- The base-ball sampling map sends the whole convex domain to itself. -/
theorem convexApproxSample_mapsTo_of_isOpenBoundedConvexDomain {U}
    (hU : IsOpenBoundedConvexDomain U)
    {x0 z : Vec d} {r ε}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hz : ‖z‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Set.MapsTo (convexApproxSample x0 z r ε) U U :=
      fun x hx => convexApproxSample_mem_of_isOpenBoundedConvexDomain
        hU hx hball hr hz hε0 hε1

private theorem IsBoundedDomain.norm_sub_le_two_mul_choose' {U} (hU : IsBoundedDomain U)
    {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    ‖x - y‖ ≤ 2 * Classical.choose hU := by
  have hRPos :=
    (Classical.choose_spec hU).1
  have hR :=
    (Classical.choose_spec hU).2
  have hxNorm : ‖x‖ ≤ Classical.choose hU := by
    refine (pi_norm_le_iff_of_nonneg hRPos.le).2 ?_
    intro i
    exact hR x hx i
  have hyNorm : ‖y‖ ≤ Classical.choose hU := by
    refine (pi_norm_le_iff_of_nonneg hRPos.le).2 ?_
    intro i
    exact hR y hy i
  calc
    ‖x - y‖ ≤ ‖x‖ + ‖y‖ :=
      norm_sub_le x y
    _ ≤ Classical.choose hU + Classical.choose hU :=
      add_le_add hxNorm hyNorm
    _ = 2 * Classical.choose hU := by
      ring

end

theorem
    norm_convexApproxSample_sub_le_two_mul_choose_of_isOpenBoundedConvexDomain
    {d} {U}
    (hU : IsOpenBoundedConvexDomain U)
    {x x0 z : Vec d} {r ε} (hx : x ∈ U)
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hz : ‖z‖ ≤ 1) (hε0 : 0 ≤ ε) :
    ‖convexApproxSample x0 z r ε x - x‖ ≤
      ε * (2 * Classical.choose hU.isBoundedDomain) :=
  by
    have hy :=
      sub_smul_mem_of_closedBall_subset hball hr hz
    calc
      ‖convexApproxSample x0 z r ε x - x‖ ≤
          ε * ‖x0 - r • z - x‖ :=
        (by
          rw [show ‖convexApproxSample x0 z r ε x - x‖ = |ε| * ‖x0 - r • z - x‖ from by
              rw [convexApproxSample_eq_segmentBlend,
                norm_segmentBlend_sub_right], abs_of_nonneg hε0])
      _ ≤ ε * (2 * Classical.choose hU.isBoundedDomain) :=
        mul_le_mul_of_nonneg_left
          (hU.isBoundedDomain.norm_sub_le_two_mul_choose' hy hx) hε0

end PDE

/-!
# Convex-domain smoothing kernels

This file defines the normalized smooth kernel and the affine
convex-approximation operator. It also records the exact positive-dilation
Jacobian formulas and the convolution representation used by later smoothness,
weak-derivative, and convergence modules.
-/

open scoped Pointwise Convolution

namespace PDE

/-- Cache smooth-bump existence on native vectors for this module and its
transitive importers. -/
private instance instHasContDiffBumpVec (d : ℕ) :
    HasContDiffBump (Vec d) :=
  inferInstance

/-- A nonnegative smooth unit-mass kernel supported in the closed unit ball
for the inherited native-vector norm. -/
structure IsConvexApproxKernel {d : ℕ} (ρ : Vec d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ρ
  compactSupport : HasCompactSupport ρ
  support_subset_closedBall :
    tsupport ρ ⊆ Metric.closedBall (0 : Vec d) 1
  nonneg : ∀ z, 0 ≤ ρ z
  setIntegral_one : ∫ z in tsupport ρ, ρ z = 1

namespace IsConvexApproxKernel

theorem continuous {d} {ρ : Vec d → ℝ}
    (hρ : IsConvexApproxKernel ρ) :
    Continuous ρ :=
  hρ.smooth.continuous

end IsConvexApproxKernel

namespace ContDiffBump

theorem isConvexApproxKernel_normed {d}
    (φ : ContDiffBump (0 : Vec d)) (hφ : φ.rOut ≤ 1) :
    IsConvexApproxKernel (φ.normed MeasureTheory.volume) := by
  refine
    { smooth := by
        exact φ.contDiff_normed
      compactSupport := by
        exact φ.hasCompactSupport_normed
      support_subset_closedBall := by
        rw [φ.tsupport_normed_eq]
        exact Metric.closedBall_subset_closedBall hφ
      nonneg := by
        intro z
        exact φ.nonneg_normed z
      setIntegral_one := by
        calc
          ∫ z in tsupport (φ.normed MeasureTheory.volume),
              φ.normed MeasureTheory.volume z =
              ∫ z, φ.normed MeasureTheory.volume z := MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
                (fun z ↦ image_eq_zero_of_notMem_tsupport)
          _ = 1 :=
            φ.integral_normed }

end ContDiffBump

section
variable {d : ℕ}

/-- A concrete smooth bump centered at the origin with outer radius `1`. -/
def unitContDiffBump :
    ContDiffBump (0 : Vec d) :=
  ⟨(1 / 2 : ℝ), 1, by positivity, by norm_num⟩

/-- The normalized kernel associated with `unitContDiffBump`. -/
def unitConvexApproxKernel :
    Vec d → ℝ :=
  (unitContDiffBump (d := d)).normed MeasureTheory.volume

theorem isConvexApproxKernel_unitConvexApproxKernel :
    IsConvexApproxKernel
      (unitConvexApproxKernel (d := d)) := ContDiffBump.isConvexApproxKernel_normed
      (φ := unitContDiffBump)
      (by norm_num [unitContDiffBump])

end

/-- The standard positive scale sequence for convex approximation. -/
def unitConvexApproxScale (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

theorem unitConvexApproxScale_pos n :
    0 < unitConvexApproxScale n := by
  dsimp [unitConvexApproxScale]
  positivity

theorem tendsto_unitConvexApproxScale_zero :
    Filter.Tendsto unitConvexApproxScale
      Filter.atTop (nhds 0) := by
  simpa only [unitConvexApproxScale] using!
    tendsto_one_div_add_atTop_nhds_zero_nat

section
variable {d : ℕ}

/-- The integrand defining convex approximation at a point. -/
def convexApproxIntegrand
    (ρ u : Vec d → ℝ) (x0 : Vec d) (r ε : ℝ)
    (x z : Vec d) : ℝ :=
  ρ z * u (convexApproxSample x0 z r ε x)

/-- The convex-domain smoothing operator attached to a kernel `ρ`. -/
def convexApproxSmoothing
    (ρ u : Vec d → ℝ) (x0 : Vec d) (r ε : ℝ)
    (x : Vec d) : ℝ :=
  ∫ z in tsupport ρ, convexApproxIntegrand ρ u x0 r ε x z

/-- The concrete convex smoothing sequence using the unit kernel and scale. -/
def unitConvexApproxSequence
    (u : Vec d → ℝ) (x0 : Vec d) (r : ℝ) (n : ℕ) :
    Vec d → ℝ :=
  fun x =>
    convexApproxSmoothing
      (unitConvexApproxKernel (d := d)) u x0 r
        (unitConvexApproxScale n) x

/-- Rescale a kernel by a positive length `a`, displaying the exact
dimension-`d` Jacobian factor. -/
def scaledConvexApproxKernel
    (ρ : Vec d → ℝ) (a : ℝ) : Vec d → ℝ :=
  fun y => (a ^ d)⁻¹ * ρ (a⁻¹ • y)

section
variable {ρ : Vec d → ℝ}

theorem continuous_scaledConvexApproxKernel (hρ : Continuous ρ) a :
    Continuous (scaledConvexApproxKernel ρ a) := by
  unfold scaledConvexApproxKernel
  fun_prop

theorem hasCompactSupport_scaledConvexApproxKernel (hρ : HasCompactSupport ρ)
    {a} (ha : 0 < a) :
    HasCompactSupport (scaledConvexApproxKernel ρ a) := by
  have hcomp := hρ.comp_smul (inv_ne_zero ha.ne')
  simpa only [scaledConvexApproxKernel] using!
    hcomp.mul_left

section
variable (hρ : IsConvexApproxKernel ρ) {a : ℝ}
include hρ

theorem scaledConvexApproxKernel_nonneg (_ha : 0 < a) (y : Vec d) :
    0 ≤ scaledConvexApproxKernel ρ a y := mul_nonneg (by
    positivity) (hρ.nonneg _)

theorem integral_scaledConvexApproxKernel (ha : 0 < a) :
    ∫ y, scaledConvexApproxKernel ρ a y = 1 := by
  have haNe :=
    ha.ne'
  have hzero :
      ∀ y, y ∉ a • tsupport ρ →
        scaledConvexApproxKernel ρ a y = 0 := by
    intro y hy
    have hy' : a⁻¹ • y ∉ tsupport ρ := by
      intro hmem
      apply hy
      exact Set.mem_smul_set.mpr
        ⟨a⁻¹ • y, hmem, by
          rw [smul_smul, mul_inv_cancel₀ haNe, one_smul]⟩
    simp [scaledConvexApproxKernel, image_eq_zero_of_notMem_tsupport hy', mul_zero]
  rw [←
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      hzero]
  calc
    ∫ y in a • tsupport ρ,
        scaledConvexApproxKernel ρ a y
        ∂MeasureTheory.volume =
        (a ^ d)⁻¹ *
          ∫ y in a • tsupport ρ, ρ (a⁻¹ • y)
            ∂MeasureTheory.volume := by
      simp only [scaledConvexApproxKernel,
        MeasureTheory.integral_const_mul]
    _ = ∫ z in tsupport ρ, ρ z
          ∂MeasureTheory.volume := by
      simpa [smul_eq_mul, smul_smul,
        inv_mul_cancel₀ haNe, mul_inv_cancel₀ haNe] using
        (MeasureTheory.Measure.setIntegral_comp_smul_of_pos
          (μ := MeasureTheory.volume)
          (f := fun y => ρ (a⁻¹ • y))
          (s := tsupport ρ) ha).symm
    _ = 1 :=
      hρ.setIntegral_one

end

end

theorem translateSet_smul_subset_of_convexApproxSample_mapsTo {U}
    {x0 z : Vec d} {r ε}
    (hmap :
      Set.MapsTo (convexApproxSample x0 z r ε) U U) :
    translateSet (ε • (x0 - r • z)) ((1 - ε) • U) ⊆
      U := by
  intro y hy
  rcases hy with ⟨w, hw, hyw⟩
  rcases Set.mem_smul_set.mp hw with ⟨x, hx, rfl⟩
  rw [hyw]
  exact hmap hx

theorem setIntegral_comp_smul_add_of_pos {E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℝ} (ha : 0 < a) b U
    (f : Vec d → E) :
    ∫ x in U, f (a • x + b) ∂MeasureTheory.volume =
      (a ^ d)⁻¹ •
        ∫ y in translateSet b (a • U), f y
          ∂MeasureTheory.volume := by
  calc
    ∫ x in U, f (a • x + b) ∂MeasureTheory.volume =
        (a ^ d)⁻¹ •
          ∫ z in a • U, f (z + b)
            ∂MeasureTheory.volume := by
      simpa [Vec] using
        MeasureTheory.Measure.setIntegral_comp_smul_of_pos
          (μ := MeasureTheory.volume)
          (f := fun z => f (z + b))
          (s := U) ha
    _ = (a ^ d)⁻¹ •
          ∫ y in translateSet b (a • U), f y
            ∂MeasureTheory.volume := by
      rw [setIntegral_comp_addRight_translateSet]

theorem convolution_scaledConvexApproxKernel_indicator_eq_setIntegral {ρ u : Vec d → ℝ} {U}
    {x0 x} {r ε}
    (hr : 0 < r) (hε0 : 0 < ε) :
    (scaledConvexApproxKernel ρ (ε * r) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume]
      Set.indicator U u) ((1 - ε) • x + ε • x0) =
      ∫ z in tsupport ρ,
        ρ z * Set.indicator U u
          (((1 - ε) • x + ε • x0) - (ε * r) • z)
          ∂MeasureTheory.volume := by
  let a :=
    ε * r
  let A :=
    (1 - ε) • x + ε • x0
  have ha : 0 < a := by positivity
  have haNe :=
    ha.ne'
  change
    ∫ t, scaledConvexApproxKernel ρ a t *
        Set.indicator U u (A - t) ∂MeasureTheory.volume =
      _
  simp [scaledConvexApproxKernel]
  have hzero :
      ∀ y, y ∉ a • tsupport ρ →
        (a ^ d)⁻¹ * ρ (a⁻¹ • y) *
          Set.indicator U u (A - y) = 0 := by
    intro y hy
    have hy' : a⁻¹ • y ∉ tsupport ρ := by
      intro hmem
      apply hy
      exact Set.mem_smul_set.mpr
        ⟨a⁻¹ • y, hmem, by
          rw [smul_smul, mul_inv_cancel₀ haNe, one_smul]⟩
    simp [image_eq_zero_of_notMem_tsupport hy', zero_mul, mul_zero]
  rw [←
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      hzero]
  have hmul :
      (fun y =>
        (a ^ d)⁻¹ * ρ (a⁻¹ • y) *
          Set.indicator U u (A - y)) =
        fun y =>
          (a ^ d)⁻¹ *
            (ρ (a⁻¹ • y) * Set.indicator U u (A - y)) := by
    funext y
    ring
  calc
    ∫ y in a • tsupport ρ,
        (a ^ d)⁻¹ * ρ (a⁻¹ • y) *
          Set.indicator U u (A - y) ∂MeasureTheory.volume =
        (a ^ d)⁻¹ *
          ∫ y in a • tsupport ρ,
            ρ (a⁻¹ • y) * Set.indicator U u (A - y)
              ∂MeasureTheory.volume := by
      rw [hmul, MeasureTheory.integral_const_mul]
    _ = ∫ z in tsupport ρ,
          ρ z * Set.indicator U u (A - a • z)
            ∂MeasureTheory.volume := by
      simpa [smul_eq_mul, mul_assoc, mul_left_comm,
        mul_comm, sub_eq_add_neg, smul_smul,
        inv_mul_cancel₀ haNe, mul_inv_cancel₀ haNe,
        zero_smul, add_zero] using
        (setIntegral_comp_smul_add_of_pos ha (b := 0)
          (U := tsupport ρ)
          (f := fun y =>
            ρ (a⁻¹ • y) * Set.indicator U u (A - y))).symm

end

theorem
    convexApproxSmoothing_eq_convolution_scaledConvexApproxKernel_indicator
    {d} {ρ u} {U}
    (hU : IsOpenBoundedConvexDomain U)
    (hρ : IsConvexApproxKernel ρ)
    {x0 x : Vec d} {r ε} (hx : x ∈ U)
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    convexApproxSmoothing ρ u x0 r ε x =
      (scaledConvexApproxKernel ρ (ε * r) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ,
          MeasureTheory.volume]
        Set.indicator U u) ((1 - ε) • x + ε • x0) := by
  rw [
    convolution_scaledConvexApproxKernel_indicator_eq_setIntegral
      hr hε0,
    convexApproxSmoothing]
  apply MeasureTheory.integral_congr_ae
  change
    ∀ᵐ z ∂MeasureTheory.volume.restrict (tsupport ρ),
      convexApproxIntegrand ρ u x0 r ε x z =
        ρ z * Set.indicator U u
          ((1 - ε) • x + ε • x0 - (ε * r) • z)
  rw [MeasureTheory.ae_restrict_iff' (isClosed_tsupport (f := ρ)).measurableSet]
  filter_upwards with z hz
  have hsampleEq :
      (1 - ε) • x + ε • x0 - (ε * r) • z =
        convexApproxSample x0 z r ε x := by
    simp [convexApproxSample, sub_eq_add_neg, smul_smul,
      add_assoc, add_left_comm, add_comm]
  have hind :
      Set.indicator U u (convexApproxSample x0 z r ε x) =
        u (convexApproxSample x0 z r ε x) := by
    rw [Set.indicator_of_mem (convexApproxSample_mem_of_isOpenBoundedConvexDomain
      hU hx hball hr.le (by
        simpa using
          hρ.support_subset_closedBall hz) hε0.le (le_of_lt hε1))]
  calc
    convexApproxIntegrand ρ u x0 r ε x z =
        ρ z * u (convexApproxSample x0 z r ε x) :=
      rfl
    _ = ρ z *
        Set.indicator U u
          (convexApproxSample x0 z r ε x) := by
      rw [hind]
    _ = ρ z *
        Set.indicator U u
          ((1 - ε) • x + ε • x0 -
            (ε * r) • z) := by
      rw [hsampleEq]

end PDE

/-!
# Smooth representatives for convex-domain approximation

This file defines the globally smooth representative of convex approximation.
It also records the measurable change of variables, exact `L^p` bounds, and
integrability lemmas needed by the later density and weak-derivative modules.

The convolution contraction used below is kept private: it is an implementation
lemma for this layer, not a second public Sobolev-space API.
-/

open scoped ENNReal Pointwise Convolution

namespace PDE

open MeasureTheory

theorem isProbabilityMeasure_withDensity_ofReal
    {α} [MeasurableSpace α] {μ : Measure α}
    {ρ}
    (hρNonneg : ∀ x, 0 ≤ ρ x)
    (hρInt : Integrable ρ μ)
    (hρOne : ∫ x, ρ x ∂μ = 1) :
    IsProbabilityMeasure
      (μ.withDensity fun x => ENNReal.ofReal (ρ x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hρInt
    (ae_of_all _ hρNonneg), hρOne]
  simp

section
variable {d : ℕ}

private theorem lintegral_comp_sub_right f (hf : Measurable f)
    t :
    ∫⁻ x, f (x - t) ∂volume =
      ∫⁻ x, f x ∂(volume : Measure (Vec d)) := by
  have heq :
      (fun x => f (x - t)) =
        f ∘ (· + (-t)) := rfl
  rw [heq, lintegral_comp hf (measurable_add_const (-t))]
  rw [map_add_right_eq_self
    (μ := volume) (-t)]

private theorem integral_withDensity_ofReal_eq_integral_mul {f g : Vec d → ℝ}
    (hfNonneg : ∀ x, 0 ≤ f x)
    (hfMeas : AEMeasurable f volume) :
    ∫ x, g x
        ∂(volume.withDensity fun x => ENNReal.ofReal (f x)) =
      ∫ x, f x * g x := by
  have heq :
      (fun x => ENNReal.ofReal (f x)) =
        fun x => (Real.toNNReal (f x) : ℝ≥0∞) := rfl
  rw [heq]
  rw [integral_withDensity_eq_integral_smul₀
    hfMeas.real_toNNReal]
  congr 1
  funext x
  simp [NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (hfNonneg x)]

section
variable {ρ g : Vec d → ℝ} {p : ENNReal} (hp : 1 ≤ p) (hpTop : p ≠ ⊤) (hρNonneg : ∀ x, 0 ≤ ρ x)
  (hρInt : Integrable ρ volume) (hρOne : ∫ x, ρ x = 1) (hρMeas : Measurable ρ)
include hp hpTop hρNonneg hρInt hρOne hρMeas

private theorem young_convolution_nonneg_integral_one
    (hgMeas : Measurable g) :
    eLpNorm
        (convolution ρ g
          (ContinuousLinearMap.lsmul ℝ ℝ) volume)
        p volume ≤
      eLpNorm g p volume := by
  have hpNeZero :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpPos :=
    ENNReal.toReal_pos hpNeZero hpTop
  let μ :=
    volume.withDensity fun t => ENNReal.ofReal (ρ t)
  let _ :=
    isProbabilityMeasure_withDensity_ofReal
      hρNonneg hρInt hρOne
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpNeZero hpTop
    (hρMeas.aestronglyMeasurable.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hgMeas.aestronglyMeasurable)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpNeZero hpTop
    hgMeas.aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _
    (by positivity : 0 ≤ 1 / p.toReal)
  have hfubini :
    ∫⁻ x, ∫⁻ t,
      (fun t => ENNReal.ofReal (ρ t)) t * ENNReal.ofReal |g (x - t)| ^ p.toReal
        ∂volume ∂volume =
    (∫⁻ t, (fun t => ENNReal.ofReal (ρ t)) t ∂volume) *
      (∫⁻ x, ENNReal.ofReal |g x| ^ p.toReal
        ∂volume) := by
    let ρ₀ := fun t => ENNReal.ofReal (ρ t)
    have hswap :
        ∫⁻ x, ∫⁻ t,
            ρ₀ t * ENNReal.ofReal |g (x - t)| ^ p.toReal
              ∂volume ∂volume =
          ∫⁻ t, ∫⁻ x,
            ρ₀ t * ENNReal.ofReal |g (x - t)| ^ p.toReal
              ∂volume ∂volume := by
      apply lintegral_lintegral_swap
      apply AEMeasurable.mul
      · fun_prop
      · fun_prop
    rw [hswap]
    have hfactor :
        ∫⁻ t, ∫⁻ x,
            ρ₀ t * ENNReal.ofReal |g (x - t)| ^ p.toReal
              ∂volume ∂volume =
          ∫⁻ t, ρ₀ t *
            ∫⁻ x, ENNReal.ofReal |g (x - t)| ^ p.toReal
              ∂volume ∂volume := by
      congr 1
      ext t
      exact
        lintegral_const_mul _ <|
          Measurable.pow_const
            (ENNReal.measurable_ofReal.comp
              (continuous_abs.measurable.comp
                (hgMeas.comp
                  (measurable_id.sub measurable_const)))) p.toReal
    rw [hfactor]
    have htrans :
        ∀ t,
          ∫⁻ x, ENNReal.ofReal |g (x - t)| ^ p.toReal
              ∂volume =
            ∫⁻ x, ENNReal.ofReal |g x| ^ p.toReal
              ∂volume := by
      intro t
      exact
        lintegral_comp_sub_right _
          (Measurable.pow_const
            (ENNReal.measurable_ofReal.comp
              (continuous_abs.measurable.comp hgMeas)) p.toReal) t
    simp_rw [htrans]
    rw [lintegral_mul_const _ hρMeas.ennreal_ofReal, mul_comm]
  have hρLintegralOne :
      ∫⁻ t, ENNReal.ofReal (ρ t) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hρInt
      (ae_of_all _ hρNonneg), hρOne]
    simp
  have hpointwise :
      ∀ x,
        ‖convolution ρ g
            (ContinuousLinearMap.lsmul ℝ ℝ) volume x‖ₑ ^
            p.toReal ≤
          ∫⁻ t,
            ENNReal.ofReal (ρ t) *
              ENNReal.ofReal |g (x - t)| ^ p.toReal
            ∂volume := by
    intro x
    rw [convolution_def]
    simp
    rw [Real.enorm_eq_ofReal_abs]
    have heqIntegral :
        ∫ t, ρ t * g (x - t) =
          ∫ t, g (x - t) ∂μ := by
      symm
      exact
        integral_withDensity_ofReal_eq_integral_mul
          hρNonneg hρMeas.aemeasurable
    rw [heqIntegral]
    by_cases hgInt :
        Integrable (fun t => g (x - t)) μ
    · by_cases hgPowInt :
          Integrable
            (fun t => |g (x - t)| ^ p.toReal) μ
      · have hJensen :=
          abs_integral_rpow_le_integral_abs_rpow ((ENNReal.toReal_le_toReal
                  ENNReal.one_ne_top hpTop).mpr hp) hgInt hgPowInt
        have heqPow :
            ∫ t, |g (x - t)| ^ p.toReal ∂μ =
              (∫⁻ t,
                  ENNReal.ofReal (ρ t) *
                    ENNReal.ofReal |g (x - t)| ^
                      p.toReal
                  ∂volume).toReal := by
          rw [integral_withDensity_ofReal_eq_integral_mul
            hρNonneg hρMeas.aemeasurable]
          rw [integral_eq_lintegral_of_nonneg_ae]
          · congr 1
            apply lintegral_congr
            intro t
            rw [ENNReal.ofReal_mul (hρNonneg t)]
            congr 1
            rw [← ENNReal.ofReal_rpow_of_nonneg
              (abs_nonneg _) hpPos.le]
          · exact
              ae_of_all _ fun t =>
                mul_nonneg (hρNonneg t)
                  (Real.rpow_nonneg (abs_nonneg _) _)
          · refine               (hρMeas.mul ?_).aestronglyMeasurable
            exact
              (continuous_abs.rpow_const
                (fun _ => Or.inr hpPos.le)).measurable.comp
                (hgMeas.comp
                  (measurable_const.sub measurable_id))
        calc
          ENNReal.ofReal
                |∫ t, g (x - t) ∂μ| ^ p.toReal =
              ENNReal.ofReal
                (|∫ t, g (x - t) ∂μ| ^ p.toReal) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg
              (abs_nonneg _) hpPos.le]
          _ ≤
              ENNReal.ofReal
                (∫ t, |g (x - t)| ^ p.toReal ∂μ) :=
            ENNReal.ofReal_le_ofReal hJensen
          _ =
              ENNReal.ofReal
                (∫⁻ t,
                    ENNReal.ofReal (ρ t) *
                      ENNReal.ofReal |g (x - t)| ^
                        p.toReal
                    ∂volume).toReal := by
            rw [heqPow]
          _ ≤
              ∫⁻ t,
                ENNReal.ofReal (ρ t) *
                  ENNReal.ofReal |g (x - t)| ^ p.toReal
                ∂volume :=
            ENNReal.ofReal_toReal_le
      · have hnotFinite :
            ∫⁻ t,
                ENNReal.ofReal (ρ t) *
                  ENNReal.ofReal |g (x - t)| ^ p.toReal
                ∂volume =
              ⊤ := by
          have heq :
              ∫⁻ t,
                  ENNReal.ofReal (ρ t) *
                    ENNReal.ofReal |g (x - t)| ^
                      p.toReal
                  ∂volume =
                ∫⁻ t,
                  ENNReal.ofReal |g (x - t)| ^ p.toReal
                  ∂μ := by
            have hMeasPow :
                Measurable
                  (fun t =>
                    ENNReal.ofReal |g (x - t)| ^
                      p.toReal) :=
              Measurable.pow_const
                (continuous_abs.measurable.comp
                  (hgMeas.comp (measurable_const.sub measurable_id))).ennreal_ofReal p.toReal
            symm
            convert
              lintegral_withDensity_eq_lintegral_mul
                volume hρMeas.ennreal_ofReal hMeasPow
              using 2
          rw [heq]
          have hAbsPowMeas :
              Measurable
                (fun t => |g (x - t)| ^ p.toReal) := by fun_prop
          have htop :
              ∫⁻ t,
                  ENNReal.ofReal |g (x - t)| ^ p.toReal
                  ∂μ =
                ⊤ := by
            rw [←
              lintegral_ofReal_ne_top_iff_integrable
                hAbsPowMeas.aestronglyMeasurable
                (ae_of_all _ (fun t =>
                  Real.rpow_nonneg (abs_nonneg _) _))] at hgPowInt
            push Not at hgPowInt
            convert hgPowInt using 1
            congr 1
            ext t
            rw [← ENNReal.ofReal_rpow_of_nonneg
              (abs_nonneg _) hpPos.le]
          rw [htop]
        simp [hnotFinite]
    · rw [integral_undef hgInt]
      simp
      rw [ENNReal.zero_rpow_of_pos hpPos]
      exact zero_le
  calc
    ∫⁻ x,
        ‖convolution ρ g
            (ContinuousLinearMap.lsmul ℝ ℝ) volume x‖ₑ ^
          p.toReal
        ∂volume ≤
      ∫⁻ x, ∫⁻ t,
          ENNReal.ofReal (ρ t) *
            ENNReal.ofReal |g (x - t)| ^ p.toReal
          ∂volume ∂volume :=
      lintegral_mono hpointwise
    _ =
        (∫⁻ t, ENNReal.ofReal (ρ t) ∂volume) *
          (∫⁻ x,
            ENNReal.ofReal |g x| ^ p.toReal
            ∂volume) :=
      hfubini
    _ =
        1 *
          (∫⁻ x,
            ENNReal.ofReal |g x| ^ p.toReal
            ∂volume) := by
      rw [hρLintegralOne]
    _ =
        ∫⁻ x,
          ENNReal.ofReal |g x| ^ p.toReal
          ∂volume := one_mul _
    _ =
        ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂volume := by
      congr 1
      ext x
      rw [Real.enorm_eq_ofReal_abs]

private theorem young_convolution_nonneg_integral_one_of_aemeasurable
    (hgMeas : AEMeasurable g volume) :
    eLpNorm
        (convolution ρ g
          (ContinuousLinearMap.lsmul ℝ ℝ) volume)
        p volume ≤
      eLpNorm g p volume := by
  let g' :=
    hgMeas.mk g
  rw [convolution_congr
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := (volume : Measure (Vec d)))
    (h1 := Filter.EventuallyEq.rfl)
    (h2 := hgMeas.ae_eq_mk)]
  calc
    eLpNorm
          (convolution ρ g'
            (ContinuousLinearMap.lsmul ℝ ℝ) volume)
          p volume ≤
        eLpNorm g' p volume :=
      young_convolution_nonneg_integral_one
        hp hpTop hρNonneg hρInt hρOne hρMeas
        hgMeas.measurable_mk
    _ = eLpNorm g p volume :=
      eLpNorm_congr_ae hgMeas.ae_eq_mk.symm

end

/-- A globally smooth representative of convex-domain approximation. -/
def convexApproxSmoothRepresentative (U : Set (Vec d)) (ρ u : Vec d → ℝ)
    (x0 : Vec d) (r ε : ℝ) : Vec d → ℝ :=
  fun x =>
    (scaledConvexApproxKernel ρ (ε * r) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Set.indicator U u) ((1 - ε) • x + ε • x0)

theorem contDiff_convexApproxSmoothRepresentative {U}
    {ρ u} {p}
    (hU : MeasurableSet U)
    (hρ : IsConvexApproxKernel ρ)
    (hp : 1 ≤ p) (hu : MemLpOn U p u)
    {x0 : Vec d} {r ε}
    (hr : 0 < r) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞)
      (convexApproxSmoothRepresentative
        U ρ u x0 r ε) := by
  have huIndicator :
      MemLp (Set.indicator U u) p volume := by
    rw [memLp_indicator_iff_restrict hU]
    exact hu
  exact (HasCompactSupport.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume)
    (f := scaledConvexApproxKernel ρ (ε * r))
    (g := Set.indicator U u)
    (hasCompactSupport_scaledConvexApproxKernel
      hρ.compactSupport (by
        positivity))
    (by
      have hscale :
          ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec d => (ε * r)⁻¹ • y) := by
        fun_prop
      simpa only [scaledConvexApproxKernel] using!
        contDiff_const.mul (hρ.smooth.comp hscale))
    (huIndicator.locallyIntegrable hp)).comp (by fun_prop)

end

theorem
    convexApproxSmoothRepresentative_eq_convexApproxSmoothing_of_mem
    {d} {U}
    {ρ u}
    (hU : IsOpenBoundedConvexDomain U)
    (hρ : IsConvexApproxKernel ρ)
    {x0 x : Vec d} {r ε} (hx : x ∈ U)
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 < r) (hε : 0 < ε) (hεOne : ε < 1) :
    convexApproxSmoothRepresentative U ρ u x0 r ε x =
      convexApproxSmoothing ρ u x0 r ε x :=
        (convexApproxSmoothing_eq_convolution_scaledConvexApproxKernel_indicator
          hU hρ hx hball hr hε hεOne).symm

section
variable {d : ℕ} {U : Set (Vec d)}

theorem map_restrict_convexApproxSample
    (_hU : MeasurableSet U)
    (x0 z : Vec d) r ε (hε : ε < 1) :
    Measure.map (convexApproxSample x0 z r ε)
        (volume.restrict U) =
      ENNReal.ofReal (((1 - ε) ^ d)⁻¹) •
        volume.restrict
          (convexApproxSample x0 z r ε '' U) := by
  let a :=
    1 - ε
  let b :=
    ε • (x0 - r • z)
  have haPos : 0 < a := by linarith
  have haNe :=
    haPos.ne'
  let e :=
    (Homeomorph.smulOfNeZero a haNe).trans
      (Homeomorph.addRight b)
  have hrestrict := by
    have htmp := by
      simpa using ((e.toMeasurableEquiv.restrict_map
        (μ := volume) (s := e '' U)).symm)
    exact htmp
  have hmapVolume :
      Measure.map (convexApproxSample x0 z r ε) volume =
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) •
          volume := by
    have hmapSmul :
        Measure.map (fun x : Vec d => a • x) volume =
          ENNReal.ofReal ((a ^ d)⁻¹) • volume := by
      have hpowNonneg : 0 ≤ a ^ d := by
        positivity
      let f :=
        a • (1 : Vec d →ₗ[ℝ] Vec d)
      have hdet : LinearMap.det f = a ^ d := by
        simp [f]
      have hmapf :=
        Real.map_linearMap_volume_pi_eq_smul_volume_pi
          (ι := Fin d) (f := f) (by
            simp [f, haNe])
      have hpowInvNonneg : 0 ≤ (a ^ d)⁻¹ := by
        positivity
      rw [hdet] at hmapf
      have hfun : (a • ·) = ⇑f := rfl
      rw [hfun]
      simpa only [abs_of_nonneg hpowInvNonneg] using
        hmapf
    calc
      Measure.map (convexApproxSample x0 z r ε) volume =
          (Measure.map (a • ·)
            volume).map
              (· + b) := by
        rw [Measure.map_map
            (μ := volume)
            (g := fun y : Vec d => y + b)
            (measurable_id.add measurable_const)
            (measurable_const_smul a)]
        rfl
      _ =
          Measure.map (· + b)
            (ENNReal.ofReal ((a ^ d)⁻¹) • volume) := by
        rw [hmapSmul]
      _ =
          ENNReal.ofReal ((a ^ d)⁻¹) •
            Measure.map (· + b)
              volume := by
        rw [Measure.map_smul (f := fun y : Vec d => y + b) _
          (measurable_add_const b).aemeasurable]
      _ =
          ENNReal.ofReal ((a ^ d)⁻¹) • volume := by
        rw [map_add_right_eq_self]
      _ =
          ENNReal.ofReal (((1 - ε) ^ d)⁻¹) •
            volume := rfl
  calc
    Measure.map (convexApproxSample x0 z r ε)
        (volume.restrict U) =
      (Measure.map (convexApproxSample x0 z r ε)
        volume).restrict
          (convexApproxSample x0 z r ε '' U) :=
      hrestrict
    _ =
        (ENNReal.ofReal (((1 - ε) ^ d)⁻¹) •
          volume).restrict
            (convexApproxSample x0 z r ε '' U) := by
      rw [hmapVolume]
    _ =
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) •
          volume.restrict
            (convexApproxSample x0 z r ε '' U) := by simp

theorem eLpNorm_comp_convexApproxSample_le
    {u : Vec d → ℝ} {p}
    (hp : p ≠ ⊤) (hU : MeasurableSet U)
    x0 z r ε (hε : ε < 1)
    (hmap :
      convexApproxSample x0 z r ε '' U ⊆ U) :
    eLpNorm
        (fun x => u (convexApproxSample x0 z r ε x))
        p (volume.restrict U) ≤
      ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
          (1 / p).toReal *
        eLpNorm u p (volume.restrict U) := by
  by_cases huMeas : AEStronglyMeasurable u (volume.restrict U)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable huMeas, ENNReal.mul_top (ENNReal.rpow_pos
      (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos (sub_pos.2 hε) d)))
      ENNReal.ofReal_ne_top).ne']
    exact le_top
  calc
    eLpNorm
        (fun x => u (convexApproxSample x0 z r ε x))
        p (volume.restrict U) =
      eLpNorm u p
        (Measure.map
          (convexApproxSample x0 z r ε)
          (volume.restrict U)) := by
      symm
      exact
        (show MeasurableEmbedding (convexApproxSample x0 z r ε) from by
            let a :=
              1 - ε
            have haPos : 0 < a := by linarith
            let e :=
              (Homeomorph.smulOfNeZero a haPos.ne').trans
                (Homeomorph.addRight (ε • (x0 - r • z)))
            exact e.toMeasurableEquiv.measurableEmbedding).eLpNorm_map_measure
    _ =
        eLpNorm u p
          (ENNReal.ofReal (((1 - ε) ^ d)⁻¹) •
            volume.restrict
              (convexApproxSample x0 z r ε '' U)) := by
      rw [map_restrict_convexApproxSample
        hU x0 z r ε hε]
    _ =
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
            (1 / p).toReal •
          eLpNorm u p
            (volume.restrict
              (convexApproxSample x0 z r ε '' U)) := by
      rw [eLpNorm_smul_measure_of_ne_top hp _ _
        (huMeas.mono_measure (Measure.restrict_mono_set volume hmap))]
    _ ≤
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
            (1 / p).toReal •
          eLpNorm u p (volume.restrict U) := smul_le_smul_of_nonneg_left
          (eLpNorm_mono_measure u
            (Measure.restrict_mono_set volume hmap))
          (by positivity)
    _ =
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
            (1 / p).toReal *
          eLpNorm u p (volume.restrict U) := rfl

theorem eLpNorm_convexApproxSmoothing_le
    {ρ u} {p}
    (hU : IsOpenBoundedConvexDomain U)
    (hρ : IsConvexApproxKernel ρ)
    (hpOne : 1 ≤ p) (hpTop : p ≠ ⊤)
    (hu : MemLpOn U p u)
    {x0 : Vec d} {r ε}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 < r) (hε : 0 < ε) (hεOne : ε < 1) :
    eLpNorm (convexApproxSmoothing ρ u x0 r ε)
        p (volume.restrict U) ≤
      ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
          (1 / p).toReal *
        eLpNorm u p (volume.restrict U) := by
  let g :=
    scaledConvexApproxKernel ρ (ε * r) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Set.indicator U u
  have hUMeas :=
    hU.isOpen.measurableSet
  have hmapZero :
      convexApproxSample x0 0 r ε '' U ⊆ U := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact (convexApproxSample_mapsTo_of_isOpenBoundedConvexDomain
      hU hball hr.le (by simp) hε.le (le_of_lt hεOne)) hx
  have hrepresentative :
      (convexApproxSmoothing ρ u x0 r ε) =ᵐ[
          volume.restrict U]
        fun x =>
          g (convexApproxSample x0 0 r ε x) := by
    filter_upwards [ae_restrict_mem hUMeas] with x hx
    simpa [g, convexApproxSample] using
      convexApproxSmoothing_eq_convolution_scaledConvexApproxKernel_indicator
        (u := u)
        hU hρ hx hball hr hε hεOne
  have hεr : 0 < ε * r := by
    positivity
  have huIndicator :
      MemLp (Set.indicator U u) p volume := by
    rw [memLp_indicator_iff_restrict hUMeas]
    exact hu
  have hconv := young_convolution_nonneg_integral_one_of_aemeasurable hpOne hpTop
        (scaledConvexApproxKernel_nonneg hρ hεr)
        ((continuous_scaledConvexApproxKernel hρ.continuous (ε * r)).integrable_of_hasCompactSupport
          (hasCompactSupport_scaledConvexApproxKernel
            hρ.compactSupport hεr))
        (integral_scaledConvexApproxKernel hρ hεr)
        (continuous_scaledConvexApproxKernel hρ.continuous (ε * r)).measurable
        huIndicator.aestronglyMeasurable.aemeasurable
  calc
    eLpNorm (convexApproxSmoothing ρ u x0 r ε)
        p (volume.restrict U) =
      eLpNorm
        (fun x =>
          g (convexApproxSample x0 0 r ε x))
        p (volume.restrict U) :=
      eLpNorm_congr_ae hrepresentative
    _ ≤
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
            (1 / p).toReal *
          eLpNorm g p (volume.restrict U) :=
      eLpNorm_comp_convexApproxSample_le
        hpTop hUMeas x0 0 r ε hεOne hmapZero
    _ ≤
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
            (1 / p).toReal *
          eLpNorm g p volume :=
      mul_le_mul' le_rfl
        (eLpNorm_mono_measure g
          Measure.restrict_le_self)
    _ ≤
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
            (1 / p).toReal *
          eLpNorm (Set.indicator U u) p volume :=
      mul_le_mul' le_rfl hconv
    _ =
        ENNReal.ofReal (((1 - ε) ^ d)⁻¹) ^
            (1 / p).toReal *
          eLpNorm u p (volume.restrict U) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hUMeas]

theorem convexApproxSmoothing_sub_ae_eq
    {ρ u v : Vec d → ℝ} {p : ENNReal} (hU : IsOpenBoundedConvexDomain U) (hρ : IsConvexApproxKernel ρ)
    (hp : 1 ≤ p)
    (hu : MemLpOn U p u) (hv : MemLpOn U p v)
    {x0 : Vec d} {r ε}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 < r) (hε : 0 < ε) (hεOne : ε < 1) :
    (fun x =>
      convexApproxSmoothing ρ
        (fun y => u y - v y) x0 r ε x) =ᵐ[
          volume.restrict U]
      fun x =>
        convexApproxSmoothing ρ u x0 r ε x -
          convexApproxSmoothing ρ v x0 r ε x := by
  let k :=
    scaledConvexApproxKernel ρ (ε * r)
  let gu :=
    k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Set.indicator U u
  let gv :=
    k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Set.indicator U v
  let gw :=
    k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Set.indicator U (fun y => u y - v y)
  have hUMeas :=
    hU.isOpen.measurableSet
  have hkContinuous := continuous_scaledConvexApproxKernel
        hρ.continuous (ε * r)
  have hkCompact : HasCompactSupport k := hasCompactSupport_scaledConvexApproxKernel
        hρ.compactSupport (by
          positivity)
  have huIndicator :
      MemLp (Set.indicator U u) p volume := by
    rw [memLp_indicator_iff_restrict hUMeas]
    exact hu
  have hvIndicator :
      MemLp (Set.indicator U v) p volume := by
    rw [memLp_indicator_iff_restrict hUMeas]
    exact hv
  have hindicatorSub :
      Set.indicator U (fun y => u y - v y) =
        Set.indicator U u +
          (-1 : ℝ) • Set.indicator U v := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx, sub_eq_add_neg]
    · simp [hx]
  have hconvSub :
      gw = fun x => gu x - gv x := by
    ext x
    dsimp [gw, gu, gv]
    rw [hindicatorSub,
      (hkCompact.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hkContinuous (huIndicator.locallyIntegrable hp)).distrib_add (hkCompact.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hkContinuous ((hvIndicator.locallyIntegrable hp).smul (-1))), convolution_smul]
    simp [sub_eq_add_neg]
  filter_upwards [ae_restrict_mem hUMeas] with x hx
  have huRepresentative :
      convexApproxSmoothing ρ u x0 r ε x =
        gu (convexApproxSample x0 0 r ε x) := by
    simpa [gu, convexApproxSample] using
      convexApproxSmoothing_eq_convolution_scaledConvexApproxKernel_indicator
        (u := u) hU hρ hx hball hr hε hεOne
  have hvRepresentative :
      convexApproxSmoothing ρ v x0 r ε x =
        gv (convexApproxSample x0 0 r ε x) := by
    simpa [gv, convexApproxSample] using
      convexApproxSmoothing_eq_convolution_scaledConvexApproxKernel_indicator
        (u := v) hU hρ hx hball hr hε hεOne
  have hwRepresentative :
      convexApproxSmoothing ρ
          (fun y => u y - v y) x0 r ε x =
        gw (convexApproxSample x0 0 r ε x) := by
    simpa [gw, convexApproxSample] using
      convexApproxSmoothing_eq_convolution_scaledConvexApproxKernel_indicator
        (u := fun y => u y - v y)
        hU hρ hx hball hr hε hεOne
  rw [huRepresentative, hvRepresentative, hwRepresentative]
  rw [hconvSub]

end

end PDE

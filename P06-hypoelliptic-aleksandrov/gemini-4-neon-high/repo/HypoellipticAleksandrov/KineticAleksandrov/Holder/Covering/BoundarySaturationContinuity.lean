module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.MaximalSelection
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
public import PDEFoundation.Measure.NormalizedLp
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.DifferentiationDefect
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
open PDE
open Filter
open scoped Topology
open MeasureTheory Set

variable {d : ℕ}

section
variable (P : KineticPoint d)

/-- At a fixed time, the free-transport position condition is an ordinary translated ball. -/
theorem position_ball_slice (t : ℝ)
    (x : Vec d) {r : ℝ} (hr : 0 < r) :
    x - P.position - (t-P.time) • P.velocity ∈ euclideanBall 0 (r ^ 3) ↔
      x ∈ euclideanBall (P.position+(t-P.time) • P.velocity) (r ^ 3) := by
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3),
    mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3), sub_zero]
  have heq : x - P.position - (t-P.time) • P.velocity =
      x - (P.position+(t-P.time) • P.velocity) := by abel
  rw [heq]

/-- Cylinder volume is time length times the two Euclidean ball volumes. -/
theorem volume_cylinder_product {r : ℝ} (hr : 0 < r) :
    volume (backwardCylinder P r) = ENNReal.ofReal (r ^ 2) *
      (volume (euclideanBall (0 : Vec d) (r ^ 3)) *
        volume (euclideanBall (0 : Vec d) r)) := by
  let s := (KineticPoint.equivProd d).symm ⁻¹' backwardCylinder P r
  have hs : MeasurableSet s := (isOpen_cylinder P r).measurableSet.preimage
    (KineticPoint.measurable_equivProd_symm d)
  have hpre : (KineticPoint.equivProd d) ⁻¹' s = backwardCylinder P r := by
    ext X
    simp only [s, mem_preimage, Equiv.symm_apply_apply]
  have hv := (KineticPoint.measurePreserving_equivProd d).measure_preimage hs.nullMeasurableSet
  rw [hpre] at hv
  rw [hv, Measure.volume_eq_prod, Measure.prod_apply hs]
  have hslice (t : ℝ) : Prod.mk t ⁻¹' s =
      if t ∈ Ioo (P.time-r^2) P.time then
        euclideanBall (P.position+(t-P.time) • P.velocity) (r ^ 3) ×ˢ
          euclideanBall P.velocity r else ∅ := by
    ext z
    simp only [mem_preimage, s, mem_backwardCylinder_iff, KineticPoint.equivProd,
      Equiv.coe_fn_symm_mk, relativePosition]
    rw [position_ball_slice P t z.1 hr]
    by_cases ht : t ∈ Ioo (P.time-r^2) P.time
    · simp only [ht, ite_true, mem_prod]
      rcases ht with ⟨ht1, ht2⟩
      simp only [ht1, ht2, true_and, and_comm]
    · simp only [ht, ite_false, mem_empty_iff_false]
      exact ⟨fun h => ht ⟨h.1, h.2.1⟩, False.elim⟩
  have hcenter (x : Vec d) {R : ℝ} (hR : 0 < R) :
      volume (euclideanBall x R) = volume (euclideanBall (0 : Vec d) R) := by
    rw [volume_euclideanBall_eq_unit_mul_of_pos x hR,
      volume_euclideanBall_eq_unit_mul_of_pos 0 hR]
  simp_rw [hslice]
  have heq : (fun t : ℝ => volume (if t ∈ Ioo (P.time-r^2) P.time then
        euclideanBall (P.position+(t-P.time) • P.velocity) (r ^ 3) ×ˢ
          euclideanBall P.velocity r else ∅)) =
      (Ioo (P.time-r^2) P.time).indicator (fun _ : ℝ =>
        volume (euclideanBall (0 : Vec d) (r ^ 3)) *
          volume (euclideanBall (0 : Vec d) r)) := by
    funext t
    by_cases ht : t ∈ Ioo (P.time-r^2) P.time
    · simp only [ht, ite_true, indicator_of_mem ht, Measure.volume_eq_prod,
        Measure.prod_prod, hcenter _ (pow_pos hr 3), hcenter _ hr]
    · simp only [ht, ite_false, measure_empty, indicator_of_notMem ht]
  rw [heq, lintegral_indicator measurableSet_Ioo, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  simp only [sub_sub_cancel]
  exact mul_comm _ _

/-- Exact homogeneous scaling of cylinder volume, independent of the center. -/
theorem volume_cylinder_eq_unit {r : ℝ} (hr : 0 < r) :
    volume (backwardCylinder P r) = ENNReal.ofReal (r ^ (4*d+2)) *
      volume (backwardCylinder (⟨0,0,0⟩ : KineticPoint d) 1) := by
  rw [volume_cylinder_product P hr, volume_cylinder_product ⟨0,0,0⟩ zero_lt_one]
  rw [volume_euclideanBall_eq_unit_mul_of_pos 0 (pow_pos hr 3),
    volume_euclideanBall_eq_unit_mul_of_pos 0 hr]
  simp
  have hp : r ^ 2 * (r ^ 3) ^ d * r ^ d = r ^ (4*d+2) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hcoeff : ENNReal.ofReal (r ^ (4*d+2)) = ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal ((r ^ 3) ^ d) * ENNReal.ofReal (r ^ d) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 2),
      ← ENNReal.ofReal_mul (by positivity), hp]
  rw [hcoeff]
  ring

/-- Positive-radius cylinders have positive finite volume. -/
theorem volume_cylinder_pos_ne_top {r : ℝ}
    (hr : 0 < r) :
    0 < volume (backwardCylinder P r) ∧ volume (backwardCylinder P r) ≠ ⊤ := by
  rw [volume_cylinder_product P hr]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
      (ENNReal.mul_pos (volume_euclideanBall_pos 0 (pow_pos hr 3)).ne'
        (volume_euclideanBall_pos 0 hr).ne').ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (volume_euclideanBall_ne_top 0 (pow_pos hr 3).le)
        (volume_euclideanBall_ne_top 0 hr.le))⟩

/-- Eightfold centered inflation has exactly the homogeneous volume multiplier. -/
theorem volume_inflatedCylinder {r : ℝ} (hr : 0 < r) :
    volume (inflatedCylinder P r 8) = ENNReal.ofReal ((8 : ℝ) ^ (4*d+2)) *
      volume (backwardCylinder P r) := by
  rw [inflatedCylinder, volume_cylinder_eq_unit _ (mul_pos (by norm_num) hr),
    volume_cylinder_eq_unit P hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

end

section
variable (d : ℕ)

/-- The transported product metric is proper; this statement concerns topology only. -/
theorem properSpace_kineticPoint : ProperSpace (KineticPoint d) := by
  refine ⟨fun P R => ?_⟩
  have h := (isCompact_closedBall ((KineticPoint.isometryEquivProd d) P) R).image
    (KineticPoint.isometryEquivProd d).symm.continuous
  rw [(KineticPoint.isometryEquivProd d).symm.image_closedBall,
    (KineticPoint.isometryEquivProd d).symm_apply_apply] at h
  exact h

/-- Literal kinetic Lebesgue volume is locally finite. -/
theorem locallyFinite_kinetic_volume :
    IsLocallyFiniteMeasure (volume : Measure (KineticPoint d)) := by
  refine ⟨fun P => ?_⟩
  refine ⟨centeredCylinder P 1,
    (isOpen_cylinder (centeredTop P 1) 1).mem_nhds (self_mem_centeredCylinder P zero_lt_one),
    ?_⟩
  exact lt_top_iff_ne_top.mpr (volume_cylinder_pos_ne_top (centeredTop P 1) zero_lt_one).2

/-- Kinetic Lebesgue volume is outer regular by its defining coordinate homeomorphism. -/
theorem outerRegular_kinetic_volume :
    Measure.OuterRegular (volume : Measure (KineticPoint d)) := by
  change Measure.OuterRegular
    (Measure.map (KineticPoint.homeomorphProd d).symm
      (volume : Measure (ℝ × (Vec d × Vec d))))
  let : Measure.Regular (volume : Measure (ℝ × (Vec d × Vec d))) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
  exact Measure.OuterRegular.map (KineticPoint.homeomorphProd d).symm volume

end

/-- Every bounded kinetic set has finite volume. -/
theorem volume_bounded_ne_top {E : Set (KineticPoint d)}
    (hE : Bornology.IsBounded E) : volume E ≠ ⊤ := by
  let : ProperSpace (KineticPoint d) := properSpace_kineticPoint d
  let : IsLocallyFiniteMeasure (volume : Measure (KineticPoint d)) :=
    locallyFinite_kinetic_volume d
  exact hE.measure_lt_top.ne

/-- The union of radius-at-most-one cylinders where E occupies at least the threshold.
The threshold is in ENNReal so the measure calculation stays exact before finite conversions. -/
def maximalCylinderUnion (E : Set (KineticPoint d)) (tau : ENNReal) :
    Set (KineticPoint d) :=
  ⋃ z ∈ {z : KineticPoint d × ℝ | 0 < z.2 ∧ z.2 ≤ 1 ∧
    tau * volume (backwardCylinder z.1 z.2) ≤ volume (E ∩ backwardCylinder z.1 z.2)},
    backwardCylinder z.1 z.2

/-- A density-threshold cylinder family satisfies the homogeneous weak measure estimate. -/
theorem cylinder_family_weak_type {ι : Type*}
    (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) (R : ℝ)
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R)
    (E : Set (KineticPoint d)) (tau : ENNReal)
    (hdensity : ∀ i ∈ t, tau * volume (backwardCylinder (P i) (r i)) ≤
      volume (E ∩ backwardCylinder (P i) (r i))) :
    tau * volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
      ENNReal.ofReal ((8 : ℝ) ^ (4*d+2)) * volume E := by
  obtain ⟨u, hut, _, _, hcover, hcharge⟩ :=
    exists_disjoint_selection_measure_bounds P r t R hr hR E
  let C := ENNReal.ofReal ((8 : ℝ) ^ (4*d+2))
  calc
    tau * volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
        tau * ∑' i : u, volume (inflatedCylinder (P i) (r i) 8) :=
      mul_le_mul_right hcover tau
    _ = C * ∑' i : u, tau * volume (backwardCylinder (P i) (r i)) := by
      simp_rw [volume_inflatedCylinder (P _) (hr _ (hut (Subtype.prop _)))]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact mul_left_comm _ _ _
    _ ≤ C * ∑' i : u, volume (E ∩ backwardCylinder (P i) (r i)) := by
      apply mul_le_mul_right
      exact ENNReal.tsum_le_tsum fun i => hdensity i (hut i.2)
    _ ≤ C * volume E := mul_le_mul_right hcharge C

/-- The literal kinetic maximal set satisfies a weak (1,1) estimate for indicators. -/
theorem maximalCylinderUnion_weak_type (E : Set (KineticPoint d)) (tau : ENNReal) :
    tau * volume (maximalCylinderUnion E tau) ≤
      ENNReal.ofReal ((8 : ℝ) ^ (4*d+2)) * volume E := by
  exact cylinder_family_weak_type Prod.fst Prod.snd
    {z : KineticPoint d × ℝ | 0 < z.2 ∧ z.2 ≤ 1 ∧
      tau * volume (backwardCylinder z.1 z.2) ≤ volume (E ∩ backwardCylinder z.1 z.2)}
    1 (fun _ hz => hz.1) (fun _ hz => hz.2.1) E tau (fun _ hz => hz.2.2)

/-- A uniformly sub-full cylinder family leaves a definite fraction of its union outside E. -/
theorem cylinder_union_density_defect {ι : Type*}
    (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) (R : ℝ)
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R)
    (E : Set (KineticPoint d)) (hE : NullMeasurableSet E volume)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hdensity : ∀ i ∈ t, (volume (E ∩ backwardCylinder (P i) (r i))).toReal ≤
      (1-eta)*(volume (backwardCylinder (P i) (r i))).toReal) :
    ENNReal.ofReal eta * volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
      ENNReal.ofReal ((8 : ℝ)^(4*d+2)) *
        volume ((⋃ i ∈ t, backwardCylinder (P i) (r i)) \ E) := by
  let H := ⋃ i ∈ t, backwardCylinder (P i) (r i)
  apply cylinder_family_weak_type P r t R hr hR (H \ E) (ENNReal.ofReal eta)
  intro i hi
  have hsub : backwardCylinder (P i) (r i) ⊆ H := subset_iUnion₂_of_subset i hi subset_rfl
  have heq : (H \ E) ∩ backwardCylinder (P i) (r i) =
      backwardCylinder (P i) (r i) \ E := by
    ext X
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩
  rw [heq]
  exact measure_density_defect hE (volume_cylinder_pos_ne_top (P i) (hr i hi)).2
    heta (hdensity i hi)

/-- Real-valued form of the strict density reduction inside a finite critical union. -/
theorem cylinder_union_density_reduction {ι : Type*}
    (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) (R : ℝ)
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R)
    (E : Set (KineticPoint d)) (hE : NullMeasurableSet E volume)
    (hfinite : volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≠ ⊤)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hdensity : ∀ i ∈ t, (volume (E ∩ backwardCylinder (P i) (r i))).toReal ≤
      (1-eta)*(volume (backwardCylinder (P i) (r i))).toReal) :
    (volume (E ∩ (⋃ i ∈ t, backwardCylinder (P i) (r i)))).toReal ≤
      (1-eta/((8 : ℝ)^(4*d+2))) *
        (volume (⋃ i ∈ t, backwardCylinder (P i) (r i))).toReal := by
  let H := ⋃ i ∈ t, backwardCylinder (P i) (r i)
  have hD : volume (H \ E) ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono sdiff_subset)
  have hI : volume (H ∩ E) ≠ ⊤ := ne_top_of_le_ne_top hfinite
    (measure_mono inter_subset_left)
  have hineq := cylinder_union_density_defect P r t R hr hR E hE heta hdensity
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal heta,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (8 : ℝ)^(4*d+2))] at hreal
  have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ (μ := volume) H hE)
  rw [ENNReal.toReal_add hI hD, inter_comm H E] at hsum
  have hB : 0 < (8 : ℝ)^(4*d+2) := by positivity
  have hdiv : eta*(volume H).toReal/((8 : ℝ)^(4*d+2)) ≤ (volume (H \ E)).toReal :=
    (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hreal)
  rw [mul_div_right_comm] at hdiv
  nlinarith only [hsum, hdiv]

/-- Points of E with arbitrarily small failures of a fixed near-full density threshold. -/
def densityFailure (E : Set (KineticPoint d)) (eta : ℝ) : Set (KineticPoint d) :=
  {P | P ∈ E ∧ ∀ r0 : ℝ, 0 < r0 → ∃ r : ℝ, 0 < r ∧ r < r0 ∧
    (volume (E ∩ centeredCylinder P r)).toReal <
      (1-eta)*(volume (centeredCylinder P r)).toReal}

/-- A failed density point lies in the maximal set of the error of any open approximation. -/
theorem densityFailure_subset_error_maximal {E U : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hU : IsOpen U) (hEU : E ⊆ U)
    {eta : ℝ} (heta : 0 < eta) :
    densityFailure E eta ⊆ maximalCylinderUnion (U \ E) (ENNReal.ofReal eta) := by
  intro P hP
  obtain ⟨r0, hr0, hsmall⟩ := centeredCylinder_eventually_subset_open hU (hEU hP.1)
  obtain ⟨r, hr, hrr, hdef⟩ := hP.2 (min r0 1) (lt_min hr0 zero_lt_one)
  have hsub := hsmall r hr (hrr.trans_le (min_le_left _ _))
  have heq : (U \ E) ∩ centeredCylinder P r = centeredCylinder P r \ E := by
    ext X
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩
  have hcharge := measure_density_defect hE
    (volume_cylinder_pos_ne_top (centeredTop P r) hr).2 heta.le hdef.le
  change ENNReal.ofReal eta * volume (centeredCylinder P r) ≤
    volume (centeredCylinder P r \ E) at hcharge
  rw [← heq] at hcharge
  exact mem_iUnion₂.mpr ⟨(centeredTop P r, r),
    ⟨hr, (hrr.trans_le (min_le_right _ _)).le, hcharge⟩,
    self_mem_centeredCylinder P hr⟩

section
variable {E : Set (KineticPoint d)}

/-- A measurable finite-volume set has no positive-measure density failures. -/
theorem volume_densityFailure_eq_zero_of_measurable
    (hE : MeasurableSet E) (hfinite : volume E ≠ ⊤) {eta : ℝ} (heta : 0 < eta) :
    volume (densityFailure E eta) = 0 := by
  let : Measure.OuterRegular (volume : Measure (KineticPoint d)) :=
    outerRegular_kinetic_volume d
  let C := ENNReal.ofReal ((8 : ℝ) ^ (4*d+2))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hzero : ENNReal.ofReal eta * volume (densityFailure E eta) = 0 := by
    apply le_antisymm ?_ bot_le
    apply le_of_forall_gt
    intro eps heps
    have hdiv := (ENNReal.div_pos_iff.mpr ⟨heps.ne', hCtop⟩).ne'
    obtain ⟨U, hEU, hU, _, herror⟩ := hE.exists_isOpen_sdiff_lt hfinite hdiv
    have hbound := (mul_le_mul_right (measure_mono
      (densityFailure_subset_error_maximal hE.nullMeasurableSet hU hEU heta))
      (ENNReal.ofReal eta)).trans
      (maximalCylinderUnion_weak_type (U \ E) (ENNReal.ofReal eta))
    have herr : C * volume (U \ E) < eps := by
      have h := ENNReal.mul_lt_mul_left hC0 hCtop herror
      rwa [mul_comm (volume (U \ E)) C, mul_comm (eps/C) C,
        ENNReal.mul_div_cancel hC0 hCtop] at h
    exact hbound.trans_lt herr
  exact (mul_eq_zero.mp hzero).resolve_left (ENNReal.ofReal_pos.mpr heta).ne'

/-- Null-measurable finite-volume sets satisfy the same density theorem. -/
theorem volume_densityFailure_eq_zero
    (hE : NullMeasurableSet E volume) (hfinite : volume E ≠ ⊤)
    {eta : ℝ} (heta : 0 < eta) : volume (densityFailure E eta) = 0 := by
  obtain ⟨M, hEM, hM, hME⟩ := hE.exists_measurable_superset_ae_eq
  have hMf : volume M ≠ ⊤ := by rwa [measure_congr hME]
  have hsub : densityFailure E eta ⊆ densityFailure M eta := by
    intro P hP
    refine ⟨hEM hP.1, ?_⟩
    intro r0 hr0
    obtain ⟨r, hr, hrr, hbad⟩ := hP.2 r0 hr0
    refine ⟨r, hr, hrr, ?_⟩
    rwa [measure_congr (hME.inter EventuallyEq.rfl)]
  exact measure_mono_null hsub (volume_densityFailure_eq_zero_of_measurable hM hMf heta)

/-- At almost every point of a bounded null-measurable set, all sufficiently small centered
kinetic cylinders meet any fixed near-full density threshold. -/
theorem ae_centeredCylinder_density
    (hE : NullMeasurableSet E volume) (hbounded : Bornology.IsBounded E)
    {eta : ℝ} (heta : 0 < eta) :
    ∀ᵐ P ∂(volume.restrict E), ∃ r0 : ℝ, 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 →
        (1-eta)*(volume (centeredCylinder P r)).toReal ≤
          (volume (E ∩ centeredCylinder P r)).toReal := by
  have hzero := volume_densityFailure_eq_zero hE (volume_bounded_ne_top hbounded) heta
  have hae : ∀ᵐ P ∂volume, P ∉ densityFailure E eta := by
    apply ae_iff.mpr
    have heq : {P : KineticPoint d | ¬P ∉ densityFailure E eta} = densityFailure E eta := by
      ext P
      exact not_not
    rwa [heq]
  rw [ae_restrict_iff'₀ hE]
  filter_upwards [hae] with P hP hPE
  by_contra hnot
  apply hP
  refine ⟨hPE, ?_⟩
  intro r0 hr0
  by_contra hnone
  apply hnot
  refine ⟨r0, hr0, ?_⟩
  intro r hr hrr
  by_contra hbad
  exact hnone ⟨r, hr, hrr, lt_of_not_ge hbad⟩

/-- A single full-measure subset has near-full density at every positive threshold. -/
theorem ae_centeredCylinder_density_all
    (hE : NullMeasurableSet E volume) (hbounded : Bornology.IsBounded E) :
    ∀ᵐ P ∂(volume.restrict E), ∀ eta : ℝ, 0 < eta →
      ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
        (1-eta)*(volume (centeredCylinder P r)).toReal ≤
          (volume (E ∩ centeredCylinder P r)).toReal := by
  have hnat : ∀ n : ℕ, ∀ᵐ P ∂(volume.restrict E), ∃ r0 : ℝ, 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 →
        (1-1/((n : ℝ)+1))*(volume (centeredCylinder P r)).toReal ≤
          (volume (E ∩ centeredCylinder P r)).toReal := by
    intro n
    exact ae_centeredCylinder_density hE hbounded (by positivity)
  filter_upwards [ae_all_iff.mpr hnat] with P hP
  intro eta heta
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt heta
  obtain ⟨r0, hr0, hsmall⟩ := hP n
  refine ⟨r0, hr0, ?_⟩
  intro r hr hrr
  have h := hsmall r hr hrr
  have hvol := ENNReal.toReal_nonneg (a := volume (centeredCylinder P r))
  have hdiff := sub_le_sub_left hn.le 1
  exact (mul_le_mul_of_nonneg_right hdiff hvol).trans h

end

/-- The unit backward cylinder used by the covering theorem. -/
def unitCylinder (d : ℕ) : Set (KineticPoint d) := backwardCylinder ⟨0, 0, 0⟩ 1

section
variable (X : KineticPoint d)
include X

/-- Centers of a path retaining X while shrinking velocity toward the origin. -/
def saturationCenter (r : ℝ) : KineticPoint d :=
  ⟨(1-r^2)*X.time, X.position+(((1-r^2)*X.time)-X.time) • ((1-r) • X.velocity),
    (1-r) • X.velocity⟩

/-- Native coordinate inequalities for membership in the unit cylinder. -/
theorem mem_unitCylinder_iff :
    X ∈ unitCylinder d ↔ -1 < X.time ∧ X.time < 0 ∧
      vecEuclideanNorm X.velocity < 1 ∧ vecEuclideanNorm X.position < 1 := by
  simp only [unitCylinder, mem_backwardCylinder_iff, zero_sub, one_pow,
    mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero,
    relativePosition, smul_zero]

/-- The point retained by the admissible path has zero relative position. -/
theorem relativePosition_saturationCenter (r : ℝ) :
    relativePosition (saturationCenter X r) X = 0 := by
  ext i
  simp only [relativePosition, saturationCenter, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

end

/-- Every positive-radius path cylinder contains its point. -/
theorem self_mem_saturationCylinder {X : KineticPoint d}
    (hX : X ∈ unitCylinder d) {r : ℝ} (hr : 0 < r) :
    X ∈ backwardCylinder (saturationCenter X r) r := by
  obtain ⟨htlo, hthi, hv, _⟩ := (mem_unitCylinder_iff X).mp hX
  have hr2 := sq_pos_of_pos hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1-r^2)*X.time-r^2 < X.time
    nlinarith
  · change X.time < (1-r^2)*X.time
    nlinarith
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
    have heq : X.velocity-(saturationCenter X r).velocity = r • X.velocity := by
      ext i
      simp only [saturationCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, vecEuclideanNorm_smul, abs_of_pos hr]
    nlinarith
  · rw [relativePosition_saturationCenter]
    exact center_mem_euclideanBall 0 (pow_pos hr 3)

/-- Points of a path cylinder stay within r² in time of its retained point. -/
theorem saturationCylinder_time_bound {X Y : KineticPoint d}
    (hX : X ∈ unitCylinder d) {r : ℝ} (hr : 0 < r)
    (hY : Y ∈ backwardCylinder (saturationCenter X r) r) :
    |Y.time-X.time| < r^2 :=
  abs_time_sub_lt_sq hY (self_mem_saturationCylinder hX hr)

section
variable {X : KineticPoint d} (hX : X ∈ unitCylinder d)
include hX

/-- The path is contained in the unit cylinder away from a spatial shell. -/
theorem saturationCylinder_subset_unit {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hR : R ≤ 1) (hx : vecEuclideanNorm X.position < 1-2*R^2) :
    backwardCylinder (saturationCenter X r) r ⊆ unitCylinder d := by
  have hRp := hr.trans_le hrR
  have hr1 := hrR.trans hR
  obtain ⟨htlo, hthi, hv, _⟩ := (mem_unitCylinder_iff X).mp hX
  have hv0 := vecEuclideanNorm_nonneg X.velocity
  have hvc : vecEuclideanNorm (saturationCenter X r).velocity ≤ 1-r := by
    change vecEuclideanNorm ((1-r) • X.velocity) ≤ 1-r
    rw [vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr hr1)]
    nlinarith
  intro Y hY
  apply (mem_unitCylinder_iff Y).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hbot : -1 ≤ (saturationCenter X r).time-r^2 := by
      change -1 ≤ (1-r^2)*X.time-r^2
      have : 0 ≤ 1-r^2 := by nlinarith
      nlinarith
    exact hbot.trans_lt hY.1
  · have htop : (saturationCenter X r).time ≤ 0 := by
      change (1-r^2)*X.time ≤ 0
      apply mul_nonpos_of_nonneg_of_nonpos <;> nlinarith
    exact hY.2.1.trans_le htop
  · have hy := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hY.2.2.1
    have heq : Y.velocity = (Y.velocity-(saturationCenter X r).velocity)+
        (saturationCenter X r).velocity := by abel
    rw [heq]
    exact (vecEuclideanNorm_add_le _ _).trans_lt (by linarith)
  · have hy := (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (pow_pos hr 3)).mp hY.2.2.2
    rw [sub_zero] at hy
    have htime := saturationCylinder_time_bound hX hr hY
    have heq : Y.position = X.position+relativePosition (saturationCenter X r) Y+
        (Y.time-X.time) • (saturationCenter X r).velocity := by
      ext i
      simp only [relativePosition, saturationCenter, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hnorm := vecEuclideanNorm_add_le X.position
      (relativePosition (saturationCenter X r) Y)
    have hnorm2 := vecEuclideanNorm_add_le
      (X.position+relativePosition (saturationCenter X r) Y)
      ((Y.time-X.time) • (saturationCenter X r).velocity)
    have hmul : |Y.time-X.time| *vecEuclideanNorm (saturationCenter X r).velocity ≤ r^2 :=
      calc
        _ ≤ r^2*(1-r) := mul_le_mul htime.le hvc
          (vecEuclideanNorm_nonneg _) (sq_nonneg r)
        _ ≤ r^2 := by nlinarith [sq_nonneg r]
    rw [vecEuclideanNorm_smul] at hnorm2
    have hs : r^2 ≤ R^2 := by nlinarith
    have hc : r^3 ≤ r^2 := by nlinarith [sq_nonneg r]
    rw [heq]
    linarith

/-- A path cylinder fits in the centered kinetic cylinder of twice its radius. -/
theorem saturationCylinder_subset_centered {r : ℝ} (hr : 0 < r) :
    backwardCylinder (saturationCenter X r) r ⊆ centeredCylinder X (2*r) := by
  have hv := ((mem_unitCylinder_iff X).mp hX).2.2.1
  intro Y hY
  apply (mem_centeredCylinder_iff X Y (by positivity : 0 < 2*r)).mpr
  have ht := saturationCylinder_time_bound hX hr hY
  have hyv := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hY.2.2.1
  have hyp := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos hr 3)).mp hY.2.2.2
  rw [sub_zero] at hyp
  have heq : (saturationCenter X r).velocity-X.velocity = (-r) • X.velocity := by
    ext i
    simp only [saturationCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hvc : vecEuclideanNorm ((saturationCenter X r).velocity-X.velocity) < r := by
    rw [heq, vecEuclideanNorm_smul, abs_neg, abs_of_pos hr]
    nlinarith
  have hvsum : Y.velocity-X.velocity =
      (Y.velocity-(saturationCenter X r).velocity)+
        ((saturationCenter X r).velocity-X.velocity) := by abel
  have hpsum : relativePosition X Y = relativePosition (saturationCenter X r) Y+
      (Y.time-X.time) • ((saturationCenter X r).velocity-X.velocity) := by
    ext i
    simp only [relativePosition, saturationCenter, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨by nlinarith [sq_pos_of_pos hr], ?_, ?_⟩
  · rw [hvsum]
    exact (vecEuclideanNorm_add_le _ _).trans_lt (by linarith)
  · rw [hpsum]
    have hsum := vecEuclideanNorm_add_le (relativePosition (saturationCenter X r) Y)
      ((Y.time-X.time) • ((saturationCenter X r).velocity-X.velocity))
    rw [vecEuclideanNorm_smul] at hsum
    have hmul : |Y.time-X.time| *
        vecEuclideanNorm ((saturationCenter X r).velocity-X.velocity) ≤ r^3 := by
      have h := mul_le_mul ht.le hvc.le (vecEuclideanNorm_nonneg _) (sq_nonneg r)
      nlinarith
    nlinarith [pow_pos hr 3]

end

/-- A strict comparison of continuous real functions is locally constant away from equality. -/
theorem eventually_lt_iff_of_ne {f g : ℝ → ℝ} {r : ℝ}
    (hf : ContinuousAt f r) (hg : ContinuousAt g r) (hne : f r ≠ g r) :
    ∀ᶠ s in 𝓝 r, f s < g s ↔ f r < g r := by
  by_cases h : f r < g r
  · filter_upwards [hf.eventually_lt hg h] with s hs
    exact ⟨fun _ => h, fun _ => hs⟩
  · have hgt : g r < f r := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    filter_upwards [hg.eventually_lt hf hgt] with s hs
    exact ⟨fun hlt => (not_lt_of_ge hs.le hlt).elim, fun hlt => (h hlt).elim⟩

/-- A null equality fiber is avoided almost everywhere. -/
theorem ae_ne_of_null_fiber {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (c : ℝ) (h : μ {x | f x = c} = 0) : ∀ᵐ x ∂μ, f x ≠ c := by
  simpa only [ae_iff, not_not] using h

section
variable (P : ℝ → KineticPoint d) (hP : Continuous P)
include hP

/-- Cylinder membership is locally constant in radius away from the four null faces. -/
theorem ae_eventually_mem_cylinder_iff {r : ℝ} (hr : 0 < r) :
    ∀ᵐ Y ∂volume, ∀ᶠ s in 𝓝 r,
      Y ∈ backwardCylinder (P s) s ↔ Y ∈ backwardCylinder (P r) r := by
  have hvface :=
    volume_velocity_sphere_face (P r).velocity hr
  have hpface : volume {Y : KineticPoint d |
      vecNormSq (relativePosition (P r) Y) = (r^3)^2} = 0 := by
    simpa only [euclideanSphere, euclideanSqDist, mem_ofPred_eq, sub_zero] using
      volume_position_sphere_face (P r) (pow_pos hr 3)
  filter_upwards [ae_ne_of_null_fiber (fun Y : KineticPoint d => Y.time)
      ((P r).time-r^2) (volume_time_face _),
    ae_ne_of_null_fiber (fun Y : KineticPoint d => Y.time) (P r).time (volume_time_face _),
    ae_ne_of_null_fiber _ _ hvface, ae_ne_of_null_fiber _ _ hpface] with Y ht₁ ht₂ hv hp
  have ht : Continuous (fun s => (P s).time) := continuous_time.comp hP
  have hx : Continuous (fun s => (P s).position) := continuous_position.comp hP
  have hvp : Continuous (fun s => (P s).velocity) := continuous_velocity.comp hP
  have hrel : Continuous (fun s => relativePosition (P s) Y) :=
    (continuous_const.sub hx).sub ((continuous_const.sub ht).smul hvp)
  have e₁ := eventually_lt_iff_of_ne (ht.sub (continuous_id.pow 2)).continuousAt
    continuous_const.continuousAt ht₁.symm
  have e₂ := eventually_lt_iff_of_ne continuous_const.continuousAt ht.continuousAt ht₂
  have e₃ := eventually_lt_iff_of_ne
    (continuous_vecNormSq.comp (continuous_const.sub hvp)).continuousAt
    (continuous_id.pow 2).continuousAt hv
  have e₄ := eventually_lt_iff_of_ne (continuous_vecNormSq.comp hrel).continuousAt
    ((continuous_id.pow 3).pow 2).continuousAt hp
  filter_upwards [e₁, e₂, e₃, e₄] with s h₁ h₂ h₃ h₄
  simpa only [backwardCylinder, euclideanBall, euclideanSqDist, mem_ofPred_eq,
    sub_zero, Pi.sub_apply, Pi.pow_apply, Function.comp_apply, id_eq] using
      and_congr h₁ (and_congr h₂ (and_congr h₃ h₄))

/-- Intersection volume with any finite-volume set is continuous along continuous centers. -/
theorem continuousAt_cylinder_inter_volume {E : Set (KineticPoint d)} (hE : volume E ≠ ⊤)
    {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun s => (volume (E ∩ backwardCylinder (P s) s)).toReal) r := by
  change Tendsto _ (𝓝 r) (𝓝 _)
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE.lt_top⟩
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 r)
    (μ := volume.restrict E) (isOpen_cylinder (P r) r).measurableSet
    (fun s => (isOpen_cylinder (P s) s).measurableSet)
    (ae_restrict_of_ae (ae_eventually_mem_cylinder_iff P hP hr))
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top
    (volume.restrict E) (backwardCylinder (P r) r))).tendsto.comp hlim
  simpa only [Measure.restrict_apply (isOpen_cylinder _ _).measurableSet, inter_comm,
    Function.comp_def]
    using hreal

end

/-- The saturation centers depend continuously on the radius. -/
theorem continuous_saturationCenter (X : KineticPoint d) :
    Continuous (saturationCenter X) := by
  apply KineticPoint.continuous_mk <;> fun_prop

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering

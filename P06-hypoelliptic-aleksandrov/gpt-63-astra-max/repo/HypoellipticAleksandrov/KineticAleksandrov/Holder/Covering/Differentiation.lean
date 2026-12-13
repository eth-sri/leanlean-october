module

public import HypoellipticAleksandrov.KineticAleksandrov.Geometry
public import PDEFoundation.Measure.SegmentDouble
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Centered inflation and engulfing of backward kinetic cylinders

All vector bounds use the explicit Euclidean norm. Centered inflation moves the top face
along free transport, so it preserves relative position and velocity coordinates.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering

open Set

section
variable {d : ℕ}

/-- The center of the time-centered inflation, transported along the center velocity. -/
def inflationCenter (P : KineticPoint d) (r k : ℝ) : KineticPoint d :=
  ⟨P.time + (k ^ 2 - 1) * r ^ 2 / 2,
    P.position + ((k ^ 2 - 1) * r ^ 2 / 2) • P.velocity, P.velocity⟩

/-- Centered kinetic inflation by the factor k. -/
def inflatedCylinder (P : KineticPoint d) (r k : ℝ) :
    Set (KineticPoint d) := backwardCylinder (inflationCenter P r k) (k * r)

/-- Inflation preserves the free-transport position coordinates. -/
theorem relativePosition_inflationCenter (P Z : KineticPoint d) r k :
    relativePosition (inflationCenter P r k) Z = relativePosition P Z := by
  ext i
  simp [relativePosition, inflationCenter]
  ring

section
variable (P : KineticPoint d)

/-- Every backward kinetic cylinder is open in the transported product topology. -/
theorem isOpen_cylinder r :
    IsOpen (backwardCylinder P r) := (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      (((PDE.isOpen_euclideanBall P.velocity r).preimage continuous_velocity).inter
        ((PDE.isOpen_euclideanBall 0 (r ^ 3)).preimage ((continuous_position.sub continuous_const).sub
          ((continuous_time.sub continuous_const).smul continuous_const)))))

/-- Positive-radius cylinders have an explicit interior point. -/
theorem cylinder_nonempty {r} (hr : 0 < r) :
    (backwardCylinder P r).Nonempty := by
  refine ⟨⟨P.time - r ^ 2 / 2, P.position - (r ^ 2 / 2) • P.velocity, P.velocity⟩,
    ?_, ?_, PDE.center_mem_euclideanBall _ hr, ?_⟩
  · nlinarith [sq_pos_of_pos hr]
  · nlinarith [sq_pos_of_pos hr]
  · have heq : relativePosition P
        ⟨P.time - r ^ 2 / 2, P.position - (r ^ 2 / 2) • P.velocity, P.velocity⟩ = 0 := by
      ext i
      simp only [relativePosition, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    rw [heq]
    exact PDE.center_mem_euclideanBall 0 (pow_pos hr 3)

end

/-- Two points in the same backward cylinder differ in time by less than its squared radius. -/
theorem abs_time_sub_lt_sq {P X Y : KineticPoint d} {r}
    (hX : X ∈ backwardCylinder P r) (hY : Y ∈ backwardCylinder P r) :
    |X.time - Y.time| < r ^ 2 := by
  rw [abs_lt]
  constructor <;> linarith only [hX.1, hX.2.1, hY.1, hY.2.1]

/-- A cylinder intersecting another of at least half its radius lies in its eightfold inflation. -/
theorem cylinder_subset_inflation_of_inter {P Q : KineticPoint d} {r s}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ 2 * s)
    (hinter : (backwardCylinder P r ∩ backwardCylinder Q s).Nonempty) :
    backwardCylinder P r ⊆ inflatedCylinder Q s 8 := by
  obtain ⟨Z, hZP, hZQ⟩ := hinter
  have hr2 : r ^ 2 ≤ 4 * s ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hr.le hrs 2]
  have hr3 : r ^ 3 ≤ 8 * s ^ 3 := by
    nlinarith only [pow_le_pow_left₀ hr.le hrs 3]
  have hvPQ : PDE.vecEuclideanNorm (P.velocity - Q.velocity) < r + s := by
    have hP := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hZP.2.2.1
    have hQ := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hZQ.2.2.1
    have heq : P.velocity - Q.velocity =
        -(Z.velocity - P.velocity) + (Z.velocity - Q.velocity) := by abel
    rw [heq]
    calc
      _ ≤ PDE.vecEuclideanNorm (-(Z.velocity - P.velocity)) +
          PDE.vecEuclideanNorm (Z.velocity - Q.velocity) := PDE.vecEuclideanNorm_add_le _ _
      _ < r + s := by rw [PDE.vecEuclideanNorm_neg]; exact add_lt_add hP hQ
  intro X hX
  have htime := abs_time_sub_lt_sq hX hZP
  have hXP := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp hX.2.2.2
  have hZP' := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos hr 3)).mp hZP.2.2.2
  have hZQ' := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos hs 3)).mp hZQ.2.2.2
  simp only [sub_zero] at hXP hZP' hZQ'
  have hpos : PDE.vecEuclideanNorm (relativePosition Q X) < 29 * s ^ 3 := by
    rw [show relativePosition Q X = relativePosition P X - relativePosition P Z + relativePosition Q Z + (X.time - Z.time) • (P.velocity - Q.velocity) from by
        ext i
        simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring]
    have htri := PDE.vecEuclideanNorm_add_le
      (relativePosition P X - relativePosition P Z + relativePosition Q Z)
      ((X.time - Z.time) • (P.velocity - Q.velocity))
    have htri'' := PDE.vecEuclideanNorm_add_le
      (relativePosition P X) (-relativePosition P Z)
    rw [← sub_eq_add_neg, PDE.vecEuclideanNorm_neg] at htri''
    rw [PDE.vecEuclideanNorm_smul] at htri
    have hprod : |X.time - Z.time| *
        PDE.vecEuclideanNorm (P.velocity - Q.velocity) ≤ 12 * s ^ 3 := by
      calc
        _ ≤ 4 * s ^ 2 * (3 * s) :=
          mul_le_mul (htime.le.trans hr2) (by linarith)
            (PDE.vecEuclideanNorm_nonneg _) (by positivity)
        _ = 12 * s ^ 3 := by ring
    linarith only [htri, PDE.vecEuclideanNorm_add_le
      (relativePosition P X - relativePosition P Z) (relativePosition Q Z), htri'', hXP, hZP', hZQ', hr3, hprod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [inflationCenter]
    nlinarith only [(abs_lt.mp htime).1, hZQ.1, hr2, sq_pos_of_pos hs]
  · simp [inflationCenter]
    nlinarith only [(abs_lt.mp htime).2, hZQ.2.1, hr2, sq_pos_of_pos hs]
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 8*s)).mpr
    change PDE.vecEuclideanNorm (X.velocity - Q.velocity) < 8 * s
    have heq : X.velocity - Q.velocity =
        X.velocity - P.velocity + (P.velocity - Q.velocity) := by abel
    rw [heq]
    linarith only [PDE.vecEuclideanNorm_add_le
      (X.velocity - P.velocity) (P.velocity - Q.velocity), (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hX.2.2.1, hvPQ, hrs, hs]
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
      (pow_pos (by positivity : 0 < 8*s) 3)).mpr
    rw [sub_zero, relativePosition_inflationCenter]
    nlinarith only [hpos, pow_pos hs 3]

end

open MeasureTheory

/-! # Cylinder volumes by time slicing

This proof uses product Lebesgue measure and the Euclidean-ball volume formula.
It does not use a general kinetic affine-map volume formula.
-/

section
variable {d : ℕ} (P : KineticPoint d)

variable {r : ℝ} (hr : 0 < r)
include hr

/-- Cylinder volume is time length times the two Euclidean ball volumes. -/
theorem volume_cylinder_product :
    volume (backwardCylinder P r) = ENNReal.ofReal (r ^ 2) *
      (volume (PDE.euclideanBall (0 : PDE.Vec d) (r ^ 3)) *
        volume (PDE.euclideanBall (0 : PDE.Vec d) r)) := by
  let s := (KineticPoint.equivProd d).symm ⁻¹' backwardCylinder P r
  have hs : MeasurableSet s := (isOpen_cylinder P r).measurableSet.preimage
    (KineticPoint.measurable_equivProd_symm d)
  have hpre : KineticPoint.equivProd d ⁻¹' s = backwardCylinder P r := rfl
  have hv := (KineticPoint.measurePreserving_equivProd d).measure_preimage hs.nullMeasurableSet
  rw [hpre] at hv
  rw [hv, Measure.volume_eq_prod, Measure.prod_apply hs]
  have hslice (t : ℝ) : Prod.mk t ⁻¹' s =
      if t ∈ Ioo (P.time-r^2) P.time then
        PDE.euclideanBall (P.position+(t-P.time) • P.velocity) (r ^ 3) ×ˢ
          PDE.euclideanBall P.velocity r else ∅ := by
    ext z
    simp only [mem_preimage, s, mem_backwardCylinder_iff, KineticPoint.equivProd,
      Equiv.coe_fn_symm_mk, relativePosition]
    rw [show z.1 - P.position - (t-P.time) • P.velocity ∈ PDE.euclideanBall 0 (r ^ 3) ↔ z.1 ∈ PDE.euclideanBall (P.position+(t-P.time) • P.velocity) (r ^ 3) from by
        rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3),
          PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3), sub_zero]
        have heq : z.1 - P.position - (t-P.time) • P.velocity =
            z.1 - (P.position+(t-P.time) • P.velocity) := by abel
        rw [heq]]
    by_cases ht : t ∈ Ioo (P.time-r^2) P.time
    · grind
    · grind
  have hcenter (x : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
      volume (PDE.euclideanBall x R) = volume (PDE.euclideanBall (0 : PDE.Vec d) R) := by
    rw [PDE.volume_euclideanBall_eq_unit_mul_of_pos x hR,
      PDE.volume_euclideanBall_eq_unit_mul_of_pos 0 hR]
  simp_rw [hslice]
  have heq : (fun t => volume (if t ∈ Ioo (P.time-r^2) P.time then
        PDE.euclideanBall (P.position+(t-P.time) • P.velocity) (r ^ 3) ×ˢ
          PDE.euclideanBall P.velocity r else ∅)) =
      (Ioo (P.time-r^2) P.time).indicator (fun _ : ℝ =>
        volume (PDE.euclideanBall (0 : PDE.Vec d) (r ^ 3)) *
          volume (PDE.euclideanBall (0 : PDE.Vec d) r)) := by
    funext t
    by_cases ht : t ∈ Ioo (P.time-r^2) P.time
    · simp [ht, ite_true, indicator_of_mem, Measure.volume_eq_prod, Measure.prod_prod,
        hcenter _ (pow_pos hr 3), hcenter _ hr]
    · simp [ht]
  rw [heq, lintegral_indicator measurableSet_Ioo, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  simp [sub_sub_cancel]
  exact mul_comm _ _

/-- Exact homogeneous scaling of cylinder volume, independent of the center. -/
theorem volume_cylinder_eq_unit :
    volume (backwardCylinder P r) = ENNReal.ofReal (r ^ (4*d+2)) *
      volume (backwardCylinder (⟨0,0,0⟩ : KineticPoint d) 1) := by
  rw [volume_cylinder_product P hr, volume_cylinder_product ⟨0,0,0⟩ zero_lt_one]
  rw [PDE.volume_euclideanBall_eq_unit_mul_of_pos 0 (pow_pos hr 3),
    PDE.volume_euclideanBall_eq_unit_mul_of_pos 0 hr]
  simp
  have hp : r ^ 2 * (r ^ 3) ^ d * r ^ d = r ^ (4*d+2) := by
    ring
  have hcoeff : ENNReal.ofReal (r ^ (4*d+2)) = ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal ((r ^ 3) ^ d) * ENNReal.ofReal (r ^ d) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 2),
      ← ENNReal.ofReal_mul (by positivity), hp]
  rw [hcoeff]
  ring

/-- Positive-radius cylinders have positive finite volume. -/
theorem volume_cylinder_pos_ne_top :
    0 < volume (backwardCylinder P r) ∧ volume (backwardCylinder P r) ≠ ⊤ := by
  rw [volume_cylinder_product P hr]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
      (ENNReal.mul_pos (PDE.volume_euclideanBall_pos 0 (pow_pos hr 3)).ne'
        (PDE.volume_euclideanBall_pos 0 hr).ne').ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (PDE.volume_euclideanBall_ne_top 0 (pow_pos hr 3).le)
        (PDE.volume_euclideanBall_ne_top 0 hr.le))⟩

/-- Eightfold centered inflation has exactly the homogeneous volume multiplier. -/
theorem volume_inflatedCylinder :
    volume (inflatedCylinder P r 8) = ENNReal.ofReal (8 ^ (4*d+2)) *
      volume (backwardCylinder P r) := by
  rw [inflatedCylinder, volume_cylinder_eq_unit _ (mul_pos (by norm_num) hr),
    volume_cylinder_eq_unit P hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

end

/-! # The time-centered kinetic differentiation basis

The distinguished point is in the interior, rather than on a backward cylinder's top
face. The sets shrink in the ordinary product topology; their volume eccentricity is
not compared with product-metric balls.
-/

section
variable {d : ℕ}

/-- The top of a time-centered cylinder based at P. -/
def centeredTop (P : KineticPoint d) (r : ℝ) : KineticPoint d :=
  ⟨P.time + r ^ 2 / 2, P.position + (r ^ 2 / 2) • P.velocity, P.velocity⟩

/-- The literal time-centered cylinder used for differentiation. -/
def centeredCylinder (P : KineticPoint d) (r : ℝ) : Set (KineticPoint d) :=
  backwardCylinder (centeredTop P r) r

section
variable (P X : KineticPoint d)

/-- Centering preserves the free-transport position coordinate. -/
theorem relativePosition_centeredTop r :
    relativePosition (centeredTop P r) X = relativePosition P X := by
  ext i
  simp [relativePosition, centeredTop]
  ring

/-- Membership in the centered basis is stated in its physical Euclidean coordinates. -/
theorem mem_centeredCylinder_iff {r}
    (hr : 0 < r) :
    X ∈ centeredCylinder P r ↔
      |X.time-P.time| < r ^ 2 / 2 ∧
      PDE.vecEuclideanNorm (X.velocity-P.velocity) < r ∧
      PDE.vecEuclideanNorm (relativePosition P X) < r ^ 3 := by
  rw [centeredCylinder, mem_backwardCylinder_iff,
    PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr,
    PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3),
    relativePosition_centeredTop, sub_zero]
  simp only [centeredTop, abs_lt]
  constructor
  · grind
  · grind

end

/-- The distinguished point belongs to each positive centered cylinder. -/
theorem self_mem_centeredCylinder (P : KineticPoint d) {r}
    (hr : 0 < r) : P ∈ centeredCylinder P r := by
  rw [mem_centeredCylinder_iff P P hr]
  simp only [sub_self, abs_zero, relativePosition_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
  exact ⟨half_pos (sq_pos_of_pos hr), hr, pow_pos hr 3⟩

/-- The centered kinetic basis eventually fits in every ordinary metric neighborhood. -/
theorem centeredCylinder_subset_ball (P : KineticPoint d) {eps}
    (heps : 0 < eps) :
    ∃ r0, 0 < r0 ∧ ∀ r, 0 < r → r < r0 →
      centeredCylinder P r ⊆ Metric.ball P eps := by
  let L := 1 + PDE.vecEuclideanNorm P.velocity
  have hL : 0 < L := by linarith [PDE.vecEuclideanNorm_nonneg P.velocity]
  have hL1 : 1 ≤ L := by linarith [PDE.vecEuclideanNorm_nonneg P.velocity]
  refine ⟨min 1 (eps/L), lt_min zero_lt_one (div_pos heps hL), ?_⟩
  intro r hr hrr X hX
  have hrL := (lt_div_iff₀ hL).mp (hrr.trans_le (min_le_right _ _))
  obtain ⟨ht'', hv, hx⟩ := (mem_centeredCylinder_iff P X hr).mp hX
  have hr2 : r ^ 2 ≤ r := by nlinarith only [hr, (hrr.trans_le (min_le_left _ _)).le]
  have hr3 : r ^ 3 ≤ r := by
    calc
      r ^ 3 = r ^ 2 * r := by ring
      _ ≤ r * r := mul_le_mul_of_nonneg_right hr2 hr.le
      _ ≤ r := by linarith
  have ht : |X.time-P.time| < r := by linarith
  have hx : PDE.vecEuclideanNorm (X.position-P.position) < r*(1+PDE.vecEuclideanNorm P.velocity) := by
    rw [show X.position-P.position = relativePosition P X + (X.time-P.time) • P.velocity from by
        simp [relativePosition]]
    calc
      _ ≤ PDE.vecEuclideanNorm (relativePosition P X) +
          PDE.vecEuclideanNorm ((X.time-P.time) • P.velocity) :=
        PDE.vecEuclideanNorm_add_le _ _
      _ = PDE.vecEuclideanNorm (relativePosition P X) +
          |X.time-P.time| *PDE.vecEuclideanNorm P.velocity := by
        rw [PDE.vecEuclideanNorm_smul]
      _ < r + r*PDE.vecEuclideanNorm P.velocity :=
        add_lt_add_of_lt_of_le (hx.trans_le hr3)
          (mul_le_mul_of_nonneg_right ht.le (PDE.vecEuclideanNorm_nonneg _))
      _ = r*(1+PDE.vecEuclideanNorm P.velocity) := by ring
  have hrle : r ≤ r*L := by nlinarith only [hr.le, hL1]
  change max (dist X.time P.time)
    (max (dist X.position P.position) (dist X.velocity P.velocity)) < eps
  rw [max_lt_iff, max_lt_iff, Real.dist_eq]
  refine ⟨ht.trans_le hrle |>.trans hrL, ?_,
    ((PDE.norm_le_vecEuclideanNorm _).trans_lt (hv.trans_le hrle |>.trans hrL))⟩
  exact (PDE.norm_le_vecEuclideanNorm _).trans_lt (hx.trans hrL)

end

/-! # Countable disjoint selection of kinetic cylinders

The selection theorem is abstract; the enlargement conclusion is discharged by the
Euclidean kinetic engulfing lemma rather than by a product-metric ball comparison.
-/

/-! # Measure charging for disjoint kinetic selections

The geometric selection simultaneously bounds the covered measure by inflated volumes
and charges the selected intersections to the original set. The homogeneous volume
comparison needed for the weak maximal estimate is a separate dependency.
-/

/-! # Weak maximal estimate for the kinetic cylinder basis

The estimate is proved by disjoint selection, homogeneous inflation volume, and measure
charging. In particular, no metric-ball density theorem is used for the eccentric basis.
-/

section
variable {d : ℕ}

/-- The union of radius-at-most-one cylinders where E occupies at least the threshold.
The threshold is in ENNReal so the measure calculation stays exact before finite conversions. -/
def maximalCylinderUnion (E : Set (KineticPoint d)) (tau : ENNReal) :
    Set (KineticPoint d) :=
  ⋃ z ∈ {z : KineticPoint d × ℝ | 0 < z.2 ∧ z.2 ≤ 1 ∧
    tau * volume (backwardCylinder z.1 z.2) ≤ volume (E ∩ backwardCylinder z.1 z.2)},
    backwardCylinder z.1 z.2

/-- A density-threshold cylinder family satisfies the homogeneous weak measure estimate. -/
theorem cylinder_family_weak_type {ι}
    (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) R
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R)
    E tau
    (hdensity : ∀ i ∈ t, tau * volume (backwardCylinder (P i) (r i)) ≤
      volume (E ∩ backwardCylinder (P i) (r i))) :
    tau * volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
      ENNReal.ofReal (8 ^ (4*d+2)) * volume E := by
  obtain ⟨u, hut, _, _, hcover, hcharge⟩ :
    ∃ u ⊆ t, u.Countable ∧
    u.PairwiseDisjoint (fun i => backwardCylinder (P i) (r i)) ∧
    volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
      ∑' i : u, volume (inflatedCylinder (P i) (r i) 8) ∧
    (∑' i : u, volume (E ∩ backwardCylinder (P i) (r i))) ≤ volume E := by
    obtain ⟨u, hut, hcount, hdisj, hcover⟩ :
      ∃ u ⊆ t, u.Countable ∧
      u.PairwiseDisjoint (fun i => backwardCylinder (P i) (r i)) ∧
      ⋃ i ∈ t, backwardCylinder (P i) (r i) ⊆
        ⋃ i ∈ u, inflatedCylinder (P i) (r i) 8 := by
      let : SecondCountableTopology (KineticPoint d) :=
        (KineticPoint.homeomorphProd d).secondCountableTopology
      obtain ⟨u, hut, hdisj, hcover⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement
          (fun i => backwardCylinder (P i) (r i)) t r 2 (by norm_num)
          (fun i hi => (hr i hi).le) R hR (fun i hi => cylinder_nonempty (P i) (hr i hi))
      refine ⟨u, hut, hdisj.countable_of_nonempty_interior fun i hi => by
        rw [(isOpen_cylinder (P i) (r i)).interior_eq]
        exact cylinder_nonempty (P i) (hr i (hut hi)), hdisj, ?_⟩
      intro X hX
      obtain ⟨i, hi, hXi⟩ := mem_iUnion₂.mp hX
      obtain ⟨j, hj, hij, hrj⟩ := hcover i hi
      exact mem_iUnion₂.mpr ⟨j, hj,
        cylinder_subset_inflation_of_inter (hr i hi) (hr j (hut hj)) hrj hij hXi⟩
    refine ⟨u, hut, hcount, hdisj, ?_, ?_⟩
    · exact (measure_mono hcover).trans
        (measure_biUnion_le volume hcount (fun i => inflatedCylinder (P i) (r i) 8))
    · calc
        (∑' i : u, volume (E ∩ backwardCylinder (P i) (r i))) =
            ∑' i : u, (volume.restrict E) (backwardCylinder (P i) (r i)) := by
          apply tsum_congr
          intro i
          rw [Measure.restrict_apply (isOpen_cylinder (P i) (r i)).measurableSet,
            inter_comm]
        _ = (volume.restrict E) (⋃ i ∈ u, backwardCylinder (P i) (r i)) :=
          (measure_biUnion hcount hdisj
            (fun i _ => (isOpen_cylinder (P i) (r i)).measurableSet)).symm
        _ ≤ (volume.restrict E) univ := measure_mono (subset_univ _)
        _ = volume E := Measure.restrict_apply_univ E
  let C := ENNReal.ofReal (8 ^ (4*d+2))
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
theorem maximalCylinderUnion_weak_type (E : Set (KineticPoint d)) tau :
    tau * volume (maximalCylinderUnion E tau) ≤
      ENNReal.ofReal (8 ^ (4*d+2)) * volume E := cylinder_family_weak_type Prod.fst Prod.snd
    {z : KineticPoint d × ℝ | 0 < z.2 ∧ z.2 ≤ 1 ∧
      tau * volume (backwardCylinder z.1 z.2) ≤ volume (E ∩ backwardCylinder z.1 z.2)}
    1 (fun _ hz => hz.1) (fun _ hz => hz.2.1) E tau (fun _ hz => hz.2.2)

end

/-! # Finite measure density defects

A failed near-full density bound is charged to the complement inside the comparison set.
-/

/-- A finite-volume density deficit forces the corresponding complement measure. -/
theorem measure_density_defect {d} {E C : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hC : volume C ≠ ⊤)
    {eta} (heta : 0 ≤ eta)
    (hdef : (volume (E ∩ C)).toReal ≤ (1-eta)*(volume C).toReal) :
    ENNReal.ofReal eta * volume C ≤ volume (C \ E) := by
  have hD : volume (C \ E) ≠ ⊤ := ne_top_of_le_ne_top hC (measure_mono sdiff_subset)
  have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ C hE)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hC (measure_mono inter_subset_left)) hD, inter_comm] at hsum
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) hD).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal heta]
  linarith

/-! # Regularity and finite-volume neighborhoods for kinetic Lebesgue measure -/

/-- Every bounded kinetic set has finite volume. -/
theorem volume_bounded_ne_top {d} {E : Set (KineticPoint d)}
    (hE : Bornology.IsBounded E) : volume E ≠ ⊤ := by
  let : ProperSpace (KineticPoint d) := by
      refine ⟨fun P R => ?_⟩
      have h := (isCompact_closedBall ((KineticPoint.isometryEquivProd d) P) R).image
        (KineticPoint.isometryEquivProd d).symm.continuous
      rw [(KineticPoint.isometryEquivProd d).symm.image_closedBall,
        (KineticPoint.isometryEquivProd d).symm_apply_apply] at h
      exact h
  let : IsLocallyFiniteMeasure (volume : Measure (KineticPoint d)) :=
    by
      refine ⟨fun P => ?_⟩
      refine ⟨centeredCylinder P 1,
        (isOpen_cylinder (centeredTop P 1) 1).mem_nhds (self_mem_centeredCylinder P zero_lt_one),
        ?_⟩
      exact lt_top_iff_ne_top.mpr (volume_cylinder_pos_ne_top (centeredTop P 1) zero_lt_one).2
  exact hE.measure_lt_top.ne

open scoped Topology

/-! # Density differentiation of indicators on centered kinetic cylinders

Outer approximation and the proved weak maximal estimate give density-one at almost
every point. Ordinary metric balls are used only to prove topological shrinking of the
basis, never to compare its eccentric volumes.
-/

section
variable {d : ℕ}

/-- Points of E with arbitrarily small failures of a fixed near-full density threshold. -/
def densityFailure (E : Set (KineticPoint d)) (eta : ℝ) : Set (KineticPoint d) :=
  {P | P ∈ E ∧ ∀ r0 : ℝ, 0 < r0 → ∃ r : ℝ, 0 < r ∧ r < r0 ∧
    (volume (E ∩ centeredCylinder P r)).toReal <
      (1-eta)*(volume (centeredCylinder P r)).toReal}

section
variable {E : Set (KineticPoint d)}

/-- A measurable finite-volume set has no positive-measure density failures. -/
theorem volume_densityFailure_eq_zero_of_measurable
    (hE : MeasurableSet E) (hfinite : volume E ≠ ⊤) {eta} (heta : 0 < eta) :
    volume (densityFailure E eta) = 0 := by
  let : Measure.OuterRegular (volume : Measure (KineticPoint d)) :=
    by
      let : Measure.Regular (volume : Measure (ℝ × (PDE.Vec d × PDE.Vec d))) :=
        Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
      exact Measure.OuterRegular.map (KineticPoint.homeomorphProd d).symm volume
  let C := ENNReal.ofReal (8 ^ (4*d+2))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (mul_eq_zero.mp ?_).resolve_left (ENNReal.ofReal_pos.mpr heta).ne'
  apply le_antisymm ?_ bot_le
  apply le_of_forall_gt
  intro eps heps
  obtain ⟨U, hEU, hU, _, herror⟩ := hE.exists_isOpen_sdiff_lt hfinite
    (ENNReal.div_pos_iff.mpr ⟨heps.ne', hCtop⟩).ne'
  have densityFailure_subset_error_maximal : densityFailure E eta ⊆ maximalCylinderUnion (U \ E) (ENNReal.ofReal eta) := by
    intro P hP
    obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hU P (hEU hP.1)
    obtain ⟨r0, hr0, hsmall⟩ := centeredCylinder_subset_ball P heps
    obtain ⟨r, hr, hrr, hdef⟩ := hP.2 (min r0 1) (lt_min hr0 zero_lt_one)
    have heq : (U \ E) ∩ centeredCylinder P r = centeredCylinder P r \ E := by
      grind
    have hcharge := measure_density_defect hE.nullMeasurableSet
      (volume_cylinder_pos_ne_top (centeredTop P r) hr).2 heta.le hdef.le
    change _ ≤
      volume (centeredCylinder P r \ E) at hcharge
    rw [← heq] at hcharge
    exact mem_iUnion₂.mpr ⟨(centeredTop P r, r),
      ⟨hr, (hrr.trans_le (min_le_right _ _)).le, hcharge⟩,
      self_mem_centeredCylinder P hr⟩
  refine ((mul_le_mul_right (measure_mono
    densityFailure_subset_error_maximal)
    (ENNReal.ofReal eta)).trans
    (maximalCylinderUnion_weak_type (U \ E) (ENNReal.ofReal eta))).trans_lt ?_
  have h := ENNReal.mul_lt_mul_left hC0 hCtop herror
  rwa [mul_comm, mul_comm (eps/C) C,
    ENNReal.mul_div_cancel] at h

section
variable (hE : NullMeasurableSet E volume)
include hE

/-- Null-measurable finite-volume sets satisfy the same density theorem. -/
theorem volume_densityFailure_eq_zero (hfinite : volume E ≠ ⊤)
    {eta} (heta : 0 < eta) : volume (densityFailure E eta) = 0 := by
  obtain ⟨M, hEM, hM, hME⟩ := hE.exists_measurable_superset_ae_eq
  refine measure_mono_null ?_ (volume_densityFailure_eq_zero_of_measurable hM
    (by rwa [measure_congr]) heta)
  intro P hP
  refine ⟨hEM hP.1, ?_⟩
  intro r0 hr0
  obtain ⟨r, hr, hrr, hbad⟩ := hP.2 r0 hr0
  refine ⟨r, hr, hrr, ?_⟩
  rw [measure_congr (hME.inter Filter.EventuallyEq.rfl)]
  exact hbad

section
variable (hbounded : Bornology.IsBounded E)
include hbounded

/-- At almost every point of a bounded null-measurable set, all sufficiently small centered
kinetic cylinders meet any fixed near-full density threshold. -/
theorem ae_centeredCylinder_density
    {eta} (heta : 0 < eta) :
    ∀ᵐ P ∂(volume.restrict E), ∃ r0, 0 < r0 ∧
      ∀ r, 0 < r → r < r0 →
        (1-eta)*(volume (centeredCylinder P r)).toReal ≤
          (volume (E ∩ centeredCylinder P r)).toReal := by
  rw [ae_restrict_iff'₀ hE]
  filter_upwards [by
    apply ae_iff.mpr
    have heq : {P : KineticPoint d | ¬P ∉ densityFailure E eta} = densityFailure E eta := by simp
    rw [heq]
    exact volume_densityFailure_eq_zero hE (volume_bounded_ne_top hbounded) heta] with P hP hPE
  by_contra hnot
  apply hP
  refine ⟨hPE, ?_⟩
  intro r0 hr0
  by_contra hnone
  apply hnot
  refine ⟨r0, hr0, ?_⟩
  intro r hr hrr
  by_contra hbad
  grind

/-- A single full-measure subset has near-full density at every positive threshold. -/
theorem ae_centeredCylinder_density_all :
    ∀ᵐ P ∂(volume.restrict E), ∀ eta, 0 < eta →
      ∃ r0, 0 < r0 ∧ ∀ r, 0 < r → r < r0 →
        (1-eta)*(volume (centeredCylinder P r)).toReal ≤
          (volume (E ∩ centeredCylinder P r)).toReal := by
  have hnat : ∀ n : ℕ, ∀ᵐ P ∂volume.restrict E, ∃ r0, 0 < r0 ∧
      ∀ r, 0 < r → r < r0 →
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
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hn.le 1) (ENNReal.toReal_nonneg)).trans (hsmall r hr hrr)

end

end

end

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering

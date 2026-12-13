module

public import HypoellipticAleksandrov.KineticAleksandrov.Geometry
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
public import PDEFoundation.Ambient.HilbertVec
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
open PDE
open MeasureTheory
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
theorem relativePosition_inflationCenter (P Z : KineticPoint d) (r k : ℝ) :
    relativePosition (inflationCenter P r k) Z = relativePosition P Z := by
  ext i
  simp only [relativePosition, inflationCenter, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Every backward kinetic cylinder is open in the transported product topology. -/
theorem isOpen_cylinder (P : KineticPoint d) (r : ℝ) :
    IsOpen (backwardCylinder P r) := by
  have hx : Continuous (relativePosition P) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  exact (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      (((isOpen_euclideanBall P.velocity r).preimage continuous_velocity).inter
        ((isOpen_euclideanBall 0 (r ^ 3)).preimage hx)))

/-- Positive-radius cylinders have an explicit interior point. -/
theorem cylinder_nonempty (P : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    (backwardCylinder P r).Nonempty := by
  refine ⟨⟨P.time - r ^ 2 / 2, P.position - (r ^ 2 / 2) • P.velocity, P.velocity⟩,
    ?_, ?_, center_mem_euclideanBall _ hr, ?_⟩
  · nlinarith [sq_pos_of_pos hr]
  · nlinarith [sq_pos_of_pos hr]
  · have heq : relativePosition P
        ⟨P.time - r ^ 2 / 2, P.position - (r ^ 2 / 2) • P.velocity, P.velocity⟩ = 0 := by
      ext i
      simp only [relativePosition, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    rw [heq]
    exact center_mem_euclideanBall 0 (pow_pos hr 3)

/-- Two points in the same backward cylinder differ in time by less than its squared radius. -/
theorem abs_time_sub_lt_sq {P X Y : KineticPoint d} {r : ℝ}
    (hX : X ∈ backwardCylinder P r) (hY : Y ∈ backwardCylinder P r) :
    |X.time - Y.time| < r ^ 2 := by
  rw [abs_lt]
  constructor <;> linarith only [hX.1, hX.2.1, hY.1, hY.2.1]

/-- Relative position at different centers can be compared using a shared point. -/
theorem relativePosition_change_center (P Q X Z : KineticPoint d) :
    relativePosition Q X = relativePosition P X - relativePosition P Z +
      relativePosition Q Z + (X.time - Z.time) • (P.velocity - Q.velocity) := by
  ext i
  simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Euclidean velocity separation between intersecting cylinders. -/
theorem velocity_centers_lt {P Q Z : KineticPoint d} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hZP : Z ∈ backwardCylinder P r)
    (hZQ : Z ∈ backwardCylinder Q s) :
    vecEuclideanNorm (P.velocity - Q.velocity) < r + s := by
  have hP := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hZP.2.2.1
  have hQ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hZQ.2.2.1
  have heq : P.velocity - Q.velocity =
      -(Z.velocity - P.velocity) + (Z.velocity - Q.velocity) := by abel
  rw [heq]
  calc
    _ ≤ vecEuclideanNorm (-(Z.velocity - P.velocity)) +
        vecEuclideanNorm (Z.velocity - Q.velocity) := vecEuclideanNorm_add_le _ _
    _ < r + s := by rw [vecEuclideanNorm_neg]; exact add_lt_add hP hQ

/-- A cylinder intersecting another of at least half its radius lies in its eightfold inflation. -/
theorem cylinder_subset_inflation_of_inter {P Q : KineticPoint d} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ 2 * s)
    (hinter : (backwardCylinder P r ∩ backwardCylinder Q s).Nonempty) :
    backwardCylinder P r ⊆ inflatedCylinder Q s 8 := by
  obtain ⟨Z, hZP, hZQ⟩ := hinter
  have hr2 : r ^ 2 ≤ 4 * s ^ 2 := by
    have h := pow_le_pow_left₀ hr.le hrs 2
    nlinarith only [h]
  have hr3 : r ^ 3 ≤ 8 * s ^ 3 := by
    have h := pow_le_pow_left₀ hr.le hrs 3
    nlinarith only [h]
  have hvPQ := velocity_centers_lt hr hs hZP hZQ
  intro X hX
  have htime := abs_time_sub_lt_sq hX hZP
  have hXP := (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp hX.2.2.2
  have hZP' := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos hr 3)).mp hZP.2.2.2
  have hZQ' := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos hs 3)).mp hZQ.2.2.2
  simp only [sub_zero] at hXP hZP' hZQ'
  have hpos : vecEuclideanNorm (relativePosition Q X) < 29 * s ^ 3 := by
    rw [relativePosition_change_center P Q X Z]
    have htri := vecEuclideanNorm_add_le
      (relativePosition P X - relativePosition P Z + relativePosition Q Z)
      ((X.time - Z.time) • (P.velocity - Q.velocity))
    have htri' := vecEuclideanNorm_add_le
      (relativePosition P X - relativePosition P Z) (relativePosition Q Z)
    have htri'' := vecEuclideanNorm_add_le
      (relativePosition P X) (-(relativePosition P Z))
    rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at htri''
    rw [vecEuclideanNorm_smul] at htri
    have hprod : |X.time - Z.time| *
        vecEuclideanNorm (P.velocity - Q.velocity) ≤ 12 * s ^ 3 := by
      calc
        _ ≤ (4 * s ^ 2) * (3 * s) :=
          mul_le_mul (htime.le.trans hr2) (by linarith only [hvPQ, hrs])
            (vecEuclideanNorm_nonneg _) (by positivity)
        _ = 12 * s ^ 3 := by ring
    linarith only [htri, htri', htri'', hXP, hZP', hZQ', hr3, hprod]
  change X ∈ backwardCylinder (inflationCenter Q s 8) (8 * s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (abs_lt.mp htime).1
    simp only [inflationCenter]
    nlinarith only [h, hZQ.1, hr2, sq_pos_of_pos hs]
  · have h := (abs_lt.mp htime).2
    simp only [inflationCenter]
    nlinarith only [h, hZQ.2.1, hr2, sq_pos_of_pos hs]
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 8*s)).mpr
    change vecEuclideanNorm (X.velocity - Q.velocity) < 8 * s
    have hXPv := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hX.2.2.1
    have heq : X.velocity - Q.velocity =
        (X.velocity - P.velocity) + (P.velocity - Q.velocity) := by abel
    rw [heq]
    have htri := vecEuclideanNorm_add_le
      (X.velocity - P.velocity) (P.velocity - Q.velocity)
    linarith only [htri, hXPv, hvPQ, hrs, hs]
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (pow_pos (by positivity : 0 < 8*s) 3)).mpr
    rw [sub_zero, relativePosition_inflationCenter]
    nlinarith only [hpos, pow_pos hs 3]

/-- The top of a time-centered cylinder based at P. -/
def centeredTop (P : KineticPoint d) (r : ℝ) : KineticPoint d :=
  ⟨P.time + r ^ 2 / 2, P.position + (r ^ 2 / 2) • P.velocity, P.velocity⟩

/-- The literal time-centered cylinder used for differentiation. -/
def centeredCylinder (P : KineticPoint d) (r : ℝ) : Set (KineticPoint d) :=
  backwardCylinder (centeredTop P r) r

/-- Centering preserves the free-transport position coordinate. -/
theorem relativePosition_centeredTop (P X : KineticPoint d) (r : ℝ) :
    relativePosition (centeredTop P r) X = relativePosition P X := by
  ext i
  simp only [relativePosition, centeredTop, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Membership in the centered basis is stated in its physical Euclidean coordinates. -/
theorem mem_centeredCylinder_iff (P X : KineticPoint d) {r : ℝ}
    (hr : 0 < r) :
    X ∈ centeredCylinder P r ↔
      |X.time-P.time| < r ^ 2 / 2 ∧
      vecEuclideanNorm (X.velocity-P.velocity) < r ∧
      vecEuclideanNorm (relativePosition P X) < r ^ 3 := by
  rw [centeredCylinder, mem_backwardCylinder_iff,
    mem_euclideanBall_iff_vecEuclideanNorm_lt hr,
    mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3),
    relativePosition_centeredTop, sub_zero]
  simp only [centeredTop, abs_lt]
  constructor
  · rintro ⟨h1, h2, hv, hx⟩
    exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩, hv, hx⟩
  · rintro ⟨⟨h1, h2⟩, hv, hx⟩
    exact ⟨by linarith only [h1], by linarith only [h2], hv, hx⟩

/-- The distinguished point belongs to each positive centered cylinder. -/
theorem self_mem_centeredCylinder (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) : P ∈ centeredCylinder P r := by
  rw [mem_centeredCylinder_iff P P hr]
  have hz : vecEuclideanNorm (0 : Vec d) = 0 :=
    vecEuclideanNorm_eq_zero_iff.mpr rfl
  simp only [sub_self, abs_zero, relativePosition_self, hz]
  exact ⟨half_pos (sq_pos_of_pos hr), hr, pow_pos hr 3⟩

/-- Relative position plus transport displacement is the physical position difference. -/
theorem position_sub_eq_relative (P X : KineticPoint d) :
    X.position-P.position = relativePosition P X + (X.time-P.time) • P.velocity := by
  simp only [relativePosition, sub_add_cancel]

/-- Small centered cylinders have uniformly small Euclidean coordinate displacements. -/
theorem centeredCylinder_coordinate_bounds (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) {X : KineticPoint d}
    (hX : X ∈ centeredCylinder P r) :
    |X.time-P.time| < r ∧
      vecEuclideanNorm (X.velocity-P.velocity) < r ∧
      vecEuclideanNorm (X.position-P.position) <
        r*(1+vecEuclideanNorm P.velocity) := by
  obtain ⟨ht, hv, hx⟩ := (mem_centeredCylinder_iff P X hr).mp hX
  have hr2 : r ^ 2 ≤ r := by nlinarith only [hr, hr1]
  have hr3 : r ^ 3 ≤ r := by
    calc
      r ^ 3 = r ^ 2 * r := by ring
      _ ≤ r * r := mul_le_mul_of_nonneg_right hr2 hr.le
      _ ≤ r := by nlinarith only [hr, hr1]
  have ht' : |X.time-P.time| < r := by linarith only [ht, hr2, hr]
  refine ⟨ht', hv, ?_⟩
  rw [position_sub_eq_relative]
  calc
    _ ≤ vecEuclideanNorm (relativePosition P X) +
        vecEuclideanNorm ((X.time-P.time) • P.velocity) :=
      vecEuclideanNorm_add_le _ _
    _ = vecEuclideanNorm (relativePosition P X) +
        |X.time-P.time| *vecEuclideanNorm P.velocity := by
      rw [vecEuclideanNorm_smul]
    _ < r + r*vecEuclideanNorm P.velocity :=
      add_lt_add_of_lt_of_le (hx.trans_le hr3)
        (mul_le_mul_of_nonneg_right ht'.le (vecEuclideanNorm_nonneg _))
    _ = r*(1+vecEuclideanNorm P.velocity) := by ring

/-- The centered kinetic basis eventually fits in every ordinary metric neighborhood. -/
theorem centeredCylinder_subset_ball (P : KineticPoint d) {eps : ℝ}
    (heps : 0 < eps) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
      centeredCylinder P r ⊆ Metric.ball P eps := by
  let L := 1 + vecEuclideanNorm P.velocity
  have hL : 0 < L := by dsimp [L]; linarith [vecEuclideanNorm_nonneg P.velocity]
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [vecEuclideanNorm_nonneg P.velocity]
  refine ⟨min 1 (eps/L), lt_min zero_lt_one (div_pos heps hL), ?_⟩
  intro r hr hrr X hX
  have hr1 := (hrr.trans_le (min_le_left _ _)).le
  have hrL := (lt_div_iff₀ hL).mp (hrr.trans_le (min_le_right _ _))
  obtain ⟨ht, hv, hx⟩ := centeredCylinder_coordinate_bounds P hr hr1 hX
  have hrle : r ≤ r*L := by nlinarith only [hr.le, hL1]
  have hpos : dist X.position P.position < eps := by
    rw [dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt (hx.trans hrL)
  have hvel : dist X.velocity P.velocity < eps := by
    rw [dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt (hv.trans_le hrle |>.trans hrL)
  rw [Metric.mem_ball, ← (KineticPoint.isometryEquivProd d).dist_eq]
  change max (dist X.time P.time)
    (max (dist X.position P.position) (dist X.velocity P.velocity)) < eps
  rw [max_lt_iff, max_lt_iff, Real.dist_eq]
  exact ⟨ht.trans_le hrle |>.trans hrL, hpos, hvel⟩

/-- Every sufficiently small centered cylinder stays in a prescribed open neighborhood. -/
theorem centeredCylinder_eventually_subset_open {U : Set (KineticPoint d)}
    (hU : IsOpen U) {P : KineticPoint d} (hP : P ∈ U) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 → centeredCylinder P r ⊆ U := by
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hU P hP
  obtain ⟨r0, hr0, hsmall⟩ := centeredCylinder_subset_ball P heps
  exact ⟨r0, hr0, fun r hr hrr => (hsmall r hr hrr).trans hball⟩

/-- A complete kinetic time slice has zero Lebesgue measure. -/
theorem volume_time_face (t : ℝ) :
    volume {P : KineticPoint d | P.time = t} = 0 := by
  have hset : {P : KineticPoint d | P.time = t} =
      (KineticPoint.equivProd d) ⁻¹'
        ({t} ×ˢ (univ : Set (Vec d × Vec d))) := by
    ext P
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ,
      and_true]
    rfl
  rw [hset, (KineticPoint.measurePreserving_equivProd d).measure_preimage
    ((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet]
  change (volume : Measure ℝ).prod volume ({t} ×ˢ univ) = 0
  rw [Measure.prod_prod]
  simp only [measure_singleton, zero_mul]

/-- A native Euclidean sphere is the coordinate preimage of the internal Hilbert sphere. -/
theorem euclideanSphere_eq_hilbert_preimage (x : Vec d) {r : ℝ}
    (hr : 0 < r) :
    euclideanSphere x r = Vec.toHilbertVec ⁻¹'
      Metric.sphere x.toHilbertVec r := by
  ext y
  change vecNormSq (y-x) = r ^ 2 ↔ dist y.toHilbertVec x.toHilbertVec = r
  rw [dist_eq_norm, ← WithLp.toLp_sub]
  change vecNormSq (y-x) = r ^ 2 ↔ ‖(y-x).toHilbertVec‖ = r
  rw [← Vec.vecEuclideanNorm_eq_norm_toHilbertVec, ← vecEuclideanNorm_sq]
  constructor
  · intro h
    nlinarith only [h, vecEuclideanNorm_nonneg (y-x), hr]
  · intro h
    rw [h]

/-- Positive-radius native Euclidean spheres have zero ordinary Lebesgue volume. -/
theorem volume_euclideanSphere (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (euclideanSphere x r) = 0 := by
  rw [euclideanSphere_eq_hilbert_preimage x hr]
  change volume (WithLp.toLp 2 ⁻¹' Metric.sphere x.toHilbertVec r) = 0
  rw [(PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (Metric.isClosed_sphere.measurableSet.nullMeasurableSet)]
  exact Measure.addHaar_sphere_of_ne_zero volume x.toHilbertVec hr.ne'

/-- A complete kinetic velocity-sphere face is null, without bounding time or position. -/
theorem volume_velocity_sphere_face (v : Vec d) {r : ℝ} (hr : 0 < r) :
    volume {P : KineticPoint d | P.velocity ∈ euclideanSphere v r} = 0 := by
  let s := (univ : Set ℝ) ×ˢ
    ((univ : Set (Vec d)) ×ˢ euclideanSphere v r)
  have hs : MeasurableSet s := MeasurableSet.univ.prod
    (MeasurableSet.univ.prod (isClosed_euclideanSphere v r).measurableSet)
  have heq : {P : KineticPoint d | P.velocity ∈ euclideanSphere v r} =
      (KineticPoint.equivProd d) ⁻¹' s := by
    ext P
    simp only [s, mem_preimage, mem_prod, mem_univ, true_and]
    rfl
  rw [heq, (KineticPoint.measurePreserving_equivProd d).measure_preimage hs.nullMeasurableSet]
  simp only [s, Measure.volume_eq_prod, Measure.prod_prod, volume_euclideanSphere v hr,
    mul_zero]

/-- A free-transport position sphere becomes a translated sphere on each time slice. -/
theorem position_sphere_slice (P : KineticPoint d) (t R : ℝ) (x : Vec d) :
    x-P.position-(t-P.time) • P.velocity ∈ euclideanSphere 0 R ↔
      x ∈ euclideanSphere (P.position+(t-P.time) • P.velocity) R := by
  have heq : x-P.position-(t-P.time) • P.velocity =
      x-(P.position+(t-P.time) • P.velocity) := by abel
  change vecNormSq ((x-P.position-(t-P.time) • P.velocity)-0) = R ^ 2 ↔ _
  rw [sub_zero, heq]
  rfl

/-- A complete free-transport position-sphere face is null. -/
theorem volume_position_sphere_face (P : KineticPoint d) {R : ℝ} (hR : 0 < R) :
    volume {X : KineticPoint d | relativePosition P X ∈ euclideanSphere 0 R} = 0 := by
  let s := (KineticPoint.equivProd d).symm ⁻¹'
    {X : KineticPoint d | relativePosition P X ∈ euclideanSphere 0 R}
  have hx : Continuous (relativePosition P) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  have hs : MeasurableSet s := ((isClosed_euclideanSphere 0 R).preimage hx).measurableSet
    |>.preimage (KineticPoint.measurable_equivProd_symm d)
  have hpre : (KineticPoint.equivProd d) ⁻¹' s =
      {X : KineticPoint d | relativePosition P X ∈ euclideanSphere 0 R} := by
    ext X
    simp only [s, mem_preimage, Equiv.symm_apply_apply]
  have hv := (KineticPoint.measurePreserving_equivProd d).measure_preimage hs.nullMeasurableSet
  rw [hpre] at hv
  rw [hv, Measure.volume_eq_prod, Measure.prod_apply hs]
  have hslice (t : ℝ) : Prod.mk t ⁻¹' s =
      euclideanSphere (P.position+(t-P.time) • P.velocity) R ×ˢ
        (univ : Set (Vec d)) := by
    ext z
    simp only [s, mem_preimage, KineticPoint.equivProd, Equiv.coe_fn_symm_mk,
      mem_ofPred_eq, relativePosition, mem_prod, mem_univ, and_true]
    exact position_sphere_slice P t R z.1
  simp_rw [hslice, Measure.volume_eq_prod, Measure.prod_prod,
    volume_euclideanSphere _ hR, zero_mul]
  exact lintegral_zero

/-- The closure of a kinetic cylinder satisfies all four weak coordinate inequalities. -/
theorem closure_cylinder_bounds (P : KineticPoint d) (r : ℝ) :
    closure (backwardCylinder P r) ⊆ {X | P.time-r^2 ≤ X.time ∧ X.time ≤ P.time ∧
      vecNormSq (X.velocity-P.velocity) ≤ r^2 ∧
      vecNormSq (relativePosition P X) ≤ (r^3)^2} := by
  have hx : Continuous (relativePosition P) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  apply closure_minimal
  · intro X hX
    have hp : vecNormSq (relativePosition P X) < (r^3)^2 := by
      simpa only [euclideanBall, euclideanSqDist, mem_ofPred_eq, sub_zero]
        using hX.2.2.2
    exact ⟨hX.1.le, hX.2.1.le, hX.2.2.1.le, hp.le⟩
  · exact (isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        ((isClosed_le (continuous_vecNormSq.comp
          (continuous_velocity.sub continuous_const)) continuous_const).inter
          (isClosed_le (continuous_vecNormSq.comp hx) continuous_const)))

/-- A bounded-radius family admits a countable disjoint selection covering its union
by eightfold centered kinetic inflations. -/
theorem exists_disjoint_cylinder_selection {ι : Type*}
    (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) (R : ℝ)
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R) :
    ∃ u ⊆ t, u.Countable ∧
      u.PairwiseDisjoint (fun i => backwardCylinder (P i) (r i)) ∧
      (⋃ i ∈ t, backwardCylinder (P i) (r i)) ⊆
        ⋃ i ∈ u, inflatedCylinder (P i) (r i) 8 := by
  let : SecondCountableTopology (KineticPoint d) :=
    (KineticPoint.homeomorphProd d).secondCountableTopology
  obtain ⟨u, hut, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun i => backwardCylinder (P i) (r i)) t r 2 (by norm_num)
      (fun i hi => (hr i hi).le) R hR (fun i hi => cylinder_nonempty (P i) (hr i hi))
  have hcount : u.Countable := hdisj.countable_of_nonempty_interior fun i hi => by
    rw [(isOpen_cylinder (P i) (r i)).interior_eq]
    exact cylinder_nonempty (P i) (hr i (hut hi))
  refine ⟨u, hut, hcount, hdisj, ?_⟩
  intro X hX
  obtain ⟨i, hi, hXi⟩ := mem_iUnion₂.mp hX
  obtain ⟨j, hj, hij, hrj⟩ := hcover i hi
  exact mem_iUnion₂.mpr ⟨j, hj,
    cylinder_subset_inflation_of_inter (hr i hi) (hr j (hut hj)) hrj hij hXi⟩

/-- Disjoint selected cylinders charge their intersections to any set E, while their
inflations cover the original family. No measurability of E is needed for this charging. -/
theorem exists_disjoint_selection_measure_bounds {ι : Type*}
    (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) (R : ℝ)
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R) (E : Set (KineticPoint d)) :
    ∃ u ⊆ t, u.Countable ∧
      u.PairwiseDisjoint (fun i => backwardCylinder (P i) (r i)) ∧
      volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
        ∑' i : u, volume (inflatedCylinder (P i) (r i) 8) ∧
      (∑' i : u, volume (E ∩ backwardCylinder (P i) (r i))) ≤ volume E := by
  obtain ⟨u, hut, hcount, hdisj, hcover⟩ :=
    exists_disjoint_cylinder_selection P r t R hr hR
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

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering

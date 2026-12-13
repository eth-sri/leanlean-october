module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.Differentiation
public import Mathlib.Topology.Order.T5
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Null time faces of kinetic cylinders and stacks

The proof uses the existing product Lebesgue measure in the literal coordinate order.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering

open Set MeasureTheory

/-- A complete kinetic time slice has zero Lebesgue measure. -/
theorem volume_time_face {d} t :
    volume {P : KineticPoint d | P.time = t} = 0 := by
  have hset : {P : KineticPoint d | P.time = t} =
      KineticPoint.equivProd d ⁻¹'
        ({t} ×ˢ univ) := by
    ext P
    simp
    rfl
  rw [hset, (KineticPoint.measurePreserving_equivProd d).measure_preimage
    ((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet]
  change (volume : Measure ℝ).prod volume ({t} ×ˢ univ) = 0
  rw [Measure.prod_prod]
  simp only [measure_singleton, zero_mul]

/-! # Null Euclidean sphere faces in native kinetic coordinates

The internal Hilbert realization is used only through its proved Euclidean norm and
measure-preserving coordinate conversion.
-/

section
variable {d : ℕ}

section
variable (x : PDE.Vec d) {r : ℝ} (hr : 0 < r)
include hr

/-- A native Euclidean sphere is the coordinate preimage of the internal Hilbert sphere. -/
theorem euclideanSphere_eq_hilbert_preimage :
    PDE.euclideanSphere x r = PDE.Vec.toHilbertVec ⁻¹'
      Metric.sphere x.toHilbertVec r := by
  ext y
  change _ ↔ dist y.toHilbertVec x.toHilbertVec = r
  rw [dist_eq_norm, ← WithLp.toLp_sub]
  change PDE.vecNormSq (y-x) = r ^ 2 ↔ ‖(y-x).toHilbertVec‖ = r
  rw [← PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec, ← PDE.vecEuclideanNorm_sq]
  constructor
  · intro h
    nlinarith only [h, PDE.vecEuclideanNorm_nonneg (y-x), hr]
  · intro h
    rw [h]

/-- Positive-radius native Euclidean spheres have zero ordinary Lebesgue volume. -/
theorem volume_euclideanSphere :
    volume (PDE.euclideanSphere x r) = 0 := by
  rw [euclideanSphere_eq_hilbert_preimage x hr]
  change volume (WithLp.toLp 2 ⁻¹' Metric.sphere x.toHilbertVec r) = 0
  rw [(PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere_of_ne_zero volume x.toHilbertVec hr.ne'

end

/-- A complete kinetic velocity-sphere face is null, without bounding time or position. -/
theorem volume_velocity_sphere_face v {r} (hr : 0 < r) :
    volume {P : KineticPoint d | P.velocity ∈ PDE.euclideanSphere v r} = 0 := by
  let s := (univ : Set ℝ) ×ˢ
    ((univ : Set (PDE.Vec d)) ×ˢ PDE.euclideanSphere v r)
  have heq : {P : KineticPoint d | P.velocity ∈ PDE.euclideanSphere v r} =
      KineticPoint.equivProd d ⁻¹' s := by
    ext P
    simp [s]
    rfl
  rw [heq, (KineticPoint.measurePreserving_equivProd d).measure_preimage (MeasurableSet.univ.prod
    (MeasurableSet.univ.prod (PDE.isClosed_euclideanSphere v r).measurableSet)).nullMeasurableSet]
  simp [s, Measure.volume_eq_prod, Measure.prod_prod, volume_euclideanSphere v hr, mul_zero]

/-- A complete free-transport position-sphere face is null. -/
theorem volume_position_sphere_face P {R} (hR : 0 < R) :
    volume {X : KineticPoint d | relativePosition P X ∈ PDE.euclideanSphere 0 R} = 0 := by
  let s := (KineticPoint.equivProd d).symm ⁻¹'
    {X : KineticPoint d | relativePosition P X ∈ PDE.euclideanSphere 0 R}
  have hs : MeasurableSet s := ((PDE.isClosed_euclideanSphere 0 R).preimage
    ((continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const))).measurableSet
    |>.preimage (KineticPoint.measurable_equivProd_symm d)
  have hpre : KineticPoint.equivProd d ⁻¹' s =
      {X : KineticPoint d | relativePosition P X ∈ PDE.euclideanSphere 0 R} := rfl
  have hv := (KineticPoint.measurePreserving_equivProd d).measure_preimage hs.nullMeasurableSet
  rw [hpre] at hv
  rw [hv, Measure.volume_eq_prod, Measure.prod_apply hs]
  have hslice t : Prod.mk t ⁻¹' s =
      PDE.euclideanSphere (P.position+(t-P.time) • P.velocity) R ×ˢ
        (univ : Set (PDE.Vec d)) := by
    ext z
    simp
    have heq : z.1-P.position-(t-P.time) • P.velocity =
        z.1-(P.position+(t-P.time) • P.velocity) := by abel
    change PDE.vecNormSq (z.1-P.position-(t-P.time) • P.velocity-0) = R ^ 2 ↔ _
    rw [sub_zero, heq]
    rfl
  simp_rw [hslice, Measure.volume_eq_prod, Measure.prod_prod,
    volume_euclideanSphere _ hR, zero_mul]
  exact lintegral_zero

end

/-! # Null boundaries of positive-radius kinetic cylinders -/

/-- The closure of a kinetic cylinder satisfies all four weak coordinate inequalities. -/
theorem closure_cylinder_bounds {d} (P : KineticPoint d) r :
    closure (backwardCylinder P r) ⊆ {X | P.time-r^2 ≤ X.time ∧ X.time ≤ P.time ∧
      PDE.vecNormSq (X.velocity-P.velocity) ≤ r^2 ∧
      PDE.vecNormSq (relativePosition P X) ≤ (r^3)^2} := by
  apply closure_minimal
  · intro X hX
    have hp := by
      simpa [PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq, sub_zero]
        using hX.2.2.2
    exact ⟨hX.1.le, hX.2.1.le, hX.2.2.1.le, hp.le⟩
  · exact (isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        ((isClosed_le (PDE.continuous_vecNormSq.comp
          (continuous_velocity.sub continuous_const)) continuous_const).inter
          (isClosed_le (PDE.continuous_vecNormSq.comp ((continuous_position.sub continuous_const).sub
            ((continuous_time.sub continuous_const).smul continuous_const))) continuous_const)))

/-! # A boundary-aware path of admissible cylinders

The path retains its point and reaches the prescribed radius cutoff. Only a spatial
shell of thickness twice the squared cutoff is excluded.
-/

/-- The unit backward cylinder used by the covering theorem. -/
def unitCylinder (d : ℕ) : Set (KineticPoint d) := backwardCylinder ⟨0, 0, 0⟩ 1

section
variable {d : ℕ}

/-- Centers of a path retaining X while shrinking velocity toward the origin. -/
def saturationCenter (X : KineticPoint d) (r : ℝ) : KineticPoint d :=
  ⟨(1-r^2)*X.time, X.position+(((1-r^2)*X.time)-X.time) • ((1-r) • X.velocity),
    (1-r) • X.velocity⟩

/-- Native coordinate inequalities for membership in the unit cylinder. -/
theorem mem_unitCylinder_iff X :
    X ∈ unitCylinder d ↔ -1 < X.time ∧ X.time < 0 ∧
      PDE.vecEuclideanNorm X.velocity < 1 ∧ PDE.vecEuclideanNorm X.position < 1 := by
  simp [unitCylinder, mem_backwardCylinder_iff, zero_sub, one_pow,
    PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt, sub_zero, relativePosition, smul_zero]

/-- Every positive-radius path cylinder contains its point. -/
theorem self_mem_saturationCylinder {X}
    (hX : X ∈ unitCylinder d) {r} (hr : 0 < r) :
    X ∈ backwardCylinder (saturationCenter X r) r := by
  obtain ⟨htlo, hthi, hv, _⟩ := (mem_unitCylinder_iff X).mp hX
  have hr2 := sq_pos_of_pos hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1-r^2)*X.time-r^2 < X.time
    nlinarith
  · change X.time < (1-r^2)*X.time
    nlinarith
  · rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
    have heq : X.velocity-(saturationCenter X r).velocity = r • X.velocity := by
      ext i
      simp only [saturationCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, PDE.vecEuclideanNorm_smul, abs_of_pos hr]
    nlinarith
  · rw [show relativePosition (saturationCenter X r) X = 0 from by
        ext i
        simp only [relativePosition, saturationCenter, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring]
    exact PDE.center_mem_euclideanBall 0 (pow_pos hr 3)

/-- Points of a path cylinder stay within r² in time of its retained point. -/
theorem saturationCylinder_time_bound {X Y}
    (hX : X ∈ unitCylinder d) {r} (hr : 0 < r)
    (hY : Y ∈ backwardCylinder (saturationCenter X r) r) :
    |Y.time-X.time| < r^2 :=
  abs_time_sub_lt_sq hY (self_mem_saturationCylinder hX hr)

section
variable {X : KineticPoint d} (hX : X ∈ unitCylinder d)
include hX

/-- The path is contained in the unit cylinder away from a spatial shell. -/
theorem saturationCylinder_subset_unit {r R} (hr : 0 < r) (hrR : r ≤ R)
    (hR : R ≤ 1) (hx : PDE.vecEuclideanNorm X.position < 1-2*R^2) :
    backwardCylinder (saturationCenter X r) r ⊆ unitCylinder d := by
  have hRp := hr.trans_le hrR
  have hr1 := hrR.trans hR
  obtain ⟨htlo, hthi, hv, _⟩ := (mem_unitCylinder_iff X).mp hX
  have hv0 := PDE.vecEuclideanNorm_nonneg X.velocity
  have hvc : PDE.vecEuclideanNorm (saturationCenter X r).velocity ≤ 1-r := by
    change PDE.vecEuclideanNorm ((1-r) • X.velocity) ≤ _
    rw [PDE.vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr hr1)]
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
      change _ ≤ 0
      apply mul_nonpos_of_nonneg_of_nonpos <;> nlinarith
    exact hY.2.1.trans_le htop
  · have hy := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hY.2.2.1
    have heq : Y.velocity = Y.velocity-(saturationCenter X r).velocity+
        (saturationCenter X r).velocity := by abel
    rw [heq]
    exact (PDE.vecEuclideanNorm_add_le _ _).trans_lt (by linarith)
  · have hy := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
      (pow_pos hr 3)).mp hY.2.2.2
    rw [sub_zero] at hy
    have htime := saturationCylinder_time_bound hX hr hY
    have heq : Y.position = X.position+relativePosition (saturationCenter X r) Y+
        (Y.time-X.time) • (saturationCenter X r).velocity := by
      ext i
      simp only [relativePosition, saturationCenter, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hnorm := PDE.vecEuclideanNorm_add_le X.position
      (relativePosition (saturationCenter X r) Y)
    have hnorm2 := PDE.vecEuclideanNorm_add_le
      (X.position+relativePosition (saturationCenter X r) Y)
      ((Y.time-X.time) • (saturationCenter X r).velocity)
    have hmul :=
      calc
        _ ≤ r^2*(1-r) := mul_le_mul htime.le hvc
          (PDE.vecEuclideanNorm_nonneg _) (sq_nonneg r)
        _ ≤ r^2 := by nlinarith [sq_nonneg r]
    rw [PDE.vecEuclideanNorm_smul] at hnorm2
    have hs : r^2 ≤ R^2 := by nlinarith
    have hc : r^3 ≤ r^2 := by nlinarith [sq_nonneg r]
    rw [heq]
    linarith

/-- A path cylinder fits in the centered kinetic cylinder of twice its radius. -/
theorem saturationCylinder_subset_centered {r} (hr : 0 < r) :
    backwardCylinder (saturationCenter X r) r ⊆ centeredCylinder X (2*r) := by
  have hv := ((mem_unitCylinder_iff X).mp hX).2.2.1
  intro Y hY
  apply (mem_centeredCylinder_iff X Y (by positivity : 0 < 2*r)).mpr
  have ht := saturationCylinder_time_bound hX hr hY
  have hyv := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hY.2.2.1
  have hyp := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos hr 3)).mp hY.2.2.2
  rw [sub_zero] at hyp
  have heq : (saturationCenter X r).velocity-X.velocity = (-r) • X.velocity := by
    ext i
    simp only [saturationCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hvc : PDE.vecEuclideanNorm ((saturationCenter X r).velocity-X.velocity) < r := by
    rw [heq, PDE.vecEuclideanNorm_smul, abs_neg, abs_of_pos hr]
    nlinarith
  have hvsum : Y.velocity-X.velocity =
      Y.velocity-(saturationCenter X r).velocity+
        ((saturationCenter X r).velocity-X.velocity) := by abel
  have hpsum : relativePosition X Y = relativePosition (saturationCenter X r) Y+
      (Y.time-X.time) • ((saturationCenter X r).velocity-X.velocity) := by
    ext i
    simp only [relativePosition, saturationCenter, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨by nlinarith [sq_pos_of_pos hr], ?_, ?_⟩
  · rw [hvsum]
    exact (PDE.vecEuclideanNorm_add_le _ _).trans_lt (by linarith)
  · rw [hpsum]
    have hsum := PDE.vecEuclideanNorm_add_le (relativePosition (saturationCenter X r) Y)
      ((Y.time-X.time) • ((saturationCenter X r).velocity-X.velocity))
    rw [PDE.vecEuclideanNorm_smul] at hsum
    have hmul : |Y.time-X.time| *
        PDE.vecEuclideanNorm ((saturationCenter X r).velocity-X.velocity) ≤ r^3 := by
      have h := mul_le_mul ht.le hvc.le (PDE.vecEuclideanNorm_nonneg _) (sq_nonneg r)
      nlinarith
    nlinarith [pow_pos hr 3]

end

end

open Filter
open scoped Topology

/-! # Continuity of cylinder intersection volume along continuous centers -/

/-- A strict comparison of continuous real functions is locally constant away from equality. -/
theorem eventually_lt_iff_of_ne {f g : ℝ → ℝ} {r}
    (hf : ContinuousAt f r) (hg : ContinuousAt g r) (hne : f r ≠ g r) :
    ∀ᶠ s in 𝓝 r, f s < g s ↔ f r < g r := by
  by_cases h : f r < g r
  · filter_upwards [hf.eventually_lt hg h] with s hs
    exact ⟨fun _ => h, fun _ => hs⟩
  · filter_upwards [hg.eventually_lt hf (lt_of_le_of_ne (le_of_not_gt h) hne.symm)] with s hs
    exact ⟨fun hlt => (not_lt_of_ge hs.le hlt).elim, fun hlt => (h hlt).elim⟩

/-- A null equality fiber is avoided almost everywhere. -/
theorem ae_ne_of_null_fiber {α} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) c (h : μ {x | f x = c} = 0) : ∀ᵐ x ∂μ, f x ≠ c := by
  simpa [ae_iff, not_not] using h

/-- Intersection volume with any finite-volume set is continuous along continuous centers. -/
theorem continuousAt_cylinder_inter_volume {d : ℕ} (P : ℝ → KineticPoint d) (hP : Continuous P) {E} (hE : volume E ≠ ⊤)
    {r} (hr : 0 < r) :
    ContinuousAt (fun s => (volume (E ∩ backwardCylinder (P s) s)).toReal) r := by
  change Tendsto _ (𝓝 r) (𝓝 _)
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE.lt_top⟩
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 r)
    (μ := volume.restrict E) (isOpen_cylinder (P r) r).measurableSet
    (fun s => (isOpen_cylinder (P s) s).measurableSet)
    (ae_restrict_of_ae (by
        filter_upwards [ae_ne_of_null_fiber (·.time)
            ((P r).time-r^2) (volume_time_face _),
          ae_ne_of_null_fiber (·.time) (P r).time (volume_time_face _),
          ae_ne_of_null_fiber _ _ (volume_velocity_sphere_face (P r).velocity hr), ae_ne_of_null_fiber _ _ (by
            simpa [PDE.euclideanSphere, PDE.euclideanSqDist, mem_ofPred_eq, sub_zero] using
              volume_position_sphere_face (P r) (pow_pos hr 3))] with Y ht₁ ht₂ hv hp
        have ht := continuous_time.comp hP
        have hvp := continuous_velocity.comp hP
        have hrel : Continuous (fun s => relativePosition (P s) Y) :=
          (continuous_const.sub (continuous_position.comp hP)).sub ((continuous_const.sub ht).smul hvp)
        filter_upwards [eventually_lt_iff_of_ne (ht.sub (continuous_id.pow 2)).continuousAt
          continuous_const.continuousAt ht₁.symm, eventually_lt_iff_of_ne continuous_const.continuousAt ht.continuousAt ht₂, eventually_lt_iff_of_ne
          (PDE.continuous_vecNormSq.comp (continuous_const.sub hvp)).continuousAt
          (continuous_id.pow 2).continuousAt hv,
            (eventually_lt_iff_of_ne (PDE.continuous_vecNormSq.comp hrel).continuousAt
              ((continuous_id.pow 3).pow 2).continuousAt hp)] with s h₁ h₂ h₃ h₄
        simpa only [backwardCylinder, PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq,
          sub_zero, Pi.sub_apply, Pi.pow_apply, Function.comp_apply, id_eq] using
            and_congr h₁ (and_congr h₂ (and_congr h₃ h₄))))
  simpa [Measure.restrict_apply (isOpen_cylinder _ _).measurableSet, inter_comm, Function.comp_def]
    using (ENNReal.continuousAt_toReal (measure_ne_top
      (volume.restrict E) (backwardCylinder (P r) r))).tendsto.comp hlim

/-! # Interval components and the finite delayed-interval estimate

A bounded open set is decomposed into its countable disjoint order components. Each
forward interval is contained in one component; its preceding interval fits in a left
extension of that component. This avoids any assumption that the forward intervals
are disjoint.
-/

/-- A bounded nonempty open order-connected real set is its open endpoint interval. -/
theorem open_ordConnected_eq_Ioo {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty)
    (hbelow : BddBelow s) (habove : BddAbove s) (hc : s.OrdConnected) :
    s = Ioo (sInf s) (sSup s) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, b, hax, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hx)
    rcases hax with ⟨hax, hxb⟩
    have ha : (a+x)/2 ∈ s := hsub ⟨by linarith only [hax], by linarith⟩
    have hb : (x+b)/2 ∈ s := hsub ⟨by linarith, by linarith only [hxb]⟩
    exact ⟨lt_of_le_of_lt (csInf_le hbelow ha) (by linarith),
      lt_of_lt_of_le (by linarith only [hxb]) (le_csSup habove hb)⟩
  · intro hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hc.out ha hb ⟨hax.le, hxb.le⟩

section
variable {U : Set ℝ} (hU : IsOpen U)
include hU

/-- The order component of a point in an open real set is open. -/
theorem isOpen_ordConnectedComponent (x : ℝ) :
    IsOpen (ordConnectedComponent U x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [ordConnectedComponent_eq hy]
  exact ordConnectedComponent_mem_nhds.mpr (hU.mem_nhds (ordConnectedComponent_subset hy))

/-- A bounded open real set is a countable disjoint union of nonempty open intervals.
Every nonempty open interval in the set is contained in one of these components. -/
theorem bounded_open_interval_components
    (hbelow : BddBelow U) (habove : BddAbove U) :
    ∃ C : Set (Set ℝ), C.Countable ∧ C.PairwiseDisjoint id ∧
      (∀ s ∈ C, s.Nonempty ∧ s = Ioo (sInf s) (sSup s)) ∧
      (⋃ s ∈ C, s) = U ∧
      (∀ a b, a < b → Ioo a b ⊆ U → ∃ s ∈ C, Ioo a b ⊆ s) := by
  let C := {s | ∃ x ∈ U, s = ordConnectedComponent U x}
  have hnonempty : ∀ s ∈ C, s.Nonempty := by
    rintro s ⟨x, hx, rfl⟩
    exact nonempty_ordConnectedComponent.mpr hx
  have hopen : ∀ s ∈ C, IsOpen s := by
    rintro s ⟨x, _, rfl⟩
    exact isOpen_ordConnectedComponent hU x
  have hdisj : C.PairwiseDisjoint id := by
    rintro s ⟨x, _, rfl⟩ t ⟨y, _, rfl⟩ hne
    change Disjoint (ordConnectedComponent U x) (ordConnectedComponent U y)
    rw [disjoint_left]
    intro z hxz hyz
    exact hne ((ordConnectedComponent_eq hxz).trans (ordConnectedComponent_eq hyz).symm)
  refine ⟨C, hdisj.countable_of_nonempty_interior fun s hs => by
    grind, hdisj, ?_, ?_, ?_⟩
  · rintro s hs
    rcases hs with ⟨x, hx, rfl⟩
    refine ⟨nonempty_ordConnectedComponent.mpr hx, ?_⟩
    exact open_ordConnected_eq_Ioo (isOpen_ordConnectedComponent hU x)
      (nonempty_ordConnectedComponent.mpr hx)
      (hbelow.mono ordConnectedComponent_subset) (habove.mono ordConnectedComponent_subset)
      inferInstance
  · ext x
    constructor
    · aesop
    · intro hx
      exact mem_iUnion₂.mpr ⟨ordConnectedComponent U x, ⟨x, hx, rfl⟩,
        self_mem_ordConnectedComponent.mpr hx⟩
  · intro a b hab hsub
    let x := (a+b)/2
    have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    refine ⟨ordConnectedComponent U x, ⟨x, hsub hx, rfl⟩, ?_⟩
    exact subset_ordConnectedComponent hx hsub

end

/-- The backward interval lies in the left extension of any interval containing its delay. -/
theorem backwardInterval_subset_component_extension {a h m l b : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hsub : Ioo a (a+m*h) ⊆ Ioo l b) :
    Ioo (a-h) a ⊆ Ioo (l-(b-l)/m) b := by
  have hab : a < a+m*h := by nlinarith only [hh, hm]
  obtain ⟨hla, hright⟩ := (Ioo_subset_Ioo_iff hab).mp hsub
  have hlen : h ≤ (b-l)/m := (le_div_iff₀ hm).mpr (by linarith)
  intro x hx
  grind

/-- The left extension has precisely the delayed-union length multiplier. -/
theorem volume_component_extension {l b m} (hm : 0 < m) :
    volume (Ioo (l-(b-l)/m) b) =
      ENNReal.ofReal ((m+1)/m) * volume (Ioo l b) := by
  rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-! # Sharp delayed-interval union inequality

The finite estimate uses bounded open components. The countable estimate follows by
continuity from below over finite subfamilies, with no uniform bound on the intervals.
-/

section
variable {ι : Type*}

/-- A bounded forward union controls the preceding union by the sharp delay factor. -/
theorem interval_delay_of_bounded_union (a h : ι → ℝ) (I : Set ι)
    {m} (hm : 0 < m) (hh : ∀ i ∈ I, 0 < h i)
    (hbelow : BddBelow (⋃ i ∈ I, Ioo (a i) (a i + m*h i)))
    (habove : BddAbove (⋃ i ∈ I, Ioo (a i) (a i + m*h i))) :
    volume (⋃ i ∈ I, Ioo (a i-h i) (a i)) ≤
      ENNReal.ofReal ((m+1)/m) * volume (⋃ i ∈ I, Ioo (a i) (a i+m*h i)) := by
  let U := ⋃ i ∈ I, Ioo (a i) (a i+m*h i)
  obtain ⟨C, hcount, hdisj, hcomp, hcover, hcontains⟩ :=
    bounded_open_interval_components (isOpen_biUnion fun _ _ => isOpen_Ioo) hbelow habove
  let ext := fun s => Ioo (sInf s-(sSup s-sInf s)/m) (sSup s)
  have hback : ⋃ i ∈ I, Ioo (a i-h i) (a i) ⊆ ⋃ s ∈ C, ext s := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨s, hs, hIs⟩ := hcontains (a i) (a i+m*h i) (by nlinarith only [hm, hh i hi])
      (subset_iUnion₂_of_subset i hi Subset.rfl)
    exact mem_iUnion₂.mpr ⟨s, hs, (backwardInterval_subset_component_extension (hh i hi) hm
      (hIs.trans (subset_of_eq (hcomp s hs).2))) hxi⟩
  have hvol : ∀ s ∈ C, volume (ext s) = ENNReal.ofReal ((m+1)/m) * volume s := by
    intro s hs
    rw [volume_component_extension hm, ← (hcomp s hs).2]
  calc
    volume (⋃ i ∈ I, Ioo (a i-h i) (a i)) ≤ volume (⋃ s ∈ C, ext s) :=
      measure_mono hback
    _ ≤ ∑' s : C, volume (ext s) := measure_biUnion_le volume hcount ext
    _ = ∑' s : C, ENNReal.ofReal ((m+1)/m) * volume (s : Set ℝ) :=
      tsum_congr fun s => hvol s s.2
    _ = ENNReal.ofReal ((m+1)/m) * ∑' s : C, volume (s : Set ℝ) :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((m+1)/m) * volume U := by
      have hsum := measure_biUnion (μ := volume) hcount hdisj (by
        intro s hs
        rw [(hcomp s hs).2]
        exact measurableSet_Ioo)
      simp only [id_eq] at hsum
      rw [hcover] at hsum
      rw [← hsum]

/-- Countable delayed interval families satisfy the same sharp factor. -/
theorem interval_delay_countable [Countable ι] (a h : ι → ℝ)
    {m} (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    volume (⋃ i, Ioo (a i-h i) (a i)) ≤
      ENNReal.ofReal ((m+1)/m) * volume (⋃ i, Ioo (a i) (a i+m*h i)) := by
  classical
  let B : Finset ι → Set ℝ := fun s => ⋃ i ∈ s, Ioo (a i-h i) (a i)
  have hB : Monotone B := by
    intro s t hst x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hst hi, hxi⟩
  have heq : (⋃ s, B s) = ⋃ i, Ioo (a i-h i) (a i) := by
    ext x
    simp only [B, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, i, _, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨{i}, i, Finset.mem_singleton_self i, hx⟩
  rw [← heq, hB.measure_iUnion]
  apply iSup_le
  intro s
  calc
    volume (B s) ≤ ENNReal.ofReal ((m+1)/m) *
        volume (⋃ i ∈ s, Ioo (a i) (a i+m*h i)) :=
      (by
        apply interval_delay_of_bounded_union a h s hm (fun i _ => hh i)
        · obtain ⟨l, hl⟩ := (s.finite_toSet.image a).bddBelow
          refine ⟨l, ?_⟩
          intro x hx
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          exact (hl (mem_image_of_mem a hi)).trans hxi.1.le
        · obtain ⟨b, hb⟩ := (s.finite_toSet.image (fun i => a i+m*h i)).bddAbove
          refine ⟨b, ?_⟩
          intro x hx
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          exact hxi.2.le.trans (hb (mem_image_of_mem (fun i => a i+m*h i) hi)))
    _ ≤ ENNReal.ofReal ((m+1)/m) * volume (⋃ i, Ioo (a i) (a i+m*h i)) := by
      apply mul_le_mul_right
      apply measure_mono
      intro x hx
      obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩

end

/-! # Volume-preserving transport coordinates and cylinder slices -/

/-- Transport coordinates ordered as velocity, transported position, time. -/
def transportChart {d : ℕ} (z : PDE.Vec d × (PDE.Vec d × ℝ)) : KineticPoint d :=
  ⟨z.2.2, z.2.1+z.2.2 • z.1, z.1⟩

/-- The transport chart is continuous. -/
theorem continuous_transportChart d : Continuous (@transportChart d) := by
  apply KineticPoint.continuous_mk <;> fun_prop

/-- At fixed velocity, time-dependent position translation preserves product volume. -/
theorem measurePreserving_transport_fiber {d} v :
    MeasurePreserving (fun z : PDE.Vec d × ℝ => (z.2, z.1+z.2 • v)) volume volume := by
  have h : MeasurePreserving (fun z => (z.1, z.2+z.1 • v))
      ((volume : Measure ℝ).prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun t x => x+t • v) ?_ ?_
    · fun_prop
    · exact Filter.Eventually.of_forall fun t =>
        (measurePreserving_add_right volume (t • v)).map_eq
  exact h.comp (Measure.measurePreserving_swap)

/-- The full transport chart preserves kinetic volume, with Jacobian one. -/
theorem measurePreserving_transportChart d :
    MeasurePreserving (@transportChart d) volume volume := by
  have hshear : MeasurePreserving
      (fun z : PDE.Vec d × (PDE.Vec d × ℝ) => (z.1, z.2.2, z.2.1+z.2.2 • z.1))
      ((volume : Measure (PDE.Vec d)).prod volume)
      (volume.prod volume) := by
    refine (MeasurePreserving.id (volume : Measure (PDE.Vec d))).skew_product
      (g := fun v (z : PDE.Vec d × ℝ) => (z.2, z.1+z.2 • v)) ?_ ?_
    · fun_prop
    · exact Filter.Eventually.of_forall fun v => (measurePreserving_transport_fiber v).map_eq
  have hperm :=
        (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (PDE.Vec d))
          (volume : Measure (PDE.Vec d))).comp
          (Measure.measurePreserving_swap)
  have hinv : MeasurePreserving (KineticPoint.equivProd d).symm volume volume :=
    ⟨KineticPoint.measurable_equivProd_symm d, rfl⟩
  exact hinv.comp (hperm.comp hshear)

/-- Backward transport slices fit in a fixed transported position ball of radius 2r³. -/
theorem cylinder_transport_slice {d} P {r} (hr : 0 < r)
    (v y : PDE.Vec d) t
    (h : transportChart (v, y, t) ∈ backwardCylinder P r) :
    t ∈ Ioo (P.time-r^2) P.time ∧ v ∈ PDE.euclideanBall P.velocity r ∧
      y ∈ PDE.euclideanBall (P.position-P.time • v) (2*r^3) := by
  refine ⟨⟨h.1, h.2.1⟩, h.2.2.1, ?_⟩
  have hv := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp h.2.2.1
  have hx := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp h.2.2.2
  rw [sub_zero] at hx
  change PDE.vecEuclideanNorm (v-P.velocity) < r at hv
  have htime₁ : P.time-r^2 < t := h.1
  have htime₂ : t < P.time := h.2.1
  have ht : |t-P.time| < r^2 := by
    rw [abs_lt]
    constructor <;> linarith only [htime₁, htime₂]
  have heq : y-(P.position-P.time • v) = relativePosition P (transportChart (v,y,t))-
      (t-P.time) • (v-P.velocity) := by
    ext i
    simp only [relativePosition, transportChart, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2*r^3), heq]
  have hn := PDE.vecEuclideanNorm_add_le (relativePosition P (transportChart (v,y,t)))
    (-((t-P.time) • (v-P.velocity)))
  rw [PDE.vecEuclideanNorm_neg, PDE.vecEuclideanNorm_smul] at hn
  rw [sub_eq_add_neg]
  have hm := mul_le_mul ht.le hv.le (PDE.vecEuclideanNorm_nonneg _) (sq_nonneg r)
  nlinarith

/-- The delayed transport product is contained in the forward stack. -/
theorem delayed_transport_slice {d} P {r} (hr : 0 < r)
    (m : ℕ) (v y : PDE.Vec d) t
    (ht : t ∈ Ioo P.time (P.time+(m : ℝ)*r^2))
    (hv : v ∈ PDE.euclideanBall P.velocity r)
    (hy : y ∈ PDE.euclideanBall (P.position-P.time • v) (2*r^3)) :
    transportChart (v,y,t) ∈ forwardStack P r m := by
  refine ⟨by change 0 < t-P.time; linarith only [ht.1],
    by change t-P.time ≤ _; linarith only [ht.2], hv, ?_⟩
  have hyn := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by positivity : 0 < 2*r^3)).mp hy
  have heq : relativePosition P (transportChart (v,y,t)) =
      y-(P.position-P.time • v)+(t-P.time) • (v-P.velocity) := by
    ext i
    simp only [relativePosition, transportChart, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hrad : 0 < (m+2 : ℕ)*r^3 := by positivity
  rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hrad, sub_zero, heq]
  have hn := PDE.vecEuclideanNorm_add_le (y-(P.position-P.time • v))
    ((t-P.time) • (v-P.velocity))
  rw [PDE.vecEuclideanNorm_smul, abs_of_pos (sub_pos.mpr ht.1)] at hn
  have hm := mul_le_mul (by linarith only [ht.2] : t-P.time ≤ m*r^2)
    ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hv).le (PDE.vecEuclideanNorm_nonneg _) (by positivity : 0 ≤ m*r^2)
  push_cast
  nlinarith

/-! # The sharp delayed-union estimate in kinetic transport coordinates -/

section
variable {d : ℕ}

/-- Open stack interiors avoid any uncountable union of terminal faces. -/
def openForwardStack (P : KineticPoint d) (r : ℝ) (m : ℕ) :
    Set (KineticPoint d) :=
  forwardStack P r m ∩ {X | X.time < P.time+(m : ℝ)*r^2}

/-- Open forward stack interiors are open. -/
theorem isOpen_openForwardStack (P : KineticPoint d) r m :
    IsOpen (openForwardStack P r m) := by
  have hx : Continuous (relativePosition P) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  have heq : openForwardStack P r m =
      {X | P.time < X.time ∧ X.time < P.time+m*r^2 ∧
        X.velocity ∈ PDE.euclideanBall P.velocity r ∧
        relativePosition P X ∈ PDE.euclideanBall 0 ((m+2 : ℕ)*r^3)} := by
    ext X
    constructor
    · rintro ⟨⟨ht, _, hv, hx⟩, htop⟩
      exact ⟨by linarith, htop, hv, hx⟩
    · rintro ⟨ht, htop, hv, hx⟩
      exact ⟨⟨by linarith, by linarith, hv, hx⟩, htop⟩
  rw [heq]
  exact (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      (((PDE.isOpen_euclideanBall _ _).preimage continuous_velocity).inter
        ((PDE.isOpen_euclideanBall _ _).preimage hx)))

/-- Kinetic volume equals integration of time-slice volumes in transport coordinates. -/
theorem volume_transport_slices {S}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ v : PDE.Vec d, ∫⁻ y : PDE.Vec d,
      volume {t : ℝ | transportChart (v,y,t) ∈ S} := by
  have hs :=
    hS.preimage (continuous_transportChart d).measurable
  rw [← (measurePreserving_transportChart d).measure_preimage hS.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hs]
  apply lintegral_congr
  intro v
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_prodMk_left hs)]
  rfl

section
variable {ι : Type*} [Countable ι] (P : ι → KineticPoint d) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
  (m : ℕ) (hm : 0 < m)
include hr hm

/-- Countable kinetic cylinder families satisfy the sharp delayed-union estimate. -/
theorem delayed_union_countable :
    volume (⋃ i, backwardCylinder (P i) (r i)) ≤
      ENNReal.ofReal ((m+1)/m) *
        volume (⋃ i, openForwardStack (P i) (r i) m) := by
  rw [volume_transport_slices (isOpen_iUnion (fun i => isOpen_cylinder (P i) (r i))).measurableSet,
    volume_transport_slices
      (isOpen_iUnion (fun i => isOpen_openForwardStack (P i) (r i) m)).measurableSet,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => by
      let A := {i | v ∈ PDE.euclideanBall (P i).velocity (r i) ∧
        y ∈ PDE.euclideanBall ((P i).position-(P i).time • v) (2*r i^3)}
      have hback : {t : ℝ | transportChart (v,y,t) ∈ ⋃ i, backwardCylinder (P i) (r i)} ⊆
          ⋃ i : A, Ioo ((P i).time-r i^2) (P i).time := by
        intro t ht
        obtain ⟨i, hi⟩ := mem_iUnion.mp ht
        obtain ⟨htime, hv, hy⟩ := cylinder_transport_slice (P i) (hr i) v y t hi
        exact mem_iUnion.mpr ⟨⟨i, hv, hy⟩, htime⟩
      have hforward : ⋃ i : A, Ioo (P i).time ((P i).time+m*r i^2) ⊆
          {t : ℝ | transportChart (v,y,t) ∈ ⋃ i, openForwardStack (P i) (r i) m} := by
        intro t ht
        obtain ⟨i, hi⟩ := mem_iUnion.mp ht
        apply mem_iUnion.mpr
        exact ⟨i, delayed_transport_slice (P i) (hr i) m v y t hi i.2.1 i.2.2, hi.2⟩
      calc
        _ ≤ volume (⋃ i : A, Ioo ((P i).time-r i^2) (P i).time) := measure_mono hback
        _ ≤ ENNReal.ofReal (((m : ℝ)+1)/m) *
            volume (⋃ i : A, Ioo (P i).time ((P i).time+m*(r i)^2)) :=
          interval_delay_countable (fun i : A => (P i).time) (fun i : A => (r i)^2)
            (by exact_mod_cast hm) (fun i => sq_pos_of_pos (hr i))
        _ ≤ _ := mul_le_mul_right (measure_mono hforward) _

end

end

/-! # A geometric envelope for delayed stacks -/

/-- Round product boxes use native Euclidean spatial and velocity balls. -/
def roundBox (d : ℕ) (a b R : ℝ) : Set (KineticPoint d) :=
  {X | a < X.time ∧ X.time < b ∧
    X.position ∈ PDE.euclideanBall 0 R ∧ X.velocity ∈ PDE.euclideanBall 0 1}

/-- The top center with any interior velocity belongs to the cylinder closure. -/
theorem top_mem_closure_cylinder {d} P {r} (hr : 0 < r)
    {v} (hv : v ∈ PDE.euclideanBall P.velocity r) :
    (⟨P.time, P.position, v⟩ : KineticPoint d) ∈ closure (backwardCylinder P r) := by
  let f : ℝ → KineticPoint d := fun t =>
    ⟨t, P.position+(t-P.time) • P.velocity, v⟩
  have hsub : f '' Ioo (P.time-r^2) P.time ⊆ backwardCylinder P r := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨ht.1, ht.2, hv, ?_⟩
    have heq : relativePosition P (f t) = 0 := by
      ext i
      simp only [relativePosition, f, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]
      ring
    rw [heq]
    exact PDE.center_mem_euclideanBall 0 (pow_pos hr 3)
  have h := closure_mono hsub
    ((KineticPoint.continuous_mk continuous_id
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
      continuous_const).continuousOn.image_closure (mem_image_of_mem f (by
      rw [closure_Ioo (sub_lt_self _ (sq_pos_of_pos hr)).ne]
      exact ⟨by linarith [sq_nonneg r], le_rfl⟩)))
  simpa [f] using h

/-- A delayed stack lies in the time-spatial leakage envelope. -/
theorem forwardStack_subset_roundBox {d : ℕ} {P : KineticPoint d} {r R}
    (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hsub : backwardCylinder P r ⊆ unitCylinder d) m (hm : 0 < m) :
    forwardStack P r m ⊆ roundBox d (-1) (m*R^2) (1+4*m*R^2) := by
  have hb := closure_cylinder_bounds ⟨0,0,0⟩ 1 (closure_mono hsub
    (top_mem_closure_cylinder P hr (PDE.center_mem_euclideanBall _ hr)))
  have hp := by
    simpa [relativePosition] using hb.2.2.2
  have hpn := PDE.vecEuclideanNorm_nonneg P.position
  have hs := PDE.vecEuclideanNorm_sq P.position
  obtain ⟨Y, hY⟩ := cylinder_nonempty P hr
  let Z : KineticPoint d := ⟨Y.time, Y.position, P.velocity⟩
  have htlo : -1 ≤ P.time := by
    simpa using hb.1
  have hthi := hb.2.1
  have hx : PDE.vecEuclideanNorm P.position ≤ 1 := by nlinarith
  have hv :=
    ((mem_unitCylinder_iff Z).mp (hsub ⟨hY.1, hY.2.1, PDE.center_mem_euclideanBall _ hr, hY.2.2.2⟩)).2.2.1
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr1 := hrR.le.trans hR
  intro Z hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hz := hZ.1
    linarith
  · have hz := hZ.2.1
    have hs : r^2 < R^2 := by nlinarith
    nlinarith
  · rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
    have hy := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by positivity : 0 < (m+2 : ℕ)*r^3)).mp hZ.2.2.2
    rw [sub_zero] at hy
    have heq : Z.position = P.position+relativePosition P Z+(Z.time-P.time) • P.velocity := by
      ext i
      simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      ring
    have hn₁ := PDE.vecEuclideanNorm_add_le P.position (relativePosition P Z)
    have hn₂ := PDE.vecEuclideanNorm_add_le (P.position+relativePosition P Z)
      ((Z.time-P.time) • P.velocity)
    rw [PDE.vecEuclideanNorm_smul, abs_of_pos hZ.1] at hn₂
    have hprod : (Z.time-P.time)*PDE.vecEuclideanNorm P.velocity ≤ m*r^2 := by
      nlinarith only [hZ.2.1, hv, hZ.1, PDE.vecEuclideanNorm_nonneg P.velocity]
    have hc : r^3 ≤ r^2 := by nlinarith [sq_nonneg r]
    have hs : r^2 ≤ R^2 := by nlinarith
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hy
    rw [heq]
    nlinarith
  · rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero]
    obtain ⟨Y, hY⟩ := cylinder_nonempty P hr
    let Z : KineticPoint d := ⟨Y.time, Y.position, Z.velocity⟩
    exact ((mem_unitCylinder_iff Z).mp (hsub ⟨hY.1, hY.2.1, hZ.2.2.1, hY.2.2.2⟩)).2.2.1

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering

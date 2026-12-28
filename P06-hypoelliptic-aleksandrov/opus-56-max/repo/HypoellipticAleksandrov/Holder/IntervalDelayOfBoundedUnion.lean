module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Holder.CenteredCylinderEventuallySubsetOpen
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.T5
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology Convolution BigOperators ENNReal Pointwise ContDiff MatrixOrder Matrix.Norms.Elementwise

namespace KineticAleksandrovChallenge

/-- Null-measurable finite-volume sets satisfy the same density theorem. -/
theorem volume_densityFailure_eq_zero {d : ℕ} {E : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hfinite : volume E ≠ ⊤)
    {eta : ℝ} (heta : 0 < eta) : volume (densityFailure E eta) = 0 := by
  obtain ⟨M, hEM, hM, hME⟩ := hE.exists_measurable_superset_ae_eq
  have hsub : densityFailure E eta ⊆ densityFailure M eta := by
    intro P hP
    refine ⟨hEM hP.1, ?_⟩
    intro r0 hr0
    obtain ⟨r, hr, hrr, hbad⟩ := hP.2 r0 hr0
    refine ⟨r, hr, hrr, ?_⟩
    rw [measure_congr (hME.inter Filter.EventuallyEq.rfl)]
    exact hbad
  -- A measurable finite-volume set has no positive-measure density failures.
  exact measure_mono_null hsub (by
      let :=
        outerRegular_kinetic_volume d
      let C := ENNReal.ofReal (8 ^ (4*d+2))
      have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
      have hzero : ENNReal.ofReal eta * volume (densityFailure M eta) = 0 := by
        apply le_antisymm ?_ bot_le
        apply le_of_forall_gt
        intro eps heps
        obtain ⟨U, hEU, hU, _, herror⟩ := hM.exists_isOpen_sdiff_lt (by rwa [measure_congr hME]) (ENNReal.div_pos_iff.mpr ⟨heps.ne', hCtop⟩).ne'
        have herr : C * volume (U \ M) < eps := by
          have h := ENNReal.mul_lt_mul_left hC0 hCtop herror
          rwa [mul_comm (volume (U \ M)) C, mul_comm (eps/C) C,
            ENNReal.mul_div_cancel hC0 hCtop] at h
        -- A failed density point lies in the maximal set of the error of any open approximation.
        exact ((mul_le_mul_right (measure_mono
          (by
              intro P hP
              obtain ⟨r0, hr0, hsmall⟩ := centeredCylinder_eventually_subset_open hU (hEU hP.1)
              obtain ⟨r, hr, hrr, hdef⟩ := hP.2 (min r0 1) (lt_min hr0 zero_lt_one)
              have heq : (U \ M) ∩ centeredCylinder P r = centeredCylinder P r \ M := by
                grind
              have hcharge := measure_density_defect hM.nullMeasurableSet
                (volume_cylinder_pos_ne_top (centeredTop P r) hr).2 heta.le hdef.le
              change ENNReal.ofReal eta * volume (centeredCylinder P r) ≤
                volume (centeredCylinder P r \ M) at hcharge
              rw [← heq] at hcharge
              exact mem_iUnion₂.mpr ⟨(centeredTop P r, r),
                ⟨hr, (hrr.trans_le (min_le_right _ _)).le, hcharge⟩,
                self_mem_centeredCylinder P hr⟩))
          (ENNReal.ofReal eta)).trans
          (maximalCylinderUnion_weak_type (U \ M) (ENNReal.ofReal eta))).trans_lt herr
      exact (mul_eq_zero.mp hzero).resolve_left (ENNReal.ofReal_pos.mpr heta).ne')

/-- At almost every point of a bounded null-measurable set, all sufficiently small centered
kinetic cylinders meet any fixed near-full density threshold. -/
theorem ae_centeredCylinder_density {d : ℕ} {E : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hbounded : Bornology.IsBounded E)
    {eta : ℝ} (heta : 0 < eta) :
    ∀ᵐ P ∂(volume.restrict E), ∃ r0 , 0 < r0 ∧
      ∀ r , 0 < r → r < r0 →
        (1-eta)*(volume (centeredCylinder P r)).toReal ≤
          (volume (E ∩ centeredCylinder P r)).toReal := by
  have hzero := volume_densityFailure_eq_zero hE (volume_bounded_ne_top hbounded) heta
  have hae : ∀ᵐ P ∂volume, P ∉ densityFailure E eta := by
    apply ae_iff.mpr
    simp_all
  rw [ae_restrict_iff'₀ hE]
  filter_upwards [hae] with P hP hPE
  by_contra hnot
  apply hP
  refine ⟨hPE, ?_⟩
  grind

/-- Near-full density on a finite superset transfers after accounting for its volume ratio. -/
theorem density_transfer_subset {d : ℕ} {E A B : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hAB : A ⊆ B) (hB : volume B ≠ ⊤)
    {eta k : ℝ} (hk : 0 < k)
    (hvol : (volume B).toReal = k*(volume A).toReal)
    (hdensity : (1-eta/k)*(volume B).toReal ≤ (volume (E ∩ B)).toReal) :
    (1-eta)*(volume A).toReal ≤ (volume (E ∩ A)).toReal := by
  have hA := ne_top_of_le_ne_top hB (measure_mono hAB)
  have hDB : volume (B \ E) ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono sdiff_subset)
  have ha := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ A hE)
  have hb := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ B hE)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hA (measure_mono inter_subset_left)) (ne_top_of_le_ne_top hA (measure_mono sdiff_subset)), inter_comm A E] at ha
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hB (measure_mono inter_subset_left)) hDB, inter_comm B E] at hb
  have hd := ENNReal.toReal_mono hDB (measure_mono (sdiff_subset_sdiff_left hAB))
  have heq : (eta/k)*(volume B).toReal = eta*(volume A).toReal := by
    grind
  linarith

/-- A complete kinetic time slice has zero Lebesgue measure. -/
theorem volume_time_face {d : ℕ} (t : ℝ) :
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

theorem isClosed_euclideanSphere {d : ℕ}
    (x₀ : Vec d) (R : ℝ) :
    IsClosed (euclideanSphere x₀ R) := isClosed_singleton.preimage
    (continuous_euclideanSqDist_left x₀)

/-- Positive-radius native Euclidean spheres have zero ordinary Lebesgue volume. -/
theorem volume_euclideanSphere {d : ℕ} (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (euclideanSphere x r) = 0 := by
  -- A native Euclidean sphere is the coordinate preimage of the internal Hilbert sphere.
  have euclideanSphere_eq_hilbert_preimage : euclideanSphere x r = Vec.toHilbertVec ⁻¹'
        Metric.sphere x.toHilbertVec r := by
    ext y
    change vecNormSq (y-x) = r ^ 2 ↔ dist y.toHilbertVec x.toHilbertVec = r
    rw [dist_eq_norm]
    change vecNormSq (y-x) = r ^ 2 ↔ ‖(y-x).toHilbertVec‖ = r
    rw [← Vec.vecEuclideanNorm_eq_norm_toHilbertVec, ← vecEuclideanNorm_sq]
    constructor
    · intro h
      nlinarith only [h, vecEuclideanNorm_nonneg (y-x), hr]
    simp_all
  rw [euclideanSphere_eq_hilbert_preimage]
  change volume (WithLp.toLp 2 ⁻¹' Metric.sphere x.toHilbertVec r) = 0
  rw [(PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (Metric.isClosed_sphere.measurableSet.nullMeasurableSet)]
  exact Measure.addHaar_sphere_of_ne_zero volume x.toHilbertVec hr.ne'

/-- A complete kinetic velocity-sphere face is null, without bounding time or position. -/
theorem volume_velocity_sphere_face {d : ℕ} (v : Vec d) {r : ℝ} (hr : 0 < r) :
    volume {P : KineticPoint d | P.velocity ∈ euclideanSphere v r} = 0 := by
  let s := (univ : Set ℝ) ×ˢ
    ((univ : Set (Vec d)) ×ˢ euclideanSphere v r)
  have heq : {P | P.velocity ∈ euclideanSphere v r} =
      (KineticPoint.equivProd d) ⁻¹' s := by
    aesop
  rw [heq, (KineticPoint.measurePreserving_equivProd d).measure_preimage (MeasurableSet.univ.prod
    (MeasurableSet.univ.prod (isClosed_euclideanSphere v r).measurableSet)).nullMeasurableSet]
  simp [Measure.volume_eq_prod, volume_euclideanSphere v hr,
    mul_zero]

/-- A complete free-transport position-sphere face is null. -/
theorem volume_position_sphere_face {d : ℕ} (P : KineticPoint d) {R : ℝ} (hR : 0 < R) :
    volume {X | relativePosition P X ∈ euclideanSphere 0 R} = 0 := by
  let s := (KineticPoint.equivProd d).symm ⁻¹'
    {X | relativePosition P X ∈ euclideanSphere 0 R}
  have hs : MeasurableSet s := ((isClosed_euclideanSphere 0 R).preimage ((continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const))).measurableSet
    |>.preimage (KineticPoint.measurable_equivProd_symm d)
  have hpre : (KineticPoint.equivProd d) ⁻¹' s =
      {X | relativePosition P X ∈ euclideanSphere 0 R} := by
    rfl
  have hv := (KineticPoint.measurePreserving_equivProd d).measure_preimage hs.nullMeasurableSet
  rw [hpre] at hv
  rw [hv, Measure.volume_eq_prod, Measure.prod_apply hs]
  have hslice (t : ℝ) : Prod.mk t ⁻¹' s =
      euclideanSphere (P.position+(t-P.time) • P.velocity) R ×ˢ
        univ := by
    ext z
    simp
    -- A free-transport position sphere becomes a translated sphere on each time slice.
    have heq : z.1-P.position-(t-P.time) • P.velocity =
        z.1-(P.position+(t-P.time) • P.velocity) := by abel
    change vecNormSq ((z.1-P.position-(t-P.time) • P.velocity)-0) = R ^ 2 ↔ _
    aesop
  simp_rw [hslice, Measure.volume_eq_prod, Measure.prod_prod,
    volume_euclideanSphere _ hR, zero_mul]
  exact lintegral_zero

/-- A strict comparison of continuous real functions is locally constant away from equality. -/
theorem eventually_lt_iff_of_ne {f g : ℝ → ℝ} {r : ℝ}
    (hf : ContinuousAt f r) (hg : ContinuousAt g r) (hne : f r ≠ g r) :
    ∀ᶠ s in 𝓝 r, f s < g s ↔ f r < g r := by
  by_cases h : f r < g r
  · filter_upwards [hf.eventually_lt hg h] with s hs
    grind
  · filter_upwards [hg.eventually_lt hf (lt_of_le_of_ne (le_of_not_gt h) hne.symm)] with s hs
    grind

/-- A null equality fiber is avoided almost everywhere. -/
theorem ae_ne_of_null_fiber {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (c : ℝ) (h : μ {x | f x = c} = 0) : ∀ᵐ x ∂μ, f x ≠ c := by
  simpa [ae_iff, not_not] using h

/-- Intersection volume with any finite-volume set is continuous along continuous centers. -/
theorem continuousAt_cylinder_inter_volume {d : ℕ} (P : ℝ → KineticPoint d)
    (hP : Continuous P) {E : Set (KineticPoint d)} (hE : volume E ≠ ⊤)
    {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun s => (volume (E ∩ backwardCylinder (P s) s)).toReal) r := by
  change Tendsto _ (𝓝 r) (𝓝 _)
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE.lt_top⟩
  -- Cylinder membership is locally constant in radius away from the four null faces.
  simpa [Measure.restrict_apply (isOpen_cylinder _ _).measurableSet, inter_comm,
    Function.comp_def]
    using (ENNReal.continuousAt_toReal (measure_ne_top
    (volume.restrict E) (backwardCylinder (P r) r))).tendsto.comp (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 r)
     (isOpen_cylinder (P r) r).measurableSet
    (fun s => (isOpen_cylinder (P s) s).measurableSet)
    (ae_restrict_of_ae (by
        have hpface : volume {Y |
            vecNormSq (relativePosition (P r) Y) = (r^3)^2} = 0 := by
          simpa [euclideanSphere, euclideanSqDist, sub_zero] using
            volume_position_sphere_face (P r) (pow_pos hr 3)
        filter_upwards [ae_ne_of_null_fiber (fun Y => Y.time)
            ((P r).time-r^2) (volume_time_face _),
          ae_ne_of_null_fiber (fun Y => Y.time) (P r).time (volume_time_face _),
          ae_ne_of_null_fiber _ _ (volume_velocity_sphere_face (P r).velocity hr), ae_ne_of_null_fiber _ _ hpface] with Y ht₁ ht₂ hv hp
        have ht := continuous_time.comp hP
        have hx := continuous_position.comp hP
        have hvp := continuous_velocity.comp hP
        have hrel : Continuous (fun s => relativePosition (P s) Y) :=
          (continuous_const.sub hx).sub ((continuous_const.sub ht).smul hvp)
        have e₄ := eventually_lt_iff_of_ne (continuous_vecNormSq.comp hrel).continuousAt
          ((continuous_id.pow 3).pow 2).continuousAt hp
        filter_upwards [(eventually_lt_iff_of_ne (ht.sub (continuous_id.pow 2)).continuousAt
          continuous_const.continuousAt ht₁.symm), (eventually_lt_iff_of_ne continuous_const.continuousAt ht.continuousAt ht₂), (eventually_lt_iff_of_ne
          (continuous_vecNormSq.comp (continuous_const.sub hvp)).continuousAt
          (continuous_id.pow 2).continuousAt hv), e₄] with s h₁ h₂ h₃ h₄
        simpa [euclideanBall, euclideanSqDist, Function.comp_apply] using
            and_congr h₁ (and_congr h₂ (and_congr h₃ h₄)))))

/-- Exact volume of a product box in the coordinate measure. -/
theorem volume_roundBox (d : ℕ) (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    volume (roundBox d a b R) = ENNReal.ofReal (b-a)*ENNReal.ofReal (R^d)*
      volume (unitCylinder d) := by
  let s := Ioo a b ×ˢ (euclideanBall (0 : Vec d) R ×ˢ
    euclideanBall (0 : Vec d) 1)
  have hs : MeasurableSet s := measurableSet_Ioo.prod
    ((measurableSet_euclideanBall _ _).prod (measurableSet_euclideanBall _ _))
  have heq : roundBox d a b R = (KineticPoint.equivProd d) ⁻¹' s := by
    ext X
    simp [roundBox, s, KineticPoint.equivProd, and_assoc]
  have hunit : volume (unitCylinder d) =
      volume (euclideanBall (0 : Vec d) 1)*
        volume (euclideanBall (0 : Vec d) 1) := by
    rw [unitCylinder, volume_cylinder_product _ zero_lt_one]
    simp
  rw [heq, (KineticPoint.measurePreserving_equivProd d).measure_preimage hs.nullMeasurableSet]
  rw [show s = Ioo a b ×ˢ (euclideanBall (0 : Vec d) R ×ˢ
    euclideanBall (0 : Vec d) 1) from rfl]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, volume_euclideanBall_eq_unit_mul_of_pos _ hR, hunit]
  ring

/-- Real volume formula for a nonempty round product box. -/
theorem volume_roundBox_toReal (d : ℕ) {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) :
    (volume (roundBox d a b R)).toReal = (b-a)*R^d*(volume (unitCylinder d)).toReal := by
  rw [volume_roundBox d a b hR, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (by positivity)]

/-- Finite-volume subtraction for a null-measurable subset. -/
theorem volume_sdiff_toReal_of_subset {d : ℕ} {A B : Set (KineticPoint d)}
    (hB : NullMeasurableSet B volume) (hBA : B ⊆ A) (hA : volume A ≠ ⊤) :
    (volume (A \ B)).toReal = (volume A).toReal-(volume B).toReal := by
  have hs := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ A hB)
  rw [inter_eq_right.mpr hBA, ENNReal.toReal_add (ne_top_of_le_ne_top hA (measure_mono hBA)) (ne_top_of_le_ne_top hA (measure_mono sdiff_subset))] at hs
  linarith

/-- Bernoulli's lower bound for the inner spatial radius. -/
theorem one_sub_pow_lower (d : ℕ) {z : ℝ} (_hz : 0 ≤ z) (hz1 : z ≤ 1) :
    1-d*z ≤ (1-z)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg z)]

/-- Outside the critical union, E costs only the spatial boundary layer. -/
theorem volume_outside_criticalUnion_le {d : ℕ} {E : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hbounded : Bornology.IsBounded E)
    (hEQ : E ⊆ unitCylinder d) {eta R : ℝ} (heta : 0 < eta)
    (hR : 0 < R) (hRsmall : R ≤ 1/4)
    (hcutoff : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal → r < R) :
    (volume (E \ criticalUnion E eta)).toReal ≤
      2*d*(volume (unitCylinder d)).toReal*R^2 := by
  -- Almost every point away from the spatial shell has an admissible critical cylinder.
  have ae_exists_critical_cylinder : ∀ᵐ X ∂(volume.restrict E), vecEuclideanNorm X.position < 1-2*R^2 →
        ∃ P r, 0 < r ∧ r < R ∧ X ∈ backwardCylinder P r ∧
          backwardCylinder P r ⊆ unitCylinder d ∧
          (volume (E ∩ backwardCylinder P r)).toReal =
            (1-eta)*(volume (backwardCylinder P r)).toReal := by
    -- Path cylinders have density arbitrarily close to one at almost every point of E in Q.
    have ae_saturationCylinder_density : ∀ᵐ X ∂(volume.restrict E), ∀ eta , 0 < eta →
          ∃ r1 , 0 < r1 ∧ ∀ r , 0 < r → r < r1 →
            (1-eta)*(volume (backwardCylinder (saturationCenter X r) r)).toReal ≤
              (volume (E ∩ backwardCylinder (saturationCenter X r) r)).toReal := by
      -- A single full-measure subset has near-full density at every positive threshold.
      have ae_centeredCylinder_density_all : ∀ᵐ P ∂(volume.restrict E), ∀ eta , 0 < eta →
            ∃ r0 , 0 < r0 ∧ ∀ r , 0 < r → r < r0 →
              (1-eta)*(volume (centeredCylinder P r)).toReal ≤
                (volume (E ∩ centeredCylinder P r)).toReal := by
        have hnat : ∀ n : ℕ, ∀ᵐ P ∂(volume.restrict E), ∃ r0 , 0 < r0 ∧
            ∀ r , 0 < r → r < r0 →
              (1-1/(n+1))*(volume (centeredCylinder P r)).toReal ≤
                (volume (E ∩ centeredCylinder P r)).toReal := fun n => ae_centeredCylinder_density hE hbounded (by positivity)
        filter_upwards [ae_all_iff.mpr hnat] with P hP
        intro eta heta
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt heta
        obtain ⟨r0, hr0, hsmall⟩ := hP n
        refine ⟨r0, hr0, ?_⟩
        intro r hr hrr
        have h := hsmall r hr hrr
        have hvol := ENNReal.toReal_nonneg (a := volume (centeredCylinder P r))
        nlinarith
      filter_upwards [ae_centeredCylinder_density_all, ae_restrict_mem₀ hE]
        with X hX hXE
      intro eta heta
      let k : ℝ := 2^(4*d+2)
      have hk : 0 < k := by positivity
      obtain ⟨s, hs, hsmall⟩ := hX (eta/k) (div_pos heta hk)
      refine ⟨s/2, half_pos hs, ?_⟩
      intro r hr hrr
      -- A path cylinder fits in the centered kinetic cylinder of twice its radius.
      have saturationCylinder_subset_centered : backwardCylinder (saturationCenter X r) r ⊆ centeredCylinder X (2*r) := by
        have hv := ((mem_unitCylinder_iff X).mp (hEQ hXE)).2.2.1
        intro Y hY
        apply (mem_centeredCylinder_iff X Y (by positivity)).mpr
        have ht := saturationCylinder_time_bound (hEQ hXE) hr hY
        have hyv := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hY.2.2.1
        have hyp := (mem_euclideanBall_iff_vecEuclideanNorm_lt
          (pow_pos hr 3)).mp hY.2.2.2
        rw [sub_zero] at hyp
        have heq : (saturationCenter X r).velocity-X.velocity = (-r) • X.velocity := by
          ext i
          simp [saturationCenter, smul_eq_mul]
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
          simp [relativePosition, saturationCenter, Pi.sub_apply, Pi.smul_apply]
          ring
        refine ⟨by nlinarith , ?_, ?_⟩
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
          nlinarith
      apply density_transfer_subset hE (saturationCylinder_subset_centered)
        (volume_cylinder_pos_ne_top (centeredTop X (2*r)) (by positivity)).2 hk
      · unfold centeredCylinder
        rw [volume_cylinder_eq_unit _ (by positivity),
          volume_cylinder_eq_unit _ hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by positivity), mul_pow]
        ring
      grind
    filter_upwards [ae_saturationCylinder_density, ae_restrict_mem₀ hE]
      with X hd hXE
    intro hx
    obtain ⟨s, hs, hsmall⟩ := hd (eta/2) (half_pos heta)
    let a := min s R/2
    have ha := half_pos (lt_min hs hR)
    have has := (half_lt_self (lt_min hs hR)).trans_le (min_le_left _ _)
    have haR := (half_lt_self (lt_min hs hR)).trans_le (min_le_right _ _)
    have hpos : 0 < saturationGap E eta X a := by
      have hdense := hsmall a ha has
      have hvol := ENNReal.toReal_pos
        (volume_cylinder_pos_ne_top (saturationCenter X a) ha).1.ne'
        (volume_cylinder_pos_ne_top (saturationCenter X a) ha).2
      dsimp [saturationGap]
      nlinarith
    have hneg : saturationGap E eta X R < 0 := by
      by_contra hn
      have hdense : (1-eta)*(volume (backwardCylinder (saturationCenter X R) R)).toReal ≤
          (volume (E ∩ backwardCylinder (saturationCenter X R) R)).toReal := by
        dsimp [saturationGap] at hn
        linarith
      have h := hcutoff (saturationCenter X R) R hR
        (saturationCylinder_subset_unit (hEQ hXE) hR le_rfl (hRsmall.trans (by norm_num)) hx) hdense
      exact (lt_irrefl R) h
    have hc : ContinuousOn (saturationGap E eta X) (Icc a R) := by
      intro r hr
      -- The threshold gap is continuous at every positive radius.
      have continuousAt_saturationGap : ContinuousAt (saturationGap E eta X) r := by
        have hV : ContinuousAt
            (fun s => (volume (backwardCylinder (saturationCenter X s) s)).toReal) r := by
          have heq : (fun s => (volume (backwardCylinder (saturationCenter X s) s)).toReal)
              =ᶠ[𝓝 r] (fun s => s^(4*d+2)*(volume (unitCylinder d)).toReal) := by
            filter_upwards [eventually_gt_nhds (ha.trans_le hr.1)] with s hs
            rw [volume_cylinder_eq_unit _ hs, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (by positivity)]
            rfl
          apply ContinuousAt.congr_of_eventuallyEq ?_ heq
          fun_prop
        -- The saturation centers depend continuously on the radius.
        exact (continuousAt_cylinder_inter_volume (saturationCenter X)
          (by apply KineticPoint.continuous_mk <;> fun_prop) (volume_bounded_ne_top hbounded) (ha.trans_le hr.1)).sub (continuousAt_const.mul hV)
      exact (continuousAt_saturationGap).continuousWithinAt
    obtain ⟨r, hr, heq⟩ := intermediate_value_Icc' haR.le hc ⟨hneg.le, hpos.le⟩
    have hrpos := ha.trans_le hr.1
    have hrR := lt_of_le_of_ne hr.2 (by
      intro he
      rw [he] at heq
      linarith)
    refine ⟨saturationCenter X r, r, hrpos, hrR,
      self_mem_saturationCylinder (hEQ hXE) hrpos,
      saturationCylinder_subset_unit (hEQ hXE) hrpos hrR.le (hRsmall.trans (by norm_num)) hx, ?_⟩
    dsimp [saturationGap] at heq
    linarith
  have hc := ae_exists_critical_cylinder
  have hae := (ae_restrict_iff'₀ hE).mp hc
  have hsub : (E \ criticalUnion E eta) ≤ᵐ[volume] (unitCylinder d \ spatialCore d R) := by
    filter_upwards [hae] with X hX
    intro hEX
    refine ⟨hEQ hEX.1, ?_⟩
    intro hcore
    have hx : vecEuclideanNorm X.position < 1-2*R^2 := by
      have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt
        (by nlinarith)).mp hcore.2.2.1
      simpa using h
    obtain ⟨P, r, hr, _, hmem, hPQ, heq⟩ := hX hEX.1 hx
    apply hEX.2
    exact mem_iUnion₂.mpr ⟨(P,r), ⟨hr, hPQ, heq⟩, hmem⟩
  have hf : volume (unitCylinder d \ spatialCore d R) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
      (measure_mono sdiff_subset)
  -- The excluded spatial layer costs at most twice dimension times unit volume times R².
  exact (ENNReal.toReal_mono hf (measure_mono_ae hsub)).trans
    (by
        -- Round product boxes are open.
        have hcore : NullMeasurableSet (spatialCore d R) volume :=
          ((isOpen_lt continuous_const continuous_time).inter
                ((isOpen_lt continuous_time continuous_const).inter
                  (((isOpen_euclideanBall 0 (1-2*R^2)).preimage continuous_position).inter
                    ((isOpen_euclideanBall 0 1).preimage continuous_velocity)))).measurableSet.nullMeasurableSet
        -- The spatial core is contained in the unit cylinder for small positive cutoff.
        have spatialCore_subset_unit : spatialCore d R ⊆ unitCylinder d := by
          intro X hX
          apply (mem_unitCylinder_iff X).mpr
          refine ⟨hX.1, hX.2.1, ?_, ?_⟩
          · simpa [mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero]
              using hX.2.2.2
          · have hp := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by nlinarith)).mp hX.2.2.1
            rw [sub_zero] at hp
            nlinarith
        rw [volume_sdiff_toReal_of_subset hcore
          (spatialCore_subset_unit)
          (volume_cylinder_pos_ne_top _ zero_lt_one).2]
        rw [spatialCore, volume_roundBox_toReal d (by norm_num) (by nlinarith)]
        have hp := one_sub_pow_lower d (by positivity : 0 ≤ 2*R^2)
          (by nlinarith)
        have hv := ENNReal.toReal_nonneg (a := volume (unitCylinder d))
        nlinarith)

/-- Real-valued form of the strict density reduction inside a finite critical union. -/
theorem cylinder_union_density_reduction {d : ℕ} {ι : Type*}
    (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) (R : ℝ)
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R)
    (E : Set (KineticPoint d)) (hE : NullMeasurableSet E volume)
    (hfinite : volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≠ ⊤)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hdensity : ∀ i ∈ t, (volume (E ∩ backwardCylinder (P i) (r i))).toReal ≤
      (1-eta)*(volume (backwardCylinder (P i) (r i))).toReal) :
    (volume (E ∩ (⋃ i ∈ t, backwardCylinder (P i) (r i)))).toReal ≤
      (1-eta/(8^(4*d+2))) *
        (volume (⋃ i ∈ t, backwardCylinder (P i) (r i))).toReal := by
  let H := ⋃ i ∈ t, backwardCylinder (P i) (r i)
  have hD : volume (H \ E) ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono sdiff_subset)
  -- A uniformly sub-full cylinder family leaves a definite fraction of its union outside E.
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) (by
        let H := ⋃ i ∈ t, backwardCylinder (P i) (r i)
        apply cylinder_family_weak_type P r t R hr hR (H \ E) (ENNReal.ofReal eta)
        intro i hi
        have hsub : backwardCylinder (P i) (r i) ⊆ H := subset_iUnion₂_of_subset i hi subset_rfl
        have heq : (H \ E) ∩ backwardCylinder (P i) (r i) =
            backwardCylinder (P i) (r i) \ E := by
          grind
        rw [heq]
        exact measure_density_defect hE (volume_cylinder_pos_ne_top (P i) (hr i hi)).2
          heta (hdensity i hi))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal heta,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ H hE)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfinite
    (measure_mono inter_subset_left)) hD, inter_comm H E] at hsum
  have hdiv : eta*(volume H).toReal/((8 : ℝ)^(4*d+2)) ≤ (volume (H \ E)).toReal :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  grind

/-- Exact-density cylinders yield a fixed proportional density reduction in their union. -/
theorem criticalUnion_density_reduction {d : ℕ} {E : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) {eta R : ℝ} (heta : 0 ≤ eta)
    (hcutoff : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal → r < R) :
    (volume (E ∩ criticalUnion E eta)).toReal ≤
      (1-eta/(8^(4*d+2)))*(volume (criticalUnion E eta)).toReal := cylinder_union_density_reduction Prod.fst Prod.snd (criticalParameters E eta) R
    (fun _ hz => hz.1)
    (fun z hz => (hcutoff z.1 z.2 hz.1 hz.2.1 (le_of_eq hz.2.2.symm)).le)
    E hE (ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
      (measure_mono (by
          intro X hX
          obtain ⟨z, hz, hmem⟩ := mem_iUnion₂.mp hX
          exact hz.2.1 hmem))) heta (fun _ hz => hz.2.2.le)

/-- Open stack interiors avoid any uncountable union of terminal faces. -/
def openForwardStack {d : ℕ} (P : KineticPoint d) (r : ℝ) (m : ℕ) :
    Set (KineticPoint d) :=
  forwardStack P r m ∩ {X | X.time < P.time+m*r^2}

/-- Finite volume of every positive-radius product box. -/
theorem volume_roundBox_ne_top (d : ℕ) (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    volume (roundBox d a b R) ≠ ⊤ := by
  rw [volume_roundBox d a b hR]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (volume_cylinder_pos_ne_top _ zero_lt_one).2

/-- Transport coordinates ordered as velocity, transported position, time. -/
def transportChart {d : ℕ} (z : Vec d × (Vec d × ℝ)) : KineticPoint d :=
  ⟨z.2.2, z.2.1+z.2.2 • z.1, z.1⟩

/-- Open forward stack interiors are open. -/
theorem isOpen_openForwardStack {d : ℕ} (P : KineticPoint d) (r : ℝ) (m : ℕ) :
    IsOpen (openForwardStack P r m) := by
  have hx : Continuous (relativePosition P) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  have heq : openForwardStack P r m =
      {X | P.time < X.time ∧ X.time < P.time+m*r^2 ∧
        X.velocity ∈ euclideanBall P.velocity r ∧
        relativePosition P X ∈ euclideanBall 0 ((m+2 : ℕ)*r^3)} := by
    ext X
    constructor
    · rintro ⟨⟨ht, _, hv, hx⟩, htop⟩
      simp_all
    · rintro ⟨ht, htop, hv, hx⟩
      exact ⟨⟨by linarith, by linarith, hv, hx⟩, htop⟩
  rw [heq]
  exact (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      (((isOpen_euclideanBall _ _).preimage continuous_velocity).inter
        ((isOpen_euclideanBall _ _).preimage hx)))

/-- Kinetic volume equals integration of time-slice volumes in transport coordinates. -/
theorem volume_transport_slices {d : ℕ} {S : Set (KineticPoint d)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ v , ∫⁻ y ,
      volume {t | transportChart (v,y,t) ∈ S} := by
  -- The transport chart is continuous.
  have hs :=
    hS.preimage ((by apply KineticPoint.continuous_mk <;> fun_prop : Continuous (@transportChart d))).measurable
  -- The full transport chart preserves kinetic volume, with Jacobian one.
  have measurePreserving_transportChart : MeasurePreserving (@transportChart d) volume volume := by
    have hshear : MeasurePreserving
        (fun z : Vec d × (Vec d × ℝ) => (z.1, z.2.2, z.2.1+z.2.2 • z.1))
        (volume.prod volume)
        (volume.prod volume) := by
      refine (MeasurePreserving.id volume).skew_product
        (g := fun (v : Vec d) (z : Vec d × ℝ) => (z.2, z.1+z.2 • v)) ?_ ?_
      · fun_prop
      · -- At fixed velocity, time-dependent position translation preserves product volume.
        exact Filter.Eventually.of_forall fun v => ((by
          have h : MeasurePreserving (fun z => (z.1, z.2+z.1 • v))
              (volume.prod volume) ((volume : Measure ℝ).prod volume) := by
            refine (MeasurePreserving.id volume).skew_product
              (g := fun t x => x+t • v) ?_ ?_
            · fun_prop
            · exact Filter.Eventually.of_forall fun t =>
                (measurePreserving_add_right volume (t • v)).map_eq
          simpa [Measure.volume_eq_prod, Function.comp_def, Prod.swap] using
            h.comp (Measure.measurePreserving_swap
              ) : MeasurePreserving (fun z : Vec d × ℝ => (z.2, z.1+z.2 • v)) volume volume)).map_eq
    have hperm : MeasurePreserving
        (fun z : Vec d × (ℝ × Vec d) => (z.2.1, z.2.2, z.1)) volume volume := by
      simpa [Measure.volume_eq_prod, Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc_apply] using
        (measurePreserving_prodAssoc volume volume
          volume).comp
          (Measure.measurePreserving_swap
            )
    have hinv : MeasurePreserving (KineticPoint.equivProd d).symm volume volume :=
      ⟨KineticPoint.measurable_equivProd_symm d, rfl⟩
    change MeasurePreserving
      (fun z : Vec d × (Vec d × ℝ) =>
        KineticPoint.mk z.2.2 (z.2.1+z.2.2 • z.1) z.1) _ _
    simpa [Measure.volume_eq_prod, Function.comp_def, KineticPoint.equivProd] using hinv.comp (hperm.comp hshear)
  rw [← (measurePreserving_transportChart).measure_preimage hS.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hs]
  apply lintegral_congr
  intro v
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_prodMk_left hs)]
  rfl

/-- Backward transport slices fit in a fixed transported position ball of radius 2r³. -/
theorem cylinder_transport_slice {d : ℕ} (P : KineticPoint d) {r : ℝ} (hr : 0 < r)
    (v y : Vec d) (t : ℝ)
    (h : transportChart (v, y, t) ∈ backwardCylinder P r) :
    t ∈ Ioo (P.time-r^2) P.time ∧ v ∈ euclideanBall P.velocity r ∧
      y ∈ euclideanBall (P.position-P.time • v) (2*r^3) := by
  refine ⟨⟨h.1, h.2.1⟩, h.2.2.1, ?_⟩
  have hv := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp h.2.2.1
  have hx := (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp h.2.2.2
  rw [sub_zero] at hx
  change vecEuclideanNorm (v-P.velocity) < r at hv
  have htime₁ : P.time-r^2 < t := h.1
  have htime₂ : t < P.time := h.2.1
  have ht : |t-P.time| < r^2 := by
    rw [abs_lt]
    constructor <;> linarith only [htime₁, htime₂]
  have heq : y-(P.position-P.time • v) = relativePosition P (transportChart (v,y,t))-
      (t-P.time) • (v-P.velocity) := by
    ext i
    simp [relativePosition, transportChart, smul_eq_mul]
    ring
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), heq]
  have hn := vecEuclideanNorm_add_le (relativePosition P (transportChart (v,y,t)))
    (-((t-P.time) • (v-P.velocity)))
  rw [vecEuclideanNorm_neg, vecEuclideanNorm_smul] at hn
  rw [sub_eq_add_neg]
  have hm := mul_le_mul ht.le hv.le (vecEuclideanNorm_nonneg _) (sq_nonneg r)
  nlinarith

/-- The delayed transport product is contained in the forward stack. -/
theorem delayed_transport_slice {d : ℕ} (P : KineticPoint d) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (v y : Vec d) (t : ℝ)
    (ht : t ∈ Ioo P.time (P.time+m*r^2))
    (hv : v ∈ euclideanBall P.velocity r)
    (hy : y ∈ euclideanBall (P.position-P.time • v) (2*r^3)) :
    transportChart (v,y,t) ∈ forwardStack P r m := by
  refine ⟨by change 0 < t-P.time; simp_all,
    by change t-P.time ≤ m*r^2; linarith only [ht.2], hv, ?_⟩
  have hyn := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by positivity)).mp hy
  have heq : relativePosition P (transportChart (v,y,t)) =
      (y-(P.position-P.time • v))+(t-P.time) • (v-P.velocity) := by
    ext i
    simp [relativePosition, transportChart, smul_eq_mul]
    ring
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero, heq]
  have hn := vecEuclideanNorm_add_le (y-(P.position-P.time • v))
    ((t-P.time) • (v-P.velocity))
  rw [vecEuclideanNorm_smul, abs_of_pos (sub_pos.mpr ht.1)] at hn
  have hm := mul_le_mul (by linarith only [ht.2] : t-P.time ≤ (m : ℝ)*r^2)
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hv).le (vecEuclideanNorm_nonneg _) (by positivity)
  push_cast
  nlinarith

/-- A bounded nonempty open order-connected real set is its open endpoint interval. -/
theorem open_ordConnected_eq_Ioo {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty)
    (hbelow : BddBelow s) (habove : BddAbove s) (hc : s.OrdConnected) :
    s = Ioo (sInf s) (sSup s) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, b, hax, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hx)
    rcases hax with ⟨hax, hxb⟩
    have ha : (a+x)/2 ∈ s := hsub ⟨by linarith, by linarith⟩
    have hb : (x+b)/2 ∈ s := hsub ⟨by linarith, by linarith⟩
    exact ⟨lt_of_le_of_lt (csInf_le hbelow ha) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup habove hb)⟩
  · intro hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hc.out ha hb ⟨hax.le, hxb.le⟩

/-- The order component of a point in an open real set is open. -/
theorem isOpen_ordConnectedComponent {U : Set ℝ} (hU : IsOpen U) (x : ℝ) :
    IsOpen (ordConnectedComponent U x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [ordConnectedComponent_eq hy]
  exact ordConnectedComponent_mem_nhds.mpr (hU.mem_nhds (ordConnectedComponent_subset hy))

/-- A bounded open real set is a countable disjoint union of nonempty open intervals.
Every nonempty open interval in the set is contained in one of these components. -/
theorem bounded_open_interval_components {U : Set ℝ} (hU : IsOpen U)
    (hbelow : BddBelow U) (habove : BddAbove U) :
    ∃ C : Set (Set ℝ), C.Countable ∧ C.PairwiseDisjoint id ∧
      (∀ s ∈ C, s.Nonempty ∧ s = Ioo (sInf s) (sSup s)) ∧
      (⋃ s ∈ C, s) = U ∧
      (∀ a b , a < b → Ioo a b ⊆ U → ∃ s ∈ C, Ioo a b ⊆ s) := by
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
  have hcount := hdisj.countable_of_nonempty_interior fun s hs => by
    change (interior s).Nonempty
    rw [(hopen s hs).interior_eq]
    exact hnonempty s hs
  refine ⟨C, hcount, hdisj, ?_, ?_, ?_⟩
  · rintro s hs
    rcases hs with ⟨x, hx, rfl⟩
    refine ⟨nonempty_ordConnectedComponent.mpr hx, ?_⟩
    exact open_ordConnected_eq_Ioo (isOpen_ordConnectedComponent hU x)
      (nonempty_ordConnectedComponent.mpr hx)
      (hbelow.mono ordConnectedComponent_subset) (habove.mono ordConnectedComponent_subset)
      inferInstance
  · ext x
    constructor
    · intro hx
      obtain ⟨s, ⟨y, _, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
      exact ordConnectedComponent_subset hx
    · intro hx
      exact mem_iUnion₂.mpr ⟨ordConnectedComponent U x, ⟨x, hx, rfl⟩,
        self_mem_ordConnectedComponent.mpr hx⟩
  · intro a b hab hsub
    let x := (a+b)/2
    have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    refine ⟨ordConnectedComponent U x, ⟨x, hsub hx, rfl⟩, ?_⟩
    exact subset_ordConnectedComponent hx hsub

/-- The backward interval lies in the left extension of any interval containing its delay. -/
theorem backwardInterval_subset_component_extension {a h m l b : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hsub : Ioo a (a+m*h) ⊆ Ioo l b) :
    Ioo (a-h) a ⊆ Ioo (l-(b-l)/m) b := by
  have hab : a < a+m*h := by nlinarith
  obtain ⟨hla, hright⟩ := (Ioo_subset_Ioo_iff hab).mp hsub
  have hlen : h ≤ (b-l)/m := (le_div_iff₀ hm).mpr (by linarith)
  grind

/-- The left extension has precisely the delayed-union length multiplier. -/
theorem volume_component_extension {l b m : ℝ} (hm : 0 < m) :
    volume (Ioo (l-(b-l)/m) b) =
      ENNReal.ofReal ((m+1)/m) * volume (Ioo l b) := by
  rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  grind

/-- A bounded forward union controls the preceding union by the sharp delay factor. -/
theorem interval_delay_of_bounded_union {ι : Type*} (a h : ι → ℝ) (I : Set ι)
    {m : ℝ} (hm : 0 < m) (hh : ∀ i ∈ I, 0 < h i)
    (hbelow : BddBelow (⋃ i ∈ I, Ioo (a i) (a i + m*h i)))
    (habove : BddAbove (⋃ i ∈ I, Ioo (a i) (a i + m*h i))) :
    volume (⋃ i ∈ I, Ioo (a i-h i) (a i)) ≤
      ENNReal.ofReal ((m+1)/m) * volume (⋃ i ∈ I, Ioo (a i) (a i+m*h i)) := by
  let U := ⋃ i ∈ I, Ioo (a i) (a i+m*h i)
  obtain ⟨C, hcount, hdisj, hcomp, hcover, hcontains⟩ :=
    bounded_open_interval_components (isOpen_biUnion fun _ _ => isOpen_Ioo) hbelow habove
  let ext := fun s => Ioo (sInf s-(sSup s-sInf s)/m) (sSup s)
  have hback : (⋃ i ∈ I, Ioo (a i-h i) (a i)) ⊆ ⋃ s ∈ C, ext s := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨s, hs, hIs⟩ := hcontains (a i) (a i+m*h i) (by nlinarith only [hm, hh i hi])
      (subset_iUnion₂_of_subset i hi Subset.rfl)
    exact mem_iUnion₂.mpr ⟨s, hs, (backwardInterval_subset_component_extension (hh i hi) hm
      (hIs.trans (subset_of_eq (hcomp s hs).2))) hxi⟩
  have hvol : ∀ s ∈ C, volume (ext s) = ENNReal.ofReal ((m+1)/m) * volume s := by
    intro s hs
    rw [volume_component_extension hm, ← (hcomp s hs).2]
  have hmeas : ∀ s ∈ C, MeasurableSet s := by
    intro s hs
    rw [(hcomp s hs).2]
    exact measurableSet_Ioo
  calc
    volume (⋃ i ∈ I, Ioo (a i-h i) (a i)) ≤ volume (⋃ s ∈ C, ext s) :=
      measure_mono hback
    _ ≤ _ := measure_biUnion_le volume hcount ext
    _ = _ :=
      tsum_congr fun s => hvol s s.2
    _ = _ :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((m+1)/m) * volume U := by
      have hsum := measure_biUnion (μ := volume) hcount hdisj hmeas
      simp at hsum
      grind

end KineticAleksandrovChallenge

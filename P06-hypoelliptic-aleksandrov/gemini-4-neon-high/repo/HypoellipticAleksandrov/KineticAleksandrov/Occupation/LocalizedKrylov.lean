module

public import HypoellipticAleksandrov.Parabolic.KrylovCylinder
public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.ResidualNorm
public import HypoellipticAleksandrov.Parabolic.TimeReversal
public import HypoellipticAleksandrov.Parabolic.ScalingMeasure
public import HypoellipticAleksandrov.Measure.TimeVelocity
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import HypoellipticAleksandrov.KineticAleksandrov.ClassicalInputs
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletComparison
public import HypoellipticAleksandrov.Parabolic.AffineScalarCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE
open Filter HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped Topology

section
variable {d : ℕ}

/-- The reflect-and-rescale map `(t, y) ↦ (1 - R² t, v_* + R y)`. -/
def reflectScale (R : ℝ) (vStar : Vec d) (z : TimeVelocity d) : TimeVelocity d :=
  (1 - R ^ 2 * z.1, vStar + R • z.2)

/-- The reflect-and-rescale map is the time reflection of a parabolic affine map. -/
theorem reflectScale_eq (R : ℝ) (vStar : Vec d) :
    reflectScale R vStar = timeReflection ∘ parabolicAffine 0 vStar R := by
  funext z
  simp only [reflectScale, Function.comp_apply, timeReflection, parabolicAffine, zero_add]

/-- The reflect-and-rescale map is continuous. -/
theorem continuous_reflectScale (R : ℝ) (vStar : Vec d) :
    Continuous (reflectScale R vStar) := by
  unfold reflectScale
  fun_prop

/-- Reflection reverses the scalar time derivative. -/
theorem scalarTimeDerivative_timeReflectedScalar (V : TimeVelocity d → ℝ)
    (z : TimeVelocity d) :
    scalarTimeDerivative (timeReflectedScalar V) z =
      -scalarTimeDerivative V (timeReflection z) := by
  unfold scalarTimeDerivative timeReflectedScalar timeReflection
  exact deriv_comp_const_sub (f := fun r : ℝ => V (r, z.2)) (a := 1) (x := z.1)

/-- Reflection preserves the scalar spatial gradient. -/
theorem scalarSpatialGradient_timeReflectedScalar (V : TimeVelocity d → ℝ)
    (z : TimeVelocity d) :
    scalarSpatialGradient (timeReflectedScalar V) z =
      scalarSpatialGradient V (timeReflection z) :=
  rfl

/-- Reflection preserves the scalar spatial Hessian. -/
theorem scalarSpatialHessian_timeReflectedScalar (V : TimeVelocity d → ℝ)
    (z : TimeVelocity d) :
    scalarSpatialHessian (timeReflectedScalar V) z =
      scalarSpatialHessian V (timeReflection z) :=
  rfl

/-- Scalar `C^{1,2}` regularity transfers through the time reflection. -/
theorem isScalarC12On_timeReflectedScalar {V : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)}
    (hV : IsScalarC12On V D) :
    IsScalarC12On (timeReflectedScalar V) (timeReflection ⁻¹' D) := by
  have hm : MapsTo (timeReflection (d := d)) (timeReflection ⁻¹' D) D := fun _ hz => hz
  have hc : ContinuousOn (timeReflection (d := d)) (timeReflection ⁻¹' D) :=
    continuous_timeReflection.continuousOn
  refine ⟨hV.continuousOn.comp hc hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 := hV.timeSlice_differentiableAt (z := timeReflection z) hz
    have h2 : DifferentiableAt ℝ (fun r : ℝ => 1 - r) z.1 := by fun_prop
    have h3 : DifferentiableAt ℝ (fun r : ℝ => V (r, z.2)) (1 - z.1) := h1
    exact h3.comp z.1 h2
  · intro z hz
    exact hV.spatialSlice_contDiffAt (z := timeReflection z) hz
  · refine ((hV.continuousOn_scalarTimeDerivative.comp hc hm).neg).congr ?_
    intro z _
    exact scalarTimeDerivative_timeReflectedScalar V z
  · exact hV.continuousOn_scalarSpatialGradient.comp hc hm
  · exact hV.continuousOn_scalarSpatialHessian.comp hc hm

private theorem gradient_affine_aux (f : Vec d → ℝ)
    (v : Vec d) (ρ : ℝ) (x : Vec d)
    (hf : DifferentiableAt ℝ f (v + ρ • x)) :
    classicalGradient (fun y => f (v + ρ • y)) x =
      ρ • classicalGradient f (v + ρ • x) := by
  have ha : HasFDerivAt (fun y : Vec d => v + ρ • y)
      (ρ • ContinuousLinearMap.id ℝ (Vec d)) x := by
    simpa only [Pi.smul_def, id_eq] using! ((hasFDerivAt_id x).const_smul ρ).const_add v
  have hc := hf.hasFDerivAt.comp x ha
  ext i
  simp only [classicalGradient, Pi.smul_apply, smul_eq_mul]
  simp only [Function.comp_def] at hc
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- The spatial gradient under a parabolic affine pullback. -/
theorem scalarSpatialGradient_parabolicAffine (u : TimeVelocity d → ℝ) (b : ℝ)
    (v : Vec d) (ρ : ℝ) (z : TimeVelocity d)
    (hu : DifferentiableAt ℝ (fun y : Vec d => u (b + ρ ^ 2 * z.1, y)) (v + ρ • z.2)) :
    scalarSpatialGradient (u ∘ parabolicAffine b v ρ) z =
      ρ • scalarSpatialGradient u (parabolicAffine b v ρ z) :=
  gradient_affine_aux (fun y => u (b + ρ ^ 2 * z.1, y)) v ρ z.2 hu

/-- `C^{1,2}` regularity and the derivative identities for `V ∘ reflectScale`. -/
theorem isScalarC12On_reflectScale {V : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)}
    (hD : IsOpen D) (hV : IsScalarC12On V D) {R : ℝ} (hR : 0 < R) (vStar : Vec d) :
    IsScalarC12On (fun z => V (reflectScale R vStar z)) (reflectScale R vStar ⁻¹' D) ∧
    ∀ z ∈ reflectScale R vStar ⁻¹' D,
      scalarTimeDerivative (fun w => V (reflectScale R vStar w)) z =
        -R ^ 2 * scalarTimeDerivative V (reflectScale R vStar z) ∧
      scalarSpatialGradient (fun w => V (reflectScale R vStar w)) z =
        R • scalarSpatialGradient V (reflectScale R vStar z) ∧
      scalarSpatialHessian (fun w => V (reflectScale R vStar w)) z =
        R ^ 2 • scalarSpatialHessian V (reflectScale R vStar z) := by
  have hD' :=
    hD.preimage continuous_timeReflection
  have hV' := isScalarC12On_timeReflectedScalar hV
  have hfun : (fun z => V (reflectScale R vStar z)) =
      timeReflectedScalar V ∘ parabolicAffine 0 vStar R := by
    funext z
    simp only [Function.comp_apply, timeReflectedScalar_apply]
    exact congrArg V (congrFun (reflectScale_eq R vStar) z)
  have hpre : parabolicAffine 0 vStar R ⁻¹' (timeReflection ⁻¹' D) =
      reflectScale R vStar ⁻¹' D := by
    rw [reflectScale_eq, Set.preimage_comp]
  obtain ⟨hC, hform⟩ := KrylovEstimate.scalarC12On_affine_pullback hD'
    (timeReflectedScalar V) hV' 0 vStar hR
  rw [hpre] at hC hform
  rw [hfun]
  refine ⟨hC, ?_⟩
  intro z hz
  have hz' : z ∈ parabolicAffine 0 vStar R ⁻¹' (timeReflection ⁻¹' D) := by
    rw [hpre]; exact hz
  have hΦ : reflectScale R vStar z = timeReflection (parabolicAffine 0 vStar R z) :=
    congrFun (reflectScale_eq R vStar) z
  obtain ⟨ht, hh⟩ := hform z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [ht, scalarTimeDerivative_timeReflectedScalar, hΦ]
    ring
  · have hslice := (hV'.spatialSlice_contDiffAt hz').differentiableAt (by norm_num)
    rw [scalarSpatialGradient_parabolicAffine _ 0 vStar R z hslice,
      scalarSpatialGradient_timeReflectedScalar, hΦ]
  · rw [hh, scalarSpatialHessian_timeReflectedScalar, hΦ]

/-- The scaled backward operator: `u_t - a : D² u = -R² (V_r + B : D² V)` at `reflectScale`. -/
theorem scaled_operator_eq {V : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)}
    (hD : IsOpen D) (hV : IsScalarC12On V D) {R : ℝ} (hR : 0 < R) (vStar : Vec d)
    (B : CoefficientField d) {z : TimeVelocity d} (hz : z ∈ reflectScale R vStar ⁻¹' D) :
    scalarTimeDerivative (fun w => V (reflectScale R vStar w)) z -
        matrixContraction (coefficientAt B (reflectScale R vStar z))
          (scalarSpatialHessian (fun w => V (reflectScale R vStar w)) z) =
      -R ^ 2 * (scalarTimeDerivative V (reflectScale R vStar z) +
        matrixContraction (coefficientAt B (reflectScale R vStar z))
          (scalarSpatialHessian V (reflectScale R vStar z))) := by
  obtain ⟨-, hform⟩ := isScalarC12On_reflectScale hD hV hR vStar
  obtain ⟨h1, -, h3⟩ := hform z hz
  rw [h1, h3, HypoellipticAleksandrov.matrixContraction_smul_right]
  ring
end

section
open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- The scaled height `h = (1 - α) / R²` of the reflected cylinder. -/
def localHeight (α R : ℝ) : ℝ := (1 - α) / R ^ 2

theorem localHeight_pos {α R : ℝ} (hα : α < 1) (hR : 0 < R) : 0 < localHeight α R :=
  div_pos (sub_pos.mpr hα) (pow_pos hR 2)

theorem localHeight_le_one {α R : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R) : localHeight α R ≤ 1 := by
  unfold localHeight
  rw [div_le_one (by positivity)]
  nlinarith

theorem mul_localHeight {α R : ℝ} (hR : 0 < R) : R ^ 2 * localHeight α R = 1 - α := by
  unfold localHeight
  field_simp

/-- A closed Euclidean ball lies in the closure of the open ball of the same radius. -/
theorem euclideanClosedBall_subset_closure_euclideanBall {x : Vec d} {R : ℝ}
    (hR : 0 < R) : euclideanClosedBall x R ⊆ closure (euclideanBall x R) := by
  intro y hy
  have hpath : Tendsto (fun t : ℝ => t • (y - x) + x) (𝓝[<] 1) (𝓝 y) := by
    have h1 : Tendsto (fun t : ℝ => t • (y - x) + x) (𝓝 1) (𝓝 ((1 : ℝ) • (y - x) + x)) :=
      ((continuous_id.smul continuous_const).add continuous_const).tendsto 1
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hpath ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  change euclideanSqDist (t • (y - x) + x) x < R ^ 2
  rw [euclideanSqDist_affine_center]
  have hy' : euclideanSqDist y x ≤ R ^ 2 := hy
  have hs : euclideanSqDist (y - x) 0 = euclideanSqDist y x := by
    simp [euclideanSqDist]
  rw [hs]
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  nlinarith [vecNormSq_nonneg (y - x), sq_nonneg t]

/-- The open Euclidean ball is bounded. -/
theorem isBounded_euclideanBall (x : Vec d) {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded (euclideanBall x R) :=
  (Metric.isBounded_ball (x := x) (r := R)).subset (euclideanBall_subset_supBall hR)

section Cylinders

variable {α R : ℝ} {vStar : Vec d}

/-- The ball part: `v_* + R y` lies in `B_R(v_*)` iff `y ∈ B_1(0)`. -/
theorem vStar_add_smul_mem_ball_iff (hR : 0 < R) (y : Vec d) :
    vStar + R • y ∈ euclideanBall vStar R ↔ y ∈ euclideanBall (0 : Vec d) 1 := by
  rw [add_comm]
  exact affine_mem_euclideanBall_iff_of_pos vStar y hR

/-- The closed-ball part of the same correspondence. -/
theorem vStar_add_smul_mem_closedBall_iff (hR : 0 < R) (y : Vec d) :
    vStar + R • y ∈ euclideanClosedBall vStar R ↔
      y ∈ euclideanClosedBall (0 : Vec d) 1 := by
  rw [add_comm]
  exact affine_mem_euclideanClosedBall_iff_of_pos vStar y hR

/-- The Krylov cylinder is exactly the preimage of the source cylinder. -/
theorem mem_krylovCylinder_iff_reflectScale (hR : 0 < R) (z : TimeVelocity d) :
    z ∈ krylovCylinder (localHeight α R) (localHeight α R) (0 : Vec d) ↔
      reflectScale R vStar z ∈ scalarParabolicOpenCylinder α 1 (euclideanBall vStar R) := by
  rcases z with ⟨t, y⟩
  rw [mem_krylovCylinder_iff]
  change _ ↔ (1 - R ^ 2 * t, vStar + R • y) ∈
    scalarParabolicOpenCylinder α 1 (euclideanBall vStar R)
  rw [mem_scalarParabolicOpenCylinder_iff, vStar_add_smul_mem_ball_iff hR,
    sub_self]
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hh : R ^ 2 * localHeight α R = 1 - α := mul_localHeight hR
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, h2⟩ <;> nlinarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, h2⟩
    · by_contra hcon
      nlinarith
    · by_contra hcon
      nlinarith

/-- The closed Krylov cylinder maps into the closed source cylinder. -/
theorem krylovClosedCylinder_subset_preimage (hR : 0 < R) :
    krylovClosedCylinder (localHeight α R) (localHeight α R) (0 : Vec d) ⊆
      reflectScale R vStar ⁻¹'
        scalarParabolicClosedCylinder α 1 (euclideanBall vStar R) := by
  rintro ⟨t, y⟩ ⟨⟨h0, h1⟩, hy⟩
  rw [sub_self] at h0
  change (1 - R ^ 2 * t, vStar + R • y) ∈
    scalarParabolicClosedCylinder α 1 (euclideanBall vStar R)
  rw [mem_scalarParabolicClosedCylinder_iff]
  have hh : R ^ 2 * localHeight α R = 1 - α := mul_localHeight hR
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  exact euclideanClosedBall_subset_closure_euclideanBall hR
    ((vStar_add_smul_mem_closedBall_iff hR y).mpr hy)

/-- The bottom and lateral Krylov faces map to the terminal and lateral faces. -/
theorem krylovParabolicBoundary_subset_preimage (hR : 0 < R) :
    krylovParabolicBoundary (localHeight α R) (localHeight α R) (0 : Vec d) ⊆
      reflectScale R vStar ⁻¹'
        (scalarParabolicTerminalFace 1 (euclideanBall vStar R) ∪
          scalarParabolicLateralFace α 1 (euclideanBall vStar R)) := by
  have hh : R ^ 2 * localHeight α R = 1 - α := mul_localHeight hR
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  rintro ⟨t, y⟩ hz
  change (1 - R ^ 2 * t, vStar + R • y) ∈
    scalarParabolicTerminalFace 1 (euclideanBall vStar R) ∪
      scalarParabolicLateralFace α 1 (euclideanBall vStar R)
  rcases hz with ⟨ht, hy⟩ | ⟨ht, hy⟩
  · have ht' : t = localHeight α R - localHeight α R := ht
    rw [sub_self] at ht'
    left
    rw [mem_scalarParabolicTerminalFace_iff]
    refine ⟨by rw [ht']; ring, ?_⟩
    exact euclideanClosedBall_subset_closure_euclideanBall hR
      ((vStar_add_smul_mem_closedBall_iff hR y).mpr hy)
  · obtain ⟨h0, h1⟩ := ht
    rw [sub_self] at h0
    right
    rw [mem_scalarParabolicLateralFace_iff]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [(isOpen_euclideanBall vStar R).frontier_eq]
    have hsph : vStar + R • y ∈ euclideanSphere vStar R := by
      change euclideanSqDist (vStar + R • y) vStar = R ^ 2
      rw [add_comm, euclideanSqDist_affine_center]
      have : euclideanSqDist y 0 = 1 ^ 2 := hy
      rw [this]
      ring
    refine ⟨euclideanClosedBall_subset_closure_euclideanBall hR (le_of_eq hsph), ?_⟩
    intro hlt
    have h1 : euclideanSqDist (vStar + R • y) vStar < R ^ 2 := hlt
    have h2 : euclideanSqDist (vStar + R • y) vStar = R ^ 2 := hsph
    exact lt_irrefl _ (h2 ▸ h1)

/-- The inverse of `reflectScale` on points of the source cylinder. -/
def reflectScaleInv (R : ℝ) (vStar : Vec d) (w : TimeVelocity d) : TimeVelocity d :=
  ((1 - w.1) / R ^ 2, R⁻¹ • (w.2 - vStar))

theorem reflectScale_reflectScaleInv (hR : 0 < R) (w : TimeVelocity d) :
    reflectScale R vStar (reflectScaleInv R vStar w) = w := by
  rcases w with ⟨r, y⟩
  apply Prod.ext
  · change 1 - R ^ 2 * ((1 - r) / R ^ 2) = r
    field_simp
    ring
  · ext i
    change vStar i + R * (R⁻¹ * (y i - vStar i)) = y i
    field_simp
    ring

/-- A point of the source cylinder is the image of a point of the Krylov cylinder. -/
theorem exists_mem_krylovCylinder (hR : 0 < R) {w : TimeVelocity d}
    (hw : w ∈ scalarParabolicOpenCylinder α 1 (euclideanBall vStar R)) :
    ∃ z ∈ krylovCylinder (localHeight α R) (localHeight α R) (0 : Vec d),
      reflectScale R vStar z = w := by
  refine ⟨reflectScaleInv R vStar w, ?_, reflectScale_reflectScaleInv hR w⟩
  rw [mem_krylovCylinder_iff_reflectScale hR (vStar := vStar) (α := α),
    reflectScale_reflectScaleInv hR]
  exact hw

theorem parabolicAffine_surjective {t₀ : ℝ} (hR : 0 < R) :
    Function.Surjective (parabolicAffine t₀ vStar R) := by
  rintro ⟨s, y⟩
  refine ⟨((s - t₀) / R ^ 2, R⁻¹ • (y - vStar)), ?_⟩
  apply Prod.ext
  · change t₀ + R ^ 2 * ((s - t₀) / R ^ 2) = s
    field_simp
    ring
  · ext i
    change vStar i + R * (R⁻¹ * (y i - vStar i)) = y i
    field_simp
    ring

/-- The image of the Krylov cylinder under the forward parabolic affine map. -/
theorem parabolicAffine_image_krylovCylinder (hR : 0 < R) :
    parabolicAffine 0 vStar R ''
        krylovCylinder (localHeight α R) (localHeight α R) (0 : Vec d) =
      timeReflection ⁻¹' scalarParabolicOpenCylinder α 1 (euclideanBall vStar R) := by
  have hpre : krylovCylinder (localHeight α R) (localHeight α R) (0 : Vec d) =
      parabolicAffine 0 vStar R ⁻¹'
        (timeReflection ⁻¹' scalarParabolicOpenCylinder α 1 (euclideanBall vStar R)) := by
    ext z
    rw [mem_krylovCylinder_iff_reflectScale hR (vStar := vStar) (α := α), reflectScale_eq]
    rfl
  rw [hpre]
  exact Set.image_preimage_eq _ (parabolicAffine_surjective hR)

end Cylinders

section Norms

variable {α R : ℝ} {vStar : Vec d}

/-- Reflection of a measurable set preserves the restricted `L^{d+1}` extended norm. -/
theorem parabolicELpNormOn_timeReflectedScalar_preimage {F : TimeVelocity d → ℝ}
    (hF : Continuous F) {S : Set (TimeVelocity d)} (hS : MeasurableSet S) :
    parabolicELpNormOn d (timeReflectedScalar F) (timeReflection ⁻¹' S) =
      parabolicELpNormOn d F S := by
  unfold parabolicELpNormOn timeReflectedScalar
  exact eLpNorm_comp_measurePreserving hF.aestronglyMeasurable
    (timeReflection_measurePreserving.restrict_preimage hS)

/-- The source cylinder is measurable. -/
theorem measurableSet_sourceCylinder (α R : ℝ) (vStar : Vec d) :
    MeasurableSet (scalarParabolicOpenCylinder α 1 (euclideanBall vStar R)) :=
  measurableSet_Ioo.prod (measurableSet_euclideanBall vStar R)

/-- The localized source `f(t, y) = R² F(1 - R² t, v_* + R y)`. -/
def localizedSource (R : ℝ) (vStar : Vec d) (F : TimeVelocity d → ℝ) :
    TimeVelocity d → ℝ :=
  fun z => R ^ 2 * F (reflectScale R vStar z)

theorem localizedSource_eq (R : ℝ) (vStar : Vec d) (F : TimeVelocity d → ℝ) :
    localizedSource R vStar F =
      fun z => R ^ 2 * timeReflectedScalar F (parabolicAffine 0 vStar R z) := by
  funext z
  unfold localizedSource
  rw [reflectScale_eq]
  rfl

/-- The extended `L^{d+1}` norm of the localized source is the rescaled source norm. -/
theorem parabolicELpNormOn_localizedSource (hR : 0 < R) {F : TimeVelocity d → ℝ}
    (hF : Continuous F) :
    parabolicELpNormOn d (localizedSource R vStar F)
        (krylovCylinder (localHeight α R) (localHeight α R) (0 : Vec d)) =
      ‖R ^ 2‖ₑ * (ENNReal.ofReal ((R ^ (d + 2))⁻¹) ^ (1 / parabolicExponent d).toReal) *
        parabolicELpNormOn d F (scalarParabolicOpenCylinder α 1 (euclideanBall vStar R)) := by
  rw [localizedSource_eq, parabolicELpNormOn_pullback_raw 0 vStar hR,
    parabolicAffine_image_krylovCylinder hR,
    parabolicELpNormOn_timeReflectedScalar_preimage hF (measurableSet_sourceCylinder α R vStar)]

/-- The real `L^{d+1}` norm of the localized source: Jacobian factor `R^(d/(d+1))`. -/
theorem parabolicLpNormOn_localizedSource (hR : 0 < R) {F : TimeVelocity d → ℝ}
    (hF : Continuous F) :
    parabolicLpNormOn d (localizedSource R vStar F)
        (krylovCylinder (localHeight α R) (localHeight α R) (0 : Vec d)) =
      R ^ ((d : ℝ) / ((d : ℝ) + 1)) *
        parabolicLpNormOn d F (scalarParabolicOpenCylinder α 1 (euclideanBall vStar R)) := by
  rw [localizedSource_eq, parabolicLpNormOn_pullback 0 vStar hR,
    parabolicAffine_image_krylovCylinder hR]
  unfold parabolicLpNormOn
  rw [parabolicELpNormOn_timeReflectedScalar_preimage hF (measurableSet_sourceCylinder α R vStar)]

/-- The localized source is in `L^{d+1}` of the Krylov cylinder when `F` is in `L^{d+1}`. -/
theorem memLp_localizedSource (hR : 0 < R) {F : TimeVelocity d → ℝ}
    (hF : Continuous F) (hFp : MemLp F (parabolicExponent d) volume) :
    MemLp (localizedSource R vStar F) (parabolicExponent d)
      (volume.restrict
        (krylovCylinder (localHeight α R) (localHeight α R) (0 : Vec d))) := by
  change parabolicELpNormOn d (localizedSource R vStar F) _ < ⊤
  rw [parabolicELpNormOn_localizedSource hR hF]
  have hfin : parabolicELpNormOn d F
      (scalarParabolicOpenCylinder α 1 (euclideanBall vStar R)) < ⊤ := by
    refine lt_of_le_of_lt ?_ hFp
    exact eLpNorm_mono_measure F Measure.restrict_le_self
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) hfin
  · exact ENNReal.coe_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

end Norms
end

section
open scoped MatrixOrder Matrix.Norms.Elementwise
variable {d : ℕ}

section Congruence

variable {V W : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)}

private theorem eventually_slice_time (hD : IsOpen D) {z : TimeVelocity d} (hz : z ∈ D) :
    ∀ᶠ r in 𝓝 z.1, (r, z.2) ∈ D := by
  have hcont : Continuous (fun r : ℝ => (r, z.2)) := by fun_prop
  exact hcont.continuousAt.preimage_mem_nhds (hD.mem_nhds hz)

private theorem eventually_slice_space (hD : IsOpen D) {z : TimeVelocity d} (hz : z ∈ D) :
    ∀ᶠ y in 𝓝 z.2, (z.1, y) ∈ D := by
  have hcont : Continuous (fun y : Vec d => (z.1, y)) := by fun_prop
  exact hcont.continuousAt.preimage_mem_nhds (hD.mem_nhds hz)

/-- Two functions agreeing on an open set have the same `C^{1,2}` jets there. -/
theorem scalarJet_eqOn_of_eqOn_open (hD : IsOpen D) (hVW : EqOn V W D) :
    EqOn (scalarTimeDerivative V) (scalarTimeDerivative W) D ∧
    EqOn (scalarSpatialGradient V) (scalarSpatialGradient W) D ∧
    EqOn (scalarSpatialHessian V) (scalarSpatialHessian W) D := by
  have hgrad : EqOn (scalarSpatialGradient V) (scalarSpatialGradient W) D := by
    intro z hz
    have hs : (fun y => V (z.1, y)) =ᶠ[𝓝 z.2] (fun y => W (z.1, y)) := by
      filter_upwards [eventually_slice_space hD hz] with y hy using hVW hy
    unfold scalarSpatialGradient classicalGradient
    ext i
    rw [hs.fderiv_eq (𝕜 := ℝ)]
  refine ⟨?_, hgrad, ?_⟩
  · intro z hz
    have ht : (fun r => V (r, z.2)) =ᶠ[𝓝 z.1] (fun r => W (r, z.2)) := by
      filter_upwards [eventually_slice_time hD hz] with r hr using hVW hr
    exact ht.deriv_eq
  · intro z hz
    have hg : (fun y => classicalGradient (fun w => V (z.1, w)) y) =ᶠ[𝓝 z.2]
        (fun y => classicalGradient (fun w => W (z.1, w)) y) := by
      filter_upwards [eventually_slice_space hD hz] with y hy using hgrad hy
    unfold scalarSpatialHessian
    ext i j
    rw [hg.fderiv_eq (𝕜 := ℝ)]

/-- `C^{1,2}` regularity on an open set is invariant under equality on that set. -/
theorem isScalarC12On_congr_open (hD : IsOpen D) (hW : IsScalarC12On W D)
    (hVW : EqOn V W D) : IsScalarC12On V D := by
  obtain ⟨ht, hg, hh⟩ := scalarJet_eqOn_of_eqOn_open hD hVW
  refine ⟨hW.continuousOn.congr hVW, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h : (fun r => V (r, z.2)) =ᶠ[𝓝 z.1] (fun r => W (r, z.2)) := by
      filter_upwards [eventually_slice_time hD hz] with r hr using hVW hr
    exact (hW.timeSlice_differentiableAt hz).congr_of_eventuallyEq h
  · intro z hz
    have h : (fun y => V (z.1, y)) =ᶠ[𝓝 z.2] (fun y => W (z.1, y)) := by
      filter_upwards [eventually_slice_space hD hz] with y hy using hVW hy
    exact (hW.spatialSlice_contDiffAt hz).congr_of_eventuallyEq h
  · exact hW.continuousOn_scalarTimeDerivative.congr ht
  · exact hW.continuousOn_scalarSpatialGradient.congr hg
  · exact hW.continuousOn_scalarSpatialHessian.congr hh

end Congruence

section Solution

variable {lam Lam : ℝ} {B : CoefficientField d} {F : TimeVelocity d → ℝ}
  {α : ℝ} {vStar : Vec d} {R : ℝ}

/-- Positive lower Loewner bound makes the coefficient positive semidefinite. -/
theorem posSemidef_of_lower_loewner (hlam : 0 < lam)
    (hlow : ∀ r v, lam • (1 : Mat d) ≤ B r v) (r : ℝ) (v : Vec d) :
    (B r v).PosSemidef := by
  have h0 : (0 : Mat d) ≤ lam • (1 : Mat d) := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul hlam.le
  exact Matrix.nonneg_iff_posSemidef.mp (h0.trans (hlow r v))

/-- Nonnegativity of the localized source solution (weak maximum principle). -/
theorem classical_solution_nonneg (hlam : 0 < lam) (hF0 : ∀ z, 0 ≤ F z)
    (hα1 : α < 1) (hR : 0 < R)
    (hsmooth : IsSmoothCoefficient B) (hlow : ∀ r v, lam • (1 : Mat d) ≤ B r v)
    {V : TimeVelocity d → ℝ}
    (hV : IsClassicalBackwardDirichletSolution α 1 (euclideanBall vStar R) B
      (fun _ _ => 0) (fun _ _ => 0) (fun r v => -F (r, v)) (fun _ => 0) (fun _ => 0) V) :
    ∀ z ∈ scalarParabolicClosedCylinder α 1 (euclideanBall vStar R), 0 ≤ V z := by
  obtain ⟨hcont, hC12, hpde, hterm, hlat⟩ := hV
  have hw := scalar_le_zero_on_closedCylinder_of_zeroOrderOperator_nonneg
    (isOpen_euclideanBall vStar R) (isBounded_euclideanBall vStar hR) hα1 B
    (fun _ _ => 0) (fun _ _ => 0) hsmooth.continuous continuous_const
    (posSemidef_of_lower_loewner hlam hlow) (fun _ _ => le_rfl)
    (fun z => -1 * V z + 0)
    ((continuousOn_const.mul hcont).add continuousOn_const)
    (IsScalarC12On.const_mul_add_const hC12 (-1) 0)
    (by
      intro z hz
      rw [scalarParabolicZeroOrderOperator_const_mul_add_const, hpde z hz]
      simpa using hF0 z)
    (by
      rintro ⟨r, y⟩ hz
      rw [mem_scalarParabolicTerminalFace_iff] at hz
      obtain ⟨rfl, hy⟩ := hz
      have h0 := hterm y hy
      show -1 * V (1, y) + 0 ≤ 0
      rw [h0]
      norm_num)
    (by
      intro z hz
      have h0 := hlat z hz
      show -1 * V z + 0 ≤ 0
      rw [h0]
      norm_num)
  intro z hz
  have := hw z hz
  linarith

end Solution
end

section
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise ENNReal
variable {d : ℕ}

/-- The reflected and rescaled solution `u(t, y) = V(1 - R² t, v_* + R y)`. -/
def localizedScaled (R : ℝ) (vStar : Vec d) (V : TimeVelocity d → ℝ) :
    TimeVelocity d → ℝ :=
  fun z => V (reflectScale R vStar z)

/-- The reflected and rescaled coefficient `a(t, y) = B(1 - R² t, v_* + R y)`. -/
def localizedCoefficient (R : ℝ) (vStar : Vec d) (B : CoefficientField d) :
    TimeVelocity d → Mat d :=
  fun z => coefficientAt B (reflectScale R vStar z)
end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

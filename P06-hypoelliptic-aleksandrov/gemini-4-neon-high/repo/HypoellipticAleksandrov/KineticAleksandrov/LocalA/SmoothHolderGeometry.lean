module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SmoothLocalStatement
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Cap
public import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Calculus
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.CovarianceBoundsTrace
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateEllipticity
public import HypoellipticAleksandrov.Parabolic.Scaling
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.TimeVelocityCorollaryGeometry
import Mathlib.Tactic
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity
import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE Real Finset
open Holder Parabolic Set

section
open Filter Scaling
open scoped Topology
section
variable {d : ℕ}

/-- Pull a physical solution back to the centered unit coordinates. -/
def kineticPullback (u : KineticPoint d → ℝ) (P₀ : KineticPoint d) (R : ℝ) :=
  u ∘ kineticAffine P₀ R

/-- The coordinate gradient of an affine slice scales by its linear factor. -/
theorem classicalGradient_affine {f : Vec d → ℝ}
    (a : Vec d) (c : ℝ) (x : Vec d)
    (hf : DifferentiableAt ℝ f (a + c • x)) :
    classicalGradient (fun y => f (a + c • y)) x =
      c • classicalGradient f (a + c • x) := by
  have hc := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c).const_add a
  have h := hf.hasFDerivAt.comp x hc
  simp only [Function.comp_def, Pi.smul_apply, id_eq] at h
  ext i
  rw [classicalGradient_apply, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  rfl

/-- Position jets acquire the cubic spatial dilation. -/
theorem kineticPullback_positionGradient {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D)
    (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d)
    (hp : kineticAffine P₀ R P ∈ D) :
    kineticPositionGradient (kineticPullback u P₀ R) P =
      R ^ 3 • kineticPositionGradient u (kineticAffine P₀ R P) := by
  let a := P₀.position + (R ^ 2 * P.time) • P₀.velocity
  have he : (fun x => kineticPullback u P₀ R ⟨P.time, x, P.velocity⟩) =
      (fun x => u ⟨P₀.time + R ^ 2 * P.time, a + R ^ 3 • x,
        P₀.velocity + R • P.velocity⟩) := by
    funext x
    simp only [kineticPullback, Function.comp_def, kineticAffine, a]
    congr 1
    abel_nf
  unfold kineticPositionGradient
  rw [he]
  have hpos : (kineticAffine P₀ R P).position = a + R ^ 3 • P.position := by
    dsimp [kineticAffine, a]
    abel_nf
  have hf := hu.positionSlice_contDiffAt hp
  rw [hpos] at hf ⊢
  exact classicalGradient_affine a (R ^ 3) P.position
    (hf.differentiableAt (by norm_num))

/-- Velocity jets acquire the linear velocity dilation. -/
theorem kineticPullback_velocityGradient {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D)
    (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d)
    (hp : kineticAffine P₀ R P ∈ D) :
    kineticVelocityGradient (kineticPullback u P₀ R) P =
      R • kineticVelocityGradient u (kineticAffine P₀ R P) := by
  unfold kineticVelocityGradient kineticPullback
  exact classicalGradient_affine P₀.velocity R P.velocity
    ((hu.velocitySlice_contDiffAt hp).differentiableAt (by norm_num))

/-- Velocity Hessians acquire the quadratic dilation. -/
theorem kineticPullback_velocityHessian {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D)
    (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d)
    (hp : kineticAffine P₀ R P ∈ D) :
    kineticVelocityHessian (kineticPullback u P₀ R) P =
      R ^ 2 • kineticVelocityHessian u (kineticAffine P₀ R P) := by
  rw [kineticVelocityHessian_eq_sliceHessian, kineticVelocityHessian_eq_sliceHessian]
  exact sliceHessian_affine (hu.velocitySlice_contDiffAt hp)

/-- Time dilation also differentiates the Galilean translation of position. -/
theorem kineticPullback_time_hasDerivAt {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hD : IsOpen D) (hu : IsKineticC112On u D)
    (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d)
    (hp : kineticAffine P₀ R P ∈ D) :
    HasDerivAt (fun t => kineticPullback u P₀ R ⟨t, P.position, P.velocity⟩)
      (R ^ 2 * (kineticTimeDerivative u (kineticAffine P₀ R P) +
        vecDot P₀.velocity (kineticPositionGradient u (kineticAffine P₀ R P))))
      P.time := by
  have he : ∀ t : ℝ, t • (R ^ 2 • P₀.velocity) =
      (R ^ 2 * t) • P₀.velocity := by
    intro t
    rw [smul_smul, mul_comm]
  have h := kinetic_moving_time_hasDerivAt hD hu P₀.time (R ^ 2)
    (P₀.position + R ^ 3 • P.position) (R ^ 2 • P₀.velocity)
    (P₀.velocity + R • P.velocity) P.time (by simpa only [he, kineticAffine] using hp)
  simp only [he] at h
  simp only [kineticPullback, Function.comp_def, kineticAffine]
  convert h using 1
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  ring

/-- The exact time jet of the normalized solution. -/
theorem kineticPullback_timeDerivative {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hD : IsOpen D) (hu : IsKineticC112On u D)
    (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d)
    (hp : kineticAffine P₀ R P ∈ D) :
    kineticTimeDerivative (kineticPullback u P₀ R) P =
      R ^ 2 * (kineticTimeDerivative u (kineticAffine P₀ R P) +
        vecDot P₀.velocity (kineticPositionGradient u (kineticAffine P₀ R P))) :=
  (kineticPullback_time_hasDerivAt hD hu P₀ R P hp).deriv
end

end

section
open Filter MeasureTheory
open scoped Topology MatrixOrder ContDiff Matrix.Norms.Elementwise
section
variable {d : ℕ}

/-- The time--velocity coefficient in the normalized physical coordinates. -/
def kineticPullbackCoefficient (A : CoefficientField d)
    (P₀ : KineticPoint d) (R : ℝ) : CoefficientField d :=
  fun t v => A (P₀.time + R ^ 2 * t) (P₀.velocity + R • v)

/-- Normalization preserves smoothness of the time--velocity coefficient. -/
theorem kineticPullbackCoefficient_smooth {A : CoefficientField d}
    (hA : IsSmoothCoefficient A) (P₀ : KineticPoint d) (R : ℝ) :
    IsSmoothCoefficient (kineticPullbackCoefficient A P₀ R) := by
  exact hA.comp (show ContDiff ℝ ∞ (fun z : TimeVelocity d =>
    (P₀.time + R ^ 2 * z.1, P₀.velocity + R • z.2)) by fun_prop)

/-- Normalization preserves the symmetry and the literal ellipticity constants. -/
theorem kineticPullbackCoefficient_bounds {A : CoefficientField d}
    {lam Lam : ℝ} (hs : IsSymmetricCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A)
    (P₀ : KineticPoint d) (R : ℝ) :
    IsSymmetricCoefficient (kineticPullbackCoefficient A P₀ R) ∧
    HasLowerEllipticity lam (kineticPullbackCoefficient A P₀ R) ∧
    HasUpperEllipticity Lam (kineticPullbackCoefficient A P₀ R) :=
  ⟨fun t v => hs (P₀.time + R ^ 2 * t) (P₀.velocity + R • v),
    fun t v => hlo (P₀.time + R ^ 2 * t) (P₀.velocity + R • v),
    fun t v => hhi (P₀.time + R ^ 2 * t) (P₀.velocity + R • v)⟩

/-- The anisotropic classical class is preserved by the moving affine pullback. -/
theorem kineticPullback_C112 {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hD : IsOpen D) (hu : IsKineticC112On u D)
    (P₀ : KineticPoint d) (R : ℝ) :
    IsKineticC112On (kineticPullback u P₀ R) (kineticAffine P₀ R ⁻¹' D) := by
  let E := kineticAffine P₀ R ⁻¹' D
  have hc := (continuous_kineticAffine P₀ R).continuousOn (s := E)
  have hmap : ∀ P ∈ E, kineticAffine P₀ R P ∈ D := fun _ h => h
  have ht := hu.continuousOn_kineticTimeDerivative.comp hc hmap
  have hx := hu.continuousOn_kineticPositionGradient.comp hc hmap
  have hv := hu.continuousOn_kineticVelocityGradient.comp hc hmap
  have hh := hu.continuousOn_kineticVelocityHessian.comp hc hmap
  refine ⟨hu.continuousOn.comp hc hmap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hp
    exact (kineticPullback_time_hasDerivAt hD hu P₀ R P hp).differentiableAt
  · intro P hp
    let a := P₀.position + (R ^ 2 * P.time) • P₀.velocity
    have hs := hu.positionSlice_contDiffAt hp
    have he : (kineticAffine P₀ R P).position = a + R ^ 3 • P.position := by
      dsimp [kineticAffine, a]
      abel_nf
    rw [he] at hs
    have h := hs.comp P.position
      (show ContDiffAt ℝ 1 (fun x : Vec d => a + R ^ 3 • x) P.position by fun_prop)
    convert h using 1
    funext x
    simp only [kineticPullback, Function.comp_def, kineticAffine, a]
    congr 1
    abel_nf
  · intro P hp
    change ContDiffAt ℝ 2
      (fun v => u ⟨P₀.time + R ^ 2 * P.time,
        (kineticAffine P₀ R P).position, P₀.velocity + R • v⟩) P.velocity
    have h := (hu.velocitySlice_contDiffAt hp).comp P.velocity
      (show ContDiffAt ℝ 2 (fun v : Vec d => P₀.velocity + R • v)
        P.velocity by fun_prop)
    exact h
  · have hdot : ContinuousOn
        (fun P => vecDot P₀.velocity (kineticPositionGradient u
          (kineticAffine P₀ R P))) E := by
      unfold vecDot
      apply continuousOn_finsetSum
      intro i _
      exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn hx)
    exact ((ht.add hdot).const_smul (R ^ 2)).congr
      (fun P hp => kineticPullback_timeDerivative hD hu P₀ R P hp)
  · exact (hx.const_smul (R ^ 3)).congr
      (fun P hp => kineticPullback_positionGradient hu P₀ R P hp)
  · exact (hv.const_smul R).congr
      (fun P hp => kineticPullback_velocityGradient hu P₀ R P hp)
  · exact (hh.const_smul (R ^ 2)).congr
      (fun P hp => kineticPullback_velocityHessian hu P₀ R P hp)

/-- The normalized operator is the original operator multiplied by the time dilation. -/
theorem kineticPullback_operator {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hD : IsOpen D) (hu : IsKineticC112On u D)
    (A : CoefficientField d) (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d)
    (hp : kineticAffine P₀ R P ∈ D) :
    backwardOperatorOfTimeVelocityCoefficient (kineticPullbackCoefficient A P₀ R)
      (kineticPullback u P₀ R) P =
    R ^ 2 * backwardOperatorOfTimeVelocityCoefficient A u (kineticAffine P₀ R P) := by
  rw [backwardOperatorOfTimeVelocityCoefficient_apply,
    kineticPullback_timeDerivative hD hu P₀ R P hp,
    kineticPullback_positionGradient hu P₀ R P hp,
    kineticPullback_velocityHessian hu P₀ R P hp,
    matrixContraction_smul_right, backwardOperatorOfTimeVelocityCoefficient_apply]
  have hd₁ : ∀ (c : ℝ) (v g : Vec d),
      vecDot v (c • g) = c * vecDot v g := by
    intro c v g
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hd₂ : ∀ (c : ℝ) (v w g : Vec d),
      vecDot (v + c • w) g = vecDot v g + c * vecDot w g := by
    intro c v w g
    simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [hd₁, kineticAffine_velocity, hd₂]
  simp only [kineticPullbackCoefficient, kineticAffine_time]
  ring

/-- The classical kinetic operator is continuous on its open solution domain. -/
theorem continuousOn_backwardOperator {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D)
    {A : CoefficientField d} (hA : IsContinuousCoefficient A) :
    ContinuousOn (backwardOperatorOfTimeVelocityCoefficient A u) D := by
  have hc : ContinuousOn (fun P : KineticPoint d => A P.time P.velocity) D :=
    hA.comp (continuous_time.prodMk continuous_velocity) |>.continuousOn
  have hg := hu.continuousOn_kineticPositionGradient
  have hh := hu.continuousOn_kineticVelocityHessian
  change ContinuousOn (fun P => kineticTimeDerivative u P +
    (∑ i, P.velocity i * kineticPositionGradient u P i) -
    (∑ i, ∑ j, A P.time P.velocity i j * kineticVelocityHessian u P i j)) D
  refine (hu.continuousOn_kineticTimeDerivative.add ?_).sub ?_
  · apply continuousOn_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_velocity).continuousOn.mul
      ((continuous_apply i).comp_continuousOn hg)
  · apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hc)).mul
      ((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hh))

/-- A continuous classical equation holding almost everywhere holds at every interior point. -/
theorem backwardEquation_pointwise {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hD : IsOpen D) (hu : IsKineticC112On u D)
    {A : CoefficientField d} (hA : IsContinuousCoefficient A)
    (he : ∀ᵐ P ∂volume.restrict D, backwardOperatorOfTimeVelocityCoefficient A u P = 0) :
    ∀ P ∈ D, backwardOperatorOfTimeVelocityCoefficient A u P = 0 :=
  Evolution.eqOn_of_ae_eq_of_continuousOn_kinetic hD
    ((continuousOn_backwardOperator hu hA).comp
      (Evolution.evolutionHomeomorph d).continuous.continuousOn (fun _ h => h))
    continuousOn_const he

/-- Normalization supplies the pointwise homogeneous equation on the unit cylinder. -/
theorem kineticPullback_normalized {u : KineticPoint d → ℝ}
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (hu : IsKineticC112On u (backwardCylinder P₀ R))
    {A : CoefficientField d} (hA : IsSmoothCoefficient A)
    (he : ∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
      backwardOperatorOfTimeVelocityCoefficient A u P = 0) :
    IsKineticC112On (kineticPullback u P₀ R)
      (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) ∧
    ∀ P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1,
      backwardOperatorOfTimeVelocityCoefficient (kineticPullbackCoefficient A P₀ R)
        (kineticPullback u P₀ R) P = 0 := by
  have hD := isOpen_backwardCylinder P₀ R hR
  have hp : ∀ P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1,
      kineticAffine P₀ R P ∈ backwardCylinder P₀ R :=
    fun P h => (kineticAffine_mem_cylinder P₀ P hR).mpr h
  have hreg := kineticPullback_C112 hD hu P₀ R
  have hreg' : IsKineticC112On (kineticPullback u P₀ R)
      (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) := by
    exact ⟨hreg.1.mono hp, fun P h => hreg.2.1 P (hp P h),
      fun P h => hreg.2.2.1 P (hp P h), fun P h => hreg.2.2.2.1 P (hp P h),
      hreg.2.2.2.2.1.mono hp, hreg.2.2.2.2.2.1.mono hp,
      hreg.2.2.2.2.2.2.1.mono hp, hreg.2.2.2.2.2.2.2.mono hp⟩
  refine ⟨hreg', ?_⟩
  intro P hP
  rw [kineticPullback_operator hD hu A P₀ R P (hp P hP),
    backwardEquation_pointwise hD hu hA.continuous he _ (hp P hP), mul_zero]
end

end

section
open MeasureTheory
section
variable {d : ℕ}

/-- A fixed-position outer parabolic slice is contained in the three-quarter cylinder. -/
theorem holder_slice_mem_inner (x : Vec d)
    (hx : x ∈ euclideanBall 0 (1 / 8 : ℝ)) (z : TimeVelocity d)
    (hz : z ∈ scalarParabolicOpenCylinder (-9 / 16) 0
      (euclideanBall 0 (3 / 4 : ℝ))) :
    (⟨z.1, x, z.2⟩ : KineticPoint d) ∈
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) (3 / 4) := by
  change (0 : ℝ) - (3 / 4) ^ 2 < z.1 ∧ z.1 < 0 ∧
    z.2 ∈ euclideanBall 0 (3 / 4) ∧
    relativePosition (⟨0, 0, 0⟩ : KineticPoint d) ⟨z.1, x, z.2⟩ ∈
      euclideanBall 0 ((3 / 4) ^ 3)
  refine ⟨by linarith only [hz.1.1], hz.1.2, hz.2, ?_⟩
  simpa only [relativePosition, sub_zero, smul_zero] using
    euclideanBall_mono (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ (3 / 4) ^ 3) hx

/-- A point in the half kinetic cylinder supplies precisely the inner slice coordinates. -/
theorem holder_half_coordinates {P : KineticPoint d}
    (hP : P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) (1 / 2)) :
    (P.time, P.velocity) ∈ scalarParabolicOpenCylinder (-1 / 4) 0
      (euclideanBall 0 (1 / 2 : ℝ)) ∧
    P.position ∈ euclideanBall 0 (1 / 8 : ℝ) := by
  rcases hP with ⟨ht, ht', hv, hx⟩
  refine ⟨⟨⟨by linarith only [ht], ht'⟩, hv⟩, ?_⟩
  simpa only [relativePosition, sub_zero, smul_zero,
    show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num] using hx

/-- Kinetic affine normalization transports every positive subradius exactly. -/
theorem kineticAffine_mem_radius (P₀ P : KineticPoint d)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    kineticAffine P₀ R P ∈ backwardCylinder P₀ (R * r) ↔
      P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) r := by
  rw [mem_backwardCylinder_iff, mem_backwardCylinder_iff]
  rw [relativePosition_kineticAffine]
  simp only [kineticAffine_time, kineticAffine_velocity,
    relativePosition, sub_zero, smul_zero]
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hR hr),
    mem_euclideanBall_iff_vecEuclideanNorm_lt hr,
    mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos (mul_pos hR hr) 3),
    mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)]
  simp only [add_sub_cancel_left, sub_zero, vecEuclideanNorm_smul,
    abs_of_pos hR, abs_of_pos (pow_pos hR 3), mul_pow]
  have hR2 := pow_pos hR 2
  have hR3 := pow_pos hR 3
  constructor
  · rintro ⟨ha, hb, hv, hx⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [ha, hb, hv, hx, hR, hR2, hR3]
  · rintro ⟨ha, hb, hv, hx⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [ha, hb, hv, hx, hR, hR2, hR3]

/-- Pullback leaves the oscillation unchanged on corresponding full cylinders. -/
theorem oscillationOn_kineticPullback (u : KineticPoint d → ℝ)
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R) :
    oscillationOn (kineticPullback u P₀ R)
      (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) =
      oscillationOn u (backwardCylinder P₀ R) := by
  have he : kineticPullback u P₀ R ''
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 =
      u '' backwardCylinder P₀ R := by
    simp only [kineticPullback, Function.comp_def]
    rw [← image_image u (kineticAffine P₀ R),
      kineticAffine_image_unitCylinder P₀ hR]
  simp only [oscillationOn, he]

/-- Continuity on the closed outer cylinder is preserved under normalization. -/
theorem continuousOn_kineticPullback_closure {u : KineticPoint d → ℝ}
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closure (backwardCylinder P₀ R))) :
    ContinuousOn (kineticPullback u P₀ R)
      (closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)) := by
  apply hu.comp (continuous_kineticAffine P₀ R).continuousOn
  intro P hP
  rw [← kineticAffine_image_closedUnitCylinder P₀ hR]
  exact mem_image_of_mem _ hP

/-- Kinetic increments scale by one power of the physical radius. -/
theorem kineticIncrement_kineticAffine (P₀ P Q : KineticPoint d)
    {R : ℝ} (hR : 0 < R) :
    kineticIncrement P₀ (kineticAffine P₀ R P) (kineticAffine P₀ R Q) / R =
      kineticIncrement (⟨0, 0, 0⟩ : KineticPoint d) P Q := by
  have ht : (kineticAffine P₀ R P).time - (kineticAffine P₀ R Q).time =
      R ^ 2 * (P.time - Q.time) := by simp only [kineticAffine_time]; ring
  have hv : (kineticAffine P₀ R P).velocity - (kineticAffine P₀ R Q).velocity =
      R • (P.velocity - Q.velocity) := by simp only [kineticAffine_velocity]; module
  have hx : (kineticAffine P₀ R P).position - (kineticAffine P₀ R Q).position -
      ((kineticAffine P₀ R P).time - (kineticAffine P₀ R Q).time) • P₀.velocity =
      R ^ 3 • (P.position - Q.position) := by
    simp only [kineticAffine_position, ht]
    module
  have hp2 : (R ^ 2) ^ (1 / 2 : ℝ) = R := by
    rw [← rpow_natCast_mul hR.le]
    norm_num
  have hp3 : (R ^ 3) ^ (1 / 3 : ℝ) = R := by
    rw [← rpow_natCast_mul hR.le]
    norm_num
  simp only [kineticIncrement]
  rw [hx, ht, hv]
  simp only [abs_mul, abs_of_pos (pow_pos hR 2),
    vecEuclideanNorm_smul, abs_of_pos hR, abs_of_pos (pow_pos hR 3),
    mul_rpow (pow_nonneg hR.le 2) (abs_nonneg (P.time - Q.time)),
    mul_rpow (pow_nonneg hR.le 3) (vecEuclideanNorm_nonneg _),
    hp2, hp3, smul_zero, sub_zero]
  field_simp
end

end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA

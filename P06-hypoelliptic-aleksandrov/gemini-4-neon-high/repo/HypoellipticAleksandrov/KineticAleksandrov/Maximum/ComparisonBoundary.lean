module

public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open Set

variable {d : ℕ}

section
open HypoellipticAleksandrov.Parabolic
section
variable {d : ℕ}

/-- The terminal-time affine function has unit time derivative and zero spatial derivatives. -/
theorem comparison_time_sub_formulas (T : ℝ) (P : KineticPoint d) :
    kineticTimeDerivative (fun Q : KineticPoint d => Q.time - T) P = 1 ∧
    kineticPositionGradient (fun Q : KineticPoint d => Q.time - T) P = 0 ∧
    kineticVelocityGradient (fun Q : KineticPoint d => Q.time - T) P = 0 ∧
    kineticVelocityHessian (fun Q : KineticPoint d => Q.time - T) P = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [kineticTimeDerivative]
    simp
  · ext i
    simp [kineticPositionGradient, classicalGradient]
  · ext i
    simp [kineticVelocityGradient, classicalGradient]
  · have hg : (fun v : Vec d =>
        classicalGradient (fun _ : Vec d => P.time - T) v) = fun _ => 0 := by
      funext v
      ext i
      simp [classicalGradient]
    unfold kineticVelocityHessian
    rw [hg]
    ext i j
    simp

/-- The time-affine function is in the source classical class on every set. -/
theorem comparison_regular_time_sub (T : ℝ) (D : Set (KineticPoint d)) :
    IsKineticC112On (fun Q : KineticPoint d => Q.time - T) D := by
  refine ⟨(continuous_time.sub continuous_const).continuousOn,
    fun _ _ => differentiableAt_id.sub_const T,
    fun P _ => (show ContDiffAt ℝ 1 (fun _ : Vec d => P.time - T) P.position from
      contDiffAt_const),
    fun P _ => (show ContDiffAt ℝ 2 (fun _ : Vec d => P.time - T) P.velocity from
      contDiffAt_const),?_,?_,?_,?_⟩
  · have h : kineticTimeDerivative (fun Q : KineticPoint d => Q.time - T) =
        fun _ => 1 := funext fun P => (comparison_time_sub_formulas T P).1
    rw [h]
    exact continuousOn_const
  · have h : kineticPositionGradient (fun Q : KineticPoint d => Q.time - T) =
        fun _ => 0 := funext fun P => (comparison_time_sub_formulas T P).2.1
    rw [h]
    exact continuousOn_const
  · have h : kineticVelocityGradient (fun Q : KineticPoint d => Q.time - T) =
        fun _ => 0 := funext fun P => (comparison_time_sub_formulas T P).2.2.1
    rw [h]
    exact continuousOn_const
  · have h : kineticVelocityHessian (fun Q : KineticPoint d => Q.time - T) =
        fun _ => 0 := funext fun P => (comparison_time_sub_formulas T P).2.2.2
    rw [h]
    exact continuousOn_const

/-- The forward operator of the terminal-time affine function equals one. -/
theorem comparison_forwardOperator_time_sub
    (A : FullKineticCoefficient d) (T : ℝ) (P : KineticPoint d) :
    forwardKineticOperator A (fun Q : KineticPoint d => Q.time - T) P = 1 := by
  obtain ⟨ht,hx,_,hv⟩ := comparison_time_sub_formulas T P
  rw [forwardKineticOperator_apply,ht,hx,hv]
  simp [vecDot, matrixContraction]

/-- The exact source tilt preserves regularity and is a strict subsolution at positive points. -/
theorem comparison_strictification
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (A : FullKineticCoefficient d) (u : KineticPoint d → ℝ)
    (hu : IsKineticC112On u (forwardCylinder Z₀ R hR))
    (hsub : ∀ P ∈ forwardCylinder Z₀ R hR, 0 < u P →
      0 ≤ forwardKineticOperator A u P) (ε : ℝ) (hε : 0 < ε) :
    let w := fun P : KineticPoint d => u P + ε * (P.time - Z₀.time - R ^ 2)
    (∀ P ∈ closure (forwardCylinder Z₀ R hR), w P ≤ u P) ∧
      IsKineticC112On w (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR, 0 < w P →
        ε ≤ forwardKineticOperator A w P) := by
  let T := Z₀.time + R ^ 2
  simp only [sub_sub]
  have ht := comparison_regular_time_sub (d := d) T (forwardCylinder Z₀ R hR)
  have hle : ∀ P ∈ closure (forwardCylinder Z₀ R hR),
      u P + ε * (P.time - T) ≤ u P := by
    intro P hP
    have hp := (closure_forwardCylinder_bounds Z₀ R hR hP).1.2
    change P.time ≤ T at hp
    have hm := mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr hp)
    linarith only [hm]
  refine ⟨hle,comparison_regular_add hu (comparison_regular_const_mul ht ε),?_⟩
  intro P hP hpos
  rw [comparison_forwardOperator_add hu (comparison_regular_const_mul ht ε) A hP,
    comparison_forwardOperator_const_mul ht ε A hP,comparison_forwardOperator_time_sub,mul_one]
  have hup := lt_of_lt_of_le hpos (hle P (subset_closure hP))
  have hs := hsub P hP hup
  linarith only [hs]
end

end

section
variable {d : ℕ}

/-- Applying an involutive reflection twice to a set gives the same set. -/
theorem kineticReflection_image_image (S : Set (KineticPoint d)) :
    kineticReflection '' (kineticReflection '' S) = S := by
  rw [image_image]
  have he : (fun x : KineticPoint d => kineticReflection (kineticReflection x)) = id :=
    funext kineticReflection_involutive
  rw [he, image_id]

/-- Closure commutes with the reflection homeomorphism. -/
theorem kineticReflection_image_closure (S : Set (KineticPoint d)) :
    kineticReflection '' closure S = closure (kineticReflection '' S) :=
  (kineticReflectionHomeomorph d).image_closure S

/-- The inverse reflection maps forward cylinders onto backward cylinders. -/
theorem kineticReflection_image_forwardCylinder
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    kineticReflection '' forwardCylinder Z₀ R hR =
      backwardCylinder (kineticReflection Z₀) R := by
  have h := congrArg (fun S => kineticReflection '' S)
    (kineticReflection_image_backwardCylinder (kineticReflection Z₀) R hR)
  rw [kineticReflection_image_image, kineticReflection_involutive Z₀] at h
  exact h.symm

/-- The inverse reflection maps exit boundaries onto kinetic boundaries. -/
theorem kineticReflection_image_exitBoundary
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    kineticReflection '' exitBoundary Z₀ R hR = kineticBoundary (kineticReflection Z₀) R := by
  have h := congrArg (fun S => kineticReflection '' S)
    (kineticReflection_image_kineticBoundary (kineticReflection Z₀) R hR)
  rw [kineticReflection_image_image, kineticReflection_involutive Z₀] at h
  exact h.symm

/-- Inner boundary identification uses no arbitrary positive-radius witness. -/
theorem innerExitBoundary_eq_exitBoundary
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    ∃ hr : 0 < innerRatio R hR δ hδ0 hδlt * R,
      innerExitBoundary Z₀ R hR δ hδ0 hδlt =
        exitBoundary (innerCentre Z₀ δ) (innerRatio R hR δ hδ0 hδlt * R) hr := by
  obtain ⟨hr,heq⟩ := innerCylinder_eq_forwardCylinder Z₀ R hR δ hδ0 hδlt
  have hs := (innerRatio_spec R hR δ hδ0 hδlt).2.2
  refine ⟨hr,?_⟩
  ext P
  rw [mem_innerExitBoundary_iff, mem_exitBoundary_iff]
  rw [heq,
    (innerCentre_relative Z₀ P δ).1, (innerCentre_relative Z₀ P δ).2]
  have ht : (innerCentre Z₀ δ).time + (innerRatio R hR δ hδ0 hδlt * R)^2 =
      Z₀.time+R^2-δ := by simp only [innerCentre,mul_pow]; linarith
  rw [ht]
  simp [euclideanSphere, euclideanSqDist, relativeVelocity, innerCentre, mul_pow]

private theorem reflected_innerCentre (P₀ : KineticPoint d) (δ : ℝ) :
    kineticReflection (innerCentre (kineticReflection P₀) δ) =
      ⟨P₀.time-δ,P₀.position-δ • P₀.velocity,P₀.velocity⟩ := by
  ext i <;> simp [kineticReflection,innerCentre] <;> ring

/-- Reflection identifies the inner cylinder with a genuine backward cylinder. -/
theorem kineticReflection_image_innerCylinder
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    kineticReflection '' innerCylinder (kineticReflection P₀) R hR δ hδ0 hδlt =
      backwardCylinder
        ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩
        (innerRatio R hR δ hδ0 hδlt * R) := by
  obtain ⟨hr,h⟩ := innerCylinder_eq_forwardCylinder (kineticReflection P₀) R hR δ hδ0 hδlt
  rw [h,kineticReflection_image_forwardCylinder,reflected_innerCentre]

/-- Reflection of the inner exit boundary is the shifted backward kinetic boundary. -/
theorem kineticReflection_image_innerExitBoundary
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    kineticReflection '' innerExitBoundary (kineticReflection P₀) R hR δ hδ0 hδlt =
      kineticBoundary
        ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩
        (innerRatio R hR δ hδ0 hδlt * R) := by
  obtain ⟨hr,h⟩ := innerExitBoundary_eq_exitBoundary (kineticReflection P₀) R hR δ hδ0 hδlt
  rw [h,kineticReflection_image_exitBoundary,reflected_innerCentre]

/-- Reflected inner closures lie in the original backward open cylinder. -/
theorem closure_reflected_innerCylinder_subset
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    closure (kineticReflection ''
      innerCylinder (kineticReflection P₀) R hR δ hδ0 hδlt) ⊆ backwardCylinder P₀ R := by
  rw [← kineticReflection_image_closure]
  calc
    kineticReflection '' closure (innerCylinder (kineticReflection P₀) R hR δ hδ0 hδlt) ⊆
        kineticReflection '' forwardCylinder (kineticReflection P₀) R hR :=
      image_mono (closure_innerCylinder_subset _ R hR δ hδ0 hδlt)
    _ = backwardCylinder P₀ R := by
      rw [kineticReflection_image_forwardCylinder,kineticReflection_involutive P₀]

/-- Reflected inner closures are compact in the same topology. -/
theorem isCompact_closure_reflected_innerCylinder
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    IsCompact (closure (kineticReflection ''
      innerCylinder (kineticReflection P₀) R hR δ hδ0 hδlt)) := by
  rw [← kineticReflection_image_closure]
  exact (isCompact_closure_innerCylinder _ R hR δ hδ0 hδlt).image
    (continuous_kineticReflection d)

/-- The retraction has exactly the source formula on relative coordinates. -/
theorem innerRetraction_relative (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    let ρ := innerRatio R hR δ hδ0 hδlt
    let Q := innerRetraction Z₀ R hR δ hδ0 hδlt P
    Q.time = Z₀.time + δ + ρ ^ 2 * (P.time - Z₀.time) ∧
      relativePosition Z₀ Q = ρ ^ 3 • relativePosition Z₀ P ∧
      relativeVelocity Z₀ Q = ρ • relativeVelocity Z₀ P := by
  refine ⟨rfl,?_,?_⟩
  · ext i
    simp [relativePosition, innerRetraction]
    ring
  · ext i
    simp [relativeVelocity, innerRetraction]

/-- The affine inner map as a homeomorphism, with an explicit positive-scaling inverse. -/
def innerRetractionHomeomorph (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : KineticPoint d ≃ₜ KineticPoint d :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  let hρ := (innerRatio_spec R hR δ hδ0 hδlt).1.ne'
  let ht := ((Homeomorph.subRight Z₀.time).trans
    (Homeomorph.mulLeft₀ (ρ^2) (pow_ne_zero 2 hρ))).trans
      (Homeomorph.addLeft (Z₀.time+δ))
  let hx := Homeomorph.smulOfNeZero (ρ^3) (pow_ne_zero 3 hρ) (α := Vec d)
  let hv := Homeomorph.smulOfNeZero ρ hρ (α := Vec d)
  ((relativeHomeomorph Z₀).trans (ht.prodCongr (hx.prodCongr hv))).trans
    (relativeHomeomorph Z₀).symm

private theorem smul_ball_iff (x : Vec d) (a r : ℝ) (ha : 0 < a) :
    a • x ∈ euclideanBall 0 (a*r) ↔ x ∈ euclideanBall 0 r := by
  change vecNormSq (a • x - 0) < (a*r)^2 ↔ vecNormSq (x-0) < r^2
  simp only [sub_zero, vecNormSq_smul, mul_pow]
  exact mul_lt_mul_iff_right₀ (sq_pos_of_pos ha)

private theorem smul_sphere_iff (x : Vec d) (a r : ℝ) (ha : 0 < a) :
    a • x ∈ euclideanSphere 0 (a*r) ↔ x ∈ euclideanSphere 0 r := by
  change vecNormSq (a • x - 0) = (a*r)^2 ↔ vecNormSq (x-0) = r^2
  simp only [sub_zero, vecNormSq_smul, mul_pow]
  constructor
  · exact mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos ha))
  · intro h
    rw [h]

private theorem retraction_mem_inner_iff
    (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    innerRetraction Z₀ R hR δ hδ0 hδlt P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt ↔
      P ∈ forwardCylinder Z₀ R hR := by
  obtain ⟨hρ,_,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
  dsimp only at hr
  rw [mem_innerCylinder_iff, mem_forwardCylinder_iff, hr.1, hr.2.1, hr.2.2,
    smul_ball_iff _ _ _ hρ, smul_ball_iff _ _ _ (pow_pos hρ 3)]
  have hv : relativeVelocity Z₀ P ∈ euclideanBall 0 R ↔
      P.velocity ∈ euclideanBall Z₀.velocity R := by
    simp [relativeVelocity, euclideanBall, euclideanSqDist]
  rw [hv]
  constructor <;> rintro ⟨h1,h2,hv,hx⟩ <;> refine ⟨?_,?_,hv,hx⟩ <;>
    nlinarith [sq_pos_of_pos hρ]

/-- Retraction maps the original open cylinder onto the explicit inner cylinder. -/
theorem innerRetraction_image_forwardCylinder
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    innerRetraction Z₀ R hR δ hδ0 hδlt '' forwardCylinder Z₀ R hR =
      innerCylinder Z₀ R hR δ hδ0 hδlt := by
  ext P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact (retraction_mem_inner_iff Z₀ Q R hR δ hδ0 hδlt).2 hQ
  · intro hP
    let e := innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt
    refine ⟨e.symm P,?_,e.apply_symm_apply P⟩
    apply (retraction_mem_inner_iff Z₀ (e.symm P) R hR δ hδ0 hδlt).1
    change e (e.symm P) ∈ innerCylinder Z₀ R hR δ hδ0 hδlt
    simpa only [e.apply_symm_apply] using hP

/-- Retraction is onto on the closures. -/
theorem innerRetraction_image_closure
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    innerRetraction Z₀ R hR δ hδ0 hδlt '' closure (forwardCylinder Z₀ R hR) =
      closure (innerCylinder Z₀ R hR δ hδ0 hδlt) := by
  rw [← innerRetraction_image_forwardCylinder Z₀ R hR δ hδ0 hδlt]
  exact (innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt).image_closure _

private theorem retraction_dot
    (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    vecDot (relativeVelocity Z₀ (innerRetraction Z₀ R hR δ hδ0 hδlt P))
        (relativePosition Z₀ (innerRetraction Z₀ R hR δ hδ0 hδlt P)) =
      (innerRatio R hR δ hδ0 hδlt)^4 *
        vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P) := by
  have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
  dsimp only at hr
  rw [hr.2.1,hr.2.2]
  unfold vecDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

private theorem retraction_mem_exit_iff
    (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    innerRetraction Z₀ R hR δ hδ0 hδlt P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt ↔
      P ∈ exitBoundary Z₀ R hR := by
  obtain ⟨hρ,_,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
  dsimp only at hr
  rw [mem_innerExitBoundary_iff,mem_exitBoundary_iff]
  dsimp only
  rw [← innerRetraction_image_closure Z₀ R hR δ hδ0 hδlt]
  have hi : innerRetraction Z₀ R hR δ hδ0 hδlt P ∈
      innerRetraction Z₀ R hR δ hδ0 hδlt '' closure (forwardCylinder Z₀ R hR) ↔
      P ∈ closure (forwardCylinder Z₀ R hR) :=
    (innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt).injective.mem_set_image
  rw [hi,hr.1,hr.2.1,hr.2.2,smul_sphere_iff _ _ _ hρ,
    smul_sphere_iff _ _ _ (pow_pos hρ 3)]
  have ht : Z₀.time+δ+(innerRatio R hR δ hδ0 hδlt)^2*(P.time-Z₀.time) =
      Z₀.time+R^2-δ ↔ P.time = Z₀.time+R^2 := by
    constructor <;> intro h <;> nlinarith [sq_pos_of_pos hρ]
  have hv : relativeVelocity Z₀ P ∈ euclideanSphere 0 R ↔
      P.velocity ∈ euclideanSphere Z₀.velocity R := by
    simp [relativeVelocity,euclideanSphere,euclideanSqDist]
  rw [ht,hv]
  have hd := retraction_dot Z₀ P R hR δ hδ0 hδlt
  rw [hr.2.1,hr.2.2] at hd
  rw [hd, mul_nonneg_iff_of_pos_left (pow_pos hρ 4)]

/-- Retraction is onto on the exit boundaries, including grazing points. -/
theorem innerRetraction_image_exitBoundary
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    innerRetraction Z₀ R hR δ hδ0 hδlt '' exitBoundary Z₀ R hR =
      innerExitBoundary Z₀ R hR δ hδ0 hδlt := by
  ext P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact (retraction_mem_exit_iff Z₀ Q R hR δ hδ0 hδlt).2 hQ
  · intro hP
    let e := innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt
    refine ⟨e.symm P,?_,e.apply_symm_apply P⟩
    apply (retraction_mem_exit_iff Z₀ (e.symm P) R hR δ hδ0 hδlt).1
    change e (e.symm P) ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt
    simpa only [e.apply_symm_apply] using hP

end

section
open Filter
/-- Exact epsilon formulation of uniform convergence on the original closure. -/
theorem innerRetraction_uniformly_to_identity
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2), δ < η →
        ∀ P ∈ closure (forwardCylinder Z₀ R hR),
          dist (innerRetraction Z₀ R hR δ hδ0 hδlt P) P < ε := by
  let f : ℝ → KineticPoint d → KineticPoint d := fun δ P =>
    let ρ := sqrt (1 - 2 * δ / R ^ 2)
    let s := Z₀.time + δ + ρ ^ 2 * (P.time - Z₀.time)
    ⟨s, Z₀.position + (s - Z₀.time) • Z₀.velocity + ρ ^ 3 • relativePosition Z₀ P,
      Z₀.velocity + ρ • relativeVelocity Z₀ P⟩
  have hc : Continuous (Function.uncurry f) := by
    have ht : Continuous (fun q : ℝ × KineticPoint d => q.2.time) :=
      continuous_time.comp continuous_snd
    have hx : Continuous (fun q : ℝ × KineticPoint d => q.2.position) :=
      continuous_position.comp continuous_snd
    have hv : Continuous (fun q : ℝ × KineticPoint d => q.2.velocity) :=
      continuous_velocity.comp continuous_snd
    have hρ : Continuous (fun q : ℝ × KineticPoint d =>
        sqrt (1 - 2 * q.1 / R^2)) :=
      continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.mul continuous_fst).div_const _))
    have hs : Continuous (fun q : ℝ × KineticPoint d => Z₀.time + q.1 +
        (sqrt (1 - 2 * q.1 / R^2))^2 * (q.2.time - Z₀.time)) :=
      (continuous_const.add continuous_fst).add
      ((hρ.pow 2).mul (ht.sub continuous_const))
    exact KineticPoint.continuous_mk hs
      ((continuous_const.add ((hs.sub continuous_const).smul continuous_const)).add
        ((hρ.pow 3).smul ((hx.sub continuous_const).sub
          ((ht.sub continuous_const).smul continuous_const))))
      (continuous_const.add (hρ.smul (hv.sub continuous_const)))
  have h0 : ∀ P, f 0 P = P := by
    intro P
    ext i <;> simp [f, relativePosition, relativeVelocity] <;> ring
  intro ε hε
  obtain ⟨v,hv,he⟩ := (isCompact_closure_forwardCylinder Z₀ R hR).mem_uniformity_of_prod
    (s := univ) (q := (0 : ℝ)) hc.continuousOn (mem_univ 0)
    (Metric.dist_mem_uniformity hε)
  have hv' : v ∈ nhds (0 : ℝ) := by simpa only [nhdsWithin_univ] using hv
  obtain ⟨η,hη,hηv⟩ := Metric.mem_nhds_iff.mp hv'
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη P hP
  have hdv := hηv (show δ ∈ Metric.ball 0 η by simpa [dist_eq,abs_of_pos hδ0])
  have he' := he δ hdv P hP
  change dist (f δ P) (f 0 P) < ε at he'
  rw [h0] at he'
  exact he'
end

section
variable {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)

private theorem reflection_closure_backward :
    kineticReflection '' closure (backwardCylinder P₀ R) =
      closure (forwardCylinder (kineticReflection P₀) R hR) := by
  rw [kineticReflection_image_closure,
    kineticReflection_image_backwardCylinder]

/-- Reflected retraction maps the original closure onto the inner backward closure. -/
theorem reflectedInnerRetraction_image_closure
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    reflectedInnerRetraction P₀ R hR δ hδ0 hδlt '' closure (backwardCylinder P₀ R) =
      closure (backwardCylinder
        ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩
        (innerRatio R hR δ hδ0 hδlt * R)) := by
  change (kineticReflection ∘ (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt ∘
    kineticReflection)) '' _ = _
  simp only [Function.comp_def]
  rw [← image_image kineticReflection
    (fun P => innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt
      (kineticReflection P)),
    ← image_image (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt)
      kineticReflection, reflection_closure_backward P₀ R hR,
    innerRetraction_image_closure,kineticReflection_image_closure,
    kineticReflection_image_innerCylinder]

/-- Reflected retraction is onto the inner kinetic boundary used by Borel passage. -/
theorem reflectedInnerRetraction_image_kineticBoundary
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    reflectedInnerRetraction P₀ R hR δ hδ0 hδlt '' kineticBoundary P₀ R =
      kineticBoundary
        ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩
        (innerRatio R hR δ hδ0 hδlt * R) := by
  change (kineticReflection ∘ (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt ∘
    kineticReflection)) '' _ = _
  simp only [Function.comp_def]
  rw [← image_image kineticReflection
    (fun P => innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt
      (kineticReflection P)),
    ← image_image (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt)
      kineticReflection, kineticReflection_image_kineticBoundary P₀ R hR,
    innerRetraction_image_exitBoundary,kineticReflection_image_innerExitBoundary]

end

/-- Reflection preserves the existing product-metric distance, used only topologically. -/
theorem dist_kineticReflection (P Q : KineticPoint d) :
    dist (kineticReflection P) (kineticReflection Q) = dist P Q := by
  change dist (-P.time,(-P.position,P.velocity)) (-Q.time,(-Q.position,Q.velocity)) =
    dist (P.time,(P.position,P.velocity)) (Q.time,(Q.position,Q.velocity))
  simp only [Prod.dist_eq, dist_neg_neg]

/-- Uniform convergence of reflected retractions on the original backward closure. -/
theorem reflectedInnerRetraction_uniformly_to_identity
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2), δ < η →
        ∀ P ∈ closure (backwardCylinder P₀ R),
          dist (reflectedInnerRetraction P₀ R hR δ hδ0 hδlt P) P < ε := by
  intro ε hε
  obtain ⟨η,hη,he⟩ := innerRetraction_uniformly_to_identity (kineticReflection P₀) R hR ε hε
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη P hP
  have hp : kineticReflection P ∈ closure (forwardCylinder (kineticReflection P₀) R hR) := by
    rw [← reflection_closure_backward P₀ R hR]
    exact mem_image_of_mem _ hP
  have h := he δ hδ0 hδlt hδη (kineticReflection P) hp
  have hd := dist_kineticReflection
    (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt (kineticReflection P))
    (kineticReflection P)
  rw [kineticReflection_involutive P] at hd
  change dist (kineticReflection
    (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt (kineticReflection P))) P < ε
  rw [hd]
  exact h

/-- Uniform continuity transfers a compact-boundary upper bound through a close map. -/
theorem boundary_value_le_of_close_map {E : Type*} [MetricSpace E]
    {K S : Set E} {u : E → ℝ} (hK : IsCompact K) (hu : ContinuousOn u K)
    (hSK : S ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ T : E → E,
      (∀ x ∈ S, T x ∈ K) → (∀ x ∈ S, dist (T x) x < η) →
      ∀ x ∈ S, max (u (T x)) 0 ≤ sSup ((fun x => max (u x) 0) '' S) + ε := by
  have hc : ContinuousOn (fun x => max (u x) 0) K := hu.sup continuousOn_const
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨η,hη,?_⟩
  intro T hTK hdist x hx
  have hd := hclose (T x) (hTK x hx) x (hSK hx) (hdist x hx)
  have hb :=
    (hK.bddAbove_image hc).mono (image_mono hSK)
  have hs := le_csSup hb (mem_image_of_mem (fun x => max (u x) 0) hx)
  rw [dist_eq] at hd
  have hle := (abs_lt.mp hd).2
  linarith

/-- Exit-boundary values on inner cylinders approach the original exit-boundary bound. -/
theorem comparison_exit_boundary_approx
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) (u : KineticPoint d → ℝ)
    (hu : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2),
      δ < η → ∀ P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt,
        max (u P) 0 ≤ sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) + ε := by
  have hS : exitBoundary Z₀ R hR ⊆ closure (forwardCylinder Z₀ R hR) :=
    fun _ h => h.1
  obtain ⟨r,hr,hbound⟩ := boundary_value_le_of_close_map
    (isCompact_closure_forwardCylinder Z₀ R hR) hu hS hε
  obtain ⟨η,hη,hclose⟩ := innerRetraction_uniformly_to_identity Z₀ R hR r hr
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη P hP
  rw [← innerRetraction_image_exitBoundary Z₀ R hR δ hδ0 hδlt] at hP
  obtain ⟨x,hx,rfl⟩ := hP
  apply hbound (innerRetraction Z₀ R hR δ hδ0 hδlt) ?_ ?_ x hx
  · intro y hy
    apply subset_closure (closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt ?_)
    rw [← innerRetraction_image_closure Z₀ R hR δ hδ0 hδlt]
    exact mem_image_of_mem _ (hS hy)
  · exact fun y hy => hclose δ hδ0 hδlt hδη y (hS hy)

/-- The same compact-boundary passage in the backward kinetic geometry. -/
theorem comparison_kinetic_boundary_approx
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) (u : KineticPoint d → ℝ)
    (hu : ContinuousOn u (closure (backwardCylinder P₀ R)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2),
      δ < η → ∀ P ∈ kineticBoundary
        ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩
        (innerRatio R hR δ hδ0 hδlt * R),
        max (u P) 0 ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + ε := by
  have hS : kineticBoundary P₀ R ⊆ closure (backwardCylinder P₀ R) := fun _ h => h.1
  have hcompact : IsCompact (closure (backwardCylinder P₀ R)) := by
    have h := (isCompact_closure_forwardCylinder (kineticReflection P₀) R hR).image
      (continuous_kineticReflection d)
    rw [kineticReflection_image_closure, kineticReflection_image_forwardCylinder,
      kineticReflection_involutive P₀] at h
    exact h
  obtain ⟨r,hr,hbound⟩ := boundary_value_le_of_close_map hcompact hu hS hε
  obtain ⟨η,hη,hclose⟩ := reflectedInnerRetraction_uniformly_to_identity P₀ R hR r hr
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη P hP
  rw [← reflectedInnerRetraction_image_kineticBoundary P₀ R hR δ hδ0 hδlt] at hP
  obtain ⟨x,hx,rfl⟩ := hP
  apply hbound (reflectedInnerRetraction P₀ R hR δ hδ0 hδlt) ?_ ?_ x hx
  · intro y hy
    have hi := closure_reflected_innerCylinder_subset P₀ R hR δ hδ0 hδlt
    apply subset_closure (hi ?_)
    rw [kineticReflection_image_innerCylinder P₀ R hR δ hδ0 hδlt, ← reflectedInnerRetraction_image_closure P₀ R hR δ hδ0 hδlt]
    exact mem_image_of_mem _ (hS hy)
  · exact fun y hy => hclose δ hδ0 hδlt hδη y (hS hy)

end HypoellipticAleksandrov.KineticAleksandrov

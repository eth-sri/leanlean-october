module

public import HypoellipticAleksandrov.Parabolic.SpatialFDerivNormContinuity
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Affine scalar calculus

This module records the pointwise scalar parabolic jets, `C¹˒²` closure,
and zero-order operator identity for a constant affine transformation.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

section
variable {d : ℕ}

section
variable (K epsilon : ℝ) (ell : TimeVelocity d → ℝ) (z : TimeVelocity d)

/-- The scalar time derivative of a constant affine transformation. -/
@[simp] theorem scalarTimeDerivative_const_mul_add_const :
    scalarTimeDerivative (fun q => K * ell q + epsilon) z =
      K * scalarTimeDerivative ell z := by
  unfold scalarTimeDerivative
  rw [deriv_add_const, deriv_const_mul_field]

/-- The scalar spatial gradient of a constant affine transformation. -/
@[simp] theorem scalarSpatialGradient_const_mul_add_const :
    scalarSpatialGradient (fun q => K * ell q + epsilon) z =
      K • scalarSpatialGradient ell z := by
  unfold scalarSpatialGradient PDE.classicalGradient
  ext i
  rw [fderiv_add_const]
  change (fderiv ℝ (K • fun y => ell (z.1, y)) z.2) (PDE.basisVec i) = _
  rw [fderiv_const_smul_field]
  rfl

/-- The scalar spatial Hessian of a constant affine transformation. -/
@[simp] theorem scalarSpatialHessian_const_mul_add_const :
    scalarSpatialHessian (fun q => K * ell q + epsilon) z =
      K • scalarSpatialHessian ell z := by
  unfold scalarSpatialHessian
  have hgradient :
      (PDE.classicalGradient (fun w => K * ell (z.1, w) + epsilon)) =
        K • (PDE.classicalGradient (fun w => ell (z.1, w))) := by
    funext y
    unfold PDE.classicalGradient
    ext i
    rw [fderiv_add_const]
    change (fderiv ℝ (K • fun w => ell (z.1, w)) y) (PDE.basisVec i) = _
    rw [fderiv_const_smul_field]
    rfl
  rw [hgradient, fderiv_const_smul_field]
  rfl

end

/-- Scalar `C¹˒²` regularity is preserved by a constant affine transformation. -/
theorem IsScalarC12On.const_mul_add_const {ell : TimeVelocity d → ℝ} {Q}
    (hell : IsScalarC12On ell Q) K epsilon :
    IsScalarC12On (fun z => K * ell z + epsilon) Q := by
  refine ⟨hell.continuousOn.const_smul K |>.add continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hell.timeSlice_differentiableAt hz).const_smul K |>.add_const epsilon
  · intro z hz
    exact (ContDiffAt.const_smul K (hell.spatialSlice_contDiffAt hz)).add contDiffAt_const
  · rw [show scalarTimeDerivative (K * ell · + epsilon) =
        fun z => K * scalarTimeDerivative ell z by
      funext z
      simp]
    exact hell.continuousOn_scalarTimeDerivative.const_smul K
  · rw [show scalarSpatialGradient (K * ell · + epsilon) =
        fun z => K • scalarSpatialGradient ell z by
      funext z
      simp]
    exact hell.continuousOn_scalarSpatialGradient.const_smul K
  · rw [show scalarSpatialHessian (K * ell · + epsilon) =
        fun z => K • scalarSpatialHessian ell z by
      funext z
      simp]
    exact hell.continuousOn_scalarSpatialHessian.const_smul K

/-- The zero-order scalar parabolic operator under a constant affine transformation. -/
@[simp] theorem scalarParabolicZeroOrderOperator_const_mul_add_const a
    b c
    K epsilon ell (z : TimeVelocity d) :
    scalarParabolicZeroOrderOperator a b c
        (fun q => K * ell q + epsilon) z =
      K * scalarParabolicZeroOrderOperator a b c ell z +
        c z.1 z.2 * epsilon := by
  have hdot (x y : PDE.Vec d) : PDE.vecDot x (K • y) = K * PDE.vecDot x y := by
    unfold PDE.vecDot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    simp
    ring
  simp [HypoellipticAleksandrov.matrixContraction_smul_right, hdot]
  ring

end

/-!
# Krylov cylinders and anisotropic regularity up to their boundary

Geometry and classical regularity for the companion paper, Theorem 4.1.
-/

section
variable {N : ℕ}

/-- The round unit cylinder ending at `t₀`, with time first. -/
def krylovCylinder (t₀ h : ℝ) (v₀ : PDE.Vec N) : Set (TimeVelocity N) :=
  Set.Ioo (t₀ - h) t₀ ×ˢ PDE.euclideanBall v₀ 1

/-- The closed round unit cylinder ending at `t₀`. -/
def krylovClosedCylinder (t₀ h : ℝ) (v₀ : PDE.Vec N) : Set (TimeVelocity N) :=
  Set.Icc (t₀ - h) t₀ ×ˢ PDE.euclideanClosedBall v₀ 1

/-- The bottom and lateral faces; the top open-ball face is excluded. -/
def krylovParabolicBoundary (t₀ h : ℝ) (v₀ : PDE.Vec N) :
    Set (TimeVelocity N) :=
  ({t₀ - h} : Set ℝ) ×ˢ PDE.euclideanClosedBall v₀ 1 ∪
    Set.Icc (t₀ - h) t₀ ×ˢ PDE.euclideanSphere v₀ 1

/-- Interior anisotropic classical regularity with continuous boundary traces
of the value, time derivative, spatial gradient and spatial Hessian. -/
def IsScalarC12UpTo (u : TimeVelocity N → ℝ)
    (Q K : Set (TimeVelocity N)) : Prop :=
  IsScalarC12On u Q ∧ ContinuousOn u K ∧
    ∃ (dt : TimeVelocity N → ℝ) (dv : TimeVelocity N → PDE.Vec N)
      (dvv : TimeVelocity N → PDE.Mat N),
      ContinuousOn dt K ∧ ContinuousOn dv K ∧ ContinuousOn dvv K ∧
      Set.EqOn dt (scalarTimeDerivative u) Q ∧
      Set.EqOn dv (scalarSpatialGradient u) Q ∧
      Set.EqOn dvv (scalarSpatialHessian u) Q

/-- The Krylov cylinder is open in the ambient time–velocity space. -/
theorem isOpen_krylovCylinder t₀ h (v₀ : PDE.Vec N) :
    IsOpen (krylovCylinder t₀ h v₀) :=
  isOpen_Ioo.prod (PDE.isOpen_euclideanBall v₀ 1)

/-- Membership uses the literal time interval and round unit ball. -/
@[simp] theorem mem_krylovCylinder_iff t₀ h v₀
    (z : TimeVelocity N) :
    z ∈ krylovCylinder t₀ h v₀ ↔
      t₀ - h < z.1 ∧ z.1 < t₀ ∧ z.2 ∈ PDE.euclideanBall v₀ 1 := by
  simp only [krylovCylinder, Set.mem_prod, Set.mem_Ioo, and_assoc]

section
variable {u : TimeVelocity N → ℝ} {Q K : Set (TimeVelocity N)} (hu : IsScalarC12UpTo u Q K)
include hu

/-- Up-to-boundary regularity includes precisely the interior classical predicate. -/
theorem IsScalarC12UpTo.isScalarC12On :
    IsScalarC12On u Q :=
  hu.1

/-- Up-to-boundary regularity includes continuity of the value on the closed set. -/
theorem IsScalarC12UpTo.continuousOn :
    ContinuousOn u K :=
  hu.2.1

end

end

open Filter Set Matrix
open scoped MatrixOrder Topology

/-!
# Classical scalar backward Dirichlet comparison

This module derives comparison and uniqueness for supplied classical solutions
of the bounded scalar backward Dirichlet problem from the zero-order maximum
principle.  It constructs neither solutions nor a Dirichlet solver.
-/

section
variable {n : ℕ}

section
variable {u v : TimeVelocity n → ℝ} {D : Set (TimeVelocity n)} (hu : IsScalarC12On u D)
  (hv : IsScalarC12On v D)
include hu hv

section
variable {z : TimeVelocity n} (hz : z ∈ D)
include hz

theorem scalarTimeDerivative_sub :
    scalarTimeDerivative (fun q => u q - v q) z =
      scalarTimeDerivative u z - scalarTimeDerivative v z := ((hu.timeSlice_hasDerivAt hz).sub (hv.timeSlice_hasDerivAt hz)).deriv

private theorem scalarSpatialGradient_sub :
    scalarSpatialGradient (fun q => u q - v q) z =
      scalarSpatialGradient u z - scalarSpatialGradient v z := by
  ext i
  change fderiv ℝ (fun y => u (z.1, y) - v (z.1, y)) z.2
      (PDE.basisVec i) = _
  rw [fderiv_fun_sub ((hu.spatialSlice_contDiffAt hz).differentiableAt (by norm_num))
    ((hv.spatialSlice_contDiffAt hz).differentiableAt (by norm_num))]
  rfl

theorem scalarSpatialHessian_sub :
    scalarSpatialHessian (fun q => u q - v q) z =
      scalarSpatialHessian u z - scalarSpatialHessian v z := by
  let g_u := fun y => u (z.1, y)
  let g_v := fun y => v (z.1, y)
  have hfirst : fderiv ℝ (fun y => g_u y - g_v y) =ᶠ[𝓝 z.2]
      fun y => fderiv ℝ g_u y - fderiv ℝ g_v y := by
    filter_upwards [(hu.spatialSlice_contDiffAt hz).eventually (by norm_num),
      (hv.spatialSlice_contDiffAt hz).eventually (by norm_num)] with y huy hvy
    exact fderiv_fun_sub (huy.differentiableAt (by norm_num))
      (hvy.differentiableAt (by norm_num))
  have huSecond :=
    ((hu.spatialSlice_contDiffAt hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hvSecond :=
    ((hv.spatialSlice_contDiffAt hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hsecond : fderiv ℝ (fderiv ℝ (fun y => g_u y - g_v y)) z.2 =
      fderiv ℝ (fderiv ℝ g_u) z.2 - fderiv ℝ (fderiv ℝ g_v) z.2 := by
    calc
      fderiv ℝ (fderiv ℝ (fun y => g_u y - g_v y)) z.2 =
          fderiv ℝ (fun y => fderiv ℝ g_u y - fderiv ℝ g_v y) z.2 :=
        hfirst.fderiv_eq
      _ = fderiv ℝ (fderiv ℝ g_u) z.2 - fderiv ℝ (fderiv ℝ g_v) z.2 :=
        fderiv_fun_sub huSecond.differentiableAt hvSecond.differentiableAt
  ext i j
  rw [Matrix.sub_apply,
    scalarSpatialHessian_eq_secondFDeriv
    ((hu.spatialSlice_contDiffAt hz).sub (hv.spatialSlice_contDiffAt hz)) i j,
    scalarSpatialHessian_eq_secondFDeriv (hu.spatialSlice_contDiffAt hz) i j,
    scalarSpatialHessian_eq_secondFDeriv (hv.spatialSlice_contDiffAt hz) i j,
    hsecond]
  rfl

end

theorem isScalarC12On_sub :
    IsScalarC12On (fun q => u q - v q) D := by
  refine ⟨hu.continuousOn.sub hv.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hu.timeSlice_differentiableAt hz).sub (hv.timeSlice_differentiableAt hz)
  · intro z hz
    exact (hu.spatialSlice_contDiffAt hz).sub (hv.spatialSlice_contDiffAt hz)
  · apply (hu.continuousOn_scalarTimeDerivative.sub
      hv.continuousOn_scalarTimeDerivative).congr
    intro z hz
    exact scalarTimeDerivative_sub hu hv hz
  · apply (hu.continuousOn_scalarSpatialGradient.sub
      hv.continuousOn_scalarSpatialGradient).congr
    intro z hz
    exact scalarSpatialGradient_sub hu hv hz
  · apply (hu.continuousOn_scalarSpatialHessian.sub
      hv.continuousOn_scalarSpatialHessian).congr
    intro z hz
    exact scalarSpatialHessian_sub hu hv hz

end

theorem scalarParabolicZeroOrderOperator_sub
    (a : CoefficientField n) b
    c {u v}
    {D} (hu : IsScalarC12On u D) (hv : IsScalarC12On v D)
    {z} (hz : z ∈ D) :
    scalarParabolicZeroOrderOperator a b c (fun q => u q - v q) z =
      scalarParabolicZeroOrderOperator a b c u z -
        scalarParabolicZeroOrderOperator a b c v z := by
  rw [scalarParabolicZeroOrderOperator_apply, scalarParabolicZeroOrderOperator_apply,
    scalarParabolicZeroOrderOperator_apply, scalarTimeDerivative_sub hu hv hz,
    scalarSpatialGradient_sub hu hv hz, scalarSpatialHessian_sub hu hv hz]
  have hHessian : matrixContraction (a z.1 z.2)
      (scalarSpatialHessian u z - scalarSpatialHessian v z) =
      matrixContraction (a z.1 z.2) (scalarSpatialHessian u z) -
        matrixContraction (a z.1 z.2) (scalarSpatialHessian v z) := by
    unfold matrixContraction
    simp [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hGradient : PDE.vecDot (b z.1 z.2)
      (scalarSpatialGradient u z - scalarSpatialGradient v z) =
      PDE.vecDot (b z.1 z.2) (scalarSpatialGradient u z) -
        PDE.vecDot (b z.1 z.2) (scalarSpatialGradient v z) := by
    unfold PDE.vecDot
    simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hHessian, hGradient]
  ring

section
variable {Ω : Set (PDE.Vec n)} {r₀ r₁ : ℝ} (hΩOpen : IsOpen Ω) (hΩBounded : Bornology.IsBounded Ω)
  (hr : r₀ < r₁)
include hΩOpen hΩBounded hr

/-- Ordered source, terminal, and lateral data order supplied classical backward solutions. -/
theorem le_on_closedCylinder_of_isClassicalBackwardDirichletSolution
    a
    b
    c
    (haContinuous : IsContinuousCoefficient a)
    (hbContinuous : Continuous (fun z : TimeVelocity n => b z.1 z.2))
    (haPsd : ∀ r y, (a r y).PosSemidef)
    (hc : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω, c z.1 z.2 ≤ 0)
    F_u F_v
    phi_u phi_v
    h_u h_v u v
    (hu : IsClassicalBackwardDirichletSolution r₀ r₁ Ω a b c F_u phi_u h_u u)
    (hv : IsClassicalBackwardDirichletSolution r₀ r₁ Ω a b c F_v phi_v h_v v)
    (hF : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      F_v z.1 z.2 ≤ F_u z.1 z.2)
    (hPhi : ∀ y ∈ closure Ω, phi_u y ≤ phi_v y)
    (hLat : ∀ z ∈ scalarParabolicLateralFace r₀ r₁ Ω, h_u z ≤ h_v z) :
    ∀ z ∈ scalarParabolicClosedCylinder r₀ r₁ Ω, u z ≤ v z := by
  have hzero : ∀ z ∈ scalarParabolicClosedCylinder r₀ r₁ Ω, u z - v z ≤ 0 := by
    apply scalar_le_zero_on_closedCylinder_of_zeroOrderOperator_nonneg
      hΩOpen hΩBounded hr a b c haContinuous hbContinuous haPsd hc (fun q => u q - v q)
    · exact hu.1.sub hv.1
    · exact isScalarC12On_sub hu.2.1 hv.2.1
    · intro z hz
      rw [scalarParabolicZeroOrderOperator_sub a b c hu.2.1 hv.2.1 hz,
        hu.2.2.1 z hz, hv.2.2.1 z hz]
      bound
    · rintro ⟨r, y⟩ ⟨hr, hy⟩
      simp only [mem_singleton_iff] at hr
      subst r
      rw [hu.2.2.2.1 y hy, hv.2.2.2.1 y hy]
      exact sub_nonpos.mpr (hPhi y hy)
    · intro z hz
      rw [hu.2.2.2.2 z hz, hv.2.2.2.2 z hz]
      exact sub_nonpos.mpr (hLat z hz)
  intro z hz
  exact sub_nonpos.mp (hzero z hz)

/-- Classical backward Dirichlet solutions with identical data agree on the closed cylinder. -/
theorem eqOn_closedCylinder_of_isClassicalBackwardDirichletSolution
    a
    b
    c F
    phi h u v
    (haContinuous : IsContinuousCoefficient a)
    (hbContinuous : Continuous (fun z : TimeVelocity n => b z.1 z.2))
    (haPsd : ∀ r y, (a r y).PosSemidef)
    (hc : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω, c z.1 z.2 ≤ 0)
    (hu : IsClassicalBackwardDirichletSolution r₀ r₁ Ω a b c F phi h u)
    (hv : IsClassicalBackwardDirichletSolution r₀ r₁ Ω a b c F phi h v) :
    Set.EqOn u v (scalarParabolicClosedCylinder r₀ r₁ Ω) := by
  intro z hz
  apply le_antisymm
  · exact le_on_closedCylinder_of_isClassicalBackwardDirichletSolution
      hΩOpen hΩBounded hr a b c haContinuous hbContinuous haPsd hc F F phi phi h h u v
      hu hv (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) z hz
  · exact le_on_closedCylinder_of_isClassicalBackwardDirichletSolution
      hΩOpen hΩBounded hr a b c haContinuous hbContinuous haPsd hc F F phi phi h h v u
      hv hu (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) z hz

end

end

end HypoellipticAleksandrov.Parabolic

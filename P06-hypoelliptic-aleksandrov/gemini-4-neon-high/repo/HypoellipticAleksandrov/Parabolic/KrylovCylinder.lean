module

public import HypoellipticAleksandrov.Parabolic.ScalarDirichletData

/-!
# Krylov cylinders and anisotropic regularity up to their boundary

Geometry and classical regularity for the companion paper, Theorem 4.1.
-/

@[expose] public section

noncomputable section
namespace HypoellipticAleksandrov.Parabolic
open PDE Set

section
variable {N : ℕ} (t₀ h : ℝ) (v₀ : Vec N)

/-- The round unit cylinder ending at `t₀`, with time first. -/
def krylovCylinder : Set (TimeVelocity N) :=
  Ioo (t₀ - h) t₀ ×ˢ euclideanBall v₀ 1

/-- The closed round unit cylinder ending at `t₀`. -/
def krylovClosedCylinder : Set (TimeVelocity N) :=
  Icc (t₀ - h) t₀ ×ˢ euclideanClosedBall v₀ 1

/-- The bottom and lateral faces; the top open-ball face is excluded. -/
def krylovParabolicBoundary :
    Set (TimeVelocity N) :=
  ({t₀ - h} : Set ℝ) ×ˢ euclideanClosedBall v₀ 1 ∪
    Icc (t₀ - h) t₀ ×ˢ euclideanSphere v₀ 1

end

section
variable {N : ℕ}

/-- Interior anisotropic classical regularity with continuous boundary traces
of the value, time derivative, spatial gradient and spatial Hessian. -/
def IsScalarC12UpTo (u : TimeVelocity N → ℝ)
    (Q K : Set (TimeVelocity N)) : Prop :=
  IsScalarC12On u Q ∧ ContinuousOn u K ∧
    ∃ (dt : TimeVelocity N → ℝ) (dv : TimeVelocity N → Vec N)
      (dvv : TimeVelocity N → Mat N),
      ContinuousOn dt K ∧ ContinuousOn dv K ∧ ContinuousOn dvv K ∧
      EqOn dt (scalarTimeDerivative u) Q ∧
      EqOn dv (scalarSpatialGradient u) Q ∧
      EqOn dvv (scalarSpatialHessian u) Q

/-- The Krylov cylinder is open in the ambient time–velocity space. -/
theorem isOpen_krylovCylinder (t₀ h : ℝ) (v₀ : Vec N) :
    IsOpen (krylovCylinder t₀ h v₀) :=
  isOpen_Ioo.prod (isOpen_euclideanBall v₀ 1)

/-- Membership uses the literal time interval and round unit ball. -/
@[simp] theorem mem_krylovCylinder_iff (t₀ h : ℝ) (v₀ : Vec N)
    (z : TimeVelocity N) :
    z ∈ krylovCylinder t₀ h v₀ ↔
      t₀ - h < z.1 ∧ z.1 < t₀ ∧ z.2 ∈ euclideanBall v₀ 1 := by
  simp only [krylovCylinder, mem_prod, mem_Ioo, and_assoc]

/-- Up-to-boundary regularity includes precisely the interior classical predicate. -/
theorem IsScalarC12UpTo.isScalarC12On {u : TimeVelocity N → ℝ}
    {Q K : Set (TimeVelocity N)} (hu : IsScalarC12UpTo u Q K) :
    IsScalarC12On u Q :=
  hu.1

/-- Up-to-boundary regularity includes continuity of the value on the closed set. -/
theorem IsScalarC12UpTo.continuousOn {u : TimeVelocity N → ℝ}
    {Q K : Set (TimeVelocity N)} (hu : IsScalarC12UpTo u Q K) :
    ContinuousOn u K :=
  hu.2.1

end

end HypoellipticAleksandrov.Parabolic

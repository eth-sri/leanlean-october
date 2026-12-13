module

public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
public import HypoellipticAleksandrov.Parabolic.ScalarMaximum

/-!
# Classical kinetic product API

This module fixes the product-cylinder geometry, anisotropic classical
regularity, and plus-sign kinetic operator used in the time-velocity estimates.  The kinetic points
retain their explicit time, position, and velocity fields; product sets are transported only through
`KineticPoint.homeomorphProd`.

No maximum theorem is proved here.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

section
variable {d : ℕ}

/-- The time derivative with position and velocity held fixed. -/
def kineticTimeDerivative (u : KineticPoint d → ℝ) (z : KineticPoint d) : ℝ :=
  deriv (fun r => u ⟨r, z.position, z.velocity⟩) z.time

/-- The position gradient with time and velocity held fixed. -/
def kineticPositionGradient (u : KineticPoint d → ℝ) (z : KineticPoint d) :
    PDE.Vec d :=
  PDE.classicalGradient (fun x => u ⟨z.time, x, z.velocity⟩) z.position

/-- The velocity gradient with time and position held fixed. -/
def kineticVelocityGradient (u : KineticPoint d → ℝ) (z : KineticPoint d) :
    PDE.Vec d :=
  PDE.classicalGradient (fun v => u ⟨z.time, z.position, v⟩) z.velocity

/-- The velocity Hessian indexed as `D_i(D_j u)`. -/
def kineticVelocityHessian (u : KineticPoint d → ℝ) (z : KineticPoint d) :
    PDE.Mat d :=
  fun i j =>
    (fderiv ℝ (fun v : PDE.Vec d =>
      PDE.classicalGradient (fun w : PDE.Vec d => u ⟨z.time, z.position, w⟩) v)
      z.velocity (PDE.basisVec i)) j

/--
The anisotropic kinetic `C^{1,1,2}` regularity predicate. It asks only for
one time, one position, and two velocity derivatives on separate slices.
-/
def IsKineticC112On (u : KineticPoint d → ℝ) (D : Set (KineticPoint d)) : Prop :=
  ContinuousOn u D ∧
    (∀ z ∈ D, DifferentiableAt ℝ (fun r => u ⟨r, z.position, z.velocity⟩) z.time) ∧
    (∀ z ∈ D, ContDiffAt ℝ 1 (fun x => u ⟨z.time, x, z.velocity⟩) z.position) ∧
    (∀ z ∈ D, ContDiffAt ℝ 2 (fun v => u ⟨z.time, z.position, v⟩) z.velocity) ∧
    ContinuousOn (kineticTimeDerivative u) D ∧
    ContinuousOn (kineticPositionGradient u) D ∧
    ContinuousOn (kineticVelocityGradient u) D ∧
    ContinuousOn (kineticVelocityHessian u) D

end

namespace IsKineticC112On

section
variable {d : ℕ} {u : KineticPoint d → ℝ} {D : Set (KineticPoint d)} (h : IsKineticC112On u D)
include h

/-- The function itself is continuous on the specified set. -/
theorem continuousOn : ContinuousOn u D :=
  h.1

section
variable {z : KineticPoint d} (hz : z ∈ D)
include hz

/-- Each fixed-position-and-velocity time slice is differentiable on the set. -/
theorem timeSlice_differentiableAt :
    DifferentiableAt ℝ (fun r => u ⟨r, z.position, z.velocity⟩) z.time :=
  h.2.1 z hz

/-- Each fixed-time-and-velocity position slice is `C¹` on the set. -/
theorem positionSlice_contDiffAt :
    ContDiffAt ℝ 1 (fun x => u ⟨z.time, x, z.velocity⟩) z.position :=
  h.2.2.1 z hz

/-- Each fixed-time-and-position velocity slice is `C²` on the set. -/
theorem velocitySlice_contDiffAt :
    ContDiffAt ℝ 2 (fun v => u ⟨z.time, z.position, v⟩) z.velocity :=
  h.2.2.2.1 z hz

end

/-- The kinetic time derivative is continuous on the specified set. -/
theorem continuousOn_kineticTimeDerivative :
    ContinuousOn (kineticTimeDerivative u) D :=
  h.2.2.2.2.1

/-- The kinetic position gradient is continuous on the specified set. -/
theorem continuousOn_kineticPositionGradient :
    ContinuousOn (kineticPositionGradient u) D :=
  h.2.2.2.2.2.1

/-- The kinetic velocity gradient is continuous on the specified set. -/
theorem continuousOn_kineticVelocityGradient :
    ContinuousOn (kineticVelocityGradient u) D :=
  h.2.2.2.2.2.2.1

/-- The kinetic velocity Hessian is continuous on the specified set. -/
theorem continuousOn_kineticVelocityHessian :
    ContinuousOn (kineticVelocityHessian u) D :=
  h.2.2.2.2.2.2.2

/-- The fixed-position-and-velocity time slice has its kinetic time derivative. -/
theorem timeSlice_hasDerivAt {z : KineticPoint d}
    (hz : z ∈ D) :
    HasDerivAt (fun r => u ⟨r, z.position, z.velocity⟩) (kineticTimeDerivative u z)
      z.time := (h.timeSlice_differentiableAt hz).hasDerivAt

end

end IsKineticC112On

end HypoellipticAleksandrov.Parabolic

/-!
# The forward parabolic operator

This module defines the time--velocity operator with sign
`∂ₜ u - A : Dᵥ² u` and its transparent pointwise subsolution predicate.
-/

namespace HypoellipticAleksandrov.Parabolic

section
variable {d : ℕ}

/-- The forward parabolic operator `∂ₜ u - A : Dᵥ² u`. -/
def parabolicOperator (A : CoefficientField d)
    (u : TimeVelocity d → ℝ) (z : TimeVelocity d) : ℝ :=
  timeDerivative u z - matrixContraction (coefficientAt A z) (velocityHessian u z)

/-- Evaluation of the forward parabolic operator. -/
@[simp]
theorem parabolicOperator_apply A
    u (z : TimeVelocity d) :
    parabolicOperator A u z =
      timeDerivative u z - matrixContraction (coefficientAt A z) (velocityHessian u z) :=
  rfl

/-- A function is a subsolution when the forward operator is bounded by its source on a set. -/
def IsParabolicSubsolutionOn (A : CoefficientField d)
    (f u : TimeVelocity d → ℝ) (s : Set (TimeVelocity d)) : Prop :=
  ∀ z ∈ s, parabolicOperator A u z ≤ f z

end

end HypoellipticAleksandrov.Parabolic

/-!
# Local classical parabolic predicates

This module gives the transparent local classical surfaces used by the
parabolic Harnack development.  The predicates below contain only pointwise
regularity, ellipticity, sign, and equation data; they contain no comparison
or estimate.  The `ContDiffOn ℝ 2` surface is the deliberately stronger
smooth, isotropic local `C²` classical leaf relative to the source's
`C^{1,2}` class.
-/

namespace HypoellipticAleksandrov.Parabolic

open scoped MatrixOrder

section
variable {d : ℕ}

/-- A coefficient field is continuous at every point of a prescribed set. -/
def IsContinuousCoefficientOn (A : CoefficientField d)
    (U : Set (TimeVelocity d)) : Prop :=
  ContinuousOn (coefficientAt A) U

/-- A coefficient field obeys a lower Loewner ellipticity bound on a set. -/
def HasLowerEllipticityOn (lam : ℝ) (A : CoefficientField d)
    (U : Set (TimeVelocity d)) : Prop :=
  ∀ z ∈ U, lam • (1 : PDE.Mat d) ≤ coefficientAt A z

/-- A coefficient field obeys an upper Loewner ellipticity bound on a set. -/
def HasUpperEllipticityOn (Lam : ℝ) (A : CoefficientField d)
    (U : Set (TimeVelocity d)) : Prop :=
  ∀ z ∈ U, coefficientAt A z ≤ Lam • (1 : PDE.Mat d)

/-- A scalar function is nonnegative at every point of a set. -/
def IsNonnegativeOn (q : TimeVelocity d → ℝ)
    (U : Set (TimeVelocity d)) : Prop :=
  ∀ z ∈ U, 0 ≤ q z

/-- A scalar function is a pointwise supersolution of the forward equation on a set. -/
def IsParabolicSupersolutionOn (A : CoefficientField d)
    (f u : TimeVelocity d → ℝ) (U : Set (TimeVelocity d)) : Prop :=
  ∀ z ∈ U, f z ≤ parabolicOperator A u z

end

namespace HasLowerEllipticityOn

section
variable {d : ℕ} {lam : ℝ} {A : CoefficientField d}

/-- A local lower ellipticity bound can be evaluated at each point of its set. -/
theorem le
    {U} (h : HasLowerEllipticityOn lam A U)
    {z} (hz : z ∈ U) :
    lam • (1 : PDE.Mat d) ≤ coefficientAt A z :=
  h z hz

/-- A lower ellipticity bound restricts to a smaller set. -/
theorem mono
    {U V} (h : HasLowerEllipticityOn lam A U)
    (hVU : V ⊆ U) : HasLowerEllipticityOn lam A V :=
  fun z hz => h z (hVU hz)

end

end HasLowerEllipticityOn

namespace HasUpperEllipticityOn

/-- An upper ellipticity bound restricts to a smaller set. -/
theorem mono {d : ℕ} {Lam : ℝ} {A : CoefficientField d}
    {U V} (h : HasUpperEllipticityOn Lam A U)
    (hVU : V ⊆ U) : HasUpperEllipticityOn Lam A V :=
  fun z hz => h z (hVU hz)

end HasUpperEllipticityOn

namespace IsNonnegativeOn

/-- Nonnegativity restricts to a smaller set. -/
theorem mono {d} {q : TimeVelocity d → ℝ}
    {U V} (h : IsNonnegativeOn q U)
    (hVU : V ⊆ U) : IsNonnegativeOn q V :=
  fun z hz => h z (hVU hz)

end IsNonnegativeOn

namespace IsParabolicSupersolutionOn

/-- A supersolution inequality restricts to a smaller set. -/
theorem mono {d} {A : CoefficientField d} {f u}
    {U V} (h : IsParabolicSupersolutionOn A f u U)
    (hVU : V ⊆ U) : IsParabolicSupersolutionOn A f u V :=
  fun z hz => h z (hVU hz)

end IsParabolicSupersolutionOn

section
variable {d : ℕ}

/-- On an open set, local `C²` regularity gives pointwise `C²` regularity. -/
theorem contDiffAt_of_contDiffOn_of_isOpen {q : TimeVelocity d → ℝ}
    {U} (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    {z} (hz : z ∈ U) : ContDiffAt ℝ 2 q z :=
  (hq z hz).contDiffAt (hU.mem_nhds hz)

/-- Negation reverses the forward parabolic operator. -/
theorem parabolicOperator_neg A
    u (z : TimeVelocity d) :
    parabolicOperator A (fun y => -u y) z = -parabolicOperator A u z := by
  have hfirst : fderiv ℝ (-u ·) = fun y => -fderiv ℝ u y := by
    funext y
    exact fderiv_fun_neg
  have htime : timeDerivative (-u ·) z = -timeDerivative u z := by
    unfold timeDerivative
    simp
  have hhessian :
      velocityHessian (-u ·) z = -velocityHessian u z := by
    ext i j
    unfold velocityHessian
    rw [hfirst, fderiv_fun_neg]
    rfl
  rw [parabolicOperator_apply, parabolicOperator_apply, htime, hhessian,
    HypoellipticAleksandrov.matrixContraction_neg_right]
  ring

/-- Adding a constant preserves the forward parabolic operator. -/
theorem parabolicOperator_add_const A
    u c (z : TimeVelocity d) :
    parabolicOperator A (fun y => u y + c) z = parabolicOperator A u z := by
  have hfirst : fderiv ℝ (u · + c) = fderiv ℝ u := by
    funext y
    simp
  have htime : timeDerivative (u · + c) z = timeDerivative u z := by
    unfold timeDerivative
    simp
  have hhessian :
      velocityHessian (u · + c) z = velocityHessian u z := by
    unfold velocityHessian
    rw [hfirst]
  rw [parabolicOperator_apply, parabolicOperator_apply, htime, hhessian]

end

end HypoellipticAleksandrov.Parabolic

module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.Bounds.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal MatrixOrder

namespace KineticAleksandrovChallenge

-- Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.

/-!
# Kinetic Aleksandrov estimates for kinetic Fokker–Planck type operators

A standalone, Mathlib-only statement of the main results of the Döblin–Fourier companion paper
on the kinetic Aleksandrov–Bakelman–Pucci estimate. A kinetic point is `(t, x, v)` with
`x, v ∈ ℝᵈ = Fin d → ℝ`; the backward kinetic operator is `∂ₜ + v·∇ₓ − A : D²ᵥ`, acting on the
anisotropic class `C^{1,1,2}` (one time, one position, two velocity derivatives).

* `kinetic_aleksandrov_timeVelocity` (Theorem A): for coefficients `A(t, v)` that are Borel,
  symmetric and a.e. uniformly elliptic with bounds `lam ≤ A ≤ Lam`, and `p > 2d + 1`,
  a subsolution `u` in the backward cylinder `Q_R(P₀)` satisfies
  `sup u ≤ sup_{∂ₖ} u⁺ + C R^{2 - (4d+2)/p} ‖f⁺‖_{Lᵖ}`, with `C` independent of `P₀, R, A, f, u`.
* `kinetic_aleksandrov_timeVelocity_localised`: the same with the Lᵖ norm of `f⁺` restricted
  to the positivity set `{u > 0}`.
* `kinetic_holder_timeVelocity` (Hölder corollary c:holder-A): bounded solutions of
  `∂ₜu + v·∇ₓu − A:D²ᵥu = 0` are Hölder continuous in the kinetic quasi-distance.
* `kinetic_aleksandrov_autonomous` (Theorem a), `kinetic_aleksandrov_autonomous_localised`,
  `kinetic_holder_autonomous` (c:holder-a): the one-dimensional autonomous analogues for
  `a(x, v)` with `d = 1`, valid above the threshold `p_* = 1 + β_*(Lam/lam)`, where `β_*` is
  the Bellman exponent.
* `kinetic_aleksandrov_autonomous_counterexample`: for `1 ≤ p < 4d` the estimate fails for
  autonomous coefficients, in two forms (measurable coefficients; smooth coefficients).
* `parabolic_aleksandrov` (Krylov) and `parabolic_harnack_unit_cylinder` (Krylov–Safonov): the
  classical parabolic estimates for continuous coefficients on `ℝ × ℝᴺ`.
* `bellmanAdjointExponent` is defined explicitly as the supremum of the admissible degrees of
  the stationary adjoint equation on the punctured plane; `existsUnique_bellmanAdjointExponent`
  and `bellmanAdjointExponent_characterization` certify that it is the unique real least
  upper bound.

The quasi-distance is `√|t − t'| + |v − v'| + max(|x' − x − (t'−t)v|, |x − x' − (t−t')v'|)^{1/3}`
with Euclidean norms. The topology on kinetic points is the product topology (used only for
closures); the measure is product Lebesgue measure in the order `(t, x, v)`.
-/

/-! ## Euclidean ambient geometry -/

/-- The native coordinate model of `ℝᵈ`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Real `d × d` matrices acting on `Vec d`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The Euclidean dot product. -/
def vecDot {d : ℕ} (x y : Vec d) : ℝ := ∑ i, x i * y i

/-- The squared Euclidean norm. -/
def vecNormSq {d : ℕ} (x : Vec d) : ℝ := vecDot x x

/-- The Euclidean norm (the inherited norm on `Fin d → ℝ` is the sup norm, so it is not used). -/
def vecEuclideanNorm {d : ℕ} (x : Vec d) : ℝ := Real.sqrt (vecNormSq x)

/-- The squared Euclidean distance. -/
def euclideanSqDist {d : ℕ} (x y : Vec d) : ℝ := vecNormSq (x - y)

/-- The round open Euclidean ball. -/
def euclideanBall {d : ℕ} (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ < R ^ 2}

/-- The round Euclidean sphere. -/
def euclideanSphere {d : ℕ} (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ = R ^ 2}

/-- The `i`th coordinate basis vector. -/
def basisVec {d : ℕ} (i : Fin d) : Vec d := Pi.single i (1 : ℝ)

/-- The classical gradient `(∂ᵢ f)ᵢ` through the Fréchet derivative. -/
def classicalGradient {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => (fderiv ℝ f x) (basisVec i)

/-- The entrywise Frobenius contraction `A : H = Σᵢⱼ Aᵢⱼ Hᵢⱼ`. -/
def matrixContraction {d : ℕ} (A H : Mat d) : ℝ := ∑ i, ∑ j, A i j * H i j

/-! ## Kinetic points -/

/-- A point of kinetic spacetime. -/
structure KineticPoint (d : ℕ) where
  /-- Time coordinate. -/
  time : ℝ
  /-- Position coordinate. -/
  position : Vec d
  /-- Velocity coordinate. -/
  velocity : Vec d

attribute [ext] KineticPoint

/-- The coordinate equivalence with `ℝ × (ℝᵈ × ℝᵈ)`. -/
def KineticPoint.equivProd (d : ℕ) : KineticPoint d ≃ ℝ × (Vec d × Vec d) where
  toFun z := (z.time, (z.position, z.velocity))
  invFun z := ⟨z.1, z.2.1, z.2.2⟩
  left_inv z := by cases z; rfl
  right_inv z := by rcases z with ⟨t, x, v⟩; rfl

/-- The product metric transported along the coordinate equivalence; it supplies the product
topology only, never the kinetic or Euclidean geometry. -/
instance (d : ℕ) : MetricSpace (KineticPoint d) :=
  MetricSpace.induced (KineticPoint.equivProd d) (KineticPoint.equivProd d).injective
    inferInstance

/-- Borel sets for the product topology. -/
instance KineticPoint.instMeasurableSpace (d : ℕ) : MeasurableSpace (KineticPoint d) :=
  borel (KineticPoint d)

/-- Lebesgue measure: the product measure in the order `(t, x, v)`, transported. -/
instance KineticPoint.instMeasureSpace (d : ℕ) : MeasureSpace (KineticPoint d) where
  volume := Measure.map (KineticPoint.equivProd d).symm
    (volume : Measure (ℝ × (Vec d × Vec d)))

/-! ## Kinetic geometry -/

/-- Relative velocity of `P` with respect to the cylinder centre `P₀`. -/
def relativeVelocity {d : ℕ} (P₀ P : KineticPoint d) : Vec d := P.velocity - P₀.velocity

/-- Relative position in free-transport coordinates based at `P₀`. -/
def relativePosition {d : ℕ} (P₀ P : KineticPoint d) : Vec d :=
  P.position - P₀.position - (P.time - P₀.time) • P₀.velocity

/-- The open backward kinetic cylinder, with time, velocity and position radii `R²`, `R`, `R³`. -/
def backwardCylinder {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) : Set (KineticPoint d) :=
  {P | P₀.time - R ^ 2 < P.time ∧ P.time < P₀.time ∧
    P.velocity ∈ euclideanBall P₀.velocity R ∧
    relativePosition P₀ P ∈ euclideanBall (0 : Vec d) (R ^ 3)}

/-- The kinetic boundary: the closure intersected with the bottom face, the velocity sphere,
or the inflow part of the relative-position sphere. -/
def kineticBoundary {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) : Set (KineticPoint d) :=
  closure (backwardCylinder P₀ R) ∩
    ({P | P.time = P₀.time - R ^ 2} ∪
      {P | P.velocity ∈ euclideanSphere P₀.velocity R} ∪
      {P | relativePosition P₀ P ∈ euclideanSphere (0 : Vec d) (R ^ 3) ∧
        vecDot (relativeVelocity P₀ P) (relativePosition P₀ P) ≤ 0})

/-- The initial face and the full lateral boundary (including the whole position sphere). -/
def initialFullLateralBoundary {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) : Set (KineticPoint d) :=
  closure (backwardCylinder P₀ R) ∩
    ({P | P.time = P₀.time - R ^ 2} ∪
      {P | P.velocity ∈ euclideanSphere P₀.velocity R} ∪
      {P | relativePosition P₀ P ∈ euclideanSphere (0 : Vec d) (R ^ 3)})

/-- The kinetic quasi-distance. -/
def quasiDistance {d : ℕ} (P P' : KineticPoint d) : ℝ :=
  Real.sqrt |P.time - P'.time| +
    vecEuclideanNorm (P.velocity - P'.velocity) +
    Real.rpow
      (max
        (vecEuclideanNorm (P'.position - P.position - (P'.time - P.time) • P.velocity))
        (vecEuclideanNorm (P.position - P'.position - (P.time - P'.time) • P'.velocity)))
      (1 / 3 : ℝ)

/-- The Hölder neighbourhood `Ω_{R₀,K} = ⋃_{P ∈ K} Q_{2R₀}(P)`. -/
def holderNeighbourhood {d : ℕ} (R₀ : ℝ) (K : Set (KineticPoint d)) : Set (KineticPoint d) :=
  ⋃ P ∈ K, backwardCylinder P (2 * R₀)

/-- Oscillation: the supremum of the values minus their infimum. -/
def oscillationOn {d : ℕ} (u : KineticPoint d → ℝ) (E : Set (KineticPoint d)) : ℝ :=
  sSup (u '' E) - sInf (u '' E)

/-! ## Derivatives, the class `C^{1,1,2}` and the operators -/

/-- The time derivative with position and velocity held fixed. -/
def kineticTimeDerivative {d : ℕ} (u : KineticPoint d → ℝ) (z : KineticPoint d) : ℝ :=
  deriv (fun r => u ⟨r, z.position, z.velocity⟩) z.time

/-- The position gradient with time and velocity held fixed. -/
def kineticPositionGradient {d : ℕ} (u : KineticPoint d → ℝ) (z : KineticPoint d) : Vec d :=
  classicalGradient (fun x => u ⟨z.time, x, z.velocity⟩) z.position

/-- The velocity gradient with time and position held fixed. -/
def kineticVelocityGradient {d : ℕ} (u : KineticPoint d → ℝ) (z : KineticPoint d) : Vec d :=
  classicalGradient (fun v => u ⟨z.time, z.position, v⟩) z.velocity

/-- The velocity Hessian, indexed as `Dᵢ(Dⱼ u)`. -/
def kineticVelocityHessian {d : ℕ} (u : KineticPoint d → ℝ) (z : KineticPoint d) : Mat d :=
  fun i j =>
    (fderiv ℝ (fun v : Vec d => classicalGradient (fun w : Vec d => u ⟨z.time, z.position, w⟩) v)
      z.velocity (basisVec i)) j

/-- The anisotropic kinetic `C^{1,1,2}` class on `D`: one time derivative, one position
derivative and two velocity derivatives, all continuous on `D`. -/
def IsKineticC112On {d : ℕ} (u : KineticPoint d → ℝ) (D : Set (KineticPoint d)) : Prop :=
  ContinuousOn u D ∧
    (∀ z ∈ D, DifferentiableAt ℝ (fun r => u ⟨r, z.position, z.velocity⟩) z.time) ∧
    (∀ z ∈ D, ContDiffAt ℝ 1 (fun x => u ⟨z.time, x, z.velocity⟩) z.position) ∧
    (∀ z ∈ D, ContDiffAt ℝ 2 (fun v => u ⟨z.time, z.position, v⟩) z.velocity) ∧
    ContinuousOn (kineticTimeDerivative u) D ∧
    ContinuousOn (kineticPositionGradient u) D ∧
    ContinuousOn (kineticVelocityGradient u) D ∧
    ContinuousOn (kineticVelocityHessian u) D

/-- A matrix coefficient depending on time and velocity, curried. -/
abbrev CoefficientField (d : ℕ) := ℝ → Vec d → Mat d

/-- A matrix coefficient depending on time, position and velocity, curried. -/
abbrev FullKineticCoefficient (d : ℕ) := ℝ → Vec d → Vec d → Mat d

/-- The product measurable structure on matrices. -/
local instance matrixMeasurableSpace (d : ℕ) : MeasurableSpace (Mat d) := by
  unfold Mat Matrix
  infer_instance

/-- Evaluates a coefficient field at a time–velocity pair. -/
def coefficientAt {d : ℕ} (A : CoefficientField d) (z : ℝ × Vec d) : Mat d := A z.1 z.2

/-- The coefficient field is Borel measurable on time–velocity space. -/
def IsBorelCoefficient {d : ℕ} (A : CoefficientField d) : Prop := Measurable (coefficientAt A)

/-- Every coefficient matrix is symmetric. -/
def IsSymmetricCoefficient {d : ℕ} (A : CoefficientField d) : Prop := ∀ t v, (A t v).IsSymm

/-- Almost-everywhere lower Loewner bound `lam • 1 ≤ A`, for Lebesgue measure on `ℝ × ℝᵈ`. -/
def HasLowerEllipticityAE {d : ℕ} (lam : ℝ) (A : CoefficientField d) : Prop :=
  ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)), lam • (1 : Mat d) ≤ coefficientAt A z

/-- Almost-everywhere upper Loewner bound `A ≤ Lam • 1`, for Lebesgue measure on `ℝ × ℝᵈ`. -/
def HasUpperEllipticityAE {d : ℕ} (Lam : ℝ) (A : CoefficientField d) : Prop :=
  ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)), coefficientAt A z ≤ Lam • (1 : Mat d)

/-- The backward kinetic operator `∂ₜ + v·∇ₓ − A : D²ᵥ` with a full coefficient. -/
def backwardOperator {d : ℕ} (A : FullKineticCoefficient d) (u : KineticPoint d → ℝ)
    (z : KineticPoint d) : ℝ :=
  kineticTimeDerivative u z + vecDot z.velocity (kineticPositionGradient u z) -
    matrixContraction (A z.time z.position z.velocity) (kineticVelocityHessian u z)

/-- The backward operator for a coefficient `A(t, v)` independent of position. -/
def backwardOperatorOfTimeVelocityCoefficient {d : ℕ} (A : CoefficientField d)
    (u : KineticPoint d → ℝ) (z : KineticPoint d) : ℝ :=
  backwardOperator (fun t _x v => A t v) u z

/-- The autonomous scalar backward operator `∂ₜ + v ∂ₓ − a(x, v) ∂ᵥᵥ` for `d = 1`. -/
def autonomousScalarOperator (a : ℝ → ℝ → ℝ) (u : KineticPoint 1 → ℝ) (z : KineticPoint 1) :
    ℝ :=
  kineticTimeDerivative u z + z.velocity 0 * kineticPositionGradient u z 0 -
    a (z.position 0) (z.velocity 0) * kineticVelocityHessian u z 0 0

/-! ## The Bellman exponent -/

/-- The real position–velocity plane with its origin removed. -/
abbrev BellmanPuncturedPlane := {q : ℝ × ℝ // q ≠ (0, 0)}

/-- The kinetic dilation `(x, v) ↦ (r³x, rv)` for `r > 0`. -/
def bellmanDilation (r : ℝ) (hr : 0 < r) :
    BellmanPuncturedPlane → BellmanPuncturedPlane := fun q =>
  ⟨(r ^ 3 * q.1.1, r * q.1.2), by
    intro h
    have hx : r ^ 3 * q.1.1 = 0 := congrArg Prod.fst h
    have hv : r * q.1.2 = 0 := congrArg Prod.snd h
    apply q.2
    apply Prod.ext
    · exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 3 hr.ne')
    · exact (mul_eq_zero.mp hv).resolve_left hr.ne'⟩

/-- Density degree `β` of a measure: `μ(dilation_r E) = r^{4-β} μ(E)`. -/
def HasBellmanDensityDegree (β : ℝ) (μ : Measure BellmanPuncturedPlane) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (E : Set BellmanPuncturedPlane), MeasurableSet E →
    μ (bellmanDilation r hr '' E) = ENNReal.ofReal (r ^ (4 - β)) * μ E

/-- The stationary adjoint equation `-∂ₓ(vμ) + ∂ᵥᵥη = 0` on the punctured plane, tested against
smooth compactly supported functions whose support avoids the origin. -/
def IsBellmanStationaryAdjointPair (μ η : Measure BellmanPuncturedPlane) : Prop :=
  ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ {q : ℝ × ℝ | q ≠ (0, 0)} →
      (∫ q, q.1.2 * fderiv ℝ φ q.1 (1, 0) ∂μ) +
        (∫ q, fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q.1 (0, 1) ∂η) = 0

/-- The admissible degrees, after normalizing the ellipticity interval to `[1, ratio]`: radial
degrees of nonzero pairs of Radon measures `μ ≤ η ≤ ratio • μ` solving the adjoint equation. -/
def bellmanAdmissibleDegrees (ratio : ℝ) : Set ℝ :=
  {β | ∃ μ η : Measure BellmanPuncturedPlane,
    IsFiniteMeasureOnCompacts μ ∧ Measure.InnerRegular μ ∧
    IsFiniteMeasureOnCompacts η ∧ Measure.InnerRegular η ∧
    (μ ≠ 0 ∨ η ≠ 0) ∧ μ ≤ η ∧ η ≤ ENNReal.ofReal ratio • μ ∧
    IsBellmanStationaryAdjointPair μ η ∧
    HasBellmanDensityDegree β μ ∧ HasBellmanDensityDegree β η}

/-- The Bellman exponent `β_*(ratio)`: the supremum of the admissible degrees. -/
def bellmanAdjointExponent (ratio : ℝ) : ℝ := sSup (bellmanAdmissibleDegrees ratio)

/-! ## Parabolic Krylov–Safonov theory (Aleksandrov estimate and Harnack inequality) -/

/-- Time–velocity space `ℝ × ℝᴺ` (time first). -/
abbrev TimeVelocity (N : ℕ) := ℝ × Vec N

/-- The round closed Euclidean ball. -/
def euclideanClosedBall {d : ℕ} (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ ≤ R ^ 2}

/-- The time derivative of `u`, with the velocity coordinate fixed. -/
def scalarTimeDerivative {n : ℕ} (u : TimeVelocity n → ℝ) (z : TimeVelocity n) : ℝ :=
  deriv (fun r : ℝ => u (r, z.2)) z.1

/-- The spatial gradient of `u` at a fixed time. -/
def scalarSpatialGradient {n : ℕ} (u : TimeVelocity n → ℝ) (z : TimeVelocity n) : Vec n :=
  classicalGradient (fun y : Vec n => u (z.1, y)) z.2

/-- The spatial Hessian of `u`, indexed as `Dᵢ(Dⱼ u)`. -/
def scalarSpatialHessian {n : ℕ} (u : TimeVelocity n → ℝ) (z : TimeVelocity n) : Mat n :=
  fun i j =>
    (fderiv ℝ (fun y : Vec n => classicalGradient (fun w : Vec n => u (z.1, w)) y) z.2
      (basisVec i)) j

/-- The anisotropic scalar class `C^{1,2}` on `D`: one time and two spatial derivatives. -/
def IsScalarC12On {n : ℕ} (u : TimeVelocity n → ℝ) (D : Set (TimeVelocity n)) : Prop :=
  ContinuousOn u D ∧
    (∀ z ∈ D, DifferentiableAt ℝ (fun r : ℝ => u (r, z.2)) z.1) ∧
    (∀ z ∈ D, ContDiffAt ℝ 2 (fun y : Vec n => u (z.1, y)) z.2) ∧
    ContinuousOn (scalarTimeDerivative u) D ∧
    ContinuousOn (scalarSpatialGradient u) D ∧
    ContinuousOn (scalarSpatialHessian u) D

/-- The round unit cylinder `(t₀ − h, t₀) × B₁(v₀)`. -/
def krylovCylinder {N : ℕ} (t₀ h : ℝ) (v₀ : Vec N) : Set (TimeVelocity N) :=
  Set.Ioo (t₀ - h) t₀ ×ˢ euclideanBall v₀ 1

/-- The closed round unit cylinder `[t₀ − h, t₀] × B̄₁(v₀)`. -/
def krylovClosedCylinder {N : ℕ} (t₀ h : ℝ) (v₀ : Vec N) : Set (TimeVelocity N) :=
  Set.Icc (t₀ - h) t₀ ×ˢ euclideanClosedBall v₀ 1

/-- The bottom and lateral faces; the top face is excluded. -/
def krylovParabolicBoundary {N : ℕ} (t₀ h : ℝ) (v₀ : Vec N) : Set (TimeVelocity N) :=
  ({t₀ - h} : Set ℝ) ×ˢ euclideanClosedBall v₀ 1 ∪ Set.Icc (t₀ - h) t₀ ×ˢ euclideanSphere v₀ 1

/-- Interior `C^{1,2}` regularity with continuous boundary traces of the value, time derivative,
spatial gradient and spatial Hessian. -/
def IsScalarC12UpTo {N : ℕ} (u : TimeVelocity N → ℝ) (Q K : Set (TimeVelocity N)) : Prop :=
  IsScalarC12On u Q ∧ ContinuousOn u K ∧
    ∃ (dt : TimeVelocity N → ℝ) (dv : TimeVelocity N → Vec N) (dvv : TimeVelocity N → Mat N),
      ContinuousOn dt K ∧ ContinuousOn dv K ∧ ContinuousOn dvv K ∧
      Set.EqOn dt (scalarTimeDerivative u) Q ∧
      Set.EqOn dv (scalarSpatialGradient u) Q ∧
      Set.EqOn dvv (scalarSpatialHessian u) Q

/-- The Lebesgue exponent `N + 1` of the parabolic Aleksandrov estimate. -/
def parabolicExponent (N : ℕ) : ℝ≥0∞ := N + 1

/-- The real `L^{N+1}` norm of `f` on `s` (`ENNReal.toReal` of the extended norm). -/
def parabolicLpNormOn (N : ℕ) (f : TimeVelocity N → ℝ) (s : Set (TimeVelocity N)) : ℝ :=
  (eLpNorm f (parabolicExponent N) (volume.restrict s)).toReal

/-- The coefficient is continuous (as a matrix-valued map on time–velocity space) on `U`. -/
def IsContinuousCoefficientOn {d : ℕ} (A : CoefficientField d) (U : Set (TimeVelocity d)) :
    Prop :=
  ContinuousOn (coefficientAt A) U

/-- Lower Loewner ellipticity bound on `U`. -/
def HasLowerEllipticityOn {d : ℕ} (lam : ℝ) (A : CoefficientField d)
    (U : Set (TimeVelocity d)) : Prop :=
  ∀ z ∈ U, lam • (1 : Mat d) ≤ coefficientAt A z

/-- Upper Loewner ellipticity bound on `U`. -/
def HasUpperEllipticityOn {d : ℕ} (Lam : ℝ) (A : CoefficientField d)
    (U : Set (TimeVelocity d)) : Prop :=
  ∀ z ∈ U, coefficientAt A z ≤ Lam • (1 : Mat d)

/-- The function is nonnegative on `U`. -/
def IsNonnegativeOn {d : ℕ} (q : TimeVelocity d → ℝ) (U : Set (TimeVelocity d)) : Prop :=
  ∀ z ∈ U, 0 ≤ q z

end KineticAleksandrovChallenge

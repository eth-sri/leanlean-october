module

public import HypoellipticAleksandrov.Definitions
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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Pointwise ContDiff MatrixOrder Matrix.Norms.Elementwise ENNReal ProbabilityTheory Topology NNReal RealInnerProductSpace

namespace KineticAleksandrovChallenge

/-- Translate a set of native vectors by `z`. -/
def translateSet {d : ℕ} (z : Vec d) (U : Set (Vec d)) : Set (Vec d) :=
  {x | ∃ y ∈ U, x = y + z}

@[simp]
theorem translateSet_zero {d : ℕ} (U : Set (Vec d)) :
    translateSet (0 : Vec d) U = U := by
  ext x
  simp [translateSet]

@[simp]
theorem euclideanSqDist_self {d : ℕ} (x : Vec d) :
    euclideanSqDist x x = 0 := by
  simp [euclideanSqDist, vecNormSq, vecDot]

theorem euclideanBall_subset_euclideanClosedBall {d : ℕ}
    (x₀ : Vec d) (R : ℝ) :
    euclideanBall x₀ R ⊆ euclideanClosedBall x₀ R := by
  intro x hx
  change euclideanSqDist x x₀ < R ^ 2 at hx
  exact le_of_lt hx

theorem contDiff_vecNormSq {d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => vecNormSq x) := by
  unfold vecNormSq vecDot
  fun_prop

theorem continuous_euclideanSqDist_left {d : ℕ} (x₀ : Vec d) :
    Continuous (fun x => euclideanSqDist x x₀) :=
  (contDiff_vecNormSq.comp (contDiff_id.sub contDiff_const)).continuous

theorem isClosed_euclideanClosedBall {d : ℕ}
    (x₀ : Vec d) (R : ℝ) :
    IsClosed (euclideanClosedBall x₀ R) := isClosed_Iic.preimage (continuous_euclideanSqDist_left x₀)

theorem vecNormSq_eq_sum_sq {d : ℕ} (x : Vec d) :
    vecNormSq x = ∑ i, x i ^ 2 := by
  simp [vecNormSq, vecDot, pow_two]

theorem sq_apply_le_vecNormSq {d : ℕ} (x : Vec d) (i : Fin d) :
    x i ^ 2 ≤ vecNormSq x := by
  rw [vecNormSq_eq_sum_sq]
  exact Finset.single_le_sum
    (fun j _hj => sq_nonneg (x j))
    (Finset.mem_univ i)

theorem sq_coord_sub_le_euclideanSqDist {d : ℕ}
    (x y : Vec d) (i : Fin d) :
    (x i - y i) ^ 2 ≤ euclideanSqDist x y := by
  simpa [euclideanSqDist] using
    sq_apply_le_vecNormSq (x - y) i

theorem isCompact_euclideanClosedBall {d : ℕ}
    (x₀ : Vec d) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (euclideanClosedBall x₀ R) :=
  (ProperSpace.isCompact_closedBall x₀ R).of_isClosed_subset
    (isClosed_euclideanClosedBall x₀ R)
    (by
        intro x hx
        rw [Metric.mem_closedBall, dist_pi_le_iff hR]
        intro i
        simpa [Real.dist_eq] using abs_le_of_sq_le_sq ((sq_coord_sub_le_euclideanSqDist x x₀ i).trans hx) hR)

/-- The sole-coordinate measurable equivalence from native `Vec 1` to
scalars. -/
def vecOneEquivReal : Vec 1 ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

/-- The scalar coordinate of a native one-coordinate vector. -/
def vecOneCoordinate (x : Vec 1) : ℝ := x 0

@[simp] theorem vecOneEquivReal_apply (x : Vec 1) :
    vecOneEquivReal x = vecOneCoordinate x := by
  rw [vecOneEquivReal, MeasurableEquiv.funUnique_apply]
  change x default = x 0
  congr 1

/-- The native one-coordinate lift of a scalar. -/
def scalarToVecOne (t : ℝ) : Vec 1 := fun _ => t

@[simp] theorem vecOneEquivReal_symm_apply (t : ℝ) :
    vecOneEquivReal.symm t = scalarToVecOne t := by
  funext i
  rw [vecOneEquivReal, MeasurableEquiv.funUnique_symm_apply]
  rfl

@[simp] theorem vecOneCoordinate_scalarToVecOne (t : ℝ) :
    vecOneCoordinate (scalarToVecOne t) = t :=
  rfl

@[simp] theorem scalarToVecOne_vecOneCoordinate (x : Vec 1) :
    scalarToVecOne (vecOneCoordinate x) = x := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

/-- The open axis box `∏ i, (a i, b i)` in the native `Vec d` ambient
space. -/
def axisBox {d : ℕ} (a b : Vec d) : Set (Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (a i) (b i)

/-- The native one-coordinate realization of a scalar open interval. -/
def oneDimensionalAxisBox (a b : ℝ) : Set (Vec 1) :=
  axisBox (fun _ => a) (fun _ => b)

/-- Membership in a native one-coordinate interval is precisely membership
of the scalar coordinate in the corresponding open interval. -/
@[simp] theorem mem_oneDimensionalAxisBox_iff {a b : ℝ} {x : Vec 1} :
    x ∈ oneDimensionalAxisBox a b ↔ vecOneCoordinate x ∈ Ioo a b := by
  change x ∈ axisBox (fun _ => a) (fun _ => b) ↔ _
  constructor
  · intro hx
    exact hx 0 (Set.mem_univ 0)
  · intro hx i _
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hx

@[simp]
theorem basisVec_apply {d : ℕ} (i j : Fin d) :
    basisVec i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h
    simp [basisVec]
  · simp [basisVec, h]

@[simp]
theorem classicalGradient_apply {d : ℕ}
    (f : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    classicalGradient f x i =
      (fderiv ℝ f x) (basisVec i) :=
  rfl

/-- The contraction with a zero left factor vanishes. -/
@[simp]
theorem matrixContraction_zero_left {d : ℕ} (H : Mat d) :
    matrixContraction 0 H = 0 := by
  simp [matrixContraction]

/-- The contraction with a zero right factor vanishes. -/
@[simp]
theorem matrixContraction_zero_right {d : ℕ} (A : Mat d) :
    matrixContraction A 0 = 0 := by
  simp [matrixContraction]

/-- The contraction is additive in its left factor. -/
@[simp]
theorem matrixContraction_add_left {d : ℕ} (A B H : Mat d) :
    matrixContraction (A + B) H =
      matrixContraction A H + matrixContraction B H := by
  simp [matrixContraction, add_mul, Finset.sum_add_distrib]

/-- The contraction is additive in its right factor. -/
@[simp]
theorem matrixContraction_add_right {d : ℕ} (A H K : Mat d) :
    matrixContraction A (H + K) =
      matrixContraction A H + matrixContraction A K := by
  simp [matrixContraction, mul_add, Finset.sum_add_distrib]

/-- The contraction is homogeneous in its left factor. -/
@[simp]
theorem matrixContraction_smul_left {d : ℕ} (c : ℝ) (A H : Mat d) :
    matrixContraction (c • A) H = c * matrixContraction A H := by
  simp [matrixContraction, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The contraction is homogeneous in its right factor. -/
@[simp]
theorem matrixContraction_smul_right {d : ℕ} (c : ℝ) (A H : Mat d) :
    matrixContraction A (c • H) = c * matrixContraction A H := by
  simp [matrixContraction, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- Negating the left factor negates the contraction. -/
@[simp]
theorem matrixContraction_neg_left {d : ℕ} (A H : Mat d) :
    matrixContraction (-A) H = -matrixContraction A H := by
  simp [matrixContraction]

/-- Negating the right factor negates the contraction. -/
@[simp]
theorem matrixContraction_neg_right {d : ℕ} (A H : Mat d) :
    matrixContraction A (-H) = -matrixContraction A H := by
  simp [matrixContraction]

open Matrix in
attribute [local instance] matrixMeasurableSpace in
/-- Evaluation of a coefficient field at a pair agrees with curried evaluation. -/
@[simp] theorem coefficientAt_apply {d : ℕ} (A : CoefficientField d)
    (t : ℝ) (v : Vec d) :
    coefficientAt A (t, v) = A t v :=
  rfl

/-- The open scalar parabolic cylinder `(r₀, r₁) × Ω`. -/
def scalarParabolicOpenCylinder {n : ℕ} (r₀ r₁ : ℝ) (Ω : Set (Vec n)) :
    Set (TimeVelocity n) :=
  Set.Ioo r₀ r₁ ×ˢ Ω

/-- Membership in an open scalar parabolic cylinder. -/
@[simp] theorem mem_scalarParabolicOpenCylinder_iff {n : ℕ} {r₀ r₁ r : ℝ}
    {Ω : Set (Vec n)} {y : Vec n} :
    (r, y) ∈ scalarParabolicOpenCylinder r₀ r₁ Ω ↔
      r₀ < r ∧ r < r₁ ∧ y ∈ Ω := by
  constructor
  · rintro ⟨⟨hr₀, hr₁⟩, hy⟩
    exact ⟨hr₀, hr₁, hy⟩
  · rintro ⟨hr₀, hr₁, hy⟩
    exact ⟨⟨hr₀, hr₁⟩, hy⟩

/-- The closed scalar parabolic cylinder `[r₀, r₁] × closure Ω`. -/
def scalarParabolicClosedCylinder {n : ℕ} (r₀ r₁ : ℝ) (Ω : Set (Vec n)) :
    Set (TimeVelocity n) :=
  Set.Icc r₀ r₁ ×ˢ closure Ω

/-- Membership in a closed scalar parabolic cylinder. -/
@[simp] theorem mem_scalarParabolicClosedCylinder_iff {n : ℕ} {r₀ r₁ r : ℝ}
    {Ω : Set (Vec n)} {y : Vec n} :
    (r, y) ∈ scalarParabolicClosedCylinder r₀ r₁ Ω ↔
      r₀ ≤ r ∧ r ≤ r₁ ∧ y ∈ closure Ω := by
  constructor
  · rintro ⟨⟨hr₀, hr₁⟩, hy⟩
    exact ⟨hr₀, hr₁, hy⟩
  · rintro ⟨hr₀, hr₁, hy⟩
    exact ⟨⟨hr₀, hr₁⟩, hy⟩

/-- The terminal face `{r₁} × closure Ω` of a scalar parabolic cylinder. -/
def scalarParabolicTerminalFace {n : ℕ} (r₁ : ℝ) (Ω : Set (Vec n)) :
    Set (TimeVelocity n) :=
  ({r₁}) ×ˢ closure Ω

/-- Membership in the terminal face of a scalar parabolic cylinder. -/
@[simp] theorem mem_scalarParabolicTerminalFace_iff {n : ℕ} {r₁ r : ℝ}
    {Ω : Set (Vec n)} {y : Vec n} :
    (r, y) ∈ scalarParabolicTerminalFace r₁ Ω ↔ r = r₁ ∧ y ∈ closure Ω := by
  simp [scalarParabolicTerminalFace]

/-- The lateral face `[r₀, r₁] × frontier Ω` of a scalar parabolic cylinder. -/
def scalarParabolicLateralFace {n : ℕ} (r₀ r₁ : ℝ) (Ω : Set (Vec n)) :
    Set (TimeVelocity n) :=
  Set.Icc r₀ r₁ ×ˢ frontier Ω

/-- Membership in the lateral face of a scalar parabolic cylinder. -/
@[simp] theorem mem_scalarParabolicLateralFace_iff {n : ℕ} {r₀ r₁ r : ℝ}
    {Ω : Set (Vec n)} {y : Vec n} :
    (r, y) ∈ scalarParabolicLateralFace r₀ r₁ Ω ↔
      r₀ ≤ r ∧ r ≤ r₁ ∧ y ∈ frontier Ω := by
  constructor
  · rintro ⟨⟨hr₀, hr₁⟩, hy⟩
    exact ⟨hr₀, hr₁, hy⟩
  · rintro ⟨hr₀, hr₁, hy⟩
    exact ⟨⟨hr₀, hr₁⟩, hy⟩

/-- The scalar parabolic operator `∂_r + a : D²_y + b · D_y`. -/
def scalarParabolicOperator {n : ℕ} (a : CoefficientField n)
    (b : ℝ → Vec n → Vec n) (u : TimeVelocity n → ℝ)
    (z : TimeVelocity n) : ℝ :=
  scalarTimeDerivative u z +
    matrixContraction (a z.1 z.2) (scalarSpatialHessian u z) +
    vecDot (b z.1 z.2) (scalarSpatialGradient u z)

/-- Evaluation of the scalar parabolic operator. -/
@[simp] theorem scalarParabolicOperator_apply {n : ℕ} (a : CoefficientField n)
    (b : ℝ → Vec n → Vec n) (u : TimeVelocity n → ℝ)
    (z : TimeVelocity n) :
    scalarParabolicOperator a b u z =
      scalarTimeDerivative u z +
        matrixContraction (a z.1 z.2) (scalarSpatialHessian u z) +
        vecDot (b z.1 z.2) (scalarSpatialGradient u z) :=
  rfl

@[simp] theorem relativeVelocity_self {d : ℕ} (P₀ : KineticPoint d) :
    relativeVelocity P₀ P₀ = 0 := by
  simp [relativeVelocity]

@[simp] theorem relativePosition_self {d : ℕ} (P₀ : KineticPoint d) :
    relativePosition P₀ P₀ = 0 := by
  simp [relativePosition]

@[simp] theorem mem_backwardCylinder_iff
    {d : ℕ} {P₀ P : KineticPoint d} {R : ℝ} :
    P ∈ backwardCylinder P₀ R ↔
      P₀.time - R ^ 2 < P.time ∧ P.time < P₀.time ∧
        P.velocity ∈ euclideanBall P₀.velocity R ∧
        relativePosition P₀ P ∈ euclideanBall 0 (R ^ 3) := by
  rfl

@[simp] theorem mem_kineticBoundary_iff
    {d : ℕ} {P₀ P : KineticPoint d} {R : ℝ} :
    P ∈ kineticBoundary P₀ R ↔
      P ∈ closure (backwardCylinder P₀ R) ∧
        (P.time = P₀.time - R ^ 2 ∨
          P.velocity ∈ euclideanSphere P₀.velocity R ∨
          (relativePosition P₀ P ∈
              euclideanSphere 0 (R ^ 3) ∧
            vecDot (relativeVelocity P₀ P) (relativePosition P₀ P) ≤ 0)) := by
  simp [kineticBoundary, mem_setOf_eq, or_assoc]

/-- Kinetic dilation of ratio `R` followed by Galilean translation by `P₀`. -/
def kineticAffine {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) :
    KineticPoint d → KineticPoint d :=
  fun P =>
    { time := P₀.time + R ^ 2 * P.time
      position := P₀.position + R ^ 3 • P.position +
        (R ^ 2 * P.time) • P₀.velocity
      velocity := P₀.velocity + R • P.velocity }

@[simp] theorem kineticAffine_time
    {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d) :
    (kineticAffine P₀ R P).time = P₀.time + R ^ 2 * P.time := by
  rfl

@[simp] theorem kineticAffine_position
    {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d) :
    (kineticAffine P₀ R P).position =
      P₀.position + R ^ 3 • P.position +
        (R ^ 2 * P.time) • P₀.velocity := by
  rfl

@[simp] theorem kineticAffine_velocity
    {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d) :
    (kineticAffine P₀ R P).velocity = P₀.velocity + R • P.velocity := by
  rfl

@[simp] theorem relativeVelocity_kineticAffine
    {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d) :
    relativeVelocity P₀ (kineticAffine P₀ R P) = R • P.velocity := by
  ext i
  simp [relativeVelocity, kineticAffine]

@[simp] theorem relativePosition_kineticAffine
    {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (P : KineticPoint d) :
    relativePosition P₀ (kineticAffine P₀ R P) = R ^ 3 • P.position := by
  ext i
  simp [relativePosition]
  ring

/-- The forward stack of `backwardCylinder P₀ r` at natural height `m`. -/
def forwardStack {d : ℕ} (P₀ : KineticPoint d) (r : ℝ) (m : ℕ) :
    Set (KineticPoint d) :=
  {P | 0 < P.time - P₀.time ∧
    P.time - P₀.time ≤ m * r ^ 2 ∧
    P.velocity ∈ euclideanBall P₀.velocity r ∧
    relativePosition P₀ P ∈
      euclideanBall 0 ((m + 2 : ℕ) * r ^ 3)}

@[simp] theorem mem_forwardStack_iff
    {d : ℕ} {P₀ P : KineticPoint d} {r : ℝ} {m : ℕ} :
    P ∈ forwardStack P₀ r m ↔
      0 < P.time - P₀.time ∧
        P.time - P₀.time ≤ m * r ^ 2 ∧
        P.velocity ∈ euclideanBall P₀.velocity r ∧
        relativePosition P₀ P ∈
          euclideanBall 0 ((m + 2 : ℕ) * r ^ 3) := by
  rfl

/-- Evaluation of a full kinetic coefficient at an explicit kinetic point. -/
def fullKineticCoefficientAt {d : ℕ} (A : FullKineticCoefficient d)
    (z : KineticPoint d) : Mat d :=
  A z.time z.position z.velocity

@[simp] theorem fullKineticCoefficientAt_apply {d : ℕ}
    (A : FullKineticCoefficient d) (z : KineticPoint d) :
    fullKineticCoefficientAt A z = A z.time z.position z.velocity :=
  rfl

@[simp] theorem backwardOperator_apply {d : ℕ}
    (A : FullKineticCoefficient d) (u : KineticPoint d → ℝ)
    (z : KineticPoint d) :
    backwardOperator A u z =
      kineticTimeDerivative u z +
        vecDot z.velocity (kineticPositionGradient u z) -
          matrixContraction (fullKineticCoefficientAt A z)
            (kineticVelocityHessian u z) :=
  rfl

/-- Lift a time--velocity coefficient without introducing position dependence. -/
def ofTimeVelocityCoefficient {d : ℕ} (A : CoefficientField d) :
    FullKineticCoefficient d :=
  fun t _x v => A t v

@[simp] theorem ofTimeVelocityCoefficient_apply {d : ℕ}
    (A : CoefficientField d) (t : ℝ) (x v : Vec d) :
    ofTimeVelocityCoefficient A t x v = A t v :=
  rfl

@[simp] theorem backwardOperatorOfTimeVelocityCoefficient_apply {d : ℕ}
    (A : CoefficientField d) (u : KineticPoint d → ℝ)
    (z : KineticPoint d) :
    backwardOperatorOfTimeVelocityCoefficient A u z =
      kineticTimeDerivative u z +
        vecDot z.velocity (kineticPositionGradient u z) -
          matrixContraction (A z.time z.velocity)
            (kineticVelocityHessian u z) :=
  rfl

@[simp] theorem autonomousScalarOperator_apply (a : ℝ → ℝ → ℝ)
    (u : KineticPoint 1 → ℝ) (z : KineticPoint 1) :
    autonomousScalarOperator a u z =
      kineticTimeDerivative u z +
        z.velocity 0 * kineticPositionGradient u z 0 -
          a (z.position 0) (z.velocity 0) *
            kineticVelocityHessian u z 0 0 :=
  rfl

/-- The Hessian in the diffused `y` coordinate of a transported point. -/
def diffusedHessian {n : ℕ} (u : KineticPoint n → ℝ)
    (z : KineticPoint n) : Mat n :=
  fun i j =>
    (fderiv ℝ (fun y =>
      kineticPositionGradient u ⟨z.time, y, z.velocity⟩)
      z.position (basisVec i)) j

@[simp] theorem diffusedHessian_apply {n : ℕ}
    (u : KineticPoint n → ℝ) (z : KineticPoint n) (i j : Fin n) :
    diffusedHessian u z i j =
      (fderiv ℝ (fun y =>
        kineticPositionGradient u ⟨z.time, y, z.velocity⟩)
        z.position (basisVec i)) j :=
  rfl

/-- The forward operator with diffusion in `y` and transport in `z`. -/
def transportedForwardOperator {n : ℕ} (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (u : KineticPoint n → ℝ)
    (z : KineticPoint n) : ℝ :=
  kineticTimeDerivative u z +
    matrixContraction (fullKineticCoefficientAt B z) (diffusedHessian u z) +
      vecDot (b z.position) (kineticVelocityGradient u z)

@[simp] theorem transportedForwardOperator_apply {n : ℕ}
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (u : KineticPoint n → ℝ) (z : KineticPoint n) :
    transportedForwardOperator B b u z =
      kineticTimeDerivative u z +
        matrixContraction (fullKineticCoefficientAt B z) (diffusedHessian u z) +
          vecDot (b z.position) (kineticVelocityGradient u z) :=
  rfl

/-- Lift a coefficient independent of the transported `z` coordinate. -/
def zIndependentCoefficient {n : ℕ} (B : CoefficientField n) :
    FullKineticCoefficient n :=
  fun sigma y _z => B sigma y

@[simp] theorem zIndependentCoefficient_apply {n : ℕ}
    (B : CoefficientField n) (sigma : ℝ) (y z : Vec n) :
    zIndependentCoefficient B sigma y z = B sigma y :=
  rfl

/-- The transported operator specialized to a z-independent coefficient. -/
def transportedForwardOperatorOfTimeDiffusedCoefficient {n : ℕ}
    (B : CoefficientField n) (b : Vec n → Vec n)
    (u : KineticPoint n → ℝ) (z : KineticPoint n) : ℝ :=
  transportedForwardOperator (zIndependentCoefficient B) b u z

@[simp] theorem transportedForwardOperatorOfTimeDiffusedCoefficient_apply
    {n : ℕ} (B : CoefficientField n) (b : Vec n → Vec n)
    (u : KineticPoint n → ℝ) (z : KineticPoint n) :
    transportedForwardOperatorOfTimeDiffusedCoefficient B b u z =
      kineticTimeDerivative u z +
        matrixContraction (B z.time z.position) (diffusedHessian u z) +
          vecDot (b z.position) (kineticVelocityGradient u z) :=
  rfl

/-- The ambient fixed-time state `(y, z)`. -/
abbrev EvolutionAmbientState (n : ℕ) := Vec n × Vec n

/-- The moving spatial domain obtained by translating the base domain. -/
def movingDomain {n : ℕ} (Ω : Set (Vec n)) (γ : ℝ → Vec n) (σ : ℝ) :
    Set (Vec n) :=
  translateSet (γ σ) Ω

/-- The open ambient state fiber at a fixed time. -/
def evolutionStateSet {n : ℕ} (Ω : Set (Vec n))
    (γ : ℝ → Vec n) (σ : ℝ) : Set (EvolutionAmbientState n) :=
  movingDomain Ω γ σ ×ˢ Set.univ

/-- The raw `(sigma, (tau, (y, z)))` query carrier. -/
abbrev RawEvolutionQuery (n : ℕ) :=
  ℝ × (ℝ × EvolutionAmbientState n)

/-- A query with valid time order and a source state in the moving fiber. -/
abbrev EvolutionQuery {n : ℕ} (Ω : Set (Vec n))
    (γ : ℝ → Vec n) :=
  {q : RawEvolutionQuery n //
    q.1 ≤ q.2.1 ∧ q.2.2 ∈ evolutionStateSet Ω γ q.1}

/-- One master kernel on all valid source/time queries. -/
structure MovingFiberKernel {n : ℕ} (Ω : Set (Vec n))
    (γ : ℝ → Vec n) where
  master : ProbabilityTheory.Kernel
    (EvolutionQuery Ω γ) (EvolutionAmbientState n)
  /-- Every master output is supported on the open terminal state fiber. -/
  terminal_support : ∀ q : EvolutionQuery Ω γ,
    (master q).restrict (evolutionStateSet Ω γ q.1.2.1) = master q
  /-- The master kernel has sub-Markov mass. -/
  mass_le_one : ∀ q : EvolutionQuery Ω γ, master q Set.univ ≤ 1

/-- Master measures are finite by their sub-Markov bound. -/
instance master_isFiniteMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) : IsFiniteMeasure (K.master q) :=
  ⟨(K.mass_le_one q).trans_lt ENNReal.one_lt_top⟩

/-- Literal Section 3 notation: `movingQuery`. -/
def movingQuery {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d)
    (hv : v ∈ movingDomain Ω γ σ) : EvolutionQuery Ω γ :=
  ⟨(σ, τ, v, z), hστ, hv, mem_univ z⟩

/-- The query lift preserves the two times and both source coordinates. -/
@[simp]
theorem movingQuery_val {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d)
    (hv : v ∈ movingDomain Ω γ σ) :
    (movingQuery σ τ hστ v z hv).val = (σ, τ, v, z) := rfl

/-- A query with ordered times and a source position in the moving domain. -/
abbrev ParabolicEvolutionQuery {n : ℕ} (Ω : Set (Vec n))
    (γ : ℝ → Vec n) :=
  {q : ℝ × (ℝ × Vec n) //
    q.1 ≤ q.2.1 ∧ q.2.2 ∈ movingDomain Ω γ q.1}

/-- Literal Section 3 notation: `scalarQuery`. -/
def scalarQuery {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : Vec d)
    (hv : v ∈ movingDomain Ω γ σ) : ParabolicEvolutionQuery Ω γ :=
  ⟨(σ, τ, v), hστ, hv⟩

/-- The scalar query lift preserves the two times and source position. -/
@[simp]
theorem scalarQuery_val {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : Vec d)
    (hv : v ∈ movingDomain Ω γ σ) :
    (scalarQuery σ τ hστ v hv).val = (σ, τ, v) := rfl

/-- The master kernel is finite by its existing uniform mass bound. -/
instance master_isFiniteKernel {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) : ProbabilityTheory.IsFiniteKernel K.master :=
  ⟨1, ENNReal.one_lt_top, K.mass_le_one⟩

/-- A state whose diffused coordinate lies in the moving spatial domain. -/
abbrev EvolutionState {n : ℕ} (Ω : Set (Vec n))
    (γ : ℝ → Vec n) (σ : ℝ) :=
  {p // p ∈ evolutionStateSet Ω γ σ}

theorem mem_translateSet_iff_sub_mem {d : ℕ}
    {z x : Vec d} {U : Set (Vec d)} :
    x ∈ translateSet z U ↔ x - z ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [sub_eq_add_neg, add_assoc]
  · intro hx
    refine ⟨x - z, hx, ?_⟩
    ext i
    simp [sub_eq_add_neg, add_assoc]

theorem preimage_subRight_eq_translateSet {d : ℕ}
    (z : Vec d) (U : Set (Vec d)) :
    (fun x : Vec d => x - z) ⁻¹' U = translateSet z U := by
  ext x
  simp [mem_translateSet_iff_sub_mem]

/-- Measurability of the ambient moving state fiber. -/
theorem measurableSet_evolutionStateSet {n : ℕ} {Ω : Set (Vec n)}
    {γ : ℝ → Vec n} (hΩ : MeasurableSet Ω) (σ : ℝ) :
    MeasurableSet (evolutionStateSet Ω γ σ) := by
  -- Measurability of the translated moving spatial domain.
  have measurableSet_movingDomain : MeasurableSet (movingDomain Ω γ σ) := by
    rw [movingDomain, ← preimage_subRight_eq_translateSet]
    exact hΩ.preimage (measurable_id.sub measurable_const)
  exact (measurableSet_movingDomain).prod MeasurableSet.univ

/-- The canonical valid query associated with a fixed-time source state. -/
def evolutionQueryOfState {n : ℕ} (Ω : Set (Vec n))
    (γ : ℝ → Vec n) (σ τ : ℝ) (hστ : σ ≤ τ)
    (p : EvolutionState Ω γ σ) : EvolutionQuery Ω γ :=
  ⟨(σ, (τ, p.1)), hστ, p.2⟩

/-- The canonical query lift is measurable on its subtype source. -/
theorem measurable_evolutionQueryOfState {n : ℕ} (Ω : Set (Vec n))
    (γ : ℝ → Vec n) (σ τ : ℝ) (hστ : σ ≤ τ) :
    Measurable (evolutionQueryOfState Ω γ σ τ hστ) := by
  apply Measurable.subtype_mk
  fun_prop

/-- Derive the fixed-time kernel from the one ambient master kernel. -/
noncomputable def MovingFiberKernel.fiberKernel {n : ℕ}
    {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.Kernel
      (EvolutionState Ω γ σ) (EvolutionState Ω γ τ) :=
  ProbabilityTheory.Kernel.comapRight
    (ProbabilityTheory.Kernel.comap K.master
      (evolutionQueryOfState Ω γ σ τ hστ)
      (measurable_evolutionQueryOfState Ω γ σ τ hστ))
    (MeasurableEmbedding.subtype_coe
      (measurableSet_evolutionStateSet hΩ τ))

/-- The derived fiber is the right-measure comap of the master output. -/
theorem MovingFiberKernel.fiberKernel_apply {n : ℕ}
    {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    K.fiberKernel hΩ σ τ hστ p =
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) := by
  rfl

/-- Every derived fiber measure is sub-Markov. -/
theorem MovingFiberKernel.fiberKernel_mass_le_one {n : ℕ}
    {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    K.fiberKernel hΩ σ τ hστ p Set.univ ≤ 1 := by
  rw [MovingFiberKernel.fiberKernel_apply]
  calc
    Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) Set.univ =
        K.master (evolutionQueryOfState Ω γ σ τ hστ p)
          (((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n) '' Set.univ) := (MeasurableEmbedding.subtype_coe
              (measurableSet_evolutionStateSet hΩ τ)).comap_apply _ _
    _ ≤ _ :=
      measure_mono (Set.subset_univ _)
    _ ≤ 1 := K.mass_le_one (evolutionQueryOfState Ω γ σ τ hστ p)

/-- A derived fiber kernel is finite uniformly, by its sub-Markov mass bound. -/
instance fiberKernel_isFiniteKernel {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) : ProbabilityTheory.IsFiniteKernel (K.fiberKernel hΩ σ τ hστ) :=
  ⟨1, ENNReal.one_lt_top, K.fiberKernel_mass_le_one hΩ σ τ hστ⟩

/-- Positive elapsed times strictly below a finite or infinite horizon. -/
abbrev ElapsedTime (S : ℝ≥0∞) := {τ // 0 < τ ∧ ENNReal.ofReal τ < S}

/-- Elapsed-time Lebesgue measure on its literal interval subtype. -/
def elapsedVolume (S : ℝ≥0∞) : Measure (ElapsedTime S) :=
  Measure.comap Subtype.val volume

/-- The elapsed-time carrier is a Borel subset, even at an infinite horizon. -/
theorem measurableSet_elapsedTime (S : ℝ≥0∞) :
    MeasurableSet {τ | 0 < τ ∧ ENNReal.ofReal τ < S} :=
  measurableSet_Ioi.inter (ENNReal.measurable_ofReal measurableSet_Iio)

/-- Elapsed Lebesgue measure is sigma finite for every horizon, including infinity. -/
instance elapsedVolume_sigmaFinite (S : ℝ≥0∞) : SigmaFinite (elapsedVolume S) := by
  apply SigmaFinite.of_map (elapsedVolume S)
     measurable_subtype_coe.aemeasurable
  have heq : (elapsedVolume S).map Subtype.val =
      volume.restrict {τ | 0 < τ ∧ ENNReal.ofReal τ < S} := map_comap_subtype_coe (measurableSet_elapsedTime S) volume
  rw [heq]
  infer_instance

/-- The Green construction has an s-finite elapsed measure for every horizon. -/
instance elapsedVolume_sFinite (S : ℝ≥0∞) : SFinite (elapsedVolume S) := inferInstance

/-- The `(τ, w)` carrier `Y = (0,∞) × ℝ^d` of the position/time marginal. -/
abbrev SlabBase (d : ℕ) := ElapsedTime ⊤ × Vec d

open Complex in
/-- The Fourier-inversion integral `∫ e^{i ξ·z} φ(ξ) dξ` on `ℝ^d`. -/
def vecInvIntegral {d : ℕ} (φ : Vec d → ℂ) (z : Vec d) : ℂ :=
  ∫ ξ, cexp (I * (vecDot ξ z)) * φ ξ

open Complex in
/-- The Fourier transform `ξ ↦ ∫ e^{-i ξ·z} π_y(dz)` of the fibre measure `κ y`. -/
def fiberFourier {Y : Type*} [MeasurableSpace Y] {d : ℕ} (κ : Kernel Y (Vec d)) (ξ : Vec d) (y : Y) : ℂ :=
  ∫ z, cexp (-((vecDot ξ z) * I)) ∂(κ y)

open Complex in
/-- The fibre representative `k̃^ξ(y) = g(y) ∫ e^{-i ξ·z} π_y(dz)` of the Fourier-marginal
density. -/
def fiberDensity {Y : Type*} [MeasurableSpace Y] {d : ℕ} (g : Y → ℝ≥0∞) (κ : Kernel Y (Vec d)) (ξ : Vec d) (y : Y) : ℂ :=
  (g y).toReal * fiberFourier κ ξ y

open Complex in
/-- The fibre density `G(y, z) = (2π)^{-d} Re ∫ e^{i ξ·z} k̃^ξ(y) dξ` obtained by Fourier
inversion. -/
def fiberInversionDensity {Y : Type*} [MeasurableSpace Y] {d : ℕ} (g : Y → ℝ≥0∞) (κ : Kernel Y (Vec d)) (p : Y × Vec d) :
    ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ *
    (vecInvIntegral (fun ξ => fiberDensity g κ ξ p.1) p.2).re)

/-- Elapsed times in the open slab `T < τ < 2T`. -/
def slabTimeSet (T : ℝ) : Set (ElapsedTime ⊤) := {τ | T < τ.1 ∧ τ.1 < 2 * T}

/-- Lebesgue measure on the base `(T,2T) × ℝ^d` of the slab, as a measure on `SlabBase d`. -/
def slabBase (d : ℕ) (T : ℝ) : Measure (SlabBase d) :=
  ((elapsedVolume ⊤).restrict (slabTimeSet T)).prod volume

instance slabBase_sigmaFinite (d : ℕ) (T : ℝ) : SigmaFinite (slabBase d T) := by
  unfold slabBase; infer_instance

/-- The affine change of variables `σ = σ₀ + a τ`, `y = y₀ + c Y`,
`z = z₀ + (a τ) w + e Z` (hat variables `(τ, Y, Z)` to original variables `(σ, y, z)`). -/
structure KineticAffineScaling (d : ℕ) where
  /-- Time scale `a` (the source's `r²`). -/
  a : ℝ
  /-- Diffused-coordinate scale `c` (the source's `r`). -/
  c : ℝ
  /-- Transported-coordinate scale `e` (the source's `r³`). -/
  e : ℝ
  /-- Time origin `σ₀`. -/
  σ₀ : ℝ
  /-- Diffused-coordinate origin `y₀`. -/
  y₀ : Vec d
  /-- Transported-coordinate origin `z₀`. -/
  z₀ : Vec d
  /-- Constant transport velocity subtracted from the drift (the source's `b(v_*)`). -/
  w : Vec d
  a_pos : 0 < a
  c_pos : 0 < c
  e_pos : 0 < e

/-- Original diffused coordinate from the hat one. -/
def KineticAffineScaling.position {d : ℕ} (Φ : KineticAffineScaling d) (Y : Vec d) : Vec d := Φ.y₀ + Φ.c • Y

/-- Hat diffused coordinate from the original one. -/
def KineticAffineScaling.positionInv {d : ℕ} (Φ : KineticAffineScaling d) (y : Vec d) : Vec d := Φ.c⁻¹ • (y - Φ.y₀)

theorem KineticAffineScaling.position_positionInv {d : ℕ} (Φ : KineticAffineScaling d) (y : Vec d) : Φ.position (Φ.positionInv y) = y := by
  unfold position positionInv
  rw [smul_smul, mul_inv_cancel₀ Φ.c_pos.ne', one_smul]
  abel

theorem KineticAffineScaling.positionInv_position {d : ℕ} (Φ : KineticAffineScaling d) (Y : Vec d) : Φ.positionInv (Φ.position Y) = Y := by
  unfold position positionInv
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ Φ.c_pos.ne', one_smul]

theorem KineticAffineScaling.continuous_position {d : ℕ} (Φ : KineticAffineScaling d) : Continuous Φ.position := by
  unfold position
  fun_prop

theorem KineticAffineScaling.continuous_positionInv {d : ℕ} (Φ : KineticAffineScaling d) : Continuous Φ.positionInv := by
  unfold positionInv
  fun_prop

/-- The change of the diffused coordinate as a homeomorphism. -/
def KineticAffineScaling.positionHomeo {d : ℕ} (Φ : KineticAffineScaling d) : Vec d ≃ₜ Vec d where
  toFun := Φ.position
  invFun := Φ.positionInv
  left_inv := Φ.positionInv_position
  right_inv := Φ.position_positionInv
  continuous_toFun := Φ.continuous_position
  continuous_invFun := Φ.continuous_positionInv

@[simp] theorem KineticAffineScaling.positionHomeo_apply {d : ℕ} (Φ : KineticAffineScaling d) (Y : Vec d) : Φ.positionHomeo Y = Φ.position Y := rfl

/-- Original transported coordinate from the hat one, at hat time `τ`. -/
def KineticAffineScaling.transport {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) (Z : Vec d) : Vec d :=
  Φ.z₀ + (Φ.a * τ) • Φ.w + Φ.e • Z

/-- Hat transported coordinate from the original one, at hat time `τ`. -/
def KineticAffineScaling.transportInv {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) (z : Vec d) : Vec d :=
  Φ.e⁻¹ • (z - Φ.z₀ - (Φ.a * τ) • Φ.w)

theorem KineticAffineScaling.transport_transportInv {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) (z : Vec d) :
    Φ.transport τ (Φ.transportInv τ z) = z := by
  unfold transport transportInv
  rw [smul_smul, mul_inv_cancel₀ Φ.e_pos.ne', one_smul]
  abel

theorem KineticAffineScaling.transportInv_transport {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) (Z : Vec d) :
    Φ.transportInv τ (Φ.transport τ Z) = Z := by
  unfold transport transportInv
  have : Φ.z₀ + (Φ.a * τ) • Φ.w + Φ.e • Z - Φ.z₀ - (Φ.a * τ) • Φ.w = Φ.e • Z := by abel
  rw [this, smul_smul, inv_mul_cancel₀ Φ.e_pos.ne', one_smul]

theorem KineticAffineScaling.continuous_transport {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) : Continuous (Φ.transport τ) := by
  unfold transport
  fun_prop

theorem KineticAffineScaling.continuous_transportInv {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) : Continuous (Φ.transportInv τ) := by
  unfold transportInv
  fun_prop

/-- The change of the ambient fixed-time state `(y, z)`, hat to original, at hat time `τ`. -/
def KineticAffineScaling.ambientHomeo {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) : EvolutionAmbientState d ≃ₜ EvolutionAmbientState d where
  toFun x := (Φ.position x.1, Φ.transport τ x.2)
  invFun x := (Φ.positionInv x.1, Φ.transportInv τ x.2)
  left_inv x := by
    simp [Φ.positionInv_position, Φ.transportInv_transport]
  right_inv x := by
    simp [Φ.position_positionInv, Φ.transport_transportInv]
  continuous_toFun := (Φ.continuous_position.comp continuous_fst).prodMk
    ((Φ.continuous_transport τ).comp continuous_snd)
  continuous_invFun := (Φ.continuous_positionInv.comp continuous_fst).prodMk
    ((Φ.continuous_transportInv τ).comp continuous_snd)

@[simp] theorem KineticAffineScaling.ambientHomeo_apply {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) (x : EvolutionAmbientState d) :
    Φ.ambientHomeo τ x = (Φ.position x.1, Φ.transport τ x.2) := rfl

@[simp] theorem KineticAffineScaling.ambientHomeo_symm_apply {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) (x : EvolutionAmbientState d) :
    (Φ.ambientHomeo τ).symm x = (Φ.positionInv x.1, Φ.transportInv τ x.2) := rfl

/-- The ambient change of variables as a measurable equivalence. -/
def KineticAffineScaling.ambientEquiv {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) : EvolutionAmbientState d ≃ᵐ EvolutionAmbientState d :=
  (Φ.ambientHomeo τ).toMeasurableEquiv

@[simp] theorem KineticAffineScaling.ambientEquiv_apply {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) (x : EvolutionAmbientState d) :
    Φ.ambientEquiv τ x = (Φ.position x.1, Φ.transport τ x.2) := rfl

@[simp] theorem KineticAffineScaling.ambientEquiv_symm_apply {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) (x : EvolutionAmbientState d) :
    (Φ.ambientEquiv τ).symm x = (Φ.positionInv x.1, Φ.transportInv τ x.2) := rfl

/-- Original time from hat time. -/
def KineticAffineScaling.time {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) : ℝ := Φ.σ₀ + Φ.a * τ

/-- The change of variables on kinetic points `(τ, Y, Z) ↦ (σ, y, z)`. -/
def KineticAffineScaling.point {d : ℕ} (Φ : KineticAffineScaling d) (p : KineticPoint d) : KineticPoint d :=
  ⟨Φ.time p.time, Φ.position p.position, Φ.transport p.time p.velocity⟩

@[simp] theorem KineticAffineScaling.point_time {d : ℕ} (Φ : KineticAffineScaling d) (p : KineticPoint d) : (Φ.point p).time = Φ.time p.time := rfl

@[simp] theorem KineticAffineScaling.point_position {d : ℕ} (Φ : KineticAffineScaling d) (p : KineticPoint d) :
    (Φ.point p).position = Φ.position p.position := rfl

@[simp] theorem KineticAffineScaling.point_velocity {d : ℕ} (Φ : KineticAffineScaling d) (p : KineticPoint d) :
    (Φ.point p).velocity = Φ.transport p.time p.velocity := rfl

/-- The rescaled coefficient `B̂(τ, Y, Z) = (a / c²) B(σ, y, z)`. -/
def KineticAffineScaling.coefficient {d : ℕ} (Φ : KineticAffineScaling d) (B : FullKineticCoefficient d) : FullKineticCoefficient d :=
  fun τ Y Z => (Φ.a / Φ.c ^ 2) • B (Φ.time τ) (Φ.position Y) (Φ.transport τ Z)

@[simp] theorem KineticAffineScaling.coefficient_apply {d : ℕ} (Φ : KineticAffineScaling d) (B : FullKineticCoefficient d) (τ : ℝ) (Y Z : Vec d) :
    Φ.coefficient B τ Y Z =
      (Φ.a / Φ.c ^ 2) • B (Φ.time τ) (Φ.position Y) (Φ.transport τ Z) := rfl

/-- The rescaled drift `b̂(Y) = (a / e) (b(y₀ + c Y) - w)`. -/
def KineticAffineScaling.drift {d : ℕ} (Φ : KineticAffineScaling d) (b : Vec d → Vec d) : Vec d → Vec d :=
  fun Y => (Φ.a / Φ.e) • (b (Φ.position Y) - Φ.w)

@[simp] theorem KineticAffineScaling.drift_apply {d : ℕ} (Φ : KineticAffineScaling d) (b : Vec d → Vec d) (Y : Vec d) :
    Φ.drift b Y = (Φ.a / Φ.e) • (b (Φ.position Y) - Φ.w) := rfl

open Matrix in
/-- The viscous transported operator `L_ε u = ∂σ u + B : D_y² u + b(y) · ∇_z u + ε Δ_z u`
at a kinetic point `(σ, y, z)`; `ε = 0` is `transportedForwardOperator`. -/
def viscousTransportedOperator {n : ℕ} (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (ε : ℝ) (u : KineticPoint n → ℝ)
    (p : KineticPoint n) : ℝ :=
  transportedForwardOperator B b u p +
    ε * ∑ i, kineticVelocityHessian u p i i

open Matrix in
/-- At `ε = 0` the viscous operator is the transported forward operator. -/
@[simp] theorem viscousTransportedOperator_zero {n : ℕ}
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (u : KineticPoint n → ℝ) (p : KineticPoint n) :
    viscousTransportedOperator B b 0 u p = transportedForwardOperator B b u p := by
  simp [viscousTransportedOperator]

/-- Every master kernel is a finite kernel, by its sub-Markov bound. -/
instance isFiniteKernel_master {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) : IsFiniteKernel K.master :=
  ⟨1, ENNReal.one_lt_top, fun q => by simpa using K.mass_le_one q⟩

/-- The hat moving domains are the preimages of the original ones:
`movingDomain Ω̂ γ̂ τ = {Y | y₀ + c Y ∈ movingDomain Ω γ (σ₀ + a τ)}`. -/
def KineticAffineScaling.MapsDomain {d : ℕ} (Φ : KineticAffineScaling d) (Ω : Set (Vec d)) (γ : ℝ → Vec d)
    (Ω' : Set (Vec d)) (γ' : ℝ → Vec d) : Prop :=
  ∀ τ, movingDomain Ω' γ' τ = Φ.position ⁻¹' movingDomain Ω γ (Φ.time τ)

/-- Push a kernel forward by a family of measurable equivalences depending on the source. -/
def depMap {α β β' : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β'] (κ : Kernel α β) [IsSFiniteKernel κ] (g : α → β ≃ᵐ β')
    (_hg : Measurable fun p : α × β => g p.1 p.2) : Kernel α β' :=
  (Kernel.id ×ₖ κ).map (fun p => g p.1 p.2)

theorem KineticAffineScaling.MapsDomain.mem_iff {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) (Y : Vec d) :
    Y ∈ movingDomain Ω' γ' τ ↔ Φ.position Y ∈ movingDomain Ω γ (Φ.time τ) := by
  rw [h τ]
  rfl

theorem KineticAffineScaling.MapsDomain.stateSet_mem_iff {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ)
    (x : EvolutionAmbientState d) :
    x ∈ evolutionStateSet Ω' γ' τ ↔
      Φ.ambientEquiv τ x ∈ evolutionStateSet Ω γ (Φ.time τ) := by
  simp [evolutionStateSet, h.mem_iff]

theorem KineticAffineScaling.time_le_iff {d : ℕ} (Φ : KineticAffineScaling d) {x y : ℝ} : Φ.time x ≤ Φ.time y ↔ x ≤ y := by
  unfold time
  constructor
  · intro h
    exact le_of_mul_le_mul_left (by linarith) Φ.a_pos
  · intro h
    nlinarith [Φ.a_pos]

/-- The change of variables on raw queries `(σ, (τ, (y, z)))`. -/
def KineticAffineScaling.rawQuery {d : ℕ} (Φ : KineticAffineScaling d) (q : RawEvolutionQuery d) : RawEvolutionQuery d :=
  (Φ.time q.1, (Φ.time q.2.1, (Φ.position q.2.2.1, Φ.transport q.1 q.2.2.2)))

/-- The change of variables on queries, rescaled to original. -/
def KineticAffineScaling.queryMap {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (q : EvolutionQuery Ω' γ') :
    EvolutionQuery Ω γ :=
  ⟨Φ.rawQuery q.1, Φ.time_le_iff.2 q.2.1, (h.stateSet_mem_iff q.1.1 q.1.2.2).1 q.2.2⟩

theorem KineticAffineScaling.continuous_rawQuery {d : ℕ} (Φ : KineticAffineScaling d) : Continuous Φ.rawQuery := by
  unfold rawQuery time position transport
  fun_prop

theorem KineticAffineScaling.measurable_queryMap {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') : Measurable (queryMap h) :=
  Measurable.subtype_mk (Φ.continuous_rawQuery.measurable.comp measurable_subtype_coe)

theorem KineticAffineScaling.continuous_ambientSymm {d : ℕ} (Φ : KineticAffineScaling d) :
    Continuous (fun p : ℝ × EvolutionAmbientState d => (Φ.ambientEquiv p.1).symm p.2) := by
  simp only [ambientEquiv_symm_apply]
  unfold positionInv transportInv
  fun_prop

theorem KineticAffineScaling.measurable_outEquiv {d : ℕ} {Φ : KineticAffineScaling d} (Ω' : Set (Vec d)) (γ' : ℝ → Vec d) :
    Measurable (fun p : EvolutionQuery Ω' γ' × EvolutionAmbientState d =>
      (Φ.ambientEquiv p.1.1.2.1).symm p.2) :=
  Φ.continuous_ambientSymm.measurable.comp
    ((measurable_fst.comp (measurable_snd.comp (measurable_subtype_coe.comp
      measurable_fst))).prodMk measurable_snd)

/-- The pushed-forward master kernel. -/
def KineticAffineScaling.pushMaster {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (K : MovingFiberKernel Ω γ) :
    Kernel (EvolutionQuery Ω' γ') (EvolutionAmbientState d) :=
  depMap (K.master.comap (queryMap h) (measurable_queryMap h))
    (fun q => (Φ.ambientEquiv q.1.2.1).symm) (measurable_outEquiv Ω' γ')

theorem depMap_apply {α β β' : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β'] (κ : Kernel α β) [IsSFiniteKernel κ] (g : α → β ≃ᵐ β')
    (hg : Measurable fun p : α × β => g p.1 p.2) (a : α) :
    depMap κ g hg a = (κ a).map (g a) := by
  rw [depMap, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hg measurable_prodMk_left]
  rfl

theorem KineticAffineScaling.pushMaster_apply {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω' γ') :
    pushMaster h K q = (K.master (queryMap h q)).map (Φ.ambientEquiv q.1.2.1).symm := by
  rw [pushMaster, depMap_apply, Kernel.comap_apply]

/-- The pushed-forward moving-fiber kernel
`K̂.master q' = (K.master (Φ q')).map (Φ_{τ'})⁻¹`. -/
def KineticAffineScaling.pushKernel {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (K : MovingFiberKernel Ω γ) :
    MovingFiberKernel Ω' γ' where
  master := pushMaster h K
  terminal_support := by
    intro q
    rw [pushMaster_apply]
    have hset : (Φ.ambientEquiv q.1.2.1).symm ⁻¹' evolutionStateSet Ω' γ' q.1.2.1 =
        evolutionStateSet Ω γ (Φ.time q.1.2.1) := by
      ext x
      rw [mem_preimage, h.stateSet_mem_iff, MeasurableEquiv.apply_symm_apply]
    rw [(Φ.ambientEquiv q.1.2.1).symm.measurableEmbedding.restrict_map, hset]
    exact congrArg (Measure.map _) (K.terminal_support (queryMap h q))
  mass_le_one := by
    intro q
    rw [pushMaster_apply, Measure.map_apply (Φ.ambientEquiv q.1.2.1).symm.measurable
      MeasurableSet.univ, preimage_univ]
    exact K.mass_le_one (queryMap h q)

@[simp] theorem KineticAffineScaling.pushKernel_master {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (K : MovingFiberKernel Ω γ) :
    (pushKernel h K).master = pushMaster h K := rfl

/-- A measurable equivalence restricts to measurable equivalences of subtypes. -/
def measurableEquivSubtype {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {p : α → Prop} {q : β → Prop} (h : ∀ x, p x ↔ q (e x)) :
    {x // p x} ≃ᵐ {y // q y} where
  toEquiv := e.toEquiv.subtypeEquiv h
  measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk

@[simp] theorem coe_measurableEquivSubtype {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) {p : α → Prop} {q : β → Prop}
    (h : ∀ x, p x ↔ q (e x)) (x : {x // p x}) :
    ((measurableEquivSubtype e h x : {y // q y}) : β) = e x := rfl

@[simp] theorem coe_measurableEquivSubtype_symm {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) {p : α → Prop} {q : β → Prop}
    (h : ∀ x, p x ↔ q (e x)) (y : {y // q y}) :
    (((measurableEquivSubtype e h).symm y : {x // p x}) : α) = e.symm y := rfl

/-- The change of variables on moving fibre states, hat to original. -/
def KineticAffineScaling.stateEquiv {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) :
    EvolutionState Ω' γ' τ ≃ᵐ EvolutionState Ω γ (Φ.time τ) :=
  measurableEquivSubtype (Φ.ambientEquiv τ) (h.stateSet_mem_iff τ)

@[simp] theorem KineticAffineScaling.coe_stateEquiv {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ)
    (p : EvolutionState Ω' γ' τ) :
    ((stateEquiv h τ p : EvolutionState Ω γ (Φ.time τ)) : EvolutionAmbientState d) =
      Φ.ambientEquiv τ p.1 := rfl

@[simp] theorem KineticAffineScaling.coe_stateEquiv_symm {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ)
    (p : EvolutionState Ω γ (Φ.time τ)) :
    (((stateEquiv h τ).symm p : EvolutionState Ω' γ' τ) : EvolutionAmbientState d) =
      (Φ.ambientEquiv τ).symm p.1 := rfl

/-- The affine change of the diffused coordinate as a measurable equivalence. -/
def KineticAffineScaling.positionEquiv {d : ℕ} (Φ : KineticAffineScaling d) : Vec d ≃ᵐ Vec d :=
  Φ.positionHomeo.toMeasurableEquiv

@[simp] theorem KineticAffineScaling.positionEquiv_apply {d : ℕ} (Φ : KineticAffineScaling d) (Y : Vec d) :
    Φ.positionEquiv Y = Φ.position Y := rfl

/-- The backward scalar operator with its source zero-order term. -/
def scalarParabolicZeroOrderOperator {n : ℕ}
    (a : CoefficientField n)
    (b : ℝ → Vec n → Vec n)
    (c : ℝ → Vec n → ℝ)
    (u : TimeVelocity n → ℝ)
    (z : TimeVelocity n) : ℝ :=
  scalarParabolicOperator a b u z + c z.1 z.2 * u z

/-- Evaluation of the scalar parabolic operator with its zero-order term. -/
@[simp] theorem scalarParabolicZeroOrderOperator_apply {n : ℕ}
    (a : CoefficientField n)
    (b : ℝ → Vec n → Vec n)
    (c : ℝ → Vec n → ℝ)
    (u : TimeVelocity n → ℝ)
    (z : TimeVelocity n) :
    scalarParabolicZeroOrderOperator a b c u z =
      scalarTimeDerivative u z +
        matrixContraction (a z.1 z.2) (scalarSpatialHessian u z) +
        vecDot (b z.1 z.2) (scalarSpatialGradient u z) +
        c z.1 z.2 * u z :=
  rfl

/-- Membership uses the literal time interval and round unit ball. -/
@[simp] theorem mem_krylovCylinder_iff {N : ℕ} (t₀ h : ℝ) (v₀ : Vec N)
    (z : TimeVelocity N) :
    z ∈ krylovCylinder t₀ h v₀ ↔
      t₀ - h < z.1 ∧ z.1 < t₀ ∧ z.2 ∈ euclideanBall v₀ 1 := by
  simp [krylovCylinder, Set.mem_prod, Set.mem_Ioo, and_assoc]

/-- Product Lebesgue volume is an additive Haar measure on time--velocity space. -/
instance timeVelocityVolumeIsAddHaar (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (TimeVelocity d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- The derivative of parabolic affine scaling. -/
def parabolicLinear {d : ℕ} (r : ℝ) :
    TimeVelocity d →L[ℝ] TimeVelocity d :=
  ((r ^ 2) • ContinuousLinearMap.fst ℝ ℝ (Vec d)).prod
    (r • ContinuousLinearMap.snd ℝ ℝ (Vec d))

end KineticAleksandrovChallenge

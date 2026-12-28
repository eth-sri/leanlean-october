module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.GaussianBarrierOverlapCompare
public import HypoellipticAleksandrov.Holder.IsSmoothNearSlices
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.UniformSpace.HeineCantor
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Constructions.SumProd
public import HypoellipticAleksandrov.Holder.StackRelativePath
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology MatrixOrder Matrix.Norms.Elementwise ContDiff

namespace KineticAleksandrovChallenge

/-- The terminal face supplies an exit-boundary point for every positive-radius cylinder. -/
theorem comparison_exitBoundary_nonempty {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    (exitBoundary Z₀ R hR).Nonempty := by
  let P : KineticPoint d := ⟨Z₀.time + R ^ 2,Z₀.position + R ^ 2 • Z₀.velocity,Z₀.velocity⟩
  refine ⟨P,(mem_exitBoundary_iff Z₀ P R hR).2 ⟨?_,Or.inl rfl⟩⟩
  rw [comparison_closure_forwardCylinder_eq]
  have hx : relativePosition Z₀ P = 0 := by
    ext i
    simp only [relativePosition,P,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul]
    ring
  change (Z₀.time ≤ Z₀.time + R ^ 2 ∧ Z₀.time + R ^ 2 ≤ Z₀.time + R ^ 2) ∧
    relativePosition Z₀ P ∈ euclideanClosedBall 0 (R ^ 3) ∧
    relativeVelocity Z₀ P ∈ euclideanClosedBall 0 R
  rw [hx]
  simp [P,relativeVelocity,euclideanClosedBall,vecDot,sq_nonneg]

/-- The general forward operator is additive on its source classical class. -/
theorem comparison_forwardOperator_add {d : ℕ} {u v : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D) (hv : IsKineticC112On v D)
    (A : FullKineticCoefficient d) {P : KineticPoint d} (hP : P ∈ D) :
    forwardKineticOperator A (fun Q => u Q + v Q) P =
      forwardKineticOperator A u P + forwardKineticOperator A v P := by
  rw [forwardKineticOperator_apply,
    comparison_time_add (hu.timeSlice_differentiableAt hP) (hv.timeSlice_differentiableAt hP),
    show kineticPositionGradient (fun Q => u Q + v Q) P =
      kineticPositionGradient u P + kineticPositionGradient v P from classicalGradient_add
        ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))
        ((hv.positionSlice_contDiffAt hP).differentiableAt (by norm_num)),
    comparison_hessian_add (hu.velocitySlice_contDiffAt hP) (hv.velocitySlice_contDiffAt hP)]
  simp [matrixContraction_add_right, vecDot, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, forwardKineticOperator_apply]
  ring

/-- The general forward operator is homogeneous on its source classical class. -/
theorem comparison_forwardOperator_const_mul {d : ℕ} {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D) (c : ℝ)
    (A : FullKineticCoefficient d) {P : KineticPoint d} (hP : P ∈ D) :
    forwardKineticOperator A (fun Q => c * u Q) P = c * forwardKineticOperator A u P := by
  rw [forwardKineticOperator_apply,
    show kineticTimeDerivative (fun Q => c * u Q) P = c * kineticTimeDerivative u P from
      deriv_const_mul c (hu.timeSlice_differentiableAt hP),
    show kineticPositionGradient (fun Q => c * u Q) P = c • kineticPositionGradient u P from
      classicalGradient_const_mul c
        ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))]
  have hh : kineticVelocityHessian (fun Q => c * u Q) P = c • kineticVelocityHessian u P := by
    simp [kineticVelocityHessian_eq_sliceHessian]
    exact sliceHessian_const_mul c (hu.velocitySlice_contDiffAt hP)
  rw [hh]
  simp [vecDot, smul_eq_mul, forwardKineticOperator_apply]
  rw [show (∑ i, P.velocity i * (c * kineticPositionGradient u P i)) =
    c * ∑ i, P.velocity i * kineticPositionGradient u P i by
      rw [Finset.mul_sum]
      grind]
  ring

/-- The terminal-time affine function has unit time derivative and zero spatial derivatives. -/
theorem comparison_time_sub_formulas {d : ℕ} (T : ℝ) (P : KineticPoint d) :
    kineticTimeDerivative (fun Q => Q.time - T) P = 1 ∧
    kineticPositionGradient (fun Q => Q.time - T) P = 0 ∧
    kineticVelocityGradient (fun Q => Q.time - T) P = 0 ∧
    kineticVelocityHessian (fun Q => Q.time - T) P = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [kineticTimeDerivative]
    simp
  · ext i
    simp [kineticPositionGradient, classicalGradient]
  · ext i
    simp [kineticVelocityGradient]
  · have hg : (classicalGradient (fun _ : Vec d => P.time - T)) = fun _ => 0 := by
      aesop
    unfold kineticVelocityHessian
    aesop

/-- The forward operator of the terminal-time affine function equals one. -/
theorem comparison_forwardOperator_time_sub {d : ℕ}
    (A : FullKineticCoefficient d) (T : ℝ) (P : KineticPoint d) :
    forwardKineticOperator A (fun Q => Q.time - T) P = 1 := by
  obtain ⟨ht,hx,_,hv⟩ := comparison_time_sub_formulas T P
  rw [forwardKineticOperator_apply,ht,hx,hv]
  simp [vecDot]

/-- The exact source tilt preserves regularity and is a strict subsolution at positive points. -/
theorem comparison_strictification {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (A : FullKineticCoefficient d) (u : KineticPoint d → ℝ)
    (hu : IsKineticC112On u (forwardCylinder Z₀ R hR))
    (hsub : ∀ P ∈ forwardCylinder Z₀ R hR, 0 < u P →
      0 ≤ forwardKineticOperator A u P) (ε : ℝ) (hε : 0 < ε) :
    let w := fun P => u P + ε * (P.time - Z₀.time - R ^ 2)
    (∀ P ∈ closure (forwardCylinder Z₀ R hR), w P ≤ u P) ∧
      IsKineticC112On w (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR, 0 < w P →
        ε ≤ forwardKineticOperator A w P) := by
  let T := Z₀.time + R ^ 2
  simp only [sub_sub]
  -- The time-affine function is in the source classical class on every set.
  have comparison_regular_time_sub : IsKineticC112On (fun Q => Q.time - T) (forwardCylinder Z₀ R hR) := by
    refine ⟨(continuous_time.sub continuous_const).continuousOn,
      fun _ _ => differentiableAt_id.sub_const T,
      fun P _ => (show ContDiffAt ℝ 1 (fun _ : Vec d => P.time - T) P.position from
        contDiffAt_const),
      fun P _ => (show ContDiffAt ℝ 2 (fun _ : Vec d => P.time - T) P.velocity from
        contDiffAt_const),?_,?_,?_,?_⟩
    · rw [funext fun P => (comparison_time_sub_formulas T P).1]
      exact continuousOn_const
    · rw [funext fun P => (comparison_time_sub_formulas T P).2.1]
      exact continuousOn_const
    · rw [funext fun P => (comparison_time_sub_formulas T P).2.2.1]
      exact continuousOn_const
    · rw [funext fun P => (comparison_time_sub_formulas T P).2.2.2]
      exact continuousOn_const
  have ht := comparison_regular_time_sub
  have hle : ∀ P ∈ closure (forwardCylinder Z₀ R hR),
      u P + ε * (P.time - T) ≤ u P := by
    intro P hP
    have hp := (closure_forwardCylinder_bounds Z₀ R hR hP).1.2
    change P.time ≤ T at hp
    nlinarith
  refine ⟨hle,comparison_regular_add hu (comparison_regular_const_mul ht ε),?_⟩
  intro P hP hpos
  rw [comparison_forwardOperator_add hu (comparison_regular_const_mul ht ε) A hP,
    comparison_forwardOperator_const_mul ht ε A hP,comparison_forwardOperator_time_sub]
  have hup := lt_of_lt_of_le hpos (hle P (subset_closure hP))
  grind

/-- Literal inner scaling factor, restricted to the source parameter carrier. -/
def innerRatio (R : ℝ) (hR : 0 < R) (δ : ℝ)
    (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : ℝ :=
  Real.sqrt (1 - 2 * δ / R ^ 2)

/-- The explicit inner cylinder in the original centre's relative coordinates. -/
def innerCylinder {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : Set (KineticPoint d) :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  {P | Z₀.time + δ < P.time ∧ P.time < Z₀.time + R ^ 2 - δ ∧
    relativeVelocity Z₀ P ∈ euclideanBall 0 (ρ * R) ∧
    relativePosition Z₀ P ∈ euclideanBall 0 (ρ ^ 3 * R ^ 3)}

/-- The inner cylinder's centre as a genuine forward kinetic cylinder. -/
def innerCentre {d : ℕ} (Z₀ : KineticPoint d) (δ : ℝ) : KineticPoint d :=
  ⟨Z₀.time + δ, Z₀.position + δ • Z₀.velocity, Z₀.velocity⟩

/-- The inner exit boundary is the exit boundary of the identified inner cylinder. -/
def innerExitBoundary {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : Set (KineticPoint d) :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ∩
    ({P | P.time = Z₀.time + R ^ 2 - δ} ∪
      {P | relativeVelocity Z₀ P ∈ euclideanSphere 0 (ρ * R)} ∪
      {P | relativePosition Z₀ P ∈ euclideanSphere 0 (ρ ^ 3 * R ^ 3) ∧
        0 ≤ vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P)})

/-- Complete membership characterization of the literal inner cylinder. -/
theorem mem_innerCylinder_iff {d : ℕ} (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt ↔
      Z₀.time + δ < P.time ∧ P.time < Z₀.time + R ^ 2 - δ ∧
        relativeVelocity Z₀ P ∈ euclideanBall 0
          (innerRatio R hR δ hδ0 hδlt * R) ∧
        relativePosition Z₀ P ∈ euclideanBall 0
          ((innerRatio R hR δ hδ0 hδlt) ^ 3 * R ^ 3) := Iff.rfl

/-- Positivity and the exact squared-radius identity for inner scaling. -/
theorem innerRatio_spec (R : ℝ) (hR : 0 < R) (δ : ℝ)
    (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    0 < innerRatio R hR δ hδ0 hδlt ∧ innerRatio R hR δ hδ0 hδlt < 1 ∧
      (innerRatio R hR δ hδ0 hδlt) ^ 2 * R ^ 2 = R ^ 2 - 2 * δ := by
  have hr2 := sq_pos_of_pos hR
  have hdiv : 0 < 2 * δ / R ^ 2 := div_pos (by linarith) hr2
  have hdivlt : 2 * δ / R ^ 2 < 1 := (div_lt_one hr2).2 (by linarith)
  unfold innerRatio
  exact ⟨Real.sqrt_pos.2 (by linarith), (Real.sqrt_lt' (by norm_num)).2 (by linarith), by grind⟩

/-- Shifting to the inner centre does not change the relative coordinates. -/
theorem innerCentre_relative {d : ℕ} (Z₀ P : KineticPoint d) (δ : ℝ) :
    relativePosition (innerCentre Z₀ δ) P = relativePosition Z₀ P ∧
      relativeVelocity (innerCentre Z₀ δ) P = relativeVelocity Z₀ P := by
  constructor
  · ext i
    simp [innerCentre, relativePosition]
    ring
  · rfl

/-- Inner cylinder identification, with radius positivity supplied as part of the result. -/
theorem innerCylinder_eq_forwardCylinder {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    ∃ hr ,
      innerCylinder Z₀ R hR δ hδ0 hδlt =
        forwardCylinder (innerCentre Z₀ δ) (innerRatio R hR δ hδ0 hδlt * R) hr := by
  obtain ⟨hρ, _, hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  refine ⟨mul_pos hρ hR, ?_⟩
  ext P
  rw [mem_innerCylinder_iff, mem_forwardCylinder_iff, (innerCentre_relative Z₀ P δ).1]
  have hv : P.velocity ∈ euclideanBall (innerCentre Z₀ δ).velocity
      (innerRatio R hR δ hδ0 hδlt * R) ↔
      relativeVelocity Z₀ P ∈ euclideanBall 0 (innerRatio R hR δ hδ0 hδlt * R) := by
    simp [euclideanBall, euclideanSqDist, relativeVelocity, innerCentre]
  rw [hv, mul_pow]
  simp [innerCentre]
  grind

/-- Inner closures obey the explicit weak coordinate bounds. -/
theorem closure_innerCylinder_bounds {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ⊆
      relativeClosedBox Z₀ (Z₀.time+δ) (Z₀.time+R^2-δ)
        (innerRatio R hR δ hδ0 hδlt * R)
        ((innerRatio R hR δ hδ0 hδlt)^3 * R^3) := by
  have hρ := (innerRatio_spec R hR δ hδ0 hδlt).1
  apply closure_minimal
  · intro P hP
    rcases hP with ⟨h1,h2,hv,hx⟩
    exact ⟨⟨h1.le,h2.le⟩, euclideanBall_subset_euclideanClosedBall _ _ hx,
      euclideanBall_subset_euclideanClosedBall _ _ hv⟩
  · exact (isCompact_relativeClosedBox Z₀ _ _ _ _ (mul_pos hρ hR).le
      (mul_nonneg (pow_nonneg hρ.le 3) (pow_nonneg hR.le 3))).isClosed

/-- Inner-cylinder closure is contained in the original open cylinder. -/
theorem closure_innerCylinder_subset {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ⊆ forwardCylinder Z₀ R hR := by
  obtain ⟨hρ,hρ1,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  intro P hP
  rcases closure_innerCylinder_bounds Z₀ R hR δ hδ0 hδlt hP with ⟨⟨h1,h2⟩,hx,hv⟩
  change Z₀.time + δ ≤ P.time at h1
  change P.time ≤ Z₀.time + R^2 - δ at h2
  change relativeVelocity Z₀ P ∈ euclideanClosedBall 0
    (innerRatio R hR δ hδ0 hδlt * R) at hv
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have hb := euclideanClosedBall_subset_euclideanBall (mul_pos hρ hR).le
      (show innerRatio R hR δ hδ0 hδlt * R < R by nlinarith) hv
    simpa [euclideanBall, euclideanSqDist, relativeVelocity] using hb
  · apply euclideanClosedBall_subset_euclideanBall
      (mul_nonneg (pow_nonneg hρ.le 3) (pow_nonneg hR.le 3)) _ hx
    have hp : (innerRatio R hR δ hδ0 hδlt)^3 < 1 := pow_lt_one₀ hρ.le hρ1 (by norm_num)
    nlinarith [pow_pos hR 3]

/-- Every interior point lies in all sufficiently near-to-original inner cylinders. -/
theorem innerCylinder_exhaustion {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    ∀ P ∈ forwardCylinder Z₀ R hR, ∃ η , 0 < η ∧
      ∀ δ hδ0 hδlt, δ < η →
        P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt := by
  intro P hP
  let ρ := fun δ => Real.sqrt (1 - 2 * δ / R^2)
  have hc : Continuous ρ :=
    Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_const.mul continuous_id).div_const _))
  let E := {δ | Z₀.time + δ < P.time ∧ P.time < Z₀.time + R^2 - δ ∧
    euclideanSqDist (relativeVelocity Z₀ P) 0 < (ρ δ * R)^2 ∧
    euclideanSqDist (relativePosition Z₀ P) 0 < ((ρ δ)^3 * R^3)^2}
  have h0 : 0 ∈ E := by
    rcases hP with ⟨h1,h2,hv,hx⟩
    have hv' : euclideanSqDist (relativeVelocity Z₀ P) 0 < R^2 := by
      simpa [euclideanBall, euclideanSqDist, relativeVelocity] using hv
    aesop
  obtain ⟨η,hη,he⟩ := Metric.mem_nhds_iff.mp (((isOpen_lt (continuous_const.add continuous_id) continuous_const).inter
      ((isOpen_lt continuous_const ((continuous_const.add continuous_const).sub
        continuous_id)).inter
      ((isOpen_lt continuous_const ((hc.mul continuous_const).pow 2)).inter
        (isOpen_lt continuous_const (((hc.pow 3).mul continuous_const).pow 2))))).mem_nhds h0)
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη
  exact he (by simpa [Real.dist_eq,abs_of_pos hδ0])

/-- Complete literal membership characterization of the inner exit boundary. -/
theorem mem_innerExitBoundary_iff {d : ℕ}
    (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt ↔
      let ρ := innerRatio R hR δ hδ0 hδlt
      P ∈ closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ∧
        (P.time = Z₀.time + R ^ 2 - δ ∨
          relativeVelocity Z₀ P ∈ euclideanSphere 0 (ρ * R) ∨
          (relativePosition Z₀ P ∈ euclideanSphere 0
            (ρ ^ 3 * R ^ 3) ∧
            0 ≤ vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P))) := by
  dsimp only [innerExitBoundary]
  aesop

/-- Inner boundary identification uses no arbitrary positive-radius witness. -/
theorem innerExitBoundary_eq_exitBoundary {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    ∃ hr ,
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

/-- Literal affine retraction converted from relative to physical coordinates. -/
def innerRetraction {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2)
    (P : KineticPoint d) : KineticPoint d :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  let s := Z₀.time + δ + ρ ^ 2 * (P.time - Z₀.time)
  ⟨s, Z₀.position + (s - Z₀.time) • Z₀.velocity + ρ ^ 3 • relativePosition Z₀ P,
    Z₀.velocity + ρ • relativeVelocity Z₀ P⟩

/-- The affine inner map as a homeomorphism, with an explicit positive-scaling inverse. -/
def innerRetractionHomeomorph {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : KineticPoint d ≃ₜ KineticPoint d :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  let hρ := (innerRatio_spec R hR δ hδ0 hδlt).1.ne'
  let ht := ((Homeomorph.subRight Z₀.time).trans
    (Homeomorph.mulLeft₀ (ρ^2) (pow_ne_zero 2 hρ))).trans
      (Homeomorph.addLeft (Z₀.time+δ))
  let hx := Homeomorph.smulOfNeZero (ρ^3) (pow_ne_zero 3 hρ)
  let hv := Homeomorph.smulOfNeZero ρ hρ
  ((relativeHomeomorph Z₀).trans (ht.prodCongr (hx.prodCongr hv))).trans
    (relativeHomeomorph Z₀).symm

/-- The retraction has exactly the source formula on relative coordinates. -/
theorem innerRetraction_relative {d : ℕ} (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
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

theorem smul_ball_iff {d : ℕ} (x : Vec d) (a r : ℝ) (ha : 0 < a) :
    a • x ∈ euclideanBall 0 (a*r) ↔ x ∈ euclideanBall 0 r := by
  change vecNormSq (a • x - 0) < (a*r)^2 ↔ vecNormSq (x-0) < r^2
  simp [vecNormSq_smul, mul_pow]
  simp_all

theorem retraction_mem_inner_iff {d : ℕ}
    (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    innerRetraction Z₀ R hR δ hδ0 hδlt P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt ↔
      P ∈ forwardCylinder Z₀ R hR := by
  obtain ⟨hρ,_,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
  rw [mem_innerCylinder_iff, hr.1, hr.2.1, hr.2.2,
    smul_ball_iff _ _ _ hρ, smul_ball_iff _ _ _ (pow_pos hρ 3)]
  have hv : relativeVelocity Z₀ P ∈ euclideanBall 0 R ↔
      P.velocity ∈ euclideanBall Z₀.velocity R := by
    simp [relativeVelocity, euclideanBall, euclideanSqDist]
  rw [hv]
  constructor <;> rintro ⟨h1,h2,hv,hx⟩ <;> refine ⟨?_,?_,hv,hx⟩ <;>
    nlinarith

/-- Retraction is onto on the closures. -/
theorem innerRetraction_image_closure {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    innerRetraction Z₀ R hR δ hδ0 hδlt '' closure (forwardCylinder Z₀ R hR) =
      closure (innerCylinder Z₀ R hR δ hδ0 hδlt) := by
  -- Retraction maps the original open cylinder onto the explicit inner cylinder.
  have innerRetraction_image_forwardCylinder : innerRetraction Z₀ R hR δ hδ0 hδlt '' forwardCylinder Z₀ R hR =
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
      simpa using hP
  rw [← innerRetraction_image_forwardCylinder]
  exact (innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt).image_closure _

theorem smul_sphere_iff {d : ℕ} (x : Vec d) (a r : ℝ) (ha : 0 < a) :
    a • x ∈ euclideanSphere 0 (a*r) ↔ x ∈ euclideanSphere 0 r := by
  change vecNormSq (a • x - 0) = (a*r)^2 ↔ vecNormSq (x-0) = r^2
  simp [vecNormSq_smul, mul_pow]
  aesop

theorem retraction_mem_exit_iff {d : ℕ}
    (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    innerRetraction Z₀ R hR δ hδ0 hδlt P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt ↔
      P ∈ exitBoundary Z₀ R hR := by
  obtain ⟨hρ,_,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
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
  have retraction_dot : vecDot (relativeVelocity Z₀ (innerRetraction Z₀ R hR δ hδ0 hδlt P))
          (relativePosition Z₀ (innerRetraction Z₀ R hR δ hδ0 hδlt P)) =
        (innerRatio R hR δ hδ0 hδlt)^4 *
          vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P) := by
    have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
    rw [hr.2.1,hr.2.2]
    unfold vecDot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  have hd := retraction_dot
  rw [hr.2.1,hr.2.2] at hd
  rw [hd, mul_nonneg_iff_of_pos_left (pow_pos hρ 4)]

/-- Retraction is onto on the exit boundaries, including grazing points. -/
theorem innerRetraction_image_exitBoundary {d : ℕ}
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
    simpa using hP

/-- Exact epsilon formulation of uniform convergence on the original closure. -/
theorem innerRetraction_uniformly_to_identity {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    ∀ ε , 0 < ε → ∃ η , 0 < η ∧
      ∀ δ hδ0 hδlt, δ < η →
        ∀ P ∈ closure (forwardCylinder Z₀ R hR),
          dist (innerRetraction Z₀ R hR δ hδ0 hδlt P) P < ε := by
  let f : ℝ → KineticPoint d → KineticPoint d := fun δ P =>
    let ρ := Real.sqrt (1 - 2 * δ / R ^ 2)
    let s := Z₀.time + δ + ρ ^ 2 * (P.time - Z₀.time)
    ⟨s, Z₀.position + (s - Z₀.time) • Z₀.velocity + ρ ^ 3 • relativePosition Z₀ P,
      Z₀.velocity + ρ • relativeVelocity Z₀ P⟩
  have hc : Continuous (Function.uncurry f) := by
    have ht : Continuous (fun q : ℝ × KineticPoint d => q.2.time) :=
      continuous_time.comp continuous_snd
    have hρ : Continuous (fun q : ℝ × KineticPoint d =>
        Real.sqrt (1 - 2 * q.1 / R^2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.mul continuous_fst).div_const _))
    have hs : Continuous (fun q : ℝ × KineticPoint d => Z₀.time + q.1 +
        (Real.sqrt (1 - 2 * q.1 / R^2))^2 * (q.2.time - Z₀.time)) :=
      (continuous_const.add continuous_fst).add
      ((hρ.pow 2).mul (ht.sub continuous_const))
    exact KineticPoint.continuous_mk hs
      ((continuous_const.add ((hs.sub continuous_const).smul continuous_const)).add
        ((hρ.pow 3).smul (((continuous_position.comp continuous_snd).sub continuous_const).sub
          ((ht.sub continuous_const).smul continuous_const))))
      (continuous_const.add (hρ.smul ((continuous_velocity.comp continuous_snd).sub continuous_const)))
  have h0 : ∀ P, f 0 P = P := by
    intro P
    ext i <;> simp [f, relativePosition, relativeVelocity] <;> ring
  intro ε hε
  obtain ⟨v,hv,he⟩ := (isCompact_closure_forwardCylinder Z₀ R hR).mem_uniformity_of_prod
      hc.continuousOn (mem_univ 0)
    (Metric.dist_mem_uniformity hε)
  have hv' : v ∈ nhds 0 := by simp_all
  obtain ⟨η,hη,hηv⟩ := Metric.mem_nhds_iff.mp hv'
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη P hP
  have hdv := hηv (show δ ∈ Metric.ball 0 η by simpa [Real.dist_eq,abs_of_pos hδ0])
  have he' := he δ hdv P hP
  rwa [h0] at he'

/-- Uniform continuity transfers a compact-boundary upper bound through a close map. -/
theorem boundary_value_le_of_close_map {E : Type*} [MetricSpace E]
    {K S : Set E} {u : E → ℝ} (hK : IsCompact K) (hu : ContinuousOn u K)
    (hSK : S ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η , 0 < η ∧ ∀ T : E → E,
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
  rw [Real.dist_eq] at hd
  have hle := (abs_lt.mp hd).2
  linarith

/-- Exit-boundary values on inner cylinders approach the original exit-boundary bound. -/
theorem comparison_exit_boundary_approx {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) (u : KineticPoint d → ℝ)
    (hu : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η , 0 < η ∧ ∀ δ hδ0 hδlt,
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

/-- The position differential encoded by the existing classical gradient. -/
def comparisonPositionDifferential {d : ℕ} (u : KineticPoint d → ℝ)
    (P : KineticPoint d) : Vec d →L[ℝ] ℝ :=
  ∑ i , kineticPositionGradient u P i • ContinuousLinearMap.proj i

/-- The encoded differential agrees with the actual position-slice differential. -/
theorem comparisonPositionDifferential_eq_fderiv {d : ℕ}
    (u : KineticPoint d → ℝ) (P : KineticPoint d) :
    comparisonPositionDifferential u P =
      fderiv ℝ (fun x => u ⟨P.time,x,P.velocity⟩) P.position := by
  ext v
  rw [fderiv_apply_eq_vecDot_classicalGradient]
  simp [comparisonPositionDifferential, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    kineticPositionGradient, vecDot]

/-- A vector with strictly inward normal component stays in the closed ball for short time. -/
theorem comparison_inward_segment {d : ℕ} (Y V : Vec d) (r : ℝ)
    (hY : vecNormSq Y ≤ r ^ 2)
    (hin : ¬ (vecNormSq Y = r ^ 2 ∧ 0 ≤ vecDot V Y)) :
    ∃ η : ℝ, 0 < η ∧ ∀ h , 0 ≤ h → h < η →
      vecNormSq (Y + h • V) ≤ r ^ 2 := by
  by_cases hstrict : vecNormSq Y < r ^ 2
  · have he : ∀ᶠ h in 𝓝 (0 : ℝ), vecNormSq (Y + h • V) < r ^ 2 := by
      apply (continuous_vecNormSq.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt.eventually_lt continuousAt_const
      simpa using hstrict
    obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨η,hη,fun h hh hhη => (he ?_).le⟩
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg hh] using hhη
  · have heq := le_antisymm hY (le_of_not_gt hstrict)
    have hdot := lt_of_not_ge (fun h => hin ⟨heq,h⟩)
    have hnorm := vecNormSq_nonneg V
    have hden : 0 < vecNormSq V + 1 := by positivity
    refine ⟨-vecDot V Y / (vecNormSq V + 1), div_pos (neg_pos.mpr hdot) hden,?_⟩
    intro h hh hhη
    have hb :=
      (lt_div_iff₀ hden).mp hhη
    have hm : h * (2 * vecDot V Y + h * vecNormSq V) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh (by linarith)
    have hd : vecDot Y (h • V) = h * vecDot V Y := by
      simp [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      grind
    rw [vecNormSq_add_expand, vecNormSq_smul, hd]
    linarith

/-- A scalar boundary bound propagates for a strict subsolution on a compact cylinder. -/
theorem comparison_strict_compact_bound {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (hQD : closure (forwardCylinder Z₀ R hR) ⊆ D)
    {u : KineticPoint d → ℝ} (hu : IsKineticC112On u D)
    (A : FullKineticCoefficient d)
    (hA : ∀ P ∈ D, (A P.time P.position P.velocity).PosSemidef)
    (hstrict : ∀ P ∈ D, 0 < u P → 0 < forwardKineticOperator A u P)
    (M : ℝ) (hM : 0 ≤ M) (hboundary : ∀ P ∈ exitBoundary Z₀ R hR, u P ≤ M) :
    ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤ M := by
  intro P hP
  by_contra hn
  have hpos := not_le.mp hn
  obtain ⟨p,hp,hmax⟩ := (isCompact_closure_forwardCylinder Z₀ R hR).exists_isMaxOn
    ⟨P,hP⟩ (hu.continuousOn.mono hQD)
  -- A positive maximum of a strict subsolution is on the exit boundary.
  exact (not_le.mpr hpos) ((hmax hP).trans (hboundary p (by
      by_contra hnot
      -- At a non-exit closed-cylinder maximum, transport plus diffusion is nonpositive.
      -- Only the source anisotropic regularity on an open neighbourhood is used.
      exact (not_le.mpr (hstrict p (hQD hp) (lt_of_le_of_lt hM (lt_of_lt_of_le hpos (hmax hP)))))
        (by
            -- Continuous partial derivatives give the derivative along physical free transport.
            have hasDerivAt_freeTransport : HasDerivAt (fun r => u ⟨p.time + r,p.position + r • p.velocity,p.velocity⟩)
                  (kineticTimeDerivative u p + vecDot p.velocity (kineticPositionGradient u p)) 0 := by
              let ι : ℝ × Vec d → KineticPoint d := fun z => ⟨z.1,z.2,p.velocity⟩
              have hι : Continuous ι :=
                KineticPoint.continuous_mk continuous_fst continuous_snd continuous_const
              have hev : ∀ᶠ z in 𝓝 (p.time,p.position), ι z ∈ D :=
                hι.continuousAt (hD.mem_nhds (hQD hp))
              let f := fun s x => u ⟨s,x,p.velocity⟩
              let ft := fun s x =>
                ContinuousLinearMap.toSpanSingleton ℝ (kineticTimeDerivative u ⟨s,x,p.velocity⟩)
              let fx := fun s x =>
                comparisonPositionDifferential u ⟨s,x,p.velocity⟩
              have ht : ∀ᶠ z in 𝓝 (p.time,p.position), HasFDerivAt (f · z.2) (ft z.1 z.2) z.1 := by
                filter_upwards [hev] with z hz
                exact (hu.timeSlice_differentiableAt hz).hasDerivAt.hasFDerivAt
              have hx : ∀ᶠ z in 𝓝 (p.time,p.position), HasFDerivAt (f z.1 ·) (fx z.1 z.2) z.2 := by
                filter_upwards [hev] with z hz
                dsimp only [fx]
                rw [comparisonPositionDifferential_eq_fderiv]
                exact (hu.positionSlice_contDiffAt hz).differentiableAt (by norm_num) |>.hasFDerivAt
              have hiP : ι (p.time,p.position) = p := by rfl
              have hct : ContinuousAt (fun z => ft z.1 z.2) (p.time,p.position) := by
                have hc : ContinuousAt (kineticTimeDerivative u) (ι (p.time,p.position)) := by
                  rw [hiP]
                  exact hu.continuousOn_kineticTimeDerivative.continuousAt (hD.mem_nhds (hQD hp))
                exact (ContinuousLinearMap.toSpanSingletonCLE ).continuous.continuousAt.comp
                  (hc.comp hι.continuousAt)
              have hcx : ContinuousAt (fun z => fx z.1 z.2) (p.time,p.position) := by
                have hc : ContinuousAt (comparisonPositionDifferential u) (ι (p.time,p.position)) := by
                  rw [hiP]
                  -- Continuity of the existing position gradient implies continuity of its differential.
                  have continuousOn_comparisonPositionDifferential : ContinuousOn (comparisonPositionDifferential u) D := by
                    apply continuousOn_finsetSum
                    intro i _
                    exact ((continuous_apply i).comp_continuousOn
                      hu.continuousOn_kineticPositionGradient).smul continuousOn_const
                  exact (continuousOn_comparisonPositionDifferential).continuousAt (hD.mem_nhds (hQD hp))
                exact hc.comp hι.continuousAt
              have hline : HasDerivAt (fun r => (p.time + r,p.position + r • p.velocity))
                  (1,p.velocity) 0 := by
                simpa using
                  ((hasDerivAt_id 0).const_add p.time).prodMk
                    (((hasDerivAt_id 0).smul_const p.velocity).const_add p.position)
              have hj' := (hasStrictFDerivAt_uncurry_coprod (f₁ := ft) (f₂ := fx)
                 ht hx hct hcx).hasFDerivAt
              rw [show (p.time,p.position) =
                (p.time + 0,p.position + (0 : ℝ) • p.velocity) by simp ] at hj'
              convert (hj'.comp_hasDerivAt 0 hline) using 1
              · rfl
              · simp only [Function.HasUncurry.uncurry,id_eq,add_zero,zero_smul,
                  ContinuousLinearMap.coprod_apply,
                  ft,fx,ContinuousLinearMap.toSpanSingleton_apply,one_smul]
                rw [comparisonPositionDifferential_eq_fderiv,
                  fderiv_apply_eq_vecDot_classicalGradient, vecDot_comm]
                rfl
            have htransport := hasDerivAt_freeTransport
            -- Physical free transport remains in the closed cylinder at every non-exit point.
            obtain ⟨η,hη,hstay⟩ : ∃ η , 0 < η ∧ ∀ h , 0 ≤ h → h < η →
                  ⟨p.time + h,p.position + h • p.velocity,p.velocity⟩ ∈
                    closure (forwardCylinder Z₀ R hR) := by
              have hb := closure_forwardCylinder_bounds Z₀ R hR hp
              rcases hb with ⟨⟨ht0,ht1⟩,hx,hv⟩
              change Z₀.time ≤ p.time at ht0
              have htime : p.time < Z₀.time + R ^ 2 := by
                apply lt_of_le_of_ne ht1
                intro heq
                exact hnot ((mem_exitBoundary_iff Z₀ p R hR).2 ⟨hp,Or.inl heq⟩)
              have hin : ¬ (vecNormSq (relativePosition Z₀ p) = (R ^ 3) ^ 2 ∧
                  0 ≤ vecDot (relativeVelocity Z₀ p) (relativePosition Z₀ p)) := by
                intro hh
                apply hnot ((mem_exitBoundary_iff Z₀ p R hR).2 ⟨hp,Or.inr (Or.inr ?_)⟩)
                refine ⟨?_,hh.2⟩
                simpa only [euclideanSphere, euclideanSqDist, mem_ofPred_eq,
                  relativeHomeomorph, sub_zero] using hh.1
              have hx' : vecNormSq (relativePosition Z₀ p) ≤ (R ^ 3) ^ 2 := by
                change vecNormSq (relativePosition Z₀ p - 0) ≤ (R ^ 3) ^ 2 at hx
                simpa using hx
              obtain ⟨r,hr,hstay⟩ := comparison_inward_segment _ _ _ hx' hin
              refine ⟨min r (Z₀.time + R ^ 2 - p.time), lt_min hr (sub_pos.mpr htime),?_⟩
              intro h hh hη
              rw [comparison_closure_forwardCylinder_eq]
              change (Z₀.time ≤ p.time + h ∧ p.time + h ≤ Z₀.time + R ^ 2) ∧
                relativePosition Z₀ ⟨p.time + h,p.position + h • p.velocity,p.velocity⟩ ∈
                  euclideanClosedBall 0 (R ^ 3) ∧
                relativeVelocity Z₀ ⟨p.time + h,p.position + h • p.velocity,p.velocity⟩ ∈
                  euclideanClosedBall 0 R
              refine ⟨⟨by linarith,by have := lt_of_lt_of_le hη (min_le_right _ _); linarith⟩,?_,hv⟩
              have heq : relativePosition Z₀ ⟨p.time + h,p.position + h • p.velocity,p.velocity⟩ =
                  relativePosition Z₀ p + h • relativeVelocity Z₀ p := by
                ext i
                simp only [relativePosition, relativeVelocity, Pi.add_apply, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                ring
              rw [heq]
              simpa only [euclideanClosedBall, euclideanSqDist, mem_ofPred_eq,
                  relativeHomeomorph, sub_zero] using
                hstay h hh (lt_of_lt_of_le hη (min_le_left _ _))
            have hmaxTransport : ∀ᶠ h in 𝓝 0, 0 ≤ h →
                u ⟨p.time + h,p.position + h • p.velocity,p.velocity⟩ ≤
                  u ⟨p.time + 0,p.position + (0 : ℝ) • p.velocity,p.velocity⟩ := by
              filter_upwards [Iio_mem_nhds hη] with h hh hhn
              simpa using hmax (hstay h hhn hh)
            have ht := deriv_nonpos_of_future_localMax htransport.differentiableAt hmaxTransport
            rw [htransport.deriv] at ht
            have hv : IsLocalMax (fun v => u ⟨p.time,p.position,v⟩) p.velocity := by
              -- The velocity of a non-exit point is strictly inside the velocity ball.
              filter_upwards [(isOpen_euclideanBall Z₀.velocity R).mem_nhds (by
                  have hb := (closure_forwardCylinder_bounds Z₀ R hR hp).2.2
                  change vecNormSq (p.velocity - Z₀.velocity - 0) ≤ R ^ 2 at hb
                  simp at hb
                  apply lt_of_le_of_ne hb
                  intro heq
                  apply hnot ((mem_exitBoundary_iff Z₀ p R hR).2 ⟨hp,Or.inr (Or.inl ?_)⟩)
                  exact heq)] with v hv
              apply hmax
              rw [comparison_closure_forwardCylinder_eq]
              have hb := closure_forwardCylinder_bounds Z₀ R hR hp
              change (Z₀.time ≤ p.time ∧ p.time ≤ Z₀.time + R ^ 2) ∧
                relativePosition Z₀ p ∈ euclideanClosedBall 0 (R ^ 3) ∧
                v - Z₀.velocity ∈ euclideanClosedBall 0 R
              refine ⟨hb.1,hb.2.1,?_⟩
              simpa [euclideanClosedBall, euclideanSqDist, sub_zero] using euclideanBall_subset_euclideanClosedBall _ _ hv
            have hdiff := matrixContraction_sliceHessian_nonpos_of_localMax
              (hu.velocitySlice_contDiffAt (hQD hp)) hv (hA p (hQD hp))
            rw [forwardKineticOperator_apply, kineticVelocityHessian_eq_sliceHessian]
            linarith))))

/-- Retractions and exhaustion pass a strict comparison bound to the original closure. -/
theorem comparison_boundary_limit {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (A : FullKineticCoefficient d) (u : KineticPoint d → ℝ)
    (hA : ∀ P ∈ forwardCylinder Z₀ R hR, (A P.time P.position P.velocity).PosSemidef)
    (hcont : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    (hreg : IsKineticC112On u (forwardCylinder Z₀ R hR))
    (hstrict : ∀ P ∈ forwardCylinder Z₀ R hR, 0 < u P →
      0 < forwardKineticOperator A u P)
    (M : ℝ) (hM : 0 ≤ M) (hboundary : ∀ P ∈ exitBoundary Z₀ R hR, u P ≤ M) :
    ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤ M := by
  have hb : sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) ≤ M := by
    apply csSup_le ((comparison_exitBoundary_nonempty Z₀ R hR).image _)
    grind
  have hinterior : ∀ P ∈ forwardCylinder Z₀ R hR, u P ≤ M := by
    intro P hP
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨η,hη,hbound⟩ := comparison_exit_boundary_approx Z₀ R hR u hcont hε
    obtain ⟨τ,hτ,hexhaust⟩ := innerCylinder_exhaustion Z₀ R hR P hP
    let δ := min (R ^ 2 / 4) (min η τ / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδlt : δ < R ^ 2 / 2 := by
      grind
    have hδτ : δ < τ := by
      grind
    obtain ⟨hr,heq⟩ := innerCylinder_eq_forwardCylinder Z₀ R hR δ hδ0 hδlt
    obtain ⟨hr',heqB⟩ := innerExitBoundary_eq_exitBoundary Z₀ R hR δ hδ0 hδlt
    have hQD : closure (forwardCylinder (innerCentre Z₀ δ)
        (innerRatio R hR δ hδ0 hδlt * R) hr) ⊆ forwardCylinder Z₀ R hR := by
      rw [← heq]
      exact closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt
    have hPinner := hexhaust δ hδ0 hδlt hδτ
    rw [heq] at hPinner
    apply comparison_strict_compact_bound (innerCentre Z₀ δ) _ hr
      (isOpen_forwardCylinder Z₀ R hR) hQD hreg A hA hstrict (M + ε)
      (by positivity) ?_ P (subset_closure hPinner)
    grind
  exact le_on_closure hinterior hcont continuousOn_const

end KineticAleksandrovChallenge

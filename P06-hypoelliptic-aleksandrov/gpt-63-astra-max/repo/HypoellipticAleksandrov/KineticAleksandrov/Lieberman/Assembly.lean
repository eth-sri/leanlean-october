module

public import HypoellipticAleksandrov.KineticAleksandrov.Lieberman.EllipsoidBarrier
public import HypoellipticAleksandrov.Parabolic.LocalHolder.ReplacementEnergyBoundary
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Smooth terminal lifting for the ellipsoidal Dirichlet construction -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Lieberman

open HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.Parabolic.LocalHolder Set Filter
open scoped Topology Matrix

/-! # The zero-dimensional ellipsoid Dirichlet solution -/

/-- In dimension zero the terminal lift is constant and solves the whole problem. -/
theorem dimension_zero_solution r₀ r₁ Q (A : CoefficientField 0)
    b φ :
    IsClassicalBackwardDirichletSolution r₀ r₁ (openEllipsoid Q) A b
      (fun _ _ => 0) (fun _ _ => 0) φ (fun _ => 0) (fun z => φ z.2) := by
  have heq : (fun z : TimeVelocity 0 => φ z.2) = fun _ => φ 0 :=
    funext (fun _ => congrArg φ (Subsingleton.elim _ _))
  have hΩ : openEllipsoid Q = univ := by
    ext x
    simp [openEllipsoid, PDE.vecDot]
  rw [heq]
  refine ⟨continuous_const.continuousOn,
    isScalarC12On_of_contDiff_two contDiff_const _, ?_, ?_, ?_⟩
  · intro z _
    simp [scalarParabolicZeroOrderOperator_apply, scalarTimeDerivative,
      matrixContraction, PDE.vecDot]
  · intro y _
    exact congrArg φ (Subsingleton.elim _ _)
  · intro z hz
    have hf := hz.2
    rw [hΩ, frontier_univ] at hf
    exact hf.elim

end HypoellipticAleksandrov.KineticAleksandrov.Lieberman

namespace HypoellipticAleksandrov.KineticAleksandrov

open Parabolic.LocalHolder
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Lieberman Set
open scoped MatrixOrder Matrix.Norms.Elementwise

/-! # Ellipsoid Dirichlet solvability assembled from the proved source correction -/

/-- Smooth ellipsoidal terminal Dirichlet existence and closed-cylinder uniqueness. -/
theorem exists_isClassicalBackwardDirichletSolution_openEllipsoid_uniqueOn_of_lieberman
    {N} {r₀ r₁} {Q}
    (hQ : Q.PosDef)
    (hr : r₀ < r₁)
    (lam Lam : ℝ)
    (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam)
    a
    b
    (haSymm : ∀ t v, (a t v).IsSymm)
    (haSmooth : IsSmoothCoefficient a)
    (haLower : ∀ t v, lam • 1 ≤ a t v)
    (haUpper : ∀ t v, a t v ≤ Lam • 1)
    (hbSmooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : TimeVelocity N => b z.1 z.2))
    φ
    (hφSmooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφCompact : HasCompactSupport φ)
    (hφSupport : tsupport φ ⊆ openEllipsoid Q) :
    ∃ u,
      IsClassicalBackwardDirichletSolution
        r₀ r₁ (openEllipsoid Q) a b
        (fun _ _ => 0) (fun _ _ => 0) φ (fun _ => 0) u ∧
      ∀ v,
        IsClassicalBackwardDirichletSolution
          r₀ r₁ (openEllipsoid Q) a b
          (fun _ _ => 0) (fun _ _ => 0) φ (fun _ => 0) v →
          Set.EqOn v u
            (scalarParabolicClosedCylinder r₀ r₁ (openEllipsoid Q)) := by
  have hΩ := isOpen_openEllipsoid Q
  have hlo : HasLowerEllipticity lam a := haLower
  have hex : ∃ u,
      IsClassicalBackwardDirichletSolution r₀ r₁ (openEllipsoid Q) a b
        (fun _ _ => 0) (fun _ _ => 0) φ (fun _ => 0) u := by
    cases N with
    | zero =>
      exact ⟨fun z => φ z.2, dimension_zero_solution r₀ r₁ Q a b φ⟩
    | succ n =>
      have hbd := ellipsoid_bounded hQ
      obtain ⟨B, _, hbB⟩ := exists_closedCylinder_drift_bound hbd (r₀ - 1) r₁ b hbSmooth.continuous
      obtain ⟨W, hW⟩ := exists_signed_source_correction hΩ hbd r₀ r₁
        lam hlam a haSmooth hlo b hbSmooth (fun M hM =>
          exists_ellipsoid_drift_barrier (Nat.succ_pos n) hQ (r₀ - 1) r₁ lam M B hlam hM a b
            (fun z _ => hlo z.1 z.2) hbB) _ (contDiff_stationary_operator a b φ haSmooth hbSmooth hφSmooth)
      have hh : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity (n+1) => φ z.2) := hφSmooth.comp contDiff_snd
      have hreg := isScalarC12On_of_contDiff_two (hh.of_le (by simp))
        (scalarParabolicOpenCylinder r₀ r₁ (openEllipsoid Q))
      refine ⟨fun z => φ z.2 - W z, hh.continuous.continuousOn.sub hW.1,
        isScalarC12On_sub hreg hW.2.1, ?_, ?_, ?_⟩
      · intro z hz
        rw [scalarParabolicZeroOrderOperator_sub a b _ hreg hW.2.1 hz, hW.2.2.1 z hz]
        exact sub_self _
      · intro y hy
        simp only [hW.2.2.2.1 y hy, sub_zero]
      · intro z hz
        have hf := hz.2
        rw [hΩ.frontier_eq] at hf
        simp only [hW.2.2.2.2 z hz, sub_zero]
        exact image_eq_zero_of_notMem_tsupport (fun h => hf.2 (hφSupport h))
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, hu, ?_⟩
  intro v hv
  exact eqOn_closedCylinder_of_isClassicalBackwardDirichletSolution hΩ (ellipsoid_bounded hQ) hr
    a b (fun _ _ => 0) (fun _ _ => 0) φ (fun _ => 0) v u
    haSmooth.continuous hbSmooth.continuous
    (fun t y => (hlo.posDef hlam t y).posSemidef) (fun _ _ => le_rfl) hv hu

end HypoellipticAleksandrov.KineticAleksandrov

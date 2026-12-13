module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Realization
public import HypoellipticAleksandrov.Parabolic.ContDiffOnTwoToScalarC12
public import HypoellipticAleksandrov.Parabolic.KrylovCylinder
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FunProp

/-!
# Scalar difference calculus for the occupation comparison

The comparison argument keeps its difference calculus private. This
module exposes the two facts needed to construct the occupation barrier defect.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open HypoellipticAleksandrov.Parabolic Filter Set Matrix
open scoped MatrixOrder Topology

open scoped BigOperators

/-! # The quadratic localization barrier for the occupation estimate -/

section
variable {d : ℕ}

/-- The numerator of the source quadratic supersolution. -/
def occupationQuadratic (Lam : ℝ) (vStar : PDE.Vec d)
    (z : TimeVelocity d) : ℝ :=
  (∑ i, (z.2 i - vStar i) ^ 2) + 2 * d * Lam * (1 - z.1)

/-- The quadratic numerator is smooth. -/
theorem contDiff_occupationQuadratic Lam (vStar : PDE.Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (occupationQuadratic Lam vStar) := by
  unfold occupationQuadratic
  fun_prop

/-- Its velocity Hessian is twice the identity. -/
theorem scalarSpatialHessian_occupationQuadratic Lam
    vStar z :
    scalarSpatialHessian (occupationQuadratic Lam vStar) z =
      (2 : ℝ) • (1 : PDE.Mat d) := by
  have hg : (PDE.classicalGradient (fun w => occupationQuadratic Lam vStar (z.1, w))) =
      fun y => fun j => 2 * (y j - vStar j) := by
    funext y
    ext i
    change (fderiv ℝ (fun w =>
      (∑ j, (w j - vStar j) ^ 2) + 2 * d * Lam * (1 - z.1)) y)
      (PDE.basisVec i) = _
    rw [fderiv_add_const]
    exact congrFun (show PDE.classicalGradient (fun y => ∑ i, (y i - vStar i) ^ 2) y = fun i => 2 * (y i - vStar i) from by
        have h := HasFDerivAt.fun_sum (u := Finset.univ)
          (fun (i : Fin d) _ => ((hasFDerivAt_apply (𝕜 := ℝ) i y).sub_const (vStar i)).pow 2)
        ext i
        unfold PDE.classicalGradient
        rw [h.fderiv]
        simp) i
  unfold scalarSpatialHessian
  rw [hg]
  have hdiff : ∀ j,
      DifferentiableAt ℝ (fun y => 2 * (y j - vStar j)) z.2 := by
    intro j
    exact (((hasFDerivAt_apply (𝕜 := ℝ) j z.2).sub_const (vStar j)).const_mul 2).differentiableAt
  ext i j
  rw [fderiv_pi hdiff]
  change (fderiv ℝ (fun y => 2 * (y j - vStar j)) z.2)
    (PDE.basisVec i) = _
  rw [(((hasFDerivAt_apply (𝕜 := ℝ) j z.2).sub_const (vStar j)).const_mul 2).fderiv]
  simp [PDE.basisVec_apply, Matrix.one_apply, eq_comm]

end

open HypoellipticAleksandrov

/-! # Boundary inequalities for the occupation quadratic -/

/-- The chosen squared radius makes the central quadratic at most one half. -/
theorem occupationQuadratic_center_half {d : ℕ} {Lam α R : ℝ}
    (hLam : 0 ≤ Lam) (hα : 0 ≤ α) (hR : 0 < R)
    (hRsq : R ^ 2 = max 1 (4 * d * Lam)) :
    (2 * d * Lam * (1 - α)) / R ^ 2 ≤ 1 / 2 := by
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  have hb := hRsq ▸ le_max_right _ _
  have ha : 0 ≤ 2 * (d : ℝ) * Lam := by positivity
  nlinarith [mul_nonneg ha hα]

open SectionTwo
open scoped ContDiff

/-! # Scalar coefficient consequences of the Section Two hypotheses -/

section
variable {d : ℕ} {lam Lam : ℝ} {B : CoefficientField d} (hB : IsSectionTwoCoefficient lam Lam B)
include hB

/-- Full smoothness restricts to the time--velocity coefficient. -/
theorem sectionTwoCoefficient_smooth : IsSmoothCoefficient B := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have he : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × PDE.Vec d => (q.1, (q.2, (0 : PDE.Vec d)))) := by fun_prop
  exact (hB.2.2.1 i j).comp he

/-- Lower ellipticity implies positive semidefiniteness. -/
theorem sectionTwoCoefficient_posSemidef r
    (v : PDE.Vec d) : (B r v).PosSemidef := by
  have hzero : 0 ≤ lam • (1 : PDE.Mat d) :=
    smul_nonneg hB.1.le (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
  exact Matrix.nonneg_iff_posSemidef.mp (hzero.trans (hB.2.2.2.2.1 r v))

end

open scoped Matrix.Norms.Elementwise

/-! # Maximum-principle comparison with the occupation quadratic -/

/-- The quadratic is nonnegative before the terminal time. -/
theorem occupationQuadratic_nonneg {d} {Lam} (hLam : 0 ≤ Lam)
    (vStar : PDE.Vec d) {z} (hz : z.1 ≤ 1) :
    0 ≤ occupationQuadratic Lam vStar z := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hz))

/-- A smooth quadratic majorant controls a classical comparison defect. -/
theorem wholeSpace_quadratic_comparison {d} {lam Lam α R H}
    {B} (hB : IsSectionTwoCoefficient lam Lam B)
    (hα : α < 1) vStar
    (hΩbounded : Bornology.IsBounded (PDE.euclideanBall vStar R))
    (hH : 0 ≤ H)
    W V (F : TimeVelocity d → ℝ)
    (hWcont : ContinuousOn W
      (scalarParabolicClosedCylinder α 1 (PDE.euclideanBall vStar R)))
    (hWreg : IsScalarC12On W
      (scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R)))
    (hWeq : ∀ z ∈ scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R),
      scalarParabolicOperator B (fun _ _ => 0) W z = -F z)
    (hV : IsClassicalBackwardDirichletSolution α 1 (PDE.euclideanBall vStar R) B
      (fun _ _ => 0) (fun _ _ => 0) (fun r v => -F (r, v))
      (fun _ => 0) (fun _ => 0) V)
    (hterminal : ∀ z ∈ scalarParabolicTerminalFace 1 (PDE.euclideanBall vStar R),
      W z = 0)
    (hlateral : ∀ z ∈ scalarParabolicLateralFace α 1 (PDE.euclideanBall vStar R),
      W z ≤ H * occupationQuadratic Lam vStar z / R ^ 2) :
    ∀ z ∈ scalarParabolicClosedCylinder α 1 (PDE.euclideanBall vStar R),
      W z ≤ V z + H * occupationQuadratic Lam vStar z / R ^ 2 := by
  let c := H / R ^ 2
  let Q := occupationQuadratic Lam vStar
  let ψ := fun z => c * Q z + 0
  have hc := div_nonneg hH (sq_nonneg R)
  have hQreg : IsScalarC12On Q
      (scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R)) :=
    isScalarC12On_of_contDiff_two
      ((contDiff_occupationQuadratic Lam vStar).of_le (by simp)) _
  have hψreg := hQreg.const_mul_add_const c 0
  have hdiff := HypoellipticAleksandrov.Parabolic.isScalarC12On_sub hWreg hV.2.1
  let u := fun z => W z - V z - ψ z
  have hsub : ∀ z ∈ scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R),
      0 ≤ scalarParabolicOperator B (fun _ _ => 0) u z := by
    intro z hz
    have huop := HypoellipticAleksandrov.Parabolic.scalarParabolicZeroOrderOperator_sub B (fun _ _ => 0)
      (fun _ _ => 0) hdiff hψreg hz
    have hdop := HypoellipticAleksandrov.Parabolic.scalarParabolicZeroOrderOperator_sub B (fun _ _ => 0)
      (fun _ _ => 0) hWreg hV.2.1 hz
    have hψop := scalarParabolicZeroOrderOperator_const_mul_add_const B
      (fun _ _ => 0) (fun _ _ => 0) c 0 Q z
    have hVeq := hV.2.2.1 z hz
    simp only [scalarParabolicZeroOrderOperator, zero_mul, add_zero] at huop hdop hψop hVeq
    simp only [u, ψ, add_zero]
    rw [huop, hdop, hψop, hWeq z hz, hVeq]
    have scalarParabolicOperator_occupationQuadratic_le : scalarParabolicOperator B (fun _ _ => 0) (occupationQuadratic Lam vStar) z ≤ 0 := by
      have htrace := (Matrix.le_iff.mp (hB.2.2.2.2.2 z.1 z.2)).trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at htrace
      simp only [Fintype.card_fin, smul_eq_mul] at htrace
      have hcontract : matrixContraction (B z.1 z.2) 1 =
          (B z.1 z.2).trace := by
        simp [matrixContraction, Matrix.trace, Matrix.diag, Matrix.one_apply]
      unfold scalarParabolicOperator
      rw [show scalarTimeDerivative (occupationQuadratic Lam vStar) z = -2 * d * Lam from by
          unfold scalarTimeDerivative occupationQuadratic
          simp, scalarSpatialHessian_occupationQuadratic,
        matrixContraction_smul_right, hcontract]
      simp only [PDE.vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      linarith
    simpa using
      sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc
        scalarParabolicOperator_occupationQuadratic_le)
  have hl : ∀ z ∈ scalarParabolicLateralFace α 1 (PDE.euclideanBall vStar R),
      u z ≤ 0 := by
    intro z hz
    dsimp [u, ψ, c, Q]
    rw [hV.2.2.2.2 z hz]
    simpa [sub_zero, add_zero, div_mul_eq_mul_div, sub_nonpos] using hlateral z hz
  have hmax := scalar_le_on_closedCylinder_of_terminal_lateral_le
    (PDE.isOpen_euclideanBall vStar R) hΩbounded hα B (fun _ _ => 0)
    (sectionTwoCoefficient_smooth hB).continuous continuous_const
    (sectionTwoCoefficient_posSemidef hB) u ((hWcont.sub hV.1).sub
      (((contDiff_occupationQuadratic Lam vStar).continuous.const_mul c).add
        continuous_const).continuousOn) (HypoellipticAleksandrov.Parabolic.isScalarC12On_sub hdiff hψreg) hsub (by
      intro z hz
      obtain ⟨htime, hv⟩ := mem_scalarParabolicTerminalFace_iff.mp hz
      have hVz : V z = 0 := by
        have he : z = (1, z.2) := Prod.ext htime rfl
        rw [he]
        exact hV.2.2.2.1 z.2 hv
      dsimp [u, ψ]
      rw [hterminal z hz, hVz]
      nlinarith [mul_nonneg hc (occupationQuadratic_nonneg (hB.1.le.trans hB.2.1) vStar
        (show z.1 ≤ 1 from htime.le))]) hl
  intro z hz
  have hu := hmax z hz
  dsimp [u, ψ, c, Q] at hu
  rw [div_mul_eq_mul_div] at hu
  linarith

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

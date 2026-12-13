module

public import HypoellipticAleksandrov.Parabolic.ScalarDirichletComparison
public import HypoellipticAleksandrov.Parabolic.AffineScalarCalculus
public import HypoellipticAleksandrov.Parabolic.C2ToScalarC12
public import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE
open HypoellipticAleksandrov.Parabolic

variable {n : ℕ} {u v : TimeVelocity n → ℝ} {D : Set (TimeVelocity n)}

section
open Filter Set Matrix
open scoped MatrixOrder Topology
section
variable (hu : IsScalarC12On u D) (hv : IsScalarC12On v D) {z : TimeVelocity n} (hz : z ∈ D)
include hu hv hz

private theorem scalarTimeDerivative_sub :
    scalarTimeDerivative (fun q => u q - v q) z =
      scalarTimeDerivative u z - scalarTimeDerivative v z := by
  exact ((hu.timeSlice_hasDerivAt hz).sub (hv.timeSlice_hasDerivAt hz)).deriv

private theorem scalarSpatialGradient_sub :
    scalarSpatialGradient (fun q => u q - v q) z =
      scalarSpatialGradient u z - scalarSpatialGradient v z := by
  ext i
  change fderiv ℝ (fun y : Vec n => u (z.1, y) - v (z.1, y)) z.2
      (basisVec i) = _
  rw [fderiv_fun_sub ((hu.spatialSlice_contDiffAt hz).differentiableAt (by norm_num))
    ((hv.spatialSlice_contDiffAt hz).differentiableAt (by norm_num))]
  rfl

end

private theorem scalarSpatialHessian_apply_eq_sndFDeriv {n : ℕ}
    {u : TimeVelocity n → ℝ} {z : TimeVelocity n}
    (hu : ContDiffAt ℝ 2 (fun y : Vec n => u (z.1, y)) z.2)
    (i j : Fin n) :
    scalarSpatialHessian u z i j =
      fderiv ℝ (fderiv ℝ (fun y : Vec n => u (z.1, y))) z.2
        (basisVec i) (basisVec j) := by
  let g : Vec n → ℝ := fun y => u (z.1, y)
  have hsecond : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z.2) z.2 :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdiff : ∀ j : Fin n,
      DifferentiableAt ℝ (fun y : Vec n => fderiv ℝ g y (basisVec j)) z.2 := by
    intro j
    exact (hsecond.clm_apply (hasFDerivAt_const (basisVec j) z.2)).differentiableAt
  change (fderiv ℝ (fun y : Vec n => fun j =>
      fderiv ℝ g y (basisVec j)) z.2 (basisVec i)) j = _
  rw [fderiv_pi hdiff]
  have hj := (hsecond.clm_apply (hasFDerivAt_const (basisVec j) z.2)).fderiv
  have hjApply := congrArg (fun L : Vec n →L[ℝ] ℝ => L (basisVec i)) hj
  simpa [ContinuousLinearMap.flip_apply] using hjApply

section
variable (hu : IsScalarC12On u D) (hv : IsScalarC12On v D)
include hu hv

private theorem scalarSpatialHessian_sub
    {z : TimeVelocity n} (hz : z ∈ D) :
    scalarSpatialHessian (fun q => u q - v q) z =
      scalarSpatialHessian u z - scalarSpatialHessian v z := by
  let g_u : Vec n → ℝ := fun y => u (z.1, y)
  let g_v : Vec n → ℝ := fun y => v (z.1, y)
  have hfirst : fderiv ℝ (fun y => g_u y - g_v y) =ᶠ[𝓝 z.2]
      fun y => fderiv ℝ g_u y - fderiv ℝ g_v y := by
    filter_upwards [(hu.spatialSlice_contDiffAt hz).eventually (by norm_num),
      (hv.spatialSlice_contDiffAt hz).eventually (by norm_num)] with y huy hvy
    exact fderiv_fun_sub (huy.differentiableAt (by norm_num))
      (hvy.differentiableAt (by norm_num))
  have huSecond : HasFDerivAt (fun y : Vec n => fderiv ℝ g_u y)
      (fderiv ℝ (fderiv ℝ g_u) z.2) z.2 :=
    ((hu.spatialSlice_contDiffAt hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hvSecond : HasFDerivAt (fun y : Vec n => fderiv ℝ g_v y)
      (fderiv ℝ (fderiv ℝ g_v) z.2) z.2 :=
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
    scalarSpatialHessian_apply_eq_sndFDeriv
    ((hu.spatialSlice_contDiffAt hz).sub (hv.spatialSlice_contDiffAt hz)) i j,
    scalarSpatialHessian_apply_eq_sndFDeriv (hu.spatialSlice_contDiffAt hz) i j,
    scalarSpatialHessian_apply_eq_sndFDeriv (hv.spatialSlice_contDiffAt hz) i j,
    hsecond]
  rfl

/-- Scalar classical regularity is stable under subtraction. -/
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

/-- The scalar zero-order operator is linear on classical functions. -/
theorem scalarParabolicZeroOrderOperator_sub {n : ℕ}
    (a : CoefficientField n) (b : ℝ → Vec n → Vec n)
    (c : ℝ → Vec n → ℝ) {u v : TimeVelocity n → ℝ}
    {D : Set (TimeVelocity n)} (hu : IsScalarC12On u D) (hv : IsScalarC12On v D)
    {z : TimeVelocity n} (hz : z ∈ D) :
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
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hGradient : vecDot (b z.1 z.2)
      (scalarSpatialGradient u z - scalarSpatialGradient v z) =
      vecDot (b z.1 z.2) (scalarSpatialGradient u z) -
        vecDot (b z.1 z.2) (scalarSpatialGradient v z) := by
    unfold vecDot
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hHessian, hGradient]
  ring
end

section
open scoped BigOperators MatrixOrder
section
variable {d : ℕ}

/-- The numerator of the source quadratic supersolution. -/
def occupationQuadratic (Lam : ℝ) (vStar : Vec d)
    (z : TimeVelocity d) : ℝ :=
  (∑ i, (z.2 i - vStar i) ^ 2) + 2 * d * Lam * (1 - z.1)

private theorem gradient_sum_sq (vStar v : Vec d) :
    classicalGradient (fun y => ∑ i, (y i - vStar i) ^ 2) v =
      fun i => 2 * (v i - vStar i) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun (i : Fin d) _ => ((hasFDerivAt_apply (𝕜 := ℝ) i v).sub_const (vStar i)).pow 2)
  ext i
  unfold classicalGradient
  rw [h.fderiv]
  simp [basisVec_apply]

/-- The quadratic numerator is smooth. -/
theorem contDiff_occupationQuadratic (Lam : ℝ) (vStar : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (occupationQuadratic Lam vStar) := by
  unfold occupationQuadratic
  fun_prop

/-- Its time derivative has the backward supersolution sign. -/
theorem scalarTimeDerivative_occupationQuadratic (Lam : ℝ)
    (vStar : Vec d) (z : TimeVelocity d) :
    scalarTimeDerivative (occupationQuadratic Lam vStar) z = -2 * d * Lam := by
  unfold scalarTimeDerivative occupationQuadratic
  have h := ((hasDerivAt_id z.1).const_sub 1).const_mul (2 * d * Lam)
  have h' := h.const_add (∑ i, (z.2 i - vStar i) ^ 2)
  simpa using h'.deriv

/-- Its velocity Hessian is twice the identity. -/
theorem scalarSpatialHessian_occupationQuadratic (Lam : ℝ)
    (vStar : Vec d) (z : TimeVelocity d) :
    scalarSpatialHessian (occupationQuadratic Lam vStar) z =
      (2 : ℝ) • (1 : Mat d) := by
  have hg : (fun y : Vec d =>
      classicalGradient (fun w => occupationQuadratic Lam vStar (z.1, w)) y) =
      fun y => fun j => 2 * (y j - vStar j) := by
    funext y
    ext i
    change (fderiv ℝ (fun w : Vec d =>
      (∑ j, (w j - vStar j) ^ 2) + 2 * d * Lam * (1 - z.1)) y)
      (basisVec i) = _
    rw [fderiv_add_const]
    exact congrFun (gradient_sum_sq vStar y) i
  unfold scalarSpatialHessian
  rw [hg]
  have hdiff : ∀ j : Fin d,
      DifferentiableAt ℝ (fun y : Vec d => 2 * (y j - vStar j)) z.2 := by
    intro j
    exact (((hasFDerivAt_apply (𝕜 := ℝ) j z.2).sub_const (vStar j)).const_mul 2).differentiableAt
  ext i j
  rw [fderiv_pi hdiff]
  change (fderiv ℝ (fun y : Vec d => 2 * (y j - vStar j)) z.2)
    (basisVec i) = _
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) j z.2).sub_const (vStar j)).const_mul 2).fderiv
  rw [h]
  simp [basisVec_apply, Matrix.one_apply, eq_comm]

/-- Upper ellipticity makes the quadratic numerator a backward supersolution. -/
theorem scalarParabolicOperator_occupationQuadratic_le
    (B : CoefficientField d) (Lam : ℝ) (vStar : Vec d) (z : TimeVelocity d)
    (hB : B z.1 z.2 ≤ Lam • (1 : Mat d)) :
    scalarParabolicOperator B (fun _ _ => 0) (occupationQuadratic Lam vStar) z ≤ 0 := by
  have hpsd :=
    Matrix.le_iff.mp hB
  have htrace := hpsd.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at htrace
  simp only [Fintype.card_fin, smul_eq_mul] at htrace
  have hcontract : matrixContraction (B z.1 z.2) (1 : Mat d) =
      (B z.1 z.2).trace := by
    simp [matrixContraction, Matrix.trace, Matrix.diag, Matrix.one_apply]
  unfold scalarParabolicOperator
  rw [scalarTimeDerivative_occupationQuadratic, scalarSpatialHessian_occupationQuadratic,
    matrixContraction_smul_right, hcontract]
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  linarith
end

end

section
open HypoellipticAleksandrov Set
/-- On the lateral frontier the spatial quadratic is at least the squared radius. -/
theorem radius_sq_le_frontier_sum {d : ℕ} (vStar : Vec d) (R : ℝ)
    {v : Vec d} (hv : v ∈ frontier (euclideanBall vStar R)) :
    R ^ 2 ≤ ∑ i, (v i - vStar i) ^ 2 := by
  have hn : v ∉ euclideanBall vStar R :=
    (isOpen_euclideanBall vStar R).frontier_eq ▸ hv |>.2
  have hsq : ¬ euclideanSqDist v vStar < R ^ 2 := hn
  simpa [euclideanSqDist, vecNormSq_eq_sum_sq] using le_of_not_gt hsq

/-- The chosen squared radius makes the central quadratic at most one half. -/
theorem occupationQuadratic_center_half {d : ℕ} {Lam α R : ℝ}
    (hLam : 0 ≤ Lam) (hα : 0 ≤ α) (hR : 0 < R)
    (hRsq : R ^ 2 = max 1 (4 * d * Lam)) :
    (2 * d * Lam * (1 - α)) / R ^ 2 ≤ 1 / 2 := by
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  have hb := hRsq ▸ le_max_right _ _
  have ha : 0 ≤ 2 * (d : ℝ) * Lam := by positivity
  nlinarith [mul_nonneg ha hα]
end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

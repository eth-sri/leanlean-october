module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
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
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology MatrixOrder ENNReal BigOperators Matrix.Norms.Elementwise ContDiff Pointwise

namespace KineticAleksandrovChallenge

open Matrix in
/-- Physical scalar blocks agree with the rescaled covariance. -/
theorem gramian_eq_blocks (lam : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    gramian lam h s =
      !![covarianceXX lam h s, covarianceXV lam h s;
        covarianceXV lam h s, covarianceVV lam h s] := by
  show gramian lam h s =
      !![lam * h ^ 3 / 64 + lam * h * s ^ 2 / 64 + lam * s ^ 3 / 3,
        lam * h * s / 64 + lam * s ^ 2 / 2;
        lam * h * s / 64 + lam * s ^ 2 / 2, lam * h / 64 + lam * s]
  have hhalf : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
    rw [← Real.rpow_add hh]
    norm_num
  have hthree : h ^ (3 / 2 : ℝ) = h * h ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh, Real.rpow_one]
  have hhalf2 : (h ^ (1 / 2 : ℝ)) ^ 2 = h := by
    linarith
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [gramian, covarianceDilation, ghat, hthree]
    ring_nf
    simp only [hhalf2]
  all_goals field_simp
  all_goals ring

open Matrix in
/-- The physical scalar determinant is strictly positive on the cutoff domain. -/
theorem covarianceDet_pos {lam h s : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hs : -(h / 128) ≤ s) : 0 < covarianceDet lam h s := by
  have hp := (posDef_gramian hlam hh hs).det_pos
  rw [gramian_eq_blocks lam hh, Matrix.det_fin_two] at hp
  simpa [covarianceDet, pow_two] using hp

open Matrix in
/-- Exact inverse covariance, including the off-diagonal symmetry. -/
theorem gramian_inv_blocks (lam : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    (gramian lam h s)⁻¹ =
      !![covarianceVV lam h s / covarianceDet lam h s,
        -covarianceXV lam h s / covarianceDet lam h s;
        -covarianceXV lam h s / covarianceDet lam h s,
        covarianceXX lam h s / covarianceDet lam h s] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, gramian_eq_blocks lam hh]
  rw [Ring.inverse_eq_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covarianceDet, pow_two, div_eq_mul_inv, mul_comm]

/-- Scalar representation of the covariance quadratic form. -/
theorem qform_eq_scalar {d : ℕ} (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (y V : Vec d) :
    qform lam h s y V =
      (covarianceVV lam h s * vecDot y y -
        2 * covarianceXV lam h s * vecDot y V +
        covarianceXX lam h s * vecDot V V) / covarianceDet lam h s := by
  unfold qform
  rw [gramian_inv_blocks lam hh]
  simp
  ring

/-- Global smoothness follows by gluing to zero, without a global inverse smoothness claim. -/
theorem contDiff_raw_gaussianBarrier {d : ℕ} {lam h : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell tminus sblock : ℝ)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞)
      (rawLift (gaussianBarrier lam Lam H h L ell tminus sblock x v)) := by
  rw [contDiff_iff_contDiffAt]
  intro Q
  by_cases hs : -(1 / 128) ≤ (Q.1 - tminus - sblock) / h
  · -- Smoothness of the literal formula at each point of the closed definite strip.
    have contDiffAt_raw_gaussianFormula : ContDiffAt ℝ (⊤ : ℕ∞)
          (rawLift (gaussianFormula gaussianCutoff lam Lam H h L ell tminus sblock x v)) Q := by
      have hs : -(h / 128) ≤ Q.1 - tminus - sblock := by
        have hz := (le_div_iff₀ hh).mp hs
        linarith
      have hmap : ContDiff ℝ (⊤ : ℕ∞)
          (fun T : ℝ × (Vec d × Vec d) =>
            (T.1 - tminus - sblock, (T.2.1 - x (T.1 - tminus),
              T.2.2 - v (T.1 - tminus)))) := by
        fun_prop
      have htime : ContDiff ℝ (⊤ : ℕ∞)
          (fun T : ℝ × (Vec d × Vec d) => T.1 - tminus - sblock) := by fun_prop
      -- The raw quadratic form is smooth at every point of the positive-definite strip.
      have contDiffAt_qform_raw : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun Q => qform lam h Q.1 Q.2.1 Q.2.2)
            ((Q.1 - tminus - sblock), ((Q.2.1 - x (Q.1 - tminus)), (Q.2.2 - v (Q.1 - tminus)))) := by
        have heq : (fun Q : ℝ × (Vec d × Vec d) =>
            qform lam h Q.1 Q.2.1 Q.2.2) =
            (fun Q => (covarianceVV lam h Q.1 * vecDot Q.2.1 Q.2.1 -
              2 * covarianceXV lam h Q.1 * vecDot Q.2.1 Q.2.2 +
              covarianceXX lam h Q.1 * vecDot Q.2.2 Q.2.2) / covarianceDet lam h Q.1) := by
          funext Q
          exact qform_eq_scalar lam hh _ _ _
        rw [heq]
        apply ContDiffAt.div
        · unfold covarianceVV covarianceXV covarianceXX vecDot
          fun_prop
        · unfold covarianceDet covarianceVV covarianceXV covarianceXX
          fun_prop
        · exact (covarianceDet_pos hlam hh hs).ne'
      exact (contDiffAt_const.mul (contDiff_barrierCutoff.comp (htime.div_const h)).contDiffAt).mul
        (((contDiffAt_const.mul htime.contDiffAt).sub ((contDiffAt_qform_raw).comp Q hmap.contDiffAt)).exp.sub contDiffAt_const)
    apply (contDiffAt_raw_gaussianFormula).congr_of_eventuallyEq
    exact Eventually.of_forall (fun T => gaussianBarrier_eq_formula _ _ _ _ _ _ _ _ _ _ _)
  · have ht : Continuous (fun T : ℝ × (Vec d × Vec d) =>
        (T.1 - tminus - sblock) / h) := by fun_prop
    have he :=
      ht.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hs))
    apply (contDiffAt_const ).congr_of_eventuallyEq
    filter_upwards [he] with T hT
    exact ite_eq_right (not_lt.mpr hT.le)

/-- The globally smooth glued Gaussian is smooth near every set. -/
theorem gaussianBarrier_isSmoothNear {d : ℕ} {lam h : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell tminus sblock : ℝ)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (E : Set (KineticPoint d)) :
    IsSmoothNear (gaussianBarrier lam Lam H h L ell tminus sblock x v) E := by
  exact ⟨univ, isOpen_univ, subset_univ E, (contDiff_raw_gaussianBarrier hlam hh Lam H L ell tminus sblock hx hv).contDiffOn⟩

open Matrix in
/-- Velocity component of the inverse covariance applied to the native vector pair. -/
def pform {d : ℕ} (lam h sigma : ℝ) (y V : Vec d) : Vec d :=
  (gramian lam h sigma)⁻¹ 1 0 • y + (gramian lam h sigma)⁻¹ 1 1 • V

/-- A forward cylinder is the open product box in its free-transport coordinates. -/
theorem comparison_forwardCylinder_eq_preimage {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    forwardCylinder Z₀ R hR = (relativeHomeomorph Z₀) ⁻¹'
      (Ioo Z₀.time (Z₀.time + R ^ 2) ×ˢ
        (euclideanBall 0 (R ^ 3) ×ˢ euclideanBall 0 R)) := by
  ext P
  simp [mem_forwardCylinder_iff, mem_Ioo]
  simp [euclideanBall, euclideanSqDist, relativeVelocity]
  tauto

/-- Forward kinetic cylinders are open in the physical topology. -/
theorem isOpen_forwardCylinder {d : ℕ}
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    IsOpen (forwardCylinder Z₀ R hR) := by
  rw [comparison_forwardCylinder_eq_preimage]
  exact (isOpen_Ioo.prod ((isOpen_euclideanBall _ _).prod
    (isOpen_euclideanBall _ _))).preimage (relativeHomeomorph Z₀).continuous

/-- Backward cylinders are open in the existing physical coordinate topology. -/
theorem isOpen_backwardCylinder {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    IsOpen (backwardCylinder P₀ R) := by
  have ho := isOpen_forwardCylinder (kineticReflection P₀) R hR
  rw [← kineticReflection_image_backwardCylinder P₀ R hR] at ho
  exact (kineticReflectionHomeomorph d).isOpen_image.mp ho

/-- A smooth Euclidean Lipschitz velocity has the same Euclidean acceleration bound. -/
theorem vecEuclideanNorm_deriv_le {d : ℕ} {v : ℝ → Vec d} {H : ℝ}
    (hH : 0 ≤ H) (hv : Differentiable ℝ v)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) (s : ℝ) :
    vecEuclideanNorm (deriv v s) ≤ H := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he : HasDerivAt (fun t => e (v t)) (e (deriv v s)) s :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hv s).hasDerivAt
  have hb : ∀ᶠ t in 𝓝 s, ‖e (v t) - e (v s)‖ ≤ H * ‖t - s‖ := Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]
      change ‖(v t - v s).toHilbertVec‖ ≤ H * |t - s|
      rw [← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
      simp_all
  have hnorm := norm_deriv_le_of_lip' hH hb
  rw [he.deriv] at hnorm
  rw [Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  exact hnorm

/-- Young's inequality with exactly the source coefficient `3 lam / 2`. -/
theorem acceleration_young {d : ℕ} {lam H : ℝ} (hlam : 0 < lam)
    (a p : Vec d) (ha : vecEuclideanNorm a ≤ H) :
    2 * vecDot a p ≤ (3 * lam / 2) * vecNormSq p + 2 * H ^ 2 / (3 * lam) := by
  have hdot := (le_abs_self (vecDot a p)).trans
    ((abs_vecDot_le_vecEuclideanNorm_mul a p).trans
      (mul_le_mul_of_nonneg_right ha (vecEuclideanNorm_nonneg p)))
  have hden : 0 < 3 * lam := by positivity
  have hy : 2 * H * vecEuclideanNorm p ≤
      (3 * lam / 2) * vecNormSq p + 2 * H ^ 2 / (3 * lam) := by
    apply (mul_le_mul_iff_right₀ hden).mp
    have hcancel : (3 * lam) * (2 * H ^ 2 / (3 * lam)) = 2 * H ^ 2 := by
      field_simp
    rw [mul_add, hcancel, ← vecEuclideanNorm_sq p]
    nlinarith only [sq_nonneg (3 * lam * vecEuclideanNorm p - 2 * H)]
  linarith

open Matrix in
/-- Determinant of the dimensionless covariance. -/
theorem det_ghat (lam theta : ℝ) :
    (ghat lam theta).det = lam ^ 2 *
      (1 / 4096 + theta / 64 + theta ^ 3 / 192 + theta ^ 4 / 12) := by
  rw [Matrix.det_fin_two]
  simp [ghat]
  ring

open Matrix in
/-- Exact velocity diagonal entry of the inverse dimensionless covariance. -/
theorem ghat_inv_velocity (lam theta : ℝ) :
    (ghat lam theta)⁻¹ 1 1 =
      (lam / 64 * (1 + theta ^ 2) + lam * theta ^ 3 / 3) / (ghat lam theta).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp [ghat, div_eq_mul_inv, mul_comm]

open Matrix in
/-- Inverse velocity bound, with exactly the source's constant. -/
theorem ghat_inv_velocity_le {lam theta : ℝ} (hlam : 0 < lam)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) : (ghat lam theta)⁻¹ 1 1 ≤ 128 / lam := by
  have hstrip : -(1 / 128) ≤ theta := by linarith
  have hdet := (posDef_ghat hlam hstrip).det_pos
  have hscalar : (1 + theta ^ 2) / 64 + theta ^ 3 / 3 ≤
      128 * (1 / 4096 + theta / 64 + theta ^ 3 / 192 + theta ^ 4 / 12) := by
    nlinarith
  rw [ghat_inv_velocity, div_le_div_iff₀ hdet hlam]
  rw [det_ghat]
  nlinarith

/-- Native velocity block trace bound, with the original dimension and physical scale. -/
theorem gramian_velocity_trace_le (d : ℕ) {lam h s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hs0 : 0 ≤ s) (hs1 : s ≤ h) :
    Matrix.trace (((gramian lam h s)⁻¹ 1 1) • (1 : Mat d)) ≤
      (128 * d / lam) / h := by
  -- Exact rescaling of the inverse velocity block.
  have gramian_inv_velocity_scaling : (gramian lam h s)⁻¹ 1 1 = (ghat lam (s / h))⁻¹ 1 1 / h := by
    have hscale : covarianceDet lam h s = h ^ 4 * (ghat lam (s / h)).det := by
      rw [det_ghat]
      unfold covarianceDet covarianceXX covarianceVV covarianceXV
      field_simp
      ring
    have ha : covarianceXX lam h s =
        h ^ 3 * (lam / 64 * (1 + (s / h) ^ 2) + lam * (s / h) ^ 3 / 3) := by
      unfold covarianceXX
      field_simp
    rw [gramian_inv_blocks lam hh, ghat_inv_velocity]
    simp
    rw [hscale, ha]
    field_simp
  rw [gramian_inv_velocity_scaling, Matrix.trace_smul]
  simp
  have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ghat_inv_velocity_le hlam (div_nonneg hs0 hh.le) ((div_le_one hh).mpr hs1)) hh.le) (Nat.cast_nonneg d)
  grind

open Matrix in
/-- Lower Loewner ellipticity yields the literal native quadratic lower bound. -/
theorem loewner_quadratic_lower {d : ℕ} {A : Mat d} {lam : ℝ}
    (hl : lam • 1 ≤ A) (p : Vec d) :
    lam * vecNormSq p ≤ vecDot p (A.mulVec p) := by
  have hp := (Matrix.le_iff.mp hl).dotProduct_mulVec_nonneg p
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul] at hp
  change 0 ≤ vecDot p (A.mulVec p) - lam * vecNormSq p at hp
  linarith

open Matrix in
/-- Upper Loewner ellipticity bounds the coefficient trace by `d Lam`. -/
theorem loewner_trace_upper {d : ℕ} {A : Mat d} {Lam : ℝ}
    (hu : A ≤ Lam • 1) : A.trace ≤ d * Lam := by
  have hp := (Matrix.le_iff.mp hu).trace_nonneg
  rw [Matrix.trace_sub] at hp
  simp at hp
  linarith

open Matrix in
/-- The inverse velocity covariance scalar is nonnegative on the definite strip. -/
theorem gramian_inv_velocity_nonneg {lam h s : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hs : -(h / 128) ≤ s) : 0 ≤ (gramian lam h s)⁻¹ 1 1 :=
  (posDef_gramian hlam hh hs).inv.posSemidef.diag_nonneg

theorem vecDot_comm {d : ℕ} (x y : Vec d) :
    vecDot x y = vecDot y x := by
  refine Finset.sum_congr rfl ?_
  grind

open Matrix in
/-- `kineticVelocityHessian` is the Hessian of the transported slice. -/
theorem kineticVelocityHessian_eq_sliceHessian {n : ℕ} (u : KineticPoint n → ℝ)
    (p : KineticPoint n) :
    kineticVelocityHessian u p =
      sliceHessian (fun z => u ⟨p.time, p.position, z⟩) p.velocity :=
  rfl

theorem vecDot_smul_left {d : ℕ} (c : ℝ) (x z : Vec d) :
    vecDot (c • x) z = c * vecDot x z := by
  simp [vecDot, mul_assoc, Finset.mul_sum]

/-- Source moving-frame coordinates, without any change of velocity normalization. -/
def movingCoordinates {d : ℕ} (tminus : ℝ) (x v : ℝ → Vec d)
    (P : KineticPoint d) : ℝ × (Vec d × Vec d) :=
  (P.time - tminus, (P.position - x (P.time - tminus),
    P.velocity - v (P.time - tminus)))

/-- The literal scalar function in moving coordinates. -/
def movingLift {d : ℕ} (f : ℝ × (Vec d × Vec d) → ℝ)
    (tminus : ℝ) (x v : ℝ → Vec d) (P : KineticPoint d) : ℝ :=
  f (movingCoordinates tminus x v P)

/-- The same source zero extension in stationary raw coordinates. -/
def gaussianProfile {d : ℕ} (lam Lam H h L ell sblock : ℝ)
    (Q : ℝ × (Vec d × Vec d)) : ℝ :=
  gaussianBarrier lam Lam H h L ell 0 sblock (fun _ => 0) (fun _ => 0)
    ⟨Q.1, Q.2.1, Q.2.2⟩

open Matrix in
/-- Native rank-one contraction is the corresponding Euclidean quadratic form. -/
theorem matrixContraction_rankOne {d : ℕ} (A : Mat d) (p : Vec d) :
    matrixContraction A (fun i j => p i * p j) = vecDot p (A.mulVec p) := by
  unfold matrixContraction vecDot Matrix.mulVec dotProduct
  simp [Finset.mul_sum]
  grind

open Matrix in
/-- Contraction against the identity is exactly the native matrix trace. -/
theorem matrixContraction_identity {d : ℕ} (A : Mat d) :
    matrixContraction A 1 = A.trace := by
  simp [matrixContraction, Matrix.trace, Matrix.diag, Matrix.one_apply]

open Matrix in
/-- The exact Gaussian Hessian contraction in native Euclidean coordinates. -/
theorem matrixContraction_gaussian {d : ℕ} (A : Mat d) (p : Vec d) (a R : ℝ) :
    matrixContraction A (fun i j => a * (4 * p i * p j - 2 * R * (1 : Mat d) i j)) =
      a * (4 * vecDot p (A.mulVec p) - 2 * R * A.trace) := by
  let K : Mat d := fun i j => p i * p j
  have hm : (fun i j => a * (4 * p i * p j - 2 * R * (1 : Mat d) i j)) =
      a • ((4 : ℝ) • K + (-2 * R) • (1 : Mat d)) := by
    ext i j
    change a * (4 * p i * p j - 2 * R * (1 : Mat d) i j) =
      a * ((4 : ℝ) * (p i * p j) + (-2 * R) * (1 : Mat d) i j)
    ring
  rw [hm, matrixContraction_smul_right, matrixContraction_add_right,
    matrixContraction_smul_right, matrixContraction_smul_right,
    matrixContraction_rankOne, matrixContraction_identity]
  ring

/-- The raw coordinates `(σ, (y, z))` of a kinetic point. -/
def rawPoint {d : ℕ} (p : KineticPoint d) : ℝ × (Vec d × Vec d) :=
  (p.time, (p.position, p.velocity))

/-- Directional derivatives are Euclidean dot products with the coordinate
gradient. -/
theorem fderiv_apply_eq_vecDot_classicalGradient {d : ℕ}
    (f : Vec d → ℝ) (x v : Vec d) :
    (fderiv ℝ f x) v = vecDot (classicalGradient f x) v :=
  by
    calc
      (fderiv ℝ f x) v = (fderiv ℝ f x) (∑ i : Fin d, v i • basisVec i) := by
        rw [sum_smul_basisVec]
      _ = ∑ i : Fin d, v i * (fderiv ℝ f x) (basisVec i) := by
        simp
      _ = ∑ i : Fin d, (fderiv ℝ f x) (basisVec i) * v i := by
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = vecDot (fun i => (fderiv ℝ f x) (basisVec i)) v := by
        rfl

/-- The velocity slice is differentiable, with the derivative of the raw lift. -/
theorem hasFDerivAt_velocitySlice {d : ℕ} {u : KineticPoint d → ℝ} {p : KineticPoint d}
    (hu : DifferentiableAt ℝ (rawLift u) (rawPoint p)) :
    HasFDerivAt (fun v => u ⟨p.time, p.position, v⟩)
      ((fderiv ℝ (rawLift u) (rawPoint p)).comp
        ((0 : Vec d →L[ℝ] ℝ).prod ((0 : Vec d →L[ℝ] Vec d).prod
          (ContinuousLinearMap.id ℝ (Vec d))))) p.velocity := by
  have hι : HasFDerivAt (fun v : Vec d => ((p.time, (p.position, v)) :
      ℝ × (Vec d × Vec d)))
      ((0 : Vec d →L[ℝ] ℝ).prod ((0 : Vec d →L[ℝ] Vec d).prod
        (ContinuousLinearMap.id ℝ (Vec d)))) p.velocity :=
    (hasFDerivAt_const p.time p.velocity).prodMk
      ((hasFDerivAt_const p.position p.velocity).prodMk (hasFDerivAt_id p.velocity))
  exact hu.hasFDerivAt.comp p.velocity hι

/-- The dot product with the velocity gradient is a directional derivative. -/
theorem vecDot_kineticVelocityGradient {d : ℕ} {u : KineticPoint d → ℝ} {p : KineticPoint d}
    (hu : DifferentiableAt ℝ (rawLift u) (rawPoint p)) (x : Vec d) :
    vecDot x (kineticVelocityGradient u p) =
      fderiv ℝ (rawLift u) (rawPoint p) (0, (0, x)) := by
  -- The velocity slice has the directional derivative of the raw lift.
  have fderiv_velocitySlice : fderiv ℝ (fun v => u ⟨p.time, p.position, v⟩) p.velocity x =
        fderiv ℝ (rawLift u) (rawPoint p) (0, (0, x)) := by
    rw [(hasFDerivAt_velocitySlice hu).fderiv]
    simp
  rw [← fderiv_velocitySlice, fderiv_apply_eq_vecDot_classicalGradient]
  rw [vecDot_comm]
  rfl

/-- Time derivative at a point of differentiability of the raw lift. -/
theorem kineticTimeDerivative_eq_fderiv {d : ℕ} {u : KineticPoint d → ℝ} {p : KineticPoint d}
    (hu : DifferentiableAt ℝ (rawLift u) (rawPoint p)) :
    kineticTimeDerivative u p = fderiv ℝ (rawLift u) (rawPoint p) (1, (0, 0)) := by
  have hcurve : HasDerivAt (fun r : ℝ => ((r, (p.position, p.velocity)) :
      ℝ × (Vec d × Vec d))) ((1 : ℝ), ((0 : Vec d × Vec d))) p.time :=
    (hasDerivAt_id p.time).prodMk (hasDerivAt_const p.time (p.position, p.velocity))
  exact (hu.hasFDerivAt.comp_hasDerivAt p.time hcurve).deriv

/-- The position slice derivative is the corresponding raw coordinate direction. -/
theorem fderiv_positionSlice {d : ℕ} {u : KineticPoint d → ℝ} {P : KineticPoint d}
    (hu : DifferentiableAt ℝ (rawLift u) (rawPoint P)) (w : Vec d) :
    fderiv ℝ (fun x => u ⟨P.time, x, P.velocity⟩) P.position w =
      fderiv ℝ (rawLift u) (rawPoint P) (0, (w, 0)) := by
  change (fderiv ℝ (rawLift u ∘ fun x => (P.time, (x, P.velocity))) P.position) w = _
  rw [(hu.hasFDerivAt.comp P.position ((hasFDerivAt_const P.time P.position).prodMk
      ((hasFDerivAt_id P.position).prodMk (hasFDerivAt_const P.velocity P.position)))).fderiv]
  simp

/-- The physical free-transport curve differentiates to the source transport operator. -/
theorem hasDerivAt_kinetic_transport {d : ℕ} {u : KineticPoint d → ℝ}
    {P : KineticPoint d} (hu : DifferentiableAt ℝ (rawLift u) (rawPoint P)) :
    HasDerivAt (fun t => u ⟨P.time + t, P.position + t • P.velocity, P.velocity⟩)
      (kineticTimeDerivative u P + vecDot P.velocity (kineticPositionGradient u P))
      0 := by
  have ht : HasDerivAt (fun t : ℝ => P.time + t) 1 0 :=
    (hasDerivAt_id 0).const_add P.time
  have hx : HasDerivAt (fun t : ℝ => P.position + t • P.velocity) P.velocity 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
  have hc := ht.prodMk (hx.prodMk (hasDerivAt_const 0 P.velocity))
  have heq : (P.time + 0, (P.position + (0 : ℝ) • P.velocity, P.velocity)) =
      rawPoint P := by aesop
  have hu' := hu
  rw [← heq] at hu'
  -- The source time-plus-transport operator is the literal raw directional derivative.
  have kinetic_transport_eq_fderiv : kineticTimeDerivative u P + vecDot P.velocity (kineticPositionGradient u P) =
        fderiv ℝ (rawLift u) (rawPoint P) (1, (P.velocity, 0)) := by
    rw [kineticTimeDerivative_eq_fderiv hu, vecDot_comm]
    change _ + vecDot
      (classicalGradient (fun x => u ⟨P.time, x, P.velocity⟩) P.position) P.velocity = _
    rw [← fderiv_apply_eq_vecDot_classicalGradient, fderiv_positionSlice hu]
    rw [← map_add]
    simp
  rw [kinetic_transport_eq_fderiv]
  simpa only [heq, rawLift, Function.comp_def] using
    hu'.hasFDerivAt.comp_hasDerivAt 0 hc

/-- Transport of the moving frame includes precisely the skeleton acceleration term. -/
theorem hasDerivAt_movingCoordinates_transport {d : ℕ} (tminus : ℝ)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (hx : HasDerivAt x (v (P.time - tminus)) (P.time - tminus))
    (hv : DifferentiableAt ℝ v (P.time - tminus)) :
    HasDerivAt (fun r => movingCoordinates tminus x v
      ⟨P.time + r, P.position + r • P.velocity, P.velocity⟩)
      (1, (P.velocity - v (P.time - tminus), -deriv v (P.time - tminus))) 0 := by
  have ht : HasDerivAt (fun r => P.time + r - tminus) 1 0 := by
    simpa using ((hasDerivAt_id 0).const_add P.time).sub_const tminus
  have hx' : HasDerivAt x (v (P.time - tminus)) (P.time + 0 - tminus) := by
    grind
  have hv' : HasDerivAt v (deriv v (P.time - tminus)) (P.time + 0 - tminus) := by
    simp_all
  have hpos : HasDerivAt (fun r : ℝ => P.position + r • P.velocity) P.velocity 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
  simpa [movingCoordinates, add_zero] using
    ht.prodMk ((hpos.sub (hx'.scomp 0 ht)).prodMk ((hasDerivAt_const 0 P.velocity).sub (hv'.scomp 0 ht)))

/-- The moving-frame transport identity, before the velocity Hessian is subtracted. -/
theorem movingLift_transport {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ} {x v : ℝ → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (tminus : ℝ) (P : KineticPoint d) :
    kineticTimeDerivative (movingLift f tminus x v) P +
      vecDot P.velocity (kineticPositionGradient (movingLift f tminus x v) P) =
    fderiv ℝ f (movingCoordinates tminus x v P)
      (1, (P.velocity - v (P.time - tminus), 0)) -
    fderiv ℝ f (movingCoordinates tminus x v P)
      (0, (0, deriv v (P.time - tminus))) := by
  -- Smooth paths yield a smooth moving-coordinate map in native raw coordinates.
  have contDiff_movingCoordinates : ContDiff ℝ (⊤ : ℕ∞) (fun Q : ℝ × (Vec d × Vec d) =>
        movingCoordinates tminus x v ⟨Q.1, Q.2.1, Q.2.2⟩) := by
    exact (contDiff_fst.sub contDiff_const).prodMk
      ((contDiff_fst.comp contDiff_snd).sub
        (hx.comp (contDiff_fst.sub contDiff_const)) |>.prodMk
        ((contDiff_snd.comp contDiff_snd).sub
          (hv.comp (contDiff_fst.sub contDiff_const))))
  have hcomp := hf.comp (contDiff_movingCoordinates)
  have hd : DifferentiableAt ℝ (rawLift (movingLift f tminus x v)) (rawPoint P) :=
    hcomp.differentiable (by norm_num) _
  have htransport := hasDerivAt_kinetic_transport hd
  have heq := htransport.unique ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_movingCoordinates_transport tminus x v P
    (hkin _) (hv.differentiable (by norm_num) _)))
  simp at heq
  rw [heq]
  rw [← map_sub]
  simp

/-- Hessian scaling for an affine change of the slice variable. -/
theorem sliceHessian_affine {d : ℕ} {g : Vec d → ℝ} {y₀ : Vec d} {c : ℝ} {Y : Vec d}
    (hg : ContDiffAt ℝ 2 g (y₀ + c • Y)) :
    sliceHessian (fun y => g (y₀ + c • y)) Y = c ^ 2 • sliceHessian g (y₀ + c • Y) := by
  set A := fun y => y₀ + c • y with hAdef
  have hAcd : ContDiff ℝ (⊤) A := by
    fun_prop
  have hA : ∀ y, HasFDerivAt A (c • (ContinuousLinearMap.id ℝ (Vec d))) y := fun y => ((hasFDerivAt_id y).const_smul c).const_add y₀
  have hgA : ContDiffAt ℝ 2 (fun y => g (A y)) Y :=
    hg.comp Y (hAcd.contDiffAt.of_le (by norm_cast))
  have hfinite : (2 : WithTop ℕ∞) ≠ (↑(⊤ : ℕ∞)) := by
    norm_cast
  have hev : ∀ᶠ y in 𝓝 Y, fderiv ℝ (fun y => g (A y)) y = c • fderiv ℝ g (A y) := by
    filter_upwards [(hA Y).continuousAt.tendsto.eventually (hg.eventually hfinite)] with y hy
    change fderiv ℝ (g ∘ A) y = _
    rw [fderiv_comp y (hy.differentiableAt (by norm_num)) (hA y).differentiableAt,
      (hA y).fderiv]
    ext v
    simp
  have hc :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp Y (hA Y)
  ext i j
  change sliceHessian (fun y => g (A y)) Y i j = c ^ 2 * sliceHessian g (A Y) i j
  rw [sliceHessian_apply_eq_sndFDeriv hgA, sliceHessian_apply_eq_sndFDeriv hg, ((hc.const_smul c).congr_of_eventuallyEq hev).fderiv]
  simp
  ring

/-- Velocity translation leaves the velocity Hessian unchanged in moving coordinates. -/
theorem movingLift_velocityHessian {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (tminus : ℝ) (x v : ℝ → Vec d)
    (P : KineticPoint d) :
    kineticVelocityHessian (movingLift f tminus x v) P =
      kineticVelocityHessian
        (fun Q => f (P.time - tminus, (Q.position, Q.velocity)))
        ⟨0, P.position - x (P.time - tminus), P.velocity - v (P.time - tminus)⟩ := by
  let s := P.time - tminus
  let y := P.position - x s
  let g := fun V => f (s, (y, V))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hslice : (fun V => movingLift f tminus x v ⟨P.time, P.position, V⟩) =
      (fun V => g (-v s + 1 • V)) := by
    funext V
    simp [movingLift, movingCoordinates, s, y, g, one_smul]
    congr 2
    abel_nf
  rw [kineticVelocityHessian_eq_sliceHessian, hslice,
    kineticVelocityHessian_eq_sliceHessian]
  have h := sliceHessian_affine (y₀ := -v s) (c := (1 : ℝ)) (Y := P.velocity)
    (hg.contDiffAt.of_le (by norm_cast))
  simpa [one_pow, neg_add_eq_sub] using h

/-- The source time slice is the raw time-direction derivative. -/
theorem deriv_raw_time_slice {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℝ) (y V : Vec d) :
    deriv (fun r => f (r, (y, V))) s = fderiv ℝ f (s, (y, V)) (1, (0, 0)) := by
  exact ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (y, V)))).deriv

/-- The source position-line derivative is the raw transport-direction derivative. -/
theorem deriv_raw_position_line {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℝ) (y V : Vec d) :
    deriv (fun r : ℝ => f (s, (y + r • V, V))) 0 =
      fderiv ℝ f (s, (y, V)) (0, (V, 0)) := by
  have hx : HasDerivAt (fun r : ℝ => y + r • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add y
  simpa [Function.comp_def, zero_smul, add_zero] using
    ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 s).prodMk (hx.prodMk (hasDerivAt_const 0 V)))).deriv

/-- The complete source chain rule, with precisely the acceleration correction. -/
theorem movingLift_backwardOperator {d : ℕ} (A : FullKineticCoefficient d)
    {f : ℝ × (Vec d × Vec d) → ℝ} {x v : ℝ → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (tminus : ℝ) (P : KineticPoint d) :
    backwardOperator A (movingLift f tminus x v) P =
      deriv (fun s => f (s, (P.position - x (P.time - tminus),
        P.velocity - v (P.time - tminus)))) (P.time - tminus) +
      deriv (fun r : ℝ => f (P.time - tminus,
        (P.position - x (P.time - tminus) + r • (P.velocity - v (P.time - tminus)),
          P.velocity - v (P.time - tminus)))) 0 -
      vecDot (deriv v (P.time - tminus))
        (kineticVelocityGradient (fun Q =>
          f (P.time - tminus, (Q.position, Q.velocity)))
          ⟨0, P.position - x (P.time - tminus), P.velocity - v (P.time - tminus)⟩) -
      matrixContraction (fullKineticCoefficientAt A P)
        (kineticVelocityHessian (fun Q =>
          f (P.time - tminus, (Q.position, Q.velocity)))
          ⟨0, P.position - x (P.time - tminus), P.velocity - v (P.time - tminus)⟩) := by
  let s := P.time - tminus
  let y := P.position - x s
  let V := P.velocity - v s
  have hslice : DifferentiableAt ℝ (rawLift (fun Q =>
      f (s, (Q.position, Q.velocity)))) (rawPoint ⟨0, y, V⟩) := (hf.comp (contDiff_const.prodMk contDiff_snd)).differentiable (by norm_num) _
  rw [backwardOperator, movingLift_transport hf hx hv hkin,
    movingLift_velocityHessian hf, deriv_raw_time_slice hf, deriv_raw_position_line hf]
  rw [vecDot_kineticVelocityGradient hslice]
  have hvel : fderiv ℝ (rawLift (fun Q => f (s, (Q.position, Q.velocity))))
      (rawPoint ⟨0, y, V⟩) (0, (0, deriv v s)) =
      fderiv ℝ f (s, (y, V)) (0, (0, deriv v s)) := by
    change fderiv ℝ (f ∘ fun Q => (s, Q.2))
      (rawPoint ⟨0, y, V⟩) (0, (0, deriv v s)) = _
    rw [((hf.differentiable (by norm_num) _).hasFDerivAt.comp _ ((hasFDerivAt_const s (rawPoint ⟨0, y, V⟩)).prodMk
      (hasFDerivAt_snd ))).fderiv]
    rfl
  rw [hvel]
  rw [← map_add]
  simp [movingCoordinates, s, y, V, zero_add]

/-- The internally constructed stationary profile is smooth everywhere. -/
theorem contDiff_gaussianProfile {d : ℕ} {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (Lam H L ell sblock : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianProfile (d := d) lam Lam H h L ell sblock) :=
  contDiff_raw_gaussianBarrier hlam hh Lam H L ell 0 sblock contDiff_const contDiff_const

/-- Moving the stationary profile produces exactly the whole-carrier source barrier. -/
theorem gaussianBarrier_eq_movingLift {d : ℕ} (lam Lam H h L ell tminus sblock : ℝ)
    (x v : ℝ → Vec d) :
    gaussianBarrier lam Lam H h L ell tminus sblock x v =
      movingLift (gaussianProfile lam Lam H h L ell sblock) tminus x v := by
  funext P
  simp [gaussianBarrier, movingLift, movingCoordinates, gaussianProfile,
    sub_zero, gaussianFormula]

open Matrix in
/-- Position covariance evolves by twice the mixed covariance. -/
theorem hasDerivAt_covarianceXX (lam h s : ℝ) :
    HasDerivAt (covarianceXX lam h) (2 * covarianceXV lam h s) s := by
  convert (((hasDerivAt_const s (lam * h ^ 3 / 64)).add
    (((hasDerivAt_id s).pow 2).const_mul (lam * h / 64))).add
    (((hasDerivAt_id s).pow 3).const_mul (lam / 3))) using 1
  · funext t
    simp [covarianceXX, id_eq]
    ring
  · dsimp [covarianceXV]
    ring

open Matrix in
/-- Mixed covariance evolves by the velocity covariance. -/
theorem hasDerivAt_covarianceXV (lam h s : ℝ) :
    HasDerivAt (covarianceXV lam h) (covarianceVV lam h s) s := by
  convert (((hasDerivAt_id s).const_mul (lam * h / 64)).add
    (((hasDerivAt_id s).pow 2).const_mul (lam / 2))) using 1
  · funext t
    simp [covarianceXV, id_eq]
    ring
  · dsimp [covarianceVV]
    ring

open Matrix in
/-- Velocity covariance evolves at the diffusion rate. -/
theorem hasDerivAt_covarianceVV (lam h s : ℝ) :
    HasDerivAt (covarianceVV lam h) lam s := by
  convert ((hasDerivAt_id s).const_mul lam).const_add (lam * h / 64) using 1
  · funext t
    dsimp [covarianceVV]
  · simp

/-- Time derivative of the physical covariance quadratic form. -/
theorem hasDerivAt_qform_time {d : ℕ} {lam h s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hs : -(h / 128) ≤ s) (y V : Vec d) :
    HasDerivAt (fun t => qform lam h t y V)
      (((lam * vecDot y y - 2 * covarianceVV lam h s * vecDot y V +
          2 * covarianceXV lam h s * vecDot V V) * covarianceDet lam h s -
        (covarianceVV lam h s * vecDot y y -
          2 * covarianceXV lam h s * vecDot y V +
          covarianceXX lam h s * vecDot V V) * (lam * covarianceXX lam h s)) /
        covarianceDet lam h s ^ 2) s := by
  have hasDerivAt_covarianceDet : HasDerivAt (covarianceDet lam h) (lam * covarianceXX lam h s) s := by
    convert (((hasDerivAt_covarianceXX lam h s).mul
      (hasDerivAt_covarianceVV lam h s)).sub ((hasDerivAt_covarianceXV lam h s).pow 2)) using 1
    · funext t
      rfl
    · norm_num
      ring
  convert (((((hasDerivAt_covarianceVV lam h s).mul_const (vecDot y y)).sub
    ((hasDerivAt_covarianceXV lam h s).const_mul (2 * vecDot y V))).add
    ((hasDerivAt_covarianceXX lam h s).mul_const (vecDot V V))).div (hasDerivAt_covarianceDet) (covarianceDet_pos hlam hh hs).ne') using 1
  · funext t
    rw [qform_eq_scalar lam hh]
    congr 1
    simp
    ring
  · simp
    ring

/-- Derivative of a native dot product along a position line. -/
theorem hasDerivAt_vecDot_line {d : ℕ} (y V W : Vec d) (r : ℝ) :
    HasDerivAt (fun t => vecDot (y + t • V) W) (vecDot V W) r := by
  convert (HasDerivAt.sum (fun i _ =>
    (((hasDerivAt_id r).mul_const (V i)).const_add (y i)).mul_const (W i))) using 1
  · aesop
  · simp [vecDot]

/-- Derivative of the squared native norm along a position line. -/
theorem hasDerivAt_vecDot_line_self {d : ℕ} (y V : Vec d) (r : ℝ) :
    HasDerivAt (fun t => vecDot (y + t • V) (y + t • V))
      (2 * vecDot V (y + r • V)) r := by
  convert (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    ((((hasDerivAt_id r).mul_const (V i)).const_add (y i)).pow 2))) using 1
  · funext t
    simp [vecDot, id_eq]
    grind
  · simp [vecDot, Finset.mul_sum, smul_eq_mul]
    grind

/-- Position transport derivative of the covariance quadratic form. -/
theorem hasDerivAt_qform_transport {d : ℕ} (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (y V : Vec d) :
    HasDerivAt (fun (r : ℝ) => qform lam h s (y + r • V) V)
      ((2 * covarianceVV lam h s * vecDot V y -
        2 * covarianceXV lam h s * vecDot V V) / covarianceDet lam h s) 0 := by
  convert (((((hasDerivAt_vecDot_line_self y V 0).const_mul
    (covarianceVV lam h s)).sub ((hasDerivAt_vecDot_line y V V 0).const_mul
    (2 * covarianceXV lam h s))).add (hasDerivAt_const 0
      (covarianceXX lam h s * vecDot V V))).div_const (covarianceDet lam h s)) using 1
  · funext r
    rw [qform_eq_scalar lam hh]
    congr 1
  · simp
    ring

/-- Scalar representation of the velocity component of inverse covariance. -/
theorem pform_eq_scalar {d : ℕ} (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (y V : Vec d) :
    pform lam h s y V =
      (-covarianceXV lam h s / covarianceDet lam h s) • y +
        (covarianceXX lam h s / covarianceDet lam h s) • V := by
  unfold pform
  rw [gramian_inv_blocks lam hh]
  simp

/-- Squared Euclidean norm of the inverse velocity component. -/
theorem vecNormSq_pform {d : ℕ} (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (y V : Vec d) :
    vecNormSq (pform lam h s y V) =
      (covarianceXV lam h s ^ 2 * vecDot y y -
        2 * covarianceXV lam h s * covarianceXX lam h s * vecDot y V +
        covarianceXX lam h s ^ 2 * vecDot V V) / covarianceDet lam h s ^ 2 := by
  rw [pform_eq_scalar lam hh, vecNormSq_add_expand,
    vecNormSq_smul, vecNormSq_smul, vecDot_smul_smul]
  unfold vecNormSq
  ring

/-- The time and transport terms cancel, leaving exactly the velocity diffusion square. -/
theorem quadratic_transport_identity {d : ℕ}
    (lam h sigma : ℝ) (hlam : 0 < lam) (hh : 0 < h)
    (hsigma : -(h / 128) < sigma) (y V : Vec d) :
    deriv (fun s => qform lam h s y V) sigma +
      deriv (fun (r : ℝ) => qform lam h sigma (y + r • V) V) 0 =
        -lam * vecNormSq (pform lam h sigma y V) := by
  rw [(hasDerivAt_qform_time hlam hh hsigma.le y V).deriv,
    (hasDerivAt_qform_transport lam hh sigma y V).deriv, vecNormSq_pform lam hh]
  rw [vecDot_comm V y]
  field_simp
  unfold covarianceDet
  ring

/-- On positive block times the stationary profile is the uncut Gaussian formula. -/
theorem gaussianProfile_of_pos {d : ℕ} (lam Lam H L ell sblock : ℝ) {h s : ℝ}
    (hh : 0 < h) (hs : 0 < s - sblock) (y V : Vec d) :
    gaussianProfile lam Lam H h L ell sblock (s, (y, V)) =
      ell * (Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) - Real.exp (-L ^ 2)) := by
  unfold gaussianProfile
  rw [gaussianBarrier_eq_formula]
  dsimp only [gaussianFormula]
  simp only [sub_zero]
  rw [barrierCutoff_one (div_nonneg hs.le hh.le), mul_one]

/-- The profile time derivative on the positive block strip. -/
theorem gaussianProfile_time_deriv {d : ℕ} {lam h s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell sblock : ℝ)
    (hs : 0 < s - sblock) (y V : Vec d) :
    deriv (fun t => gaussianProfile lam Lam H h L ell sblock (t, (y, V))) s =
      ell * Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        (-Xi d lam Lam H h - deriv (fun t => qform lam h t y V) (s - sblock)) := by
  have hstrip : -(h / 128) ≤ s - sblock := by linarith
  have hqt := hasDerivAt_qform_time hlam hh hstrip y V
  have ht := (hasDerivAt_id s).sub_const sblock
  -- The time slice agrees locally with the uncut formula at a positive block time.
  rw [(((((ht.const_mul (-Xi d lam Lam H h)).sub (hqt.comp s ht)).exp.sub_const
    (Real.exp (-L ^ 2))).const_mul ell).congr_of_eventuallyEq (by
        filter_upwards [((continuousAt_id.sub continuousAt_const).eventually (lt_mem_nhds hs))] with t ht
        exact gaussianProfile_of_pos lam Lam H L ell sblock hh ht y V)).deriv, hqt.deriv]
  simp
  ring

/-- The profile position-line derivative at a positive block time. -/
theorem gaussianProfile_position_deriv {d : ℕ} (lam Lam H L ell sblock : ℝ) {h s : ℝ}
    (hh : 0 < h) (hs : 0 < s - sblock) (y V : Vec d) :
    deriv (fun r : ℝ => gaussianProfile lam Lam H h L ell sblock
      (s, (y + r • V, V))) 0 =
      -ell * Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        deriv (fun r : ℝ => qform lam h (s - sblock) (y + r • V) V) 0 := by
  have heq : (fun r => gaussianProfile lam Lam H h L ell sblock
      (s, (y + r • V, V))) =
      (fun r : ℝ => ell * (Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) (y + r • V) V) - Real.exp (-L ^ 2))) := by
    funext r
    exact gaussianProfile_of_pos lam Lam H L ell sblock hh hs _ _
  rw [heq]
  have hq := hasDerivAt_qform_transport lam hh (s - sblock) y V
  have he := (((hasDerivAt_const 0 (-Xi d lam Lam H h * (s - sblock))).sub hq).exp.sub_const
    (Real.exp (-L ^ 2))).const_mul ell
  simp only [Pi.sub_apply] at he
  rw [he.deriv, hq.deriv]
  simp
  ring

end KineticAleksandrovChallenge

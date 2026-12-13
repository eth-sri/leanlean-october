module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.Normalization
public import HypoellipticAleksandrov.Parabolic.SourceDensityNearOne
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Spacetime tests made from the stationary profile -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

/-- Initial face and the whole lateral boundary, including both hemispheres. -/
def initialFullLateralBoundary {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) : Set (KineticPoint d) :=
  closure (backwardCylinder P₀ R) ∩
    ({P | P.time = P₀.time - R ^ 2} ∪
      {P | P.velocity ∈ PDE.euclideanSphere P₀.velocity R} ∪
      {P | relativePosition P₀ P ∈ PDE.euclideanSphere (0 : PDE.Vec d) (R ^ 3)})

namespace Counterexample
open MeasureTheory Set Parabolic
open scoped MatrixOrder ContDiff

def slope (x : ℝ) := Real.smoothTransition (4 * x)
def theta (x : ℝ) := ∫ t in (0:ℝ)..x, slope t

theorem mono_slope : Monotone slope := fun a b h =>
  Real.smoothTransition.monotone (by linarith)

theorem smooth_slope : ContDiff ℝ ∞ slope :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem deriv_theta (x) : HasDerivAt theta (slope x) x :=
  (smooth_slope.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem smooth_theta : ContDiff ℝ ∞ theta :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (deriv_theta x).differentiableAt, by
    simpa only [funext fun x => (deriv_theta x).deriv] using smooth_slope⟩

theorem theta_zero {x} (h : x ≤ 0) : theta x = 0 := by
  rw [theta, intervalIntegral.integral_symm]
  have he : (∫ t in x..0, slope t) = ∫ _ in x..0, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
  simp [he]

theorem theta_nonneg (x) : 0 ≤ theta x := by
  rcases le_total x 0 with h|h
  · exact (theta_zero h).ge
  exact intervalIntegral.integral_nonneg h (fun t _ => Real.smoothTransition.nonneg _)

theorem theta_height : 1 / 4 ≤ theta (3 / 4) := by
  have hi := smooth_slope.continuous
  have he : (∫ t in (1:ℝ)/4..3/4, slope t) = ∫ _ in (1:ℝ)/4..3/4, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ)/4 ≤ 3/4)]
    intro t ht
    exact Real.smoothTransition.one_of_one_le (by linarith [ht.1])
  have h := theta_nonneg (1/4)
  unfold theta at *
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ (1/4))
    (hi.intervalIntegrable _ _), he, intervalIntegral.integral_const, smul_eq_mul]
  linarith

variable {d : ℕ} {F : XV d → ℝ}

def test (F : XV d → ℝ) (p : KineticPoint d) := theta (p.time - F (p.position,p.velocity))

/-- Apply the stationary calculation to the slices in the definition of the
kinetic operator. -/
theorem backward_test (hs : ContDiff ℝ ∞ F) (B : XV d → PDE.Mat d) t (q : XV d) :
    backwardOperator (fun _ x v => B (x,v)) (test F) ⟨t, q.1, q.2⟩ =
      slope (t - F q) + stat (fun z => theta (t - F z)) q (B q) := by
  let G := fun z => theta (t - F z)
  have hG : ContDiff ℝ ∞ G := smooth_theta.comp (contDiff_const.sub hs)
  have ht : kineticTimeDerivative (test F) ⟨t,q.1,q.2⟩ = slope (t - F q) := by
    simpa using! ((deriv_theta (t - F q)).comp t ((hasDerivAt_id' t).sub_const (F q))).deriv
  have hx : PDE.vecDot q.2 (kineticPositionGradient (test F) ⟨t,q.1,q.2⟩) =
      fderiv ℝ G q (q.2,0) := by
    change PDE.vecDot q.2 (PDE.classicalGradient (fun x => G (x,q.2)) q.1) = _
    rw [PDE.vecDot_comm, ← PDE.fderiv_apply_eq_vecDot_classicalGradient]
    exact affine_first (f := fun x => (x,q.2)) (H := G) (x := q.1)
      (fun z => (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ _))
      (hG.differentiable (by simp) q) q.2
  have hv : kineticVelocityHessian (test F) ⟨t,q.1,q.2⟩ = dvv G q := by
    ext i k
    let f := fun v : PDE.Vec d => (q.1, v)
    have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
    rw [dvv_eq _ _ hG.contDiffAt]
    change fderiv ℝ (fun y => PDE.classicalGradient (G ∘ f) y) q.2 (PDE.basisVec i) k = _
    rw [Evolution.fderiv_classicalGradient_apply ((hG.comp hf).contDiffAt.of_le (by simp))]
    exact affine_second (f := f) (H := G) (x := q.2)
      (fun z => (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id z))
      hG.contDiffAt (PDE.basisVec i) (PDE.basisVec k)
  rw [backwardOperator, ht, hx, hv, add_sub_assoc]
  rfl

/-- The only additional Hessian term has favorable sign by convexity. -/
theorem test_le (hs : ContDiff ℝ ∞ F) (B : XV d → PDE.Mat d) t (q : XV d) (hb : 0 ≤ B q) :
    backwardOperator (fun _ x v => B (x,v)) (test F) ⟨t, q.1, q.2⟩ ≤
      slope (t - F q) * (1 - stat F q (B q)) := by
  let g := fun z => t - F z
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub hs
  have he (z) : HasFDerivAt g (-fderiv ℝ F z) z :=
    (hs.differentiable (by simp) z).hasFDerivAt.const_sub _
  have hd (z) : fderiv ℝ (theta ∘ g) z = slope (g z) • (-fderiv ℝ F z) := by
    exact ((deriv_theta _).comp_hasFDerivAt z (he z)).fderiv
  have hd' : fderiv ℝ (slope ∘ g) q = deriv slope (g q) • (-fderiv ℝ F q) := by
    exact ((smooth_slope.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q (he q)).fderiv
  have hh : dvv (theta ∘ g) q = -slope (g q) • dvv F q +
      deriv slope (g q) • Matrix.vecMulVec (dv F q) (dv F q) := by
    ext i k
    have hv (x) : dv (theta ∘ g) x k = (-(slope ∘ g)) x * dv F x k := by
      simp [dv, hd]
    have hdv : DifferentiableAt ℝ (fun x => dv F x k) q :=
      ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) q
    rw [dvv, funext hv, fderiv_fun_mul ((smooth_slope.comp hg).differentiable (by simp) q).neg hdv,
      fderiv_neg, hd']
    simp [dvv, dv, Matrix.vecMulVec]
    ring
  have hn : 0 ≤ matrixContraction (B q) (Matrix.vecMulVec (dv F q) (dv F q)) := by
    rw [matrixContraction_vecMulVec_eq_vecDot_mulVec]
    simpa [PDE.vecDot] using! (Matrix.nonneg_iff_posSemidef.mp hb).dotProduct_mulVec_nonneg (dv F q)
  rw [backward_test hs, stat]
  change slope (g q) + (fderiv ℝ (theta ∘ g) q (q.2,0) -
    matrixContraction (B q) (dvv (theta ∘ g) q)) ≤ slope (g q) * _
  rw [hd, hh, matrixContraction_add_right, matrixContraction_smul_right,
    matrixContraction_smul_right, smul_apply, neg_apply, smul_eq_mul, stat]
  linarith only [mul_nonneg (mono_slope.deriv_nonneg (x := g q)) hn]

end Counterexample
end HypoellipticAleksandrov.KineticAleksandrov

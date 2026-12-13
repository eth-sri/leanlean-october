module

public import HypoellipticAleksandrov.KineticAleksandrov.EllipsoidDirichlet
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletData
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletGeometry
import HypoellipticAleksandrov.Parabolic.C2ToScalarC12
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockTaylor
import Mathlib.Tactic
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Lieberman
open PDE

section
open HypoellipticAleksandrov.Parabolic Set
/-- In dimension zero the terminal lift is constant and solves the whole problem. -/
theorem dimension_zero_solution (r₀ r₁ : ℝ) (Q : Mat 0) (A : CoefficientField 0)
    (b : ℝ → Vec 0 → Vec 0) (φ : Vec 0 → ℝ) :
    IsClassicalBackwardDirichletSolution r₀ r₁ (openEllipsoid Q) A b
      (fun _ _ => 0) (fun _ _ => 0) φ (fun _ => 0) (fun z => φ z.2) := by
  have heq : (fun z : TimeVelocity 0 => φ z.2) = fun _ => φ 0 :=
    funext (fun _ => congrArg φ (Subsingleton.elim _ _))
  have hΩ : openEllipsoid Q = univ := by
    ext x
    simp [openEllipsoid, vecDot]
  rw [heq]
  refine ⟨continuous_const.continuousOn,
    isScalarC12On_of_contDiff_two contDiff_const _, ?_, ?_, ?_⟩
  · intro z _
    simp [scalarParabolicZeroOrderOperator_apply, scalarTimeDerivative,
      matrixContraction, vecDot]
  · intro y _
    exact congrArg φ (Subsingleton.elim _ _)
  · intro z hz
    have hf := hz.2
    rw [hΩ, frontier_univ] at hf
    exact hf.elim
end

section
open HypoellipticAleksandrov Parabolic
open scoped Matrix BigOperators
section
variable {d : ℕ} (Q : Mat d)

/-- The scaled defining quadratic is smooth at every finite order. -/
theorem contDiff_scaled_quadratic (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => k * vecDot x (Q *ᵥ x)) := by
  unfold vecDot Matrix.mulVec dotProduct
  fun_prop

/-- The native gradient of the scaled symmetric quadratic. -/
theorem gradient_scaled_quadratic (hQ : Q.IsSymm)
    (k : ℝ) (x : Vec d) :
    classicalGradient (fun y => k * vecDot y (Q *ᵥ y)) x =
      (2 * k) • (Q *ᵥ x) := by
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i x).mul
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun (j : Fin d) _ =>
        (hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul (Q i j))))).const_mul k
  ext i
  unfold classicalGradient
  change fderiv ℝ (fun y => k * ∑ j, y j * ∑ l, Q j l * y l) x
    (basisVec i) = _
  change HasFDerivAt (fun y : Vec d => k * ∑ j, y j * ∑ l, Q j l * y l) _ x at h
  rw [h.fderiv]
  simp only [smul_apply, add_apply,
    sum_apply, ContinuousLinearMap.proj_apply,
    basisVec_apply, smul_eq_mul, Pi.smul_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_add_distrib]
  have he : (∑ j, x j * Q j i) = ∑ j, Q i j * x j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← hQ.apply i j]
    ring
  rw [he]
  simp only [Matrix.mulVec, dotProduct]
  ring

/-- The native Hessian of the scaled symmetric quadratic. -/
theorem hessian_scaled_quadratic (hQ : Q.IsSymm)
    (k : ℝ) (x : Vec d) :
    sliceHessian (fun y => k * vecDot y (Q *ᵥ y)) x = (2 * k) • Q := by
  have hg := funext (gradient_scaled_quadratic Q hQ k)
  have h := (hasFDerivAt_pi.mpr (fun j : Fin d =>
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun (l : Fin d) _ =>
      (hasFDerivAt_apply (𝕜 := ℝ) l x).const_mul (Q j l))).const_mul (2 * k)))
  unfold sliceHessian
  rw [hg]
  ext i j
  change fderiv ℝ (fun y => fun j => (2 * k) * ∑ l, Q j l * y l) x
    (basisVec i) j = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.pi_apply, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply,
    basisVec_apply, smul_eq_mul, Matrix.smul_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hQ.apply i j]

/-- The exponential barrier's exact gradient, including its drift sign. -/
theorem gradient_exp_quadratic (hQ : Q.IsSymm)
    (k C : ℝ) (x : Vec d) :
    classicalGradient
      (fun y => C * (Real.exp k - Real.exp (k * vecDot y (Q *ᵥ y)))) x =
      (-2 * C * k * Real.exp (k * vecDot x (Q *ᵥ x))) • (Q *ᵥ x) := by
  have hq := (contDiff_scaled_quadratic Q (-k)).differentiable (by norm_num) x
  have he : (fun y => C * (Real.exp k - Real.exp (k * vecDot y (Q *ᵥ y)))) =
      (fun y => C * Real.exp k + (-C) * Real.exp (-((-k) *
        vecDot y (Q *ᵥ y)))) := by
    funext y
    simp only [neg_mul, neg_neg]
    ring
  have heDiff : DifferentiableAt ℝ (fun y : Vec d =>
      (-C) * Real.exp (-((-k) * vecDot y (Q *ᵥ y)))) x := by
    exact hq.hasFDerivAt.neg.exp.differentiableAt.const_mul (-C)
  have hExDiff : DifferentiableAt ℝ (fun y : Vec d =>
      Real.exp (-((-k) * vecDot y (Q *ᵥ y)))) x :=
    hq.hasFDerivAt.neg.exp.differentiableAt
  have hExpGrad := Holder.classicalGradient_exp_neg hq
  rw [he, classicalGradient_add (differentiableAt_const _) heDiff,
    classicalGradient_const_mul (-C) hExDiff, hExpGrad,
    gradient_scaled_quadratic Q hQ]
  ext i
  simp
  ring

/-- The exponential barrier's exact Hessian. -/
theorem hessian_exp_quadratic (hQ : Q.IsSymm)
    (k C : ℝ) (x : Vec d) (i j : Fin d) :
    sliceHessian
      (fun y => C * (Real.exp k - Real.exp (k * vecDot y (Q *ᵥ y)))) x i j =
      -C * Real.exp (k * vecDot x (Q *ᵥ x)) *
        (2 * k * Q i j + 4 * k ^ 2 * (Q *ᵥ x) i * (Q *ᵥ x) j) := by
  have hq : ContDiff ℝ 2 (fun y => (-k) * vecDot y (Q *ᵥ y)) :=
    (contDiff_scaled_quadratic Q (-k)).of_le (by norm_cast)
  have he : (fun y => C * (Real.exp k - Real.exp (k * vecDot y (Q *ᵥ y)))) =
      (fun y => C * Real.exp k + (-C) * Real.exp (-((-k) *
        vecDot y (Q *ᵥ y)))) := by
    funext y
    simp only [neg_mul, neg_neg]
    ring
  have hc : sliceHessian (fun _ : Vec d => C * Real.exp k) x = 0 := by
    have hg : classicalGradient (fun _ : Vec d => C * Real.exp k) =
        fun _ => (0 : Vec d) := by
      funext y; ext l
      simp
    unfold sliceHessian
    rw [hg, fderiv_const_apply]
    rfl
  rw [he, sliceHessian_add contDiffAt_const (contDiffAt_const.mul hq.contDiffAt.neg.exp),
    hc, zero_add, sliceHessian_const_mul _ hq.contDiffAt.neg.exp,
    Matrix.smul_apply, Holder.sliceHessian_exp_neg hq,
    gradient_scaled_quadratic Q hQ, hessian_scaled_quadratic Q hQ]
  simp
  ring

/-- Exact backward operator of the exponential ellipsoid barrier. -/
theorem scalarOperator_exp_quadratic (hQ : Q.IsSymm)
    (k C : ℝ) (A : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (z : TimeVelocity d) :
    scalarParabolicZeroOrderOperator A b (fun _ _ => 0)
      (fun p => C * (Real.exp k - Real.exp (k * vecDot p.2 (Q *ᵥ p.2)))) z =
    -C * Real.exp (k * vecDot z.2 (Q *ᵥ z.2)) *
      (2 * k * matrixContraction (A z.1 z.2) Q +
       4 * k ^ 2 * vecDot (Q *ᵥ z.2) (A z.1 z.2 *ᵥ (Q *ᵥ z.2)) +
       2 * k * vecDot (b z.1 z.2) (Q *ᵥ z.2)) := by
  have ht : scalarTimeDerivative
      (fun p : TimeVelocity d => C *
        (Real.exp k - Real.exp (k * vecDot p.2 (Q *ᵥ p.2)))) z = 0 := by
    change deriv (fun _ : ℝ => C *
      (Real.exp k - Real.exp (k * vecDot z.2 (Q *ᵥ z.2)))) z.1 = 0
    exact deriv_const _ _
  rw [scalarParabolicZeroOrderOperator_apply, ht]
  simp only [zero_mul, add_zero, zero_add]
  change matrixContraction (A z.1 z.2)
    (sliceHessian (fun y => C * (Real.exp k - Real.exp (k * vecDot y (Q *ᵥ y))))
      z.2) + vecDot (b z.1 z.2)
        (classicalGradient
          (fun y => C * (Real.exp k - Real.exp (k * vecDot y (Q *ᵥ y)))) z.2) = _
  rw [gradient_exp_quadratic Q hQ]
  have hh : sliceHessian
      (fun y => C * (Real.exp k - Real.exp (k * vecDot y (Q *ᵥ y)))) z.2 =
      fun i j => -C * Real.exp (k * vecDot z.2 (Q *ᵥ z.2)) *
        (2 * k * Q i j + 4 * k ^ 2 * (Q *ᵥ z.2) i * (Q *ᵥ z.2) j) := by
    ext i j
    exact hessian_exp_quadratic Q hQ k C z.2 i j
  rw [hh]
  generalize Q *ᵥ z.2 = p
  generalize Real.exp (k * vecDot z.2 p) = e
  simp only [matrixContraction, vecDot, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring_nf
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring
end

end

section
open HypoellipticAleksandrov Parabolic Set
open scoped Matrix Topology BigOperators
section
variable {d : ℕ}

private theorem quadratic_continuous (Q : Mat d) :
    Continuous (fun x => vecDot x (Q *ᵥ x)) := by
  unfold vecDot Matrix.mulVec dotProduct
  fun_prop

private theorem quadratic_smul (Q : Mat d) (c : ℝ) (x : Vec d) :
    vecDot (c • x) (Q *ᵥ (c • x)) = c ^ 2 * vecDot x (Q *ᵥ x) := by
  simp only [Matrix.mulVec_smul, vecDot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem quadratic_nonneg {Q : Mat d} (hQ : Q.PosDef)
    (x : Vec d) : 0 ≤ vecDot x (Q *ᵥ x) := by
  simpa only [vecDot, dotProduct, star_trivial] using
    hQ.posSemidef.dotProduct_mulVec_nonneg x

/-- Every literal open ellipsoid is open, without a definiteness assumption. -/
theorem isOpen_openEllipsoid (Q : Mat d) : IsOpen (openEllipsoid Q) :=
  isOpen_lt (quadratic_continuous Q) continuous_const

private theorem ellipsoid_bounded {Q : Mat d} (hQ : Q.PosDef) :
    Bornology.IsBounded (openEllipsoid Q) := by
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : Vec d) 1).exists_forall_le'
    (quadratic_continuous Q).continuousOn (a := 0) (by
      intro x hx
      have hxne : x ≠ 0 := by
        intro he
        simp [he] at hx
      simpa only [vecDot, dotProduct, star_trivial] using
        hQ.dotProduct_mulVec_pos hxne)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1 + 1 / m, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    simp only [norm_zero]
    positivity
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec d) 1 := by
    simp [norm_smul, hn.ne']
  have hh := hmin _ hs
  rw [quadratic_smul] at hh
  have hmul : m * ‖x‖ ^ 2 ≤ vecDot x (Q *ᵥ x) := by
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x‖)
    field_simp at hh'
    exact hh'
  have hq : vecDot x (Q *ᵥ x) < 1 := hx
  have hmdiv : m * (1 / m) = 1 := mul_one_div_cancel hm.ne'
  have hdiv : 0 < 1 / m := one_div_pos.mpr hm
  nlinarith only [hm, hn, hmul, hq, hmdiv, hdiv, sq_nonneg (‖x‖ - 1)]

private theorem ellipsoid_closure {Q : Mat d} (_hQ : Q.PosDef) :
    closure (openEllipsoid Q) = {x | vecDot x (Q *ᵥ x) ≤ 1} := by
  apply subset_antisymm
  · exact closure_lt_subset_le (quadratic_continuous Q) continuous_const
  · intro x hx
    have hc : Continuous (fun c : ℝ => c • x) := continuous_id.smul continuous_const
    have him : (fun c : ℝ => c • x) '' Ioo 0 1 ⊆ openEllipsoid Q := by
      rintro y ⟨c, hc', rfl⟩
      change vecDot (c • x) (Q *ᵥ (c • x)) < 1
      rw [quadratic_smul]
      have hc2 : c ^ 2 < 1 := by nlinarith only [hc'.1, hc'.2]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left hx (sq_nonneg c)) (by simpa using hc2)
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨by norm_num, le_rfl⟩
    have hh := image_closure_subset_closure_image hc (mem_image_of_mem _ h1)
    have ht := closure_mono him hh
    simpa only [one_smul] using ht

private theorem quadratic_add {Q : Mat d} (hQ : Q.IsSymm)
    (x y : Vec d) :
    vecDot (x + y) (Q *ᵥ (x + y)) = vecDot x (Q *ᵥ x) +
      2 * vecDot y (Q *ᵥ x) + vecDot y (Q *ᵥ y) := by
  change (x + y) ⬝ᵥ (Q *ᵥ (x + y)) = x ⬝ᵥ (Q *ᵥ x) +
    2 * (y ⬝ᵥ (Q *ᵥ x)) + y ⬝ᵥ (Q *ᵥ y)
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hQ.dotProduct_mulVec_comm (x := x) (y := y)]
  ring

/-- Positive-definite ellipsoids have bounded closure and Euclidean exterior cones. -/
theorem openEllipsoid_geometry {Q : Mat d} (hQ : Q.PosDef) :
    Bornology.IsBounded (openEllipsoid Q) ∧
    closure (openEllipsoid Q) = {x | vecDot x (Q *ᵥ x) ≤ 1} ∧
    frontier (openEllipsoid Q) = {x | vecDot x (Q *ᵥ x) = 1} ∧
    HasUniformNondegenerateExteriorCone (openEllipsoid Q) := by
  have hcl := ellipsoid_closure hQ
  have hf : frontier (openEllipsoid Q) = {x | vecDot x (Q *ᵥ x) = 1} := by
    rw [(isOpen_openEllipsoid Q).frontier_eq, hcl]
    ext x
    change (_ ≤ 1 ∧ ¬ _ < 1) ↔ _ = 1
    exact ⟨fun h => le_antisymm h.1 (not_lt.mp h.2), fun h => by simp [h]⟩
  refine ⟨ellipsoid_bounded hQ, hcl, hf, 1, 1 / 2, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro y hy
  have hyq : vecDot y (Q *ᵥ y) = 1 := by rwa [hf] at hy
  have hyp : Q *ᵥ y ≠ 0 := by
    intro hp
    have hy0 := hQ.mulVec_injective (hp.trans (Matrix.mulVec_zero Q).symm)
    simp [hy0, vecDot] at hyq
  have hn := vecEuclideanNorm_pos_iff.mpr hyp
  let ν := (vecEuclideanNorm (Q *ᵥ y))⁻¹ • (Q *ᵥ y)
  refine ⟨ν, ?_, ?_⟩
  · rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  · intro z hz _hr hangle
    have hdot : vecDot z ν =
        (vecEuclideanNorm (Q *ᵥ y))⁻¹ * vecDot z (Q *ᵥ y) := by
      simp only [ν, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdot] at hangle
    have hpos : 0 < vecDot z (Q *ᵥ y) := by
      have hh : 0 < (vecEuclideanNorm (Q *ᵥ y))⁻¹ *
          vecDot z (Q *ᵥ y) := lt_of_lt_of_le (by positivity) hangle
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hn)).mp hh
    change ¬ vecDot (y + z) (Q *ᵥ (y + z)) < 1
    rw [quadratic_add hQ.isHermitian.isSymm, hyq]
    have hzq := quadratic_nonneg hQ z
    linarith only [hpos, hzq]

/-- A continuous drift is Euclidean-bounded on every bounded closed spatial cylinder. -/
theorem exists_closedCylinder_drift_bound {Ω : Set (Vec d)}
    (hΩ : Bornology.IsBounded Ω) (a T : ℝ) (b : ℝ → Vec d → Vec d)
    (hb : Continuous (fun z : TimeVelocity d => b z.1 z.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ scalarParabolicClosedCylinder a T Ω,
      vecEuclideanNorm (b z.1 z.2) ≤ B := by
  have hK : IsCompact (scalarParabolicClosedCylinder a T Ω) :=
    isCompact_Icc.prod hΩ.isCompact_closure
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_vecEuclideanNorm.comp hb).continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz
  exact (le_abs_self _).trans ((hB z hz).trans (le_max_left _ _))
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Lieberman

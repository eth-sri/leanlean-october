module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.GaussianBarrierVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.Separation.Regular
public import PDEFoundation.Sobolev.W1p.Composition
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Exact spatial jets of the exponential ellipsoid barrier -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Lieberman

open HypoellipticAleksandrov Parabolic
open scoped Matrix BigOperators

section
variable {d : ℕ} (Q : PDE.Mat d)

/-- The scaled defining quadratic is smooth at every finite order. -/
theorem contDiff_scaled_quadratic k :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => k * PDE.vecDot x (Q *ᵥ x)) := by
  unfold PDE.vecDot Matrix.mulVec dotProduct
  fun_prop

section
variable (hQ : Q.IsSymm)
include hQ

/-- The native gradient of the scaled symmetric quadratic. -/
theorem gradient_scaled_quadratic
    k x :
    PDE.classicalGradient (fun y => k * PDE.vecDot y (Q *ᵥ y)) x =
      (2 * k) • (Q *ᵥ x) := by
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i x).mul
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun (j : Fin d) _ =>
        (hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul (Q i j))))).const_mul k
  ext i
  unfold PDE.classicalGradient
  change fderiv ℝ (fun y => k * ∑ j, y j * ∑ l, Q j l * y l) x
    (PDE.basisVec i) = _
  change HasFDerivAt (fun y => k * ∑ j, y j * ∑ l, Q j l * y l) _ x at h
  rw [h.fderiv]
  simp only [smul_apply, add_apply,
    sum_apply, ContinuousLinearMap.proj_apply,
    PDE.basisVec_apply, smul_eq_mul, Pi.smul_apply]
  simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_add_distrib]
  have he : (∑ j, x j * Q j i) = ∑ j, Q i j * x j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← hQ.apply i j]
    ring
  rw [he]
  simp [Matrix.mulVec, dotProduct]
  ring

/-- The native Hessian of the scaled symmetric quadratic. -/
theorem hessian_scaled_quadratic
    k x :
    sliceHessian (fun y => k * PDE.vecDot y (Q *ᵥ y)) x = (2 * k) • Q := by
  have h := hasFDerivAt_pi.mpr (fun j =>
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
      (hasFDerivAt_apply (𝕜 := ℝ) l x).const_mul (Q j l))).const_mul (2 * k))
  unfold sliceHessian
  rw [funext (gradient_scaled_quadratic Q hQ k)]
  ext i j
  change fderiv ℝ (fun y => fun j => 2 * k * ∑ l, Q j l * y l) x
    (PDE.basisVec i) j = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.pi_apply, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply,
    PDE.basisVec_apply, smul_eq_mul, Matrix.smul_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hQ.apply]

/-- The exponential barrier's exact gradient, including its drift sign. -/
theorem gradient_exp_quadratic
    k C x :
    PDE.classicalGradient
      (fun y => C * (Real.exp k - Real.exp (k * PDE.vecDot y (Q *ᵥ y)))) x =
      (-2 * C * k * Real.exp (k * PDE.vecDot x (Q *ᵥ x))) • (Q *ᵥ x) := by
  have hq := (contDiff_scaled_quadratic Q (-k)).differentiable (by norm_num) x
  have he : (fun y => C * (Real.exp k - Real.exp (k * PDE.vecDot y (Q *ᵥ y)))) =
      (fun y => C * Real.exp k + (-C) * Real.exp (-((-k) *
        PDE.vecDot y (Q *ᵥ y)))) := by ring
  have heDiff : DifferentiableAt ℝ (fun y : PDE.Vec d =>
      (-C) * Real.exp (-((-k) * PDE.vecDot y (Q *ᵥ y)))) x := hq.hasFDerivAt.neg.exp.differentiableAt.const_mul (-C)
  have hExDiff : DifferentiableAt ℝ (fun y : PDE.Vec d =>
      Real.exp (-((-k) * PDE.vecDot y (Q *ᵥ y)))) x :=
    hq.hasFDerivAt.neg.exp.differentiableAt
  rw [he, classicalGradient_add (differentiableAt_const _) heDiff,
    classicalGradient_const_mul (-C) hExDiff, Holder.classicalGradient_exp_neg hq,
    gradient_scaled_quadratic Q hQ]
  ext i
  simp only [PDE.classicalGradient, fderiv_const_apply, zero_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, neg_neg, zero_add]
  ring

/-- The exponential barrier's exact Hessian. -/
theorem hessian_exp_quadratic
    k C x i j :
    sliceHessian
      (fun y => C * (Real.exp k - Real.exp (k * PDE.vecDot y (Q *ᵥ y)))) x i j =
      -C * Real.exp (k * PDE.vecDot x (Q *ᵥ x)) *
        (2 * k * Q i j + 4 * k ^ 2 * (Q *ᵥ x) i * (Q *ᵥ x) j) := by
  have hq : ContDiff ℝ 2 (fun y => (-k) * PDE.vecDot y (Q *ᵥ y)) :=
    (contDiff_scaled_quadratic Q (-k)).of_le (by norm_cast)
  have he : (fun y => C * (Real.exp k - Real.exp (k * PDE.vecDot y (Q *ᵥ y)))) =
      (fun y => C * Real.exp k + (-C) * Real.exp (-((-k) *
        PDE.vecDot y (Q *ᵥ y)))) := by ring
  have hc : sliceHessian (fun _ => C * Real.exp k) x = 0 := by
    have hg : PDE.classicalGradient (fun _ => C * Real.exp k) =
        fun _ => (0 : PDE.Vec d) := by
      funext y; ext l
      simp
    unfold sliceHessian
    rw [hg, fderiv_const_apply]
    rfl
  rw [he, sliceHessian_add contDiffAt_const (contDiffAt_const.mul hq.contDiffAt.neg.exp),
    hc, zero_add, sliceHessian_const_mul _ hq.contDiffAt.neg.exp,
    Matrix.smul_apply, Holder.sliceHessian_exp_neg hq,
    gradient_scaled_quadratic Q hQ, hessian_scaled_quadratic Q hQ]
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, neg_neg]
  ring

/-- Exact backward operator of the exponential ellipsoid barrier. -/
theorem scalarOperator_exp_quadratic
    k C A b
    z :
    scalarParabolicZeroOrderOperator A b (fun _ _ => 0)
      (fun p => C * (Real.exp k - Real.exp (k * PDE.vecDot p.2 (Q *ᵥ p.2)))) z =
    -C * Real.exp (k * PDE.vecDot z.2 (Q *ᵥ z.2)) *
      (2 * k * matrixContraction (A z.1 z.2) Q +
       4 * k ^ 2 * PDE.vecDot (Q *ᵥ z.2) (A z.1 z.2 *ᵥ (Q *ᵥ z.2)) +
       2 * k * PDE.vecDot (b z.1 z.2) (Q *ᵥ z.2)) := by
  have ht : scalarTimeDerivative
      (fun p => C *
        (Real.exp k - Real.exp (k * PDE.vecDot p.2 (Q *ᵥ p.2)))) z = 0 := by
    change deriv (fun _ => C *
      (Real.exp k - Real.exp (k * PDE.vecDot z.2 (Q *ᵥ z.2)))) z.1 = 0
    simp
  rw [scalarParabolicZeroOrderOperator_apply, ht]
  simp only [zero_mul, add_zero, zero_add]
  change matrixContraction (A z.1 z.2)
    (sliceHessian (fun y => C * (Real.exp k - Real.exp (k * PDE.vecDot y (Q *ᵥ y))))
      z.2) + PDE.vecDot (b z.1 z.2)
        (PDE.classicalGradient
          (fun y => C * (Real.exp k - Real.exp (k * PDE.vecDot y (Q *ᵥ y)))) z.2) = _
  rw [gradient_exp_quadratic Q hQ]
  have hh : sliceHessian
      (fun y => C * (Real.exp k - Real.exp (k * PDE.vecDot y (Q *ᵥ y)))) z.2 =
      fun i j => -C * Real.exp (k * PDE.vecDot z.2 (Q *ᵥ z.2)) *
        (2 * k * Q i j + 4 * k ^ 2 * (Q *ᵥ z.2) i * (Q *ᵥ z.2) j) := by
    ext i j
    exact hessian_exp_quadratic Q hQ k C z.2 i j
  rw [hh]
  generalize Q *ᵥ z.2 = p
  generalize Real.exp (k * PDE.vecDot z.2 p) = e
  simp only [matrixContraction, PDE.vecDot, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring_nf
  ring

end

end

open Set
open scoped Topology

/-! # Geometry and compact-cylinder drift bounds for the literal ellipsoid -/

section
variable {d : ℕ}

section
variable (Q : PDE.Mat d)

private theorem quadratic_continuous :
    Continuous (fun x => PDE.vecDot x (Q *ᵥ x)) := by
  unfold PDE.vecDot Matrix.mulVec dotProduct
  fun_prop

private theorem quadratic_smul (c : ℝ) x :
    PDE.vecDot (c • x) (Q *ᵥ (c • x)) = c ^ 2 * PDE.vecDot x (Q *ᵥ x) := by
  simp [Matrix.mulVec_smul, PDE.vecDot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end

/-- Every literal open ellipsoid is open, without a definiteness assumption. -/
theorem isOpen_openEllipsoid (Q : PDE.Mat d) : IsOpen (openEllipsoid Q) :=
  isOpen_lt (quadratic_continuous Q) continuous_const

theorem ellipsoid_bounded {Q : PDE.Mat d} (hQ : Q.PosDef) :
    Bornology.IsBounded (openEllipsoid Q) := by
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : PDE.Vec d) 1).exists_forall_le'
    (quadratic_continuous Q).continuousOn (by
      intro x hx
      exact hQ.dotProduct_mulVec_pos (by
        intro he
        simp [he] at hx))
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1 + 1 / m, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    simp only [norm_zero]
    positivity
  have hn := norm_pos_iff.mpr hx0
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 := by
    simp [norm_smul, hn.ne']
  have hh := hmin _ hs
  rw [quadratic_smul] at hh
  have hmul := by
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x‖)
    field_simp at hh'
    exact hh'
  have hq : PDE.vecDot x (Q *ᵥ x) < 1 := hx
  have hmdiv := mul_one_div_cancel hm.ne'
  have hdiv := one_div_pos.mpr hm
  nlinarith only [hm, hn, hmul, hq, hmdiv, hdiv, sq_nonneg (‖x‖ - 1)]

/-- A continuous drift is Euclidean-bounded on every bounded closed spatial cylinder. -/
theorem exists_closedCylinder_drift_bound {Ω}
    (hΩ : Bornology.IsBounded Ω) a T (b : ℝ → PDE.Vec d → PDE.Vec d)
    (hb : Continuous (fun z : TimeVelocity d => b z.1 z.2)) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ scalarParabolicClosedCylinder a T Ω,
      PDE.vecEuclideanNorm (b z.1 z.2) ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hΩ.isCompact_closure).exists_bound_of_continuousOn
    (PDE.continuous_vecEuclideanNorm.comp hb).continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz
  exact (le_abs_self _).trans ((hB z hz).trans (le_max_left _ _))

end

open Filter Matrix
open scoped MatrixOrder

/-! # Smooth zero-boundary ellipsoid barriers absorbing bounded drift -/

/-- Lower Loewner ellipticity controls contraction with a positive-definite matrix. -/
theorem contraction_lower {d} {A Q} (hQ : Q.PosDef)
    {lam} (hA : lam • (1 : PDE.Mat d) ≤ A) :
    lam * Q.trace ≤ matrixContraction A Q := by
  have hh := HypoellipticAleksandrov.Parabolic.trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hA) hQ.posSemidef
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul] at hh
  rw [matrixContraction_eq_trace_mul_of_isSymm _ _ hQ.isHermitian.isSymm]
  exact sub_nonneg.mp hh

private theorem drift_absorption {lam t B k s X Y D : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hk : 0 < k)
    (hrel : k * lam ^ 2 * t = lam ^ 2 * t + B ^ 2)
    (hX : lam * t ≤ X) (hY : lam * s ^ 2 ≤ Y) (hD : -B * s ≤ D) :
    k * lam * t ≤ 2 * k * X + 4 * k ^ 2 * Y + 2 * k * D := by
  have hyoung : 2 * k * B * s ≤ 2 * k ^ 2 * lam * s ^ 2 + B ^ 2 / (2 * lam) := by
    suffices hh : 2 * k * B * s - 2 * k ^ 2 * lam * s ^ 2 ≤ B ^ 2 / (2 * lam) by
      linarith only [hh]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg (2 * k * lam * s - B)]
  have hmargin : B ^ 2 / (2 * lam) ≤ k * lam * t := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * lam)).mpr
    nlinarith only [hrel, sq_nonneg B, hlam, ht]
  have hsquare : 0 ≤ 2 * k ^ 2 * lam * s ^ 2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hX (show 0 ≤ 2 * k by positivity), mul_le_mul_of_nonneg_left hY (show 0 ≤ 4 * k ^ 2 by positivity), mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * k by positivity), hyoung, hmargin, hsquare]

/-- A smooth ellipsoid barrier controls the backward operator with bounded drift. -/
theorem exists_ellipsoid_drift_barrier {d} (hd : 0 < d)
    {Q} (hQ : Q.PosDef) (a T lam M B : ℝ)
    (hlam : 0 < lam) (hM : 0 ≤ M)
    A b
    (hlo : ∀ z ∈ scalarParabolicClosedCylinder a T (openEllipsoid Q),
      lam • (1 : PDE.Mat d) ≤ A z.1 z.2)
    (hb : ∀ z ∈ scalarParabolicClosedCylinder a T (openEllipsoid Q),
      PDE.vecEuclideanNorm (b z.1 z.2) ≤ B) :
    ∃ f : PDE.Vec d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ y ∈ openEllipsoid Q, 0 ≤ f y) ∧
      (∀ y ∈ frontier (openEllipsoid Q), f y = 0) ∧
      ∀ z ∈ scalarParabolicClosedCylinder a T (openEllipsoid Q),
        scalarParabolicZeroOrderOperator A b (fun _ _ => 0) (fun p => f p.2) z ≤ -M := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have ht := hQ.trace_pos
  let k := 1 + B ^ 2 / (lam ^ 2 * Q.trace)
  let C := M / (k * lam * Q.trace)
  let f := fun y => C *
    (Real.exp k - Real.exp (k * PDE.vecDot y (Q *ᵥ y)))
  have hk : 0 < k := by positivity
  have hC : 0 ≤ C := by positivity
  have hrel : k * lam ^ 2 * Q.trace = lam ^ 2 * Q.trace + B ^ 2 := by
    dsimp [k]
    field_simp
  refine ⟨f, contDiff_const.mul (contDiff_const.sub (contDiff_scaled_quadratic Q k).exp),
    ?_, ?_, ?_⟩
  · intro y hy
    have hyq : PDE.vecDot y (Q *ᵥ y) < 1 := hy
    apply mul_nonneg hC
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith only [hyq, hk]))
  · intro y hy
    rw [(isOpen_openEllipsoid Q).frontier_eq] at hy
    have hyq := le_antisymm
      (closure_lt_subset_le (quadratic_continuous Q) continuous_const hy.1) (not_lt.mp hy.2)
    simp [f, hyq]
  · intro z hz
    let p := Q *ᵥ z.2
    let s := PDE.vecEuclideanNorm p
    have hs := PDE.vecEuclideanNorm_nonneg p
    have hy := vecDot_mulVec_lower_of_loewner (hlo z hz) p
    rw [← PDE.vecEuclideanNorm_sq] at hy
    have hd' : -B * s ≤ PDE.vecDot (b z.1 z.2) p := by
      linarith only [PDE.abs_vecDot_le_vecEuclideanNorm_mul (b z.1 z.2) p, mul_le_mul_of_nonneg_right (hb z hz) hs, neg_abs_le (PDE.vecDot (b z.1 z.2) p)]
    have hq0 := hQ.posSemidef.dotProduct_mulVec_nonneg z.2
    have hexp : 1 ≤ Real.exp (k * PDE.vecDot z.2 (Q *ᵥ z.2)) :=
      Real.one_le_exp (mul_nonneg hk.le hq0)
    have hprod := mul_le_mul_of_nonneg_left
      (drift_absorption hlam ht hk hrel (contraction_lower hQ (hlo z hz)) hy hd') (mul_nonneg hC
      (Real.exp_pos (k * PDE.vecDot z.2 (Q *ᵥ z.2))).le)
    have hex := mul_le_mul_of_nonneg_left hexp (mul_nonneg hC
      (by positivity : 0 ≤ k * lam * Q.trace))
    rw [show C * (k * lam * Q.trace) * 1 = M by rw [mul_one, (div_mul_cancel₀ M (by positivity))]] at hex
    rw [scalarOperator_exp_quadratic Q hQ.isHermitian.isSymm]
    linarith

end HypoellipticAleksandrov.KineticAleksandrov.Lieberman

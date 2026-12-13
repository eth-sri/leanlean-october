/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Real

/-!
# Finite-dimensional Weierstrass theorem

Uniform convergence on a closed polydisc passes through the product Cauchy
integral and its joint derivative. Smaller polydiscs provide neighborhoods
on which the resulting derivative convergence is uniform.
-/

/-- The product Cauchy kernel without its contour Jacobian. -/
def productCauchyKernel {N : ℕ} (z w : Fin N → ℂ) : ℂ :=
  ∏ i, (w i - z i)⁻¹

/-- Torus coordinates lie on the specified coordinate circles. -/
theorem torusMap_coordinate_mem_sphere {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 ≤ R i) (θ : Fin N → ℝ) (i : Fin N) :
    torusMap a R θ i ∈ Metric.sphere (a i) (R i) :=
  circleMap_mem_sphere _ (hR i) _

/-- The whole product torus lies in the closed coordinate polydisc. -/
theorem torusMap_mem_closed_pi {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 ≤ R i) (θ : Fin N → ℝ) :
    torusMap a R θ ∈ Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) := by
  intro i _
  exact Metric.sphere_subset_closedBall (torusMap_coordinate_mem_sphere a R hR θ i)

/-- The product torus parameterization is continuous. -/
theorem continuous_torusMap {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ) :
    Continuous (torusMap a R) := by
  unfold torusMap
  fun_prop

/-- An interior coordinate cannot meet its boundary circle. -/
theorem coordinate_sub_ne_zero_on_torus {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R)
    (θ : Fin N → ℝ) (i : Fin N) : torusMap a R θ i - z i ≠ 0 := by
  intro heq
  have hi := torusMap_coordinate_mem_sphere a R (fun i => (hR i).le) θ i
  rw [sub_eq_zero.mp heq, Metric.mem_sphere, dist_eq_norm] at hi
  exact (hz i).ne hi

/-- The product kernel is continuous on the torus for an interior parameter. -/
theorem continuous_productCauchyKernel_torus {N : ℕ} (a : Fin N → ℂ)
    (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R) :
    Continuous (fun θ => productCauchyKernel z (torusMap a R θ)) := by
  apply continuous_finsetProd
  intro i _
  exact (((continuous_apply i).comp (continuous_torusMap a R)).sub continuous_const).inv₀
    (coordinate_sub_ne_zero_on_torus a R hR z hz · i)

/-- A function continuous on the closed polydisc is continuous along its torus. -/
theorem continuous_on_torus {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (f : (Fin N → ℂ) → ℂ)
    (hf : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)))) :
    Continuous (fun θ => f (torusMap a R θ)) := by
  rw [← continuousOn_univ]
  exact hf.comp (continuous_torusMap a R).continuousOn
    (fun θ _ => torusMap_mem_closed_pi a R (fun i => (hR i).le) θ)

/-- The Cauchy integrand is torus integrable. -/
theorem torusIntegrable_productCauchyKernel {N : ℕ} (a : Fin N → ℂ)
    (R : Fin N → ℝ) (hR : ∀ i, 0 < R i) (f : (Fin N → ℂ) → ℂ)
    (hf : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R) :
    TorusIntegrable (fun w => f w * productCauchyKernel z w) a R := ((continuous_on_torus a R hR f hf).mul
    (continuous_productCauchyKernel_torus a R hR z hz)).continuousOn.integrableOn_compact
    isCompact_Icc

/-- The initial coordinate and the tail rebuild the full vector. -/
theorem cons_zero_tail {N : ℕ} (z : Fin (N + 1) → ℂ) :
    Fin.cons (z 0) (z ∘ Fin.succ) = z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

/-- Product Cauchy kernels separate the initial coordinate from the tail. -/
theorem productCauchyKernel_cons {N : ℕ} (z : Fin (N + 1) → ℂ)
    (w : ℂ) (v : Fin N → ℂ) :
    productCauchyKernel z (Fin.cons (α := fun _ => ℂ) w v) =
      (w - z 0)⁻¹ * productCauchyKernel (z ∘ Fin.succ) v := by
  simp only [productCauchyKernel, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Function.comp_apply]

/-- Inserting a fixed initial coordinate is complex differentiable. -/
theorem differentiable_cons_tail {N : ℕ} (w : ℂ) :
    Differentiable ℂ (Fin.cons (α := fun _ => ℂ) w : (Fin N → ℂ) → (Fin (N + 1) → ℂ)) := by
  fun_prop

/-- Varying just the initial coordinate is complex differentiable. -/
theorem differentiable_cons_head {N : ℕ} (v : Fin N → ℂ) :
    Differentiable ℂ (fun w => Fin.cons (α := fun _ => ℂ) w v) := by
  fun_prop

/-- Closed polydisc membership splits into initial and tail coordinates. -/
theorem mem_closed_pi_cons {N : ℕ} (a : Fin (N + 1) → ℂ) (R : Fin (N + 1) → ℝ)
    (w : ℂ) (v : Fin N → ℂ) :
    Fin.cons (α := fun _ => ℂ) w v ∈ Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ↔
      w ∈ Metric.closedBall (a 0) (R 0) ∧
      v ∈ Set.pi Set.univ (fun i => Metric.closedBall (a i.succ) (R i.succ)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact h 0 (mem_univ 0)
    · intro i _
      exact h i.succ (mem_univ i.succ)
  · rintro ⟨hw, hv⟩ i _
    refine Fin.cases ?_ (fun j => ?_) i
    · assumption
    · exact hv j (mem_univ j)

/-- Iterated scalar Cauchy gives the exact product contour representation.

The induction uses `torusIntegral_succ`, whose Fubini hypothesis was established
from continuity of the nonsingular kernel on the compact product torus. At
every scalar boundary point the remaining closed polydisc stays in `U`, so
the induction applies even on the product's distinguished boundary.
-/
theorem torusIntegral_productCauchyKernel {N : ℕ} (U : Set (Fin N → ℂ)) (hU : IsOpen U)
    (f : (Fin N → ℂ) → ℂ) (hf : DifferentiableOn ℂ f U)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (hclosed : Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ⊆ U)
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R) :
    torusIntegral (fun w => f w * productCauchyKernel z w) a R =
      (2 * Real.pi * I) ^ N * f z := by
  induction N with
  | zero =>
      simp only [torusIntegral_dim0, productCauchyKernel, Fin.prod_univ_zero,
        mul_one, pow_zero, one_mul]
      congr 1
      exact Subsingleton.elim a z
  | succ N ih =>
      rw [torusIntegral_succ (torusIntegrable_productCauchyKernel a R hR f (hf.continuousOn.mono hclosed) z hz)]
      have hstep : EqOn
          (fun w => torusIntegral (fun v => f (Fin.cons w v) * productCauchyKernel z (Fin.cons w v))
            (a ∘ Fin.succ) (R ∘ Fin.succ))
          (fun w => (2 * Real.pi * I) ^ N * ((w - z 0)⁻¹ * f (Fin.cons w (z ∘ Fin.succ))))
          (Metric.sphere (a 0) (R 0)) := by
        intro w hw
        dsimp only
        have hih := ih ((Fin.cons (α := fun _ => ℂ) w) ⁻¹' U) (hU.preimage (differentiable_cons_tail w).continuous) (f ∘ Fin.cons (α := fun _ => ℂ) w) (hf.comp (differentiable_cons_tail w).differentiableOn (fun _ ht => ht)) (a ∘ Fin.succ) (R ∘ Fin.succ)
          (hR ·.succ) (by
            intro v hv
            exact hclosed ((mem_closed_pi_cons a R w v).mpr ⟨Metric.sphere_subset_closedBall hw, hv⟩)) (z ∘ Fin.succ) (hz ·.succ)
        conv_lhs => arg 1; equals (fun v => (w - z 0)⁻¹ * (f (Fin.cons w v) * productCauchyKernel (z ∘ Fin.succ) v)) =>
          funext v
          rw [productCauchyKernel_cons]
          ring
        rw [torusIntegral_const_mul]
        change (w - z 0)⁻¹ * torusIntegral
          (fun v => (f ∘ Fin.cons (α := fun _ => ℂ) w) v * productCauchyKernel (z ∘ Fin.succ) v)
          (a ∘ Fin.succ) (R ∘ Fin.succ) = _
        rw [hih]
        simp only [Function.comp_apply]
        ring
      rw [circleIntegral.integral_congr (hR 0).le hstep, circleIntegral.integral_const_mul]
      have hheadMap : MapsTo (fun w => Fin.cons w (z ∘ Fin.succ))
          (Metric.closedBall (a 0) (R 0)) U := by
        intro w hw
        exact hclosed ((mem_closed_pi_cons a R w _).mpr ⟨hw, (by
          intro i _
          simpa only [Metric.mem_closedBall, dist_eq_norm, Function.comp_apply] using (hz i.succ).le)⟩)
      have hc : ContinuousOn (fun w => f (Fin.cons w (z ∘ Fin.succ)))
          (Metric.closedBall (a 0) (R 0)) :=
        hf.continuousOn.comp (differentiable_cons_head (z ∘ Fin.succ)).continuous.continuousOn hheadMap
      have hd : ∀ w ∈ Metric.ball (a 0) (R 0) \ (∅),
          DifferentiableAt ℂ (fun w => f (Fin.cons w (z ∘ Fin.succ))) w := by
        intro w hw
        exact (hf.differentiableAt (hU.mem_nhds (hheadMap (Metric.ball_subset_closedBall hw.1)))).comp w
          (differentiable_cons_head (z ∘ Fin.succ) w)
      have hscalar := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        countable_empty (show z 0 ∈ Metric.ball (a 0) (R 0) by
          simpa [Metric.mem_ball, dist_eq_norm] using hz 0) hc hd
      simp only [smul_eq_mul, cons_zero_tail] at hscalar
      rw [hscalar, pow_succ]
      ring

/-- The joint complex derivative of the product Cauchy kernel. -/
def productCauchyKernelDeriv {N : ℕ} (z w : Fin N → ℂ) :
    (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, (w j - z j)⁻¹) •
    (((w i - z i) ^ 2)⁻¹ • ContinuousLinearMap.proj i)

/-- Finite product differentiation supplies the joint kernel derivative. -/
theorem hasFDerivAt_productCauchyKernel {N : ℕ} (z w : Fin N → ℂ)
    (hne : ∀ i, w i - z i ≠ 0) :
    HasFDerivAt (fun v => productCauchyKernel v w) (productCauchyKernelDeriv z w) z := by
  have h := HasFDerivAt.finsetProd (u := Finset.univ)
    (fun i _ => by
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply,
          neg_smul, smul_neg, neg_neg] using (hasDerivAt_inv (hne i)).comp_hasFDerivAt z (((ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ).hasFDerivAt (x := z)).const_sub _))
  assumption

/-- Coordinate evaluation has operator norm at most one in the finite maximum norm. -/
theorem norm_coordinate_proj_le_one {N : ℕ} (i : Fin N) :
    ‖(ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simpa using norm_le_pi_norm z i

/-- Fixed coordinate bounds give a fixed bound for the joint derivative. -/
def productCauchyDerivBound {N : ℕ} (b : Fin N → ℝ) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, b j) * (b i) ^ 2

/-- The bound for the kernel derivative is nonnegative. -/
theorem productCauchyDerivBound_nonneg {N : ℕ} (b : Fin N → ℝ) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ productCauchyDerivBound b := by
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => hb j) (sq_nonneg _)

/-- Componentwise bounds give a bound for the product kernel. -/
theorem norm_productCauchyKernel_le {N : ℕ} (z w : Fin N → ℂ) (b : Fin N → ℝ)
    (_hb : ∀ i, 0 ≤ b i) (hbound : ∀ i, ‖(w i - z i)⁻¹‖ ≤ b i) :
    ‖productCauchyKernel z w‖ ≤ ∏ i, b i := by
  rw [productCauchyKernel, norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hbound i)

/-- Componentwise inverse bounds control the operator norm of the full derivative. -/
theorem norm_productCauchyKernelDeriv_le {N : ℕ} (z w : Fin N → ℂ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hbound : ∀ i, ‖(w i - z i)⁻¹‖ ≤ b i) :
    ‖productCauchyKernelDeriv z w‖ ≤ productCauchyDerivBound b := by
  unfold productCauchyKernelDeriv productCauchyDerivBound
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_prod, norm_smul, norm_inv, norm_pow]
  have hsquare : (‖w i - z i‖ ^ 2)⁻¹ ≤ b i ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by simpa using hbound i) 2
  exact mul_le_mul (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hbound j)) (by
    refine le_trans (mul_le_mul_of_nonneg_left (norm_coordinate_proj_le_one i) (by positivity)) ?_
    simpa using hsquare) (by positivity) (Finset.prod_nonneg fun j _ => hb j)

/-- The half-sized parameter polydisc stays a fixed distance from every contour coordinate. -/
theorem inverse_coordinate_bound_on_torus {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (z : Fin N → ℂ)
    (hz : z ∈ complexPolydisc a (fun i => R i / 2)) (θ : Fin N → ℝ) (i : Fin N) :
    ‖(torusMap a R θ i - z i)⁻¹‖ ≤ (R i / 2)⁻¹ := by
  have hdiff := norm_sub_norm_le (torusMap a R θ i - a i) (z i - a i)
  conv at hdiff => lhs; lhs; equals R i =>
    simpa using torusMap_coordinate_mem_sphere a R (fun i => (hR i).le) θ i
  conv at hdiff => rhs; rhs; ring
  have hden : R i / 2 ≤ ‖torusMap a R θ i - z i‖ := by linarith [hz i]
  have hhalf := half_pos (hR i)
  rw [norm_inv]
  gcongr

/-- The derivative kernel is continuous in the contour parameter. -/
theorem continuous_productCauchyKernelDeriv_torus {N : ℕ} (a : Fin N → ℂ)
    (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R) :
    Continuous (fun θ => productCauchyKernelDeriv z (torusMap a R θ)) := by
  apply continuous_finsetSum
  intro i _
  apply Continuous.fun_smul
  · apply continuous_finsetProd
    intro j _
    exact (((continuous_apply j).comp (continuous_torusMap a R)).sub continuous_const).inv₀
      (coordinate_sub_ne_zero_on_torus a R hR z hz · j)
  · apply Continuous.fun_smul
    · exact ((((continuous_apply i).comp (continuous_torusMap a R)).sub continuous_const).pow 2).inv₀
        (fun θ => pow_ne_zero _ (coordinate_sub_ne_zero_on_torus a R hR z hz θ i))
    · exact continuous_const

/-- The finite angle cube used by the torus integral. -/
def angleCube (N : ℕ) : Set (Fin N → ℝ) := Icc 0 (fun _ => 2 * Real.pi)

/-- The restricted angle measure is finite, including in dimension zero. -/
instance angleCube_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (angleCube N)) :=
  ⟨by simpa [angleCube] using (measure_Icc_lt_top (a := (0 : Fin N → ℝ))
    (b := fun _ => 2 * Real.pi))⟩

/-- The Jacobian factor in the torus parametrization. -/
def torusJacobian {N : ℕ} (R : Fin N → ℝ) (θ : Fin N → ℝ) : ℂ :=
  ∏ i, (R i : ℂ) * exp ((θ i : ℂ) * I) * I

/-- The Jacobian is continuous in the angle parameter. -/
theorem continuous_torusJacobian {N : ℕ} (R : Fin N → ℝ) :
    Continuous (torusJacobian R) := by
  unfold torusJacobian
  fun_prop

/-- Its norm is constant on the angle cube. -/
theorem norm_torusJacobian {N : ℕ} (R : Fin N → ℝ) (θ : Fin N → ℝ) :
    ‖torusJacobian R θ‖ = ∏ i, |R i| := by
  simp [torusJacobian, norm_prod]

/-- The Cauchy transform of a boundary function. -/
def polydiscCauchy {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (z : Fin N → ℂ) : ℂ :=
  torusIntegral (fun w => f w * productCauchyKernel z w) a R

/-- Its candidate joint complex derivative. -/
def polydiscCauchyDeriv {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (z : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∫ θ in angleCube N,
    torusJacobian R θ • (f (torusMap a R θ) • productCauchyKernelDeriv z (torusMap a R θ))

/-- The half-sized polydisc is contained in the original one. -/
theorem half_complexPolydisc_subset {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) :
    complexPolydisc a (R · / 2) ⊆ complexPolydisc a R := by
  intro z hz i
  exact (hz i).trans (half_lt_self (hR i))

/-- A continuous boundary function gives a differentiable Cauchy transform. -/
theorem hasFDerivAt_polydiscCauchy {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (hc : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ θ, ‖f (torusMap a R θ)‖ ≤ M)
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a (R · / 2)) :
    HasFDerivAt (polydiscCauchy f a R) (polydiscCauchyDeriv f a R z) z := by
  let b : Fin N → ℝ := fun i => (R i / 2)⁻¹
  let B := (∏ i, |R i|) * M * productCauchyDerivBound b
  let F : (Fin N → ℂ) → (Fin N → ℝ) → ℂ := fun v θ =>
    torusJacobian R θ * (f (torusMap a R θ) * productCauchyKernel v (torusMap a R θ))
  let F' : (Fin N → ℂ) → (Fin N → ℝ) → ((Fin N → ℂ) →L[ℂ] ℂ) := fun v θ =>
    torusJacobian R θ • (f (torusMap a R θ) • productCauchyKernelDeriv v (torusMap a R θ))
  have hfcont := continuous_on_torus a R hR f hc
  have hF : ∀ v ∈ complexPolydisc a (R · / 2), Continuous (F v) := by
    intro v hv
    exact (continuous_torusJacobian R).mul (hfcont.mul
      (continuous_productCauchyKernel_torus a R hR v
        (half_complexPolydisc_subset a R hR hv)))
  have hF' : ∀ v ∈ complexPolydisc a (R · / 2), Continuous (F' v) := by
    intro v hv
    exact (continuous_torusJacobian R).fun_smul (hfcont.fun_smul
      (continuous_productCauchyKernelDeriv_torus a R hR v
        (half_complexPolydisc_subset a R hR hv)))
  have hdom : ∀ θ v, v ∈ complexPolydisc a (R · / 2) → ‖F' v θ‖ ≤ B := by
    intro θ v hv
    simp [F', B, norm_smul, norm_torusJacobian]
    refine le_of_le_of_eq ?_ (mul_assoc _ _ _).symm
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    exact mul_le_mul (hbound θ)
      (norm_productCauchyKernelDeriv_le v _ b (fun i => inv_nonneg.mpr (half_pos (hR i)).le)
        (inverse_coordinate_bound_on_torus a R hR v hv θ))
      (norm_nonneg _) hM
  have hder : ∀ θ v, v ∈ complexPolydisc a (R · / 2) →
      HasFDerivAt (F · θ) (F' v θ) v := by
    intro θ v hv
    exact ((hasFDerivAt_productCauchyKernel v _
      (coordinate_sub_ne_zero_on_torus a R hR v (half_complexPolydisc_subset a R hR hv) θ)).const_mul
      (f (torusMap a R θ))).const_mul _
  have hresult := differentiableOn_integral_polydisc (volume.restrict (angleCube N)) a _
    (fun i => half_pos (hR i)) F F' _
    (fun v hv => (hF v hv).aestronglyMeasurable)
    (fun v hv => (hF' v hv).aestronglyMeasurable) ((hF a (mem_complexPolydisc_center a _ (fun i => half_pos (hR i)))).continuousOn.integrableOn_compact
      isCompact_Icc) (integrable_const B)
    (Eventually.of_forall hdom)
    (Eventually.of_forall hder)
  exact (hresult.2 z hz).2.2

/-- A fixed boundary bound controls the Cauchy transform uniformly on the half polydisc. -/
theorem norm_polydiscCauchy_le {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ θ, ‖f (torusMap a R θ)‖ ≤ M)
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a (R · / 2)) :
    ‖polydiscCauchy f a R z‖ ≤
      ((2 * Real.pi) ^ N * ∏ i, |R i|) * (M * ∏ i, (R i / 2)⁻¹) := by
  apply norm_torusIntegral_le_of_norm_le_const
  intro θ
  rw [norm_mul]
  exact mul_le_mul (hb θ)
    (norm_productCauchyKernel_le z _ _
      (fun i => inv_nonneg.mpr (half_pos (hR i)).le) (inverse_coordinate_bound_on_torus a R hR z hz θ))
    (norm_nonneg _) hM

/-- The derivative contour integrand is continuous. -/
theorem continuous_polydiscCauchyDeriv_integrand {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (hc : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R) :
    Continuous (fun θ => torusJacobian R θ •
      (f (torusMap a R θ) • productCauchyKernelDeriv z (torusMap a R θ))) :=
  (continuous_torusJacobian R).fun_smul ((continuous_on_torus a R hR f hc).fun_smul
    (continuous_productCauchyKernelDeriv_torus a R hR z hz))

/-- A fixed boundary bound also controls the full operator norm of the derivative. -/
theorem norm_polydiscCauchyDeriv_le {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ θ, ‖f (torusMap a R θ)‖ ≤ M)
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a (R · / 2)) :
    ‖polydiscCauchyDeriv f a R z‖ ≤
      (volume (angleCube N)).toReal *
        ((∏ i, |R i|) * (M * productCauchyDerivBound (fun i => (R i / 2)⁻¹))) := by
  unfold polydiscCauchyDeriv
  rw [mul_comm (volume (angleCube N)).toReal]
  conv_rhs => rhs; equals (volume.restrict (angleCube N)).real Set.univ =>
    symm
    simp [Measure.real]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun θ => by
    rw [norm_smul, norm_smul, norm_torusJacobian]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    exact mul_le_mul (hb θ)
      (norm_productCauchyKernelDeriv_le z _ _
        (fun i => inv_nonneg.mpr (half_pos (hR i)).le) (inverse_coordinate_bound_on_torus a R hR z hz θ))
      (norm_nonneg _) hM

/-- The Cauchy transform is linear in its continuous boundary function. -/
theorem polydiscCauchy_sub {N : ℕ} (f g : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (hf : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (hg : ContinuousOn g (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R) :
    polydiscCauchy (fun w => f w - g w) a R z =
      polydiscCauchy f a R z - polydiscCauchy g a R z := by
  unfold polydiscCauchy
  have heq : (fun w => (f w - g w) * productCauchyKernel z w) =
      (fun w => f w * productCauchyKernel z w) - (fun w => g w * productCauchyKernel z w) := by
    ext w
    exact sub_mul _ _ _
  exact heq ▸ torusIntegral_sub (torusIntegrable_productCauchyKernel a R hR f hf z hz)
    (torusIntegrable_productCauchyKernel a R hR g hg z hz)

/-- Its derivative contour is linear in the boundary function as well. -/
theorem polydiscCauchyDeriv_sub {N : ℕ} (f g : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (hf : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (hg : ContinuousOn g (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R) :
    polydiscCauchyDeriv (fun w => f w - g w) a R z =
      polydiscCauchyDeriv f a R z - polydiscCauchyDeriv g a R z := by
  unfold polydiscCauchyDeriv
  have heq : (fun θ => torusJacobian R θ • ((f (torusMap a R θ) - g (torusMap a R θ)) •
      productCauchyKernelDeriv z (torusMap a R θ))) =
      (fun θ => torusJacobian R θ • (f (torusMap a R θ) • productCauchyKernelDeriv z (torusMap a R θ))) -
      (fun θ => torusJacobian R θ • (g (torusMap a R θ) • productCauchyKernelDeriv z (torusMap a R θ))) := by
    funext θ
    ext x
    change torusJacobian R θ * ((f (torusMap a R θ) - g (torusMap a R θ)) *
      productCauchyKernelDeriv z (torusMap a R θ) x) =
      torusJacobian R θ * (f (torusMap a R θ) * productCauchyKernelDeriv z (torusMap a R θ) x) -
      torusJacobian R θ * (g (torusMap a R θ) * productCauchyKernelDeriv z (torusMap a R θ) x)
    ring
  exact heq ▸ integral_sub
    ((continuous_polydiscCauchyDeriv_integrand f a R hR hf z hz).continuousOn.integrableOn_compact
      isCompact_Icc)
    ((continuous_polydiscCauchyDeriv_integrand g a R hR hg z hz).continuousOn.integrableOn_compact
      isCompact_Icc)

/-- A fixed norm estimate transfers uniform convergence to another family of functions. -/
theorem tendstoUniformlyOn_of_norm_bound {X Z E : Type*} [NormedAddCommGroup E]
    (F : ℕ → X → ℂ) (f : X → ℂ) (G : ℕ → Z → E) (g : Z → E)
    (S : Set X) (T : Set Z) (C : ℝ) (hC : 0 ≤ C)
    (hlim : TendstoUniformlyOn F f atTop S)
    (hbound : ∀ n δ, 0 ≤ δ → (∀ x ∈ S, ‖F n x - f x‖ ≤ δ) →
      ∀ z ∈ T, ‖G n z - g z‖ ≤ C * δ) :
    TendstoUniformlyOn G g atTop T := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  have hden : 0 < C + 1 := by positivity
  filter_upwards [hlim _ (div_pos hε hden)] with n hn
  intro z hz
  rw [dist_eq_norm, norm_sub_rev]
  refine (hbound n (ε / (C + 1)) (div_nonneg hε.le hden.le)
    (fun x hx => ?_) z hz).trans_lt ?_
  · simpa [dist_eq_norm, norm_sub_rev] using (hn x hx).le
  · refine lt_of_lt_of_eq (b := (C + 1) * (ε / (C + 1))) ?_ ?_
    · bound
    field_simp

/-- Uniform boundary convergence passes through the full derivative contour. -/
theorem tendstoUniformlyOn_polydiscCauchyDeriv {N : ℕ} (F : ℕ → (Fin N → ℂ) → ℂ)
    (f : (Fin N → ℂ) → ℂ) (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i)
    (hF : ∀ n, ContinuousOn (F n) (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (hf : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (hlim : TendstoUniformlyOn F f atTop
      (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)))) :
    TendstoUniformlyOn (fun n => polydiscCauchyDeriv (F n) a R) (polydiscCauchyDeriv f a R)
      atTop (complexPolydisc a (R · / 2)) := by
  let C := (volume (angleCube N)).toReal * ((∏ i, |R i|) *
    productCauchyDerivBound (fun i => (R i / 2)⁻¹))
  apply tendstoUniformlyOn_of_norm_bound F f _ _ _ _ C (mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (Finset.prod_nonneg fun i _ => abs_nonneg _)
      (productCauchyDerivBound_nonneg _ fun i => inv_nonneg.mpr (half_pos (hR i)).le))) hlim
  intro n δ hδ hb z hz
  rw [← polydiscCauchyDeriv_sub (F n) f a R hR (hF n) hf z
    (half_complexPolydisc_subset a R hR hz)]
  have h := norm_polydiscCauchyDeriv_le (fun w => F n w - f w) a R hR δ hδ
    (fun θ => hb _ (torusMap_mem_closed_pi a R (fun i => (hR i).le) θ)) z hz
  linarith

/-- A normalized Cauchy representation supplies the derivative of the represented function. -/
theorem hasFDerivAt_of_polydiscCauchy_eq {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (hc : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (heq : EqOn (polydiscCauchy f a R) ((2 * Real.pi * I : ℂ) ^ N * f ·)
      (complexPolydisc a (R · / 2)))
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a (R · / 2)) :
    HasFDerivAt f (((2 * Real.pi * I) ^ N)⁻¹ • polydiscCauchyDeriv f a R z) z := by
  /- Compactness supplies a positive bound for a continuous boundary function. -/
  have exists_bound_on_torus : ∃ M > 0, ∀ θ, ‖f (torusMap a R θ)‖ ≤ M := by
    obtain ⟨M, hM, hb⟩ := ((isCompact_closed_pi a R).image_of_continuousOn hc).isBounded.exists_pos_norm_le
    exact ⟨M, hM, fun θ => hb _ (mem_image_of_mem f
      (torusMap_mem_closed_pi a R (fun i => (hR i).le) θ))⟩
  obtain ⟨M, hM, hb⟩ := exists_bound_on_torus
  apply ((hasFDerivAt_polydiscCauchy f a R hR hc M hM.le hb z hz).const_mul
    (((2 * Real.pi * I) ^ N)⁻¹)).congr_of_eventuallyEq
  filter_upwards [(isOpen_complexPolydisc a _).mem_nhds hz] with v hv
  rw [heq hv, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

/-- On a smaller polydisc, both holomorphy and derivative convergence follow from the contour. -/
theorem weierstrass_on_polydisc {N : ℕ} (U : Set (Fin N → ℂ)) (hU : IsOpen U)
    (F : ℕ → (Fin N → ℂ) → ℂ) (f : (Fin N → ℂ) → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (hclosed : Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ⊆ U)
    (hf : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (hlim : TendstoUniformlyOn F f atTop
      (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)))) :
    DifferentiableOn ℂ f (complexPolydisc a (R · / 2)) ∧
      TendstoUniformlyOn (fun n => fderiv ℂ (F n)) (fderiv ℂ f) atTop
        (complexPolydisc a (R · / 2)) := by
  /- A uniformly convergent sequence of holomorphic functions retains the Cauchy representation. -/
  have polydiscCauchy_eq_of_uniform_limit :
      EqOn (polydiscCauchy f a R) ((2 * Real.pi * I : ℂ) ^ N * f ·)
        (complexPolydisc a (R · / 2)) := by
    have tendstoUniformlyOn_polydiscCauchy :
        TendstoUniformlyOn (fun n => polydiscCauchy (F n) a R) (polydiscCauchy f a R)
          atTop (complexPolydisc a (R · / 2)) := by
      let C := ((2 * Real.pi) ^ N * ∏ i, |R i|) * (∏ i, (R i / 2)⁻¹)
      apply tendstoUniformlyOn_of_norm_bound F f _ _ _ _ C (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
        (Finset.prod_nonneg fun i _ => abs_nonneg _))
        (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (half_pos (hR i)).le)) hlim
      intro n δ hδ hb z hz
      rw [← polydiscCauchy_sub (F n) f a R hR ((fun n => (hF n).continuousOn.mono hclosed) n) hf z
        (half_complexPolydisc_subset a R hR hz)]
      have h := norm_polydiscCauchy_le (fun w => F n w - f w) a R hR δ hδ
        (fun θ => hb _ (torusMap_mem_closed_pi a R (fun i => (hR i).le) θ)) z hz
      linarith
    intro z hz
    have hcontour := (tendstoUniformlyOn_polydiscCauchy).tendsto_at hz
    conv at hcontour => arg 1; equals ((2 * Real.pi * I : ℂ) ^ N * F · z) =>
      funext n
      exact torusIntegral_productCauchyKernel U hU _ (hF n) a R hR hclosed z
        (half_complexPolydisc_subset a R hR hz)
    exact tendsto_nhds_unique hcontour ((hlim.tendsto_at
      (complexPolydisc_subset_closed_pi a R (half_complexPolydisc_subset a R hR hz))).const_mul
        ((2 * Real.pi * I) ^ N))
  have hd :=
    hasFDerivAt_of_polydiscCauchy_eq f a R hR hf (polydiscCauchy_eq_of_uniform_limit)
  have hdF : ∀ n z, z ∈ complexPolydisc a (R · / 2) →
      HasFDerivAt (F n) (((2 * Real.pi * I) ^ N)⁻¹ • polydiscCauchyDeriv (F n) a R z) z := by
    intro n
    apply hasFDerivAt_of_polydiscCauchy_eq _ a R hR ((hF n).continuousOn.mono hclosed)
    intro z hz
    exact torusIntegral_productCauchyKernel U hU _ (hF n) a R hR hclosed z
      (half_complexPolydisc_subset a R hR hz)
  refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, ?_⟩
  exact (((uniformContinuous_const_smul (((2 * Real.pi * I) ^ N)⁻¹)).comp_tendstoUniformlyOn (tendstoUniformlyOn_polydiscCauchyDeriv F f a R hR
    (fun n => (hF n).continuousOn.mono hclosed) hf hlim)).congr_right (fun z hz => (hd z hz).fderiv.symm)).congr
    (Eventually.of_forall fun n z hz => (hdF n z hz).fderiv.symm)

/-- Proof of `DOZZ.differentiableOn_of_tendstoLocallyUniformlyOn_fin`: the locally uniform limit is
jointly holomorphic, with locally uniform convergence of its full complex Fréchet derivative. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn_fin {N : ℕ}
    (U : Set (Fin N → ℂ)) (hU : IsOpen U)
    (F : ℕ → (Fin N → ℂ) → ℂ) (f : (Fin N → ℂ) → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hlim : TendstoLocallyUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (F n)) (fderiv ℂ f) atTop U := by
  have hlocal : ∀ a ∈ U, ∃ R : Fin N → ℝ, (∀ i, 0 < R i) ∧
      DifferentiableOn ℂ f (complexPolydisc a (R · / 2)) ∧
      TendstoUniformlyOn (fun n => fderiv ℂ (F n)) (fderiv ℂ f) atTop
        (complexPolydisc a (R · / 2)) := by
    intro a ha
    obtain ⟨R, hR, hclosed, _⟩ := exists_closed_polydisc_subset_open U hU a ha
    exact ⟨R, hR, weierstrass_on_polydisc U hU F f hF a R hR hclosed ((hlim.continuousOn
      (Eventually.of_forall fun n => (hF n).continuousOn).frequently).mono hclosed) ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closed_pi a R)).mp (hlim.mono hclosed))⟩
  constructor
  · intro a ha
    obtain ⟨R, hR, hd, _⟩ := hlocal a ha
    exact (hd.differentiableAt ((isOpen_complexPolydisc a _).mem_nhds
      (mem_complexPolydisc_center a _ (fun i => half_pos (hR i))))).differentiableWithinAt
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε a ha
    obtain ⟨R, hR, _, hder⟩ := hlocal a ha
    refine ⟨complexPolydisc a (fun i => R i / 2),
      mem_nhdsWithin_of_mem_nhds ((isOpen_complexPolydisc a _).mem_nhds
        (mem_complexPolydisc_center a _ (fun i => half_pos (hR i)))), ?_⟩
    exact Metric.tendstoUniformlyOn_iff.mp hder ε hε

/-!
# Holomorphic Gaussian charge moments

The random exponential is differentiated jointly on a local polydisc. Its
value and first derivative are dominated by the correlated Gaussian/mass
logarithm envelope. The deterministic factor `exp(c z)` is then restored.
-/

/-- The strict threshold leaves room for a Hölder exponent larger than one. -/
theorem exists_holder_mass_exponent (t pstar : ℝ) (ht : t < pstar) :
    ∃ p : ℝ, 1 < p ∧ p * t < pstar := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp ((continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
    (isOpen_Iio.mem_nhds (show 1 * t ∈ Iio pstar by simpa using ht)))
  refine ⟨1 + ε / 2, by linarith, hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

/-- The sum of coordinate absolute values is measurable. -/
theorem aemeasurable_gaussian_coordinate_sum {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P) :
    AEMeasurable (fun ω => ∑ i, |L ω i|) P := by
  have hcoord : ∀ i, AEMeasurable (fun ω => |L ω i|) P := by
    intro i
    have hi : AEMeasurable (L · i) P :=
      (measurable_pi_apply i).comp_aemeasurable hL.aemeasurable
    simpa only [Real.norm_eq_abs] using hi.norm
  fun_prop

/-- All linear exponential moments of the sum of Gaussian coordinate absolute values exist. -/
theorem integrable_gaussian_exp_coordinate_sum {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (K : ℝ) (hK : 0 ≤ K) : Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|)) P := by
  /- A Gaussian random variable has all linear exponential norm moments. -/
  have integrable_gaussian_exp_norm (K : ℝ) : Integrable (fun ω => Real.exp (K * ‖L ω‖)) P := by
    let _ := hL.isGaussian_map
    obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq (P.map L)
    have hgauss : Integrable (fun ω => Real.exp (C * ‖L ω‖ ^ 2)) P :=
      (integrable_map_measure (by fun_prop) hL.aemeasurable).mp hint
    apply (hgauss.const_mul (Real.exp (K ^ 2 / (4 * C)))).mono'
      (hL.aemeasurable.norm.const_mul K).exp.aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hden : 0 < 4 * C := by positivity
      apply (mul_le_mul_iff_right₀ hden).mp
      conv_rhs => equals K ^ 2 + 4 * C ^ 2 * ‖L ω‖ ^ 2 => field_simp
      have hs' : 0 ≤ (2 * C * ‖L ω‖ - K) ^ 2 := sq_nonneg _
      nlinarith
  apply (integrable_gaussian_exp_norm (K * N)).mono'
    ((aemeasurable_gaussian_coordinate_sum P L hL).const_mul K).exp.aestronglyMeasurable
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (by
      refine le_of_le_of_eq (Finset.sum_le_sum fun i _ => by
        exact norm_le_pi_norm (L ω) i) ?_
      simp) hK

/-- Young's inequality proves correlated Gaussian/mass integrability below the threshold. -/
theorem integrable_gaussian_exp_mass_power {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (pstar : ℝ)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (A · ^ (-q)) P)
    (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (A · ^ p) P)
    (K : ℝ) (hK : 0 ≤ K) (t : ℝ) (ht : t < pstar) :
    Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t) P := by
  /- All real powers below the positive threshold are integrable. -/
  have integrable_mass_power (t : ℝ) (ht : t < pstar) : Integrable (A · ^ t) P := by
    by_cases h : 0 ≤ t
    · exact hmom t h ht
    · simpa using hinv _ (neg_pos.mpr (lt_of_not_ge h))
  obtain ⟨p, hp, hpt⟩ := exists_holder_mass_exponent t pstar ht
  have hpq := Real.HolderConjugate.conjExponent hp
  apply (((integrable_mass_power _ hpt).div_const p).add ((integrable_gaussian_exp_coordinate_sum P L hL
    (K * Real.conjExponent p) (mul_nonneg hK hpq.symm.nonneg)).div_const (Real.conjExponent p))).mono'
    (((aemeasurable_gaussian_coordinate_sum P L hL).const_mul K).exp.mul
      (hA.pow_const t)).aestronglyMeasurable
  filter_upwards [hpos] with ω hω
  erw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hω _).le)]
  have h := Real.young_inequality_of_nonneg (Real.rpow_pos_of_pos hω t).le
    (Real.exp_pos (K * ∑ i, |L ω i|)).le hpq
  rw [← Real.rpow_mul hω.le, ← Real.exp_mul] at h
  change Real.exp (K * ∑ i, |L ω i|) * A ω ^ t ≤
    A ω ^ (p * t) / p + Real.exp (K * Real.conjExponent p * ∑ i, |L ω i|) / Real.conjExponent p
  have heq : (K * ∑ i, |L ω i|) * Real.conjExponent p =
      K * Real.conjExponent p * ∑ i, |L ω i| := by ring
  rw [heq, mul_comm t p] at h
  linarith

/-- A logarithm is absorbed by arbitrarily small positive and negative powers. -/
theorem abs_log_le_power_sum (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) :
    |Real.log x| ≤ δ⁻¹ * (x ^ δ + x ^ (-δ)) := by
  have hexp : δ * |Real.log x| ≤ Real.exp (δ * |Real.log x|) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  simpa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] using mul_le_mul_of_nonneg_left (hexp.trans (by
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
    by_cases hlog : 0 ≤ Real.log x
    · rw [abs_of_nonneg hlog, mul_comm δ]
      bound
    · rw [abs_of_neg (lt_of_not_ge hlog)]
      conv_lhs => rhs; equals Real.log x * -δ => ring
      bound)) (inv_nonneg.mpr hδ.le)

/-- A Gaussian exponential times a mass power and its logarithm is integrable. -/
theorem integrable_gaussian_exp_mass_power_log {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (pstar : ℝ)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (A · ^ (-q)) P)
    (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (A · ^ p) P)
    (K : ℝ) (hK : 0 ≤ K) (t : ℝ) (ht : t < pstar) :
    Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t * |Real.log (A ω)|) P := by
  let δ := (pstar - t) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ht)
  have hplus : t + δ < pstar := by dsimp [δ]; linarith
  have hminus : t - δ < pstar := by linarith
  have hint := ((integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom K hK
    (t + δ) hplus).add
    (integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom K hK
      (t - δ) hminus)).const_mul δ⁻¹
  apply hint.mono' ?_ ?_
  · exact ((((aemeasurable_gaussian_coordinate_sum P L hL).const_mul K).exp.mul
      (hA.pow_const t)).mul (show AEMeasurable (fun ω => |Real.log (A ω)|) P from by
        fun_prop)).aestronglyMeasurable
  · filter_upwards [hpos] with ω hω
    change ‖Real.exp (K * ∑ i, |L ω i|) * A ω ^ t * |Real.log (A ω)|‖ ≤
      δ⁻¹ * (Real.exp (K * ∑ i, |L ω i|) * A ω ^ (t + δ) +
        Real.exp (K * ∑ i, |L ω i|) * A ω ^ (t - δ))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_add hω, sub_eq_add_neg,
      Real.rpow_add hω]
    convert mul_le_mul_of_nonneg_left (abs_log_le_power_sum _ δ hω hδ)
      (mul_nonneg (Real.exp_pos (K * ∑ i, |L ω i|)).le (Real.rpow_pos_of_pos hω t).le) using 1
    ring

/-- The full first-derivative envelope for a single mass power. -/
theorem integrable_gaussian_mass_envelope_power {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (pstar : ℝ)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (A · ^ (-q)) P)
    (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (A · ^ p) P)
    (K : ℝ) (hK : 0 ≤ K) (t : ℝ) (ht : t < pstar) :
    Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t *
      (1 + ∑ i, |L ω i| + |Real.log (A ω)|)) P := by
  /- A Gaussian exponential absorbs the sum of absolute Gaussian coordinates. -/
  have integrable_gaussian_exp_mass_power_sum :
      Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * A ω ^ t * (∑ i, |L ω i|)) P := by
    apply (integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom
      (K + 1) (by positivity) t ht).mono' ?_ ?_
    · exact ((((aemeasurable_gaussian_coordinate_sum P L hL).const_mul K).exp.mul
        (hA.pow_const t)).mul (aemeasurable_gaussian_coordinate_sum P L hL)).aestronglyMeasurable
    · filter_upwards [hpos] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul, Real.exp_add]
      convert mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        (mul_nonneg (Real.exp_pos (K * ∑ i, |L ω i|)).le (Real.rpow_pos_of_pos hω t).le) using 1
      ring
  convert ((integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom K hK t ht).add
    (integrable_gaussian_exp_mass_power_sum)).add
    (integrable_gaussian_exp_mass_power_log P L hL A hA hpos pstar hinv hmom K hK t ht) using 1
  ext ω
  simp only [Pi.add_apply]
  ring

/-- The random linear form in the charge exponential. -/
def chargeLinear {N : ℕ} (l : Fin N → ℝ) (a : ℝ)
    (sL : (Fin N → ℂ) →L[ℂ] ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  (∑ i, (l i : ℂ) • (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)) - (a : ℂ) • sL

/-- Evaluation of the charge linear form. -/
theorem chargeLinear_apply {N : ℕ} (l : Fin N → ℝ) (a : ℝ)
    (sL : (Fin N → ℂ) →L[ℂ] ℂ) (z : Fin N → ℂ) :
    chargeLinear l a sL z = (∑ i, z i * l i) - sL z * a := by
  simp only [chargeLinear, sub_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ac_rfl

/-- The actual random charge kernel. -/
def chargeKernel {N : ℕ} (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ)
    (l : Fin N → ℝ) (A : ℝ) (z : Fin N → ℂ) : ℂ :=
  exp (∑ i, z i * (l i : ℂ)) * (A : ℂ) ^ (-(s₀ + sL z))

/-- The charge kernel has the full complex Fréchet derivative. -/
theorem hasFDerivAt_chargeKernel {N : ℕ} (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ)
    (l : Fin N → ℝ) (A : ℝ) (hA : 0 < A) (z : Fin N → ℂ) :
    HasFDerivAt (chargeKernel s₀ sL l A)
      (chargeKernel s₀ sL l A z • chargeLinear l (Real.log A) sL) z := by
  /- Positivity identifies the charge kernel with an exponential of a continuous linear form. -/
  have chargeKernel_eq_exp (z : Fin N → ℂ) :
      chargeKernel s₀ sL l A z = exp (chargeLinear l (Real.log A) sL z - s₀ * Real.log A) := by
    rw [chargeKernel, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hA.ne'), ← ofReal_log hA.le,
      ← exp_add, chargeLinear_apply]
    congr 1
    ring
  exact funext (chargeKernel_eq_exp) ▸ ((chargeLinear l (Real.log A) sL).hasFDerivAt.sub_const _).cexp

/-- The norm of a positive real base to a complex power is its real power. -/
theorem norm_cpow_positive (A : ℝ) (hA : 0 < A) (s : ℂ) :
    ‖(A : ℂ) ^ s‖ = A ^ s.re := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hA.ne'), norm_exp, ← ofReal_log hA.le,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Real.rpow_def_of_pos hA]

/-- Intermediate real powers are bounded by the sum of the endpoint powers. -/
theorem rpow_le_endpoint_sum (A : ℝ) (hA : 0 < A) (u t v : ℝ) (hu : u ≤ t) (hv : t ≤ v) :
    A ^ t ≤ A ^ u + A ^ v := by
  by_cases h : 1 ≤ A
  · exact (Real.rpow_le_rpow_of_exponent_le h hv).trans
      (le_add_of_nonneg_left (Real.rpow_pos_of_pos hA u).le)
  · exact (Real.rpow_le_rpow_of_exponent_ge hA (le_of_not_ge h) hu).trans
      (le_add_of_nonneg_right (Real.rpow_pos_of_pos hA v).le)

/-- A uniform bound for the charge kernel on a parameter neighborhood. -/
theorem norm_chargeKernel_le {N : ℕ} (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ)
    (l : Fin N → ℝ) (A : ℝ) (hA : 0 < A) (z : Fin N → ℂ)
    (K u v : ℝ) (hK : ‖z‖ ≤ K) (hu : u ≤ -(s₀ + sL z).re) (hv : -(s₀ + sL z).re ≤ v) :
    ‖chargeKernel s₀ sL l A z‖ ≤ Real.exp (K * ∑ i, |l i|) * (A ^ u + A ^ v) := by
  /- The Gaussian exponential is bounded uniformly over parameters of bounded norm. -/
  have norm_exp_charge_le : ‖exp (∑ i, z i * l i)‖ ≤ Real.exp (K * ∑ i, |l i|) := by
    rw [norm_exp, Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    change Complex.reCLM _ ≤ _
    rw [map_sum]
    apply Finset.sum_le_sum
    intro i _
    have hre : (z i * l i).re ≤ ‖z i * l i‖ := re_le_norm _
    rw [norm_mul, norm_real] at hre
    exact hre.trans (mul_le_mul_of_nonneg_right ((norm_le_pi_norm z i).trans hK) (abs_nonneg _))
  rw [chargeKernel, norm_mul, norm_cpow_positive A hA, neg_re]
  exact mul_le_mul (norm_exp_charge_le)
    (rpow_le_endpoint_sum A hA u _ v hu hv) (by positivity) (Real.exp_pos _).le

/-- The charge kernel is strongly measurable under the exact AE hypotheses. -/
theorem aestronglyMeasurable_chargeKernel {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ) (z : Fin N → ℂ) :
    AEStronglyMeasurable (fun ω => chargeKernel s₀ sL (L ω) (A ω) z) P := by
  have hs :=
    Finset.aemeasurable_fun_sum Finset.univ (fun i _ => ((fun i =>
      Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((measurable_pi_apply i).comp_aemeasurable hL.aemeasurable)) i).const_mul (z i))
  apply (Complex.continuous_exp.measurable.comp_aemeasurable
    (hs.sub ((Complex.continuous_ofReal.measurable.comp_aemeasurable hA.log).const_mul (s₀ + sL z)))).aestronglyMeasurable.congr
  filter_upwards [hpos] with ω hω
  dsimp [Function.comp]
  rw [chargeKernel, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hω.ne'), ← ofReal_log hω.le, ← exp_add]
  congr 1
  ring

/-- The random charge form is strongly measurable as a continuous linear map. -/
theorem aestronglyMeasurable_chargeLinear {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (sL : (Fin N → ℂ) →L[ℂ] ℂ) :
    AEStronglyMeasurable (fun ω => chargeLinear (L ω) (Real.log (A ω)) sL) P := by
  exact (Finset.aestronglyMeasurable_fun_sum Finset.univ
    (fun i _ => ((fun i =>
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((measurable_pi_apply i).comp_aemeasurable hL.aemeasurable)).aestronglyMeasurable) i).smul aestronglyMeasurable_const)).sub
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable hA.log).aestronglyMeasurable.smul aestronglyMeasurable_const)

/-- The first derivative shares an integrable envelope with the value. -/
theorem norm_chargeKernel_deriv_le {N : ℕ} (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ)
    (l : Fin N → ℝ) (A : ℝ) (hA : 0 < A) (z : Fin N → ℂ)
    (K u v : ℝ) (hK : ‖z‖ ≤ K) (hu : u ≤ -(s₀ + sL z).re) (hv : -(s₀ + sL z).re ≤ v) :
    ‖chargeKernel s₀ sL l A z • chargeLinear l (Real.log A) sL‖ ≤
      (1 + ‖sL‖) * (Real.exp (K * ∑ i, |l i|) * (A ^ u + A ^ v) *
        (1 + ∑ i, |l i| + |Real.log A|)) := by
  /- The operator norm of the charge form is bounded by Gaussian coordinates and a logarithm. -/
  have norm_chargeLinear_le : ‖chargeLinear l (Real.log A) sL‖ ≤ (∑ i, |l i|) + ‖sL‖ * |(Real.log A)| := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, norm_real]
      exact (mul_le_mul_of_nonneg_left (norm_coordinate_proj_le_one i) (abs_nonneg _)).trans_eq
        (mul_one _)
    · rw [norm_smul, norm_real, Real.norm_eq_abs, mul_comm]
  rw [norm_smul]
  have hs : (∑ i, |l i|) + ‖sL‖ * |Real.log A| ≤
      (1 + ‖sL‖) * (1 + ∑ i, |l i| + |Real.log A|) := by
    have hsum : 0 ≤ ∑ i, |l i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    nlinarith [norm_nonneg sL, abs_nonneg (Real.log A)]
  convert mul_le_mul (norm_chargeKernel_le s₀ sL l A hA z K u v hK hu hv)
    ((norm_chargeLinear_le).trans hs) (norm_nonneg _) (by positivity) using 1
  ring

/-- Pointwise charge integrability follows from the strict moment margin. -/
theorem integrable_chargeKernel {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (pstar : ℝ)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (A · ^ (-q)) P)
    (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (A · ^ p) P)
    (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ) (z : Fin N → ℂ)
    (hz : -(s₀ + sL z).re < pstar) :
    Integrable (fun ω => chargeKernel s₀ sL (L ω) (A ω) z) P := by
  apply ((integrable_gaussian_exp_mass_power P L hL A hA hpos pstar hinv hmom
    ‖z‖ (norm_nonneg _) _ hz).const_mul 2).mono' (aestronglyMeasurable_chargeKernel P L hL A hA hpos s₀ sL z)
  filter_upwards [hpos] with ω hω
  convert norm_chargeKernel_le s₀ sL _ _ hω z _
    _ _ le_rfl le_rfl le_rfl using 1
  ring

/-- Dominated differentiation on a polydisc inside a fixed interval of mass exponents. -/
theorem differentiableOn_chargeIntegral_polydisc {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (hL : HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (pstar : ℝ)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (A · ^ (-q)) P)
    (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (A · ^ p) P)
    (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (K u v : ℝ) (hK : 0 ≤ K) (huv : u ≤ v) (hv : v < pstar)
    (hparam : ∀ z ∈ complexPolydisc a R,
      ‖z‖ ≤ K ∧ u ≤ -(s₀ + sL z).re ∧ -(s₀ + sL z).re ≤ v) :
    DifferentiableOn ℂ (fun z => ∫ ω, chargeKernel s₀ sL (L ω) (A ω) z ∂P)
      (complexPolydisc a R) := by
  /- The correlated Gaussian/mass/logarithm envelope that dominates the random exponential and
its first derivative. -/
  have integrable_gaussian_mass_envelope :
      Integrable (fun ω => Real.exp (K * ∑ i, |L ω i|) * (A ω ^ u + A ω ^ v) *
        (1 + ∑ i, |L ω i| + |Real.log (A ω)|)) P := by
    convert (integrable_gaussian_mass_envelope_power P L hL A hA hpos pstar hinv hmom K hK u
      (huv.trans_lt hv)).add
      (integrable_gaussian_mass_envelope_power P L hL A hA hpos pstar hinv hmom K hK v hv) using 1
    ext ω
    simp only [Pi.add_apply]
    ring
  let F := fun z ω => chargeKernel s₀ sL (L ω) (A ω) z
  let bound := fun ω => (1 + ‖sL‖) * (Real.exp (K * ∑ i, |L ω i|) *
    (A ω ^ u + A ω ^ v) * (1 + ∑ i, |L ω i| + |Real.log (A ω)|))
  have hmeas :=
    aestronglyMeasurable_chargeKernel P L hL A hA hpos s₀ sL
  exact (differentiableOn_integral_polydisc P a R hR F (fun z ω => F z ω • chargeLinear (L ω) (Real.log (A ω)) sL) bound
    (fun z _ => hmeas z) (fun z _ => (fun z =>
      (hmeas z).smul (aestronglyMeasurable_chargeLinear P L hL A hA sL)) z) (integrable_chargeKernel P L hL A hA hpos
      pstar hinv hmom s₀ sL a ((hparam a (mem_complexPolydisc_center a R hR)).2.2.trans_lt hv)) ((integrable_gaussian_mass_envelope).const_mul _)
    (by
      filter_upwards [hpos] with ω hω
      intro z hz
      exact norm_chargeKernel_deriv_le s₀ sL _ _ hω z K u v
        (hparam z hz).1 (hparam z hz).2.1 (hparam z hz).2.2)
    (by
      filter_upwards [hpos] with ω hω
      intro z _
      exact hasFDerivAt_chargeKernel s₀ sL _ _ hω z)).1

/-- Factoring the deterministic exponential out of the charge expectation. -/
theorem integral_gaussian_charge_factor {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (L : Ω → Fin N → ℝ) (A : Ω → ℝ)
    (c : (Fin N → ℂ) → ℂ) (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ) (z : Fin N → ℂ) :
    (∫ ω, exp (c z + ∑ i, z i * L ω i) * A ω ^ (-(s₀ + sL z)) ∂P) =
      exp (c z) * ∫ ω, chargeKernel s₀ sL (L ω) (A ω) z ∂P := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    simp [chargeKernel, exp_add, mul_assoc]

/-- Proof of `DOZZ.differentiableOn_gaussian_charge_moment`: the Gaussian charge moment, allowing
correlation with the positive mass. -/
theorem differentiableOn_gaussian_charge_moment {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set (Fin N → ℂ)) (hU : IsOpen U)
    (L : Ω → Fin N → ℝ) (hL : ProbabilityTheory.HasGaussianLaw L P)
    (A : Ω → ℝ) (hA : AEMeasurable A P) (hpos : ∀ᵐ ω ∂P, 0 < A ω)
    (pstar : ℝ) (hpstar : 0 < pstar)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (A · ^ (-q)) P)
    (hmom : ∀ p : ℝ, 0 ≤ p → p < pstar → Integrable (A · ^ p) P)
    (c : (Fin N → ℂ) → ℂ) (hc : DifferentiableOn ℂ c U)
    (s₀ : ℂ) (sL : (Fin N → ℂ) →L[ℂ] ℂ) :
    (∀ z ∈ {z ∈ U | -(s₀ + sL z).re < pstar},
      Integrable (fun ω => Complex.exp (c z + ∑ i, z i * L ω i) *
        A ω ^ (-(s₀ + sL z))) P) ∧
    DifferentiableOn ℂ
      (fun z => ∫ ω, Complex.exp (c z + ∑ i, z i * L ω i) *
        A ω ^ (-(s₀ + sL z)) ∂P)
      {z ∈ U | -(s₀ + sL z).re < pstar} := by
  have hzero := hmom 0 le_rfl hpstar
  constructor
  · intro z hz
    convert (integrable_chargeKernel P L hL A hA hpos pstar hinv hmom s₀ sL z hz.2).const_mul
      (exp (c z)) using 1
    simp [chargeKernel, exp_add, mul_assoc]
  · have differentiableOn_chargeIntegral :
        DifferentiableOn ℂ (fun z => ∫ ω, chargeKernel s₀ sL (L ω) (A ω) z ∂P)
          {z ∈ U | -(s₀ + sL z).re < pstar} := by
      intro a ha
      let t := -(s₀ + sL a).re
      let δ := (pstar - t) / 2
      let u := t - δ
      let v := t + δ
      let K := ‖a‖ + 1
      have hδ : 0 < δ := half_pos (sub_pos.mpr ha.2)
      have huv : u ≤ v := by linarith
      have ht := ha.2
      let W := U ∩ (fun z => -(s₀ + sL z).re) ⁻¹' Ioo u v ∩ (‖·‖) ⁻¹' Iio K
      obtain ⟨R, hR, _, hsub⟩ := exists_closed_polydisc_subset_open W ((hU.inter (isOpen_Ioo.preimage (by fun_prop))).inter
        (isOpen_Iio.preimage continuous_norm)) a ⟨⟨ha.1, by grind⟩,
        by change ‖a‖ < K; linarith⟩
      refine ((differentiableOn_chargeIntegral_polydisc P L hL A hA hpos pstar hinv hmom s₀ sL
        a R hR K u v (by positivity) huv ?_
        (fun z hz => ⟨(hsub hz).2.le, (hsub hz).1.2.1.le, (hsub hz).1.2.2.le⟩)).differentiableAt ((isOpen_complexPolydisc a R).mem_nhds
        (mem_complexPolydisc_center a R hR))).differentiableWithinAt
      dsimp [v, δ]; linarith
    exact funext (integral_gaussian_charge_factor P L A c s₀ sL) ▸ (hc.mono (fun _ hz => hz.1)).cexp.mul (differentiableOn_chargeIntegral)

end DOZZ.Proofs

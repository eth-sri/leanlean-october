module
public import Glennie.Measurements
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace Glennie.SubmissionR04Intrinsic
noncomputable section
set_option synthInstance.maxSize 4096
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
open ContinuousLinearMap Filter
open scoped ContDiff Topology

/-- Uncurrying and currying cost no coordinate or basis choices. -/
def polar (P : BasedCubic E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    P.form.curryRight.curryLeft

variable (P : BasedCubic E)

theorem polar_apply (x y z : E) : polar P x y z = P.form ![x,y,z] := by
  simp [polar, continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply,
    ContinuousMultilinearMap.curryRight_apply]

theorem cubic_eval (x : E) : cubic P x = polar P x x x := by
  rw [polar_apply, cubic]; congr 1; ext i; fin_cases i <;> rfl

theorem swap (x y z : E) : polar P x y z = polar P y x z := by
  simpa only [polar_apply] using P.swap12 x y z

theorem flip_last (x y z : E) : polar P x y z = polar P x z y := by
  simpa only [polar_apply] using P.swap23 x y z

local notation "T" => traceAt P
local notation "N" => cubic P
local notation "G" => metric P
local notation "D" => ambientMetricD1 P
local notation "Γ" => ambientConnection P

private theorem dN (x : E) : HasFDerivAt N ((3:ℝ) • polar P x x) x := by
  simp only [funext (cubic_eval P)]
  refine (((polar P).hasFDerivAt.clm_apply (hasFDerivAt_id x)).clm_apply
    (hasFDerivAt_id x)).congr_fderiv ?_
  ext y
  simp [swap P y x, flip_last P x y x]
  ring

theorem grad (x y : E) : T x y = 3 * polar P x x y := by
  rw [traceAt, (dN P x).fderiv]; rfl

private theorem dn (x : E) : HasFDerivAt N (T x) x := (dN P x).differentiableAt.hasFDerivAt

private theorem dT (x : E) : HasFDerivAt T ((6:ℝ) • polar P x) x := by
  rw [show T = (fun y => (3:ℝ) • polar P y y) from funext fun y => (dN P y).fderiv]
  refine (((polar P).hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_smul (3:ℝ)).congr_fderiv ?_
  ext y z
  simp [swap P y x]
  ring

theorem raw_eval (e x y : E) : rawPair P e x y = T e x * T e y - 6 * polar P e x y := by
  change T e x * T e y - fderiv ℝ T e x y = _
  rw [(dT P e).fderiv]; rfl

private theorem smooth {x : E} (hx : N x ≠ 0) : ContDiffAt ℝ ⊤ G x := by
  have h : ContDiffAt ℝ ⊤ (fun x => Real.log (N x)) x := by
    apply ContDiffAt.log _ hx
    simp only [funext (cubic_eval P)]
    fun_prop
  exact ((h.fderiv_right (m := ⊤) (by simp)).fderiv_right (by simp)).const_smul (-1/3:ℝ)

variable {P} {x : E}
private theorem metric_eval (hx : N x ≠ 0) (v w : E) :
    G x v w = (-1/3:ℝ) * ((N x)⁻¹ * (6 * polar P x v w - (N x)⁻¹ * T x v * T x w)) := by
  have h : fderiv ℝ (fun y => Real.log (N y)) =ᶠ[𝓝 x] fun y => (N y)⁻¹ • T y :=
    ((dn P x).continuousAt.eventually_ne hx).mono fun y hy => ((dn P y).log hy).fderiv
  have hd := ((hasDerivAt_inv hx).comp_hasFDerivAt x (dn P x)).smul (dT P x)
  rw [metric, (hd.congr_of_eventuallyEq h).fderiv]
  simp; ring

theorem metric_raw (he : N x = 1) (v w : E) : G x v w = rawPair P x v w / 3 := by
  rw [metric_eval (by rw [he]; norm_num : N x ≠ 0), raw_eval, he, inv_one]; ring

private theorem eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → E →L[ℝ] F} {f' : E →L[ℝ] E →L[ℝ] F} (hf : HasFDerivAt f f' x) (v : E) :
    HasFDerivAt (fun y => f y v) (f'.flip v) x :=
  (hf.clm_apply (hasFDerivAt_const v x)).congr_fderiv (by ext; simp)

private theorem metric_jet (hx : N x ≠ 0) (u v w : E) :
    D x u v w = (-1/3:ℝ) * ((N x)⁻¹ * (6 * polar P u v w - (N x)⁻¹ *
      (T x u * (6 * polar P x v w) + T x v * (6 * polar P x u w) + T x w * (6 * polar P x u v)) +
      2 * (N x)⁻¹ ^ 2 * T x u * T x v * T x w)) := by
  have hi := (hasDerivAt_inv hx).comp_hasFDerivAt x (dn P x)
  have h := (hi.mul (((eval (eval (polar P).hasFDerivAt v) w).const_smul (6:ℝ)).sub
    ((hi.mul (eval (dT P x) v)).mul (eval (dT P x) w)))).const_smul (-1/3:ℝ)
  have hd := eval (eval (((smooth P hx).differentiableAt (by simp)).hasFDerivAt) v) w
  have he := hd.unique (h.congr_of_eventuallyEq
    (((dn P x).continuousAt.eventually_ne hx).mono fun _ hy => metric_eval hy v w))
  change ((fderiv ℝ G x).flip v).flip w u = _
  rw [he]; simp [inv_pow]; ring

private theorem koszul (hx : N x ≠ 0) (u v : E) :
    ambientKoszulTensor P x u v = (1/2:ℝ) • D x u v := by
  ext w
  change (1/2:ℝ) * (D x u v w + D x v u w - D x w u v) = (1/2) * D x u v w
  simp only [metric_jet hx, swap P v u, swap P w u, flip_last P]
  ring

private theorem lower (hx : N x ≠ 0) (hi : (G x).IsInvertible) (u v : E) :
    G x (Γ x u v) = (1/2:ℝ) • D x u v :=
  (hi.self_apply_inverse _).trans (koszul hx u v)

/-- Differentiate the *lowered* connection. The fourth derivatives cancel by
Schwarz, so no coordinate formula for the inverse derivative is needed. -/
theorem curvature_eq [CompleteSpace E] (hx : N x ≠ 0) (hi : (G x).IsInvertible) (u v w : E) :
    ambientCurvature P x u v w = -(Γ x u (Γ x v w) - Γ x v (Γ x u w)) := by
  have hg := smooth P hx
  have hd : ContDiffAt ℝ ⊤ D x := hg.fderiv_right (by simp)
  have hh : ∀ᶠ y in 𝓝 x, N y ≠ 0 := (dn P x).continuousAt.eventually_ne hx
  have hΓ (a : E) : DifferentiableAt ℝ (fun y => Γ y a w) x := by
    have hm := (hi.contDiffAt_map_inverse (n := ⊤)).fun_comp x hg
    have hk := (hd.clm_apply (contDiffAt_const (c := a))).clm_apply (contDiffAt_const (c := w))
    refine (hm.clm_apply (hk.const_smul (1/2:ℝ))).differentiableAt (by simp) |>.congr_of_eventuallyEq ?_
    exact hh.mono fun y hy => congrArg _ (koszul hy a w)
  have der (a b : E) : G x (fderiv ℝ (fun y => Γ y b w) x a) + D x a (Γ x b w) =
      (1/2:ℝ) • fderiv ℝ D x a b w := by
    have h₁ := ((hg.differentiableAt (by simp)).hasFDerivAt).clm_apply (hΓ b).hasFDerivAt
    have h₂ := (eval (eval ((hd.differentiableAt (by simp)).hasFDerivAt) b) w).const_smul (1/2:ℝ)
    have hc := h₁.unique (h₂.congr_of_eventuallyEq
      ((hh.and (hg.continuousAt.eventually hi.eventually_nhds)).mono fun _ h => lower h.1 h.2 b w))
    exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L a) hc
  have sym : fderiv ℝ D x u v = fderiv ℝ D x v u := (hg.isSymmSndFDerivAt le_top).eq u v
  have h := der u v
  rw [sym, ← der v u] at h
  apply hi.injective
  unfold ambientCurvature ambientCovariantDerivative
  simp only [fderiv_const_apply, zero_apply,
    zero_add, map_sub, map_add, map_neg, lower hx hi]
  linear_combination (norm := module) h

theorem pos_inv [FiniteDimensional ℝ E] {M : E →L[ℝ] E →L[ℝ] ℝ}
    (hp : ∀ y : E, y ≠ 0 → 0 < M y y) : M.IsInvertible := by
  let B : LinearMap.BilinForm ℝ E := (coeLM ℝ).comp M.toLinearMap
  have hb : B.Nondegenerate := by
    constructor <;> intro y h <;> by_contra hn <;> exact (hp y hn).ne' (h y)
  exact ⟨((B.toDual hb).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv, rfl⟩

variable {e : E} (he : cubic P e = 1)

include he in
theorem trace_base : T e e = 3 := by rw [grad, ← cubic_eval, he, mul_one]

include he in
theorem raw_unit (w : E) : rawPair P e e w = T e w := by
  rw [raw_eval, trace_base he, grad]; ring

variable [FiniteDimensional ℝ E] (hp : ∀ y, y ≠ 0 → 0 < metric P e y y)
include he hp

theorem product_lower (u v w : E) :
    rawPair P e (product P e u v) w = 3 * polar P u v w +
      (T e u * rawPair P e v w + T e v * rawPair P e u w -
        (T e u * T e v - rawPair P e u v) * T e w) / 2 := by
  have hi : (rawPair P e).IsInvertible := pos_inv fun y hy => by
    have h := hp y hy
    rw [metric_raw he] at h; linarith
  have ha (z) : rawPair P e (adjoint P e z) = T z := hi.self_apply_inverse _
  simp only [product, map_smul, map_sub, map_add, smul_apply, add_apply, sub_apply, smul_eq_mul,
    ha, raw_unit he]
  simp only [grad, map_add, add_apply, swap P v u]
  ring

theorem connection (u v : E) : Γ e u v = -product P e u v := by
  have h : N e ≠ 0 := by rw [he]; norm_num
  apply (pos_inv hp).injective
  ext w
  rw [lower h (pos_inv hp), smul_apply, smul_eq_mul, metric_jet h, he, map_neg, neg_apply,
    metric_raw he, product_lower he hp]
  simp only [raw_eval, inv_one]; ring

end
end Glennie.SubmissionR04Intrinsic

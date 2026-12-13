module

public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Order.Compact

@[expose] public section

open scoped BigOperators ContDiff Topology
open Filter

namespace AlbertGeometry.Cubic
noncomputable section

abbrev TrilinearForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ

structure SymmetricTrilinearForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  form : TrilinearForm E
  swap12 : ∀ x y z : E, form ![x, y, z] = form ![y, x, z]
  swap23 : ∀ x y z : E, form ![x, y, z] = form ![x, z, y]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

def diagonalCubic (P : TrilinearForm E) (x : E) : ℝ := P (fun _ : Fin 3 => x)

def diagonalEmbedding : E →L[ℝ] (Fin 3 → E) :=
  ContinuousLinearMap.pi fun _ : Fin 3 => ContinuousLinearMap.id ℝ E

theorem hasFDerivAt_diagonalCubic (P : TrilinearForm E) (x : E) :
    HasFDerivAt (diagonalCubic P)
      ((P.linearDeriv (fun _ : Fin 3 => x)).comp (diagonalEmbedding (E := E))) x :=
  (P.hasFDerivAt (diagonalEmbedding (E := E) x)).comp x (diagonalEmbedding (E := E)).hasFDerivAt

theorem differentiable_diagonalCubic (P : TrilinearForm E) : Differentiable ℝ (diagonalCubic P) :=
  fun x => (hasFDerivAt_diagonalCubic P x).differentiableAt

theorem contDiff_diagonalCubic (P : TrilinearForm E) (n : ℕ∞ω) : ContDiff ℝ n (diagonalCubic P) :=
  P.contDiff.comp (diagonalEmbedding (E := E)).contDiff

theorem fderiv_diagonalCubic_apply (P : TrilinearForm E) (x y : E) :
    fderiv ℝ (diagonalCubic P) x y = ∑ i : Fin 3, P (Function.update (fun _ : Fin 3 => x) i y) := by
  rw [(hasFDerivAt_diagonalCubic P x).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
    diagonalEmbedding, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]

theorem fderiv_diagonalCubic_radial (P : TrilinearForm E) (x : E) :
    fderiv ℝ (diagonalCubic P) x x = 3 * diagonalCubic P x := by
  rw [fderiv_diagonalCubic_apply]
  simp only [Function.update_eq_self, Fin.sum_univ_three, diagonalCubic]; ring

theorem fderiv_diagonalCubic_at_one (P : TrilinearForm E) (e : E) (he : diagonalCubic P e = 1) :
    fderiv ℝ (diagonalCubic P) e e = 3 := by
  rw [fderiv_diagonalCubic_radial, he]; ring

theorem fderiv_diagonalCubic_apply_symmetric (P : SymmetricTrilinearForm E) (x y : E) :
    fderiv ℝ (diagonalCubic P.form) x y = 3 * P.form ![x, x, y] := by
  have h0 : Function.update (fun _ : Fin 3 => x) 0 y = ![y, x, x] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update (fun _ : Fin 3 => x) 1 y = ![x, y, x] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update (fun _ : Fin 3 => x) 2 y = ![x, x, y] := by ext i; fin_cases i <;> rfl
  rw [fderiv_diagonalCubic_apply, Fin.sum_univ_three, h0, h1, h2, P.swap12 y x x, P.swap23 x y x]
  ring

def rightCurried (P : SymmetricTrilinearForm E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) (E →L[ℝ] ℝ) := P.form.curryRight

@[simp] theorem rightCurried_apply (P : SymmetricTrilinearForm E) (x y z : E) :
    rightCurried P ![x, y] z = P.form ![x, y, z] := by
  change P.form (Fin.snoc ![x, y] z) = P.form ![x, y, z]
  congr 1; ext i; fin_cases i <;> simp

def fullyCurried (P : SymmetricTrilinearForm E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (((continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).toContinuousLinearEquiv).toContinuousLinearMap).comp
    (rightCurried P).curryLeft

@[simp] theorem fullyCurried_apply (P : SymmetricTrilinearForm E) (x u v : E) :
    fullyCurried P x u v = P.form ![x, u, v] := by
  change continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ) ((rightCurried P).curryLeft x) u v = _
  rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
  have h : Fin.cons x (Fin.snoc (0 : Fin 0 → E) u) = ![x, u] := by ext i; fin_cases i <;> simp
  rw [h, rightCurried_apply]

def diagonalEmbeddingTwo : E →L[ℝ] (Fin 2 → E) :=
  ContinuousLinearMap.pi fun _ : Fin 2 => ContinuousLinearMap.id ℝ E

theorem fderiv_diagonalCubic_eq_curried (P : SymmetricTrilinearForm E) (x : E) :
    fderiv ℝ (diagonalCubic P.form) x = (3 : ℝ) • rightCurried P (fun _ : Fin 2 => x) := by
  ext y
  rw [fderiv_diagonalCubic_apply_symmetric]
  have h2 : (fun _ : Fin 2 => x) = ![x, x] := by ext i; fin_cases i <;> rfl
  simp only [smul_apply, smul_eq_mul, h2, rightCurried_apply]

def cubicHessian (P : SymmetricTrilinearForm E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun z : E => fderiv ℝ (diagonalCubic P.form) z) x

theorem hasFDerivAt_fderiv_diagonalCubic (P : SymmetricTrilinearForm E) (x : E) :
    HasFDerivAt (fun z : E => fderiv ℝ (diagonalCubic P.form) z)
      ((3 : ℝ) • ((rightCurried P).linearDeriv (fun _ : Fin 2 => x)).comp (diagonalEmbeddingTwo (E := E))) x := by
  simp only [fderiv_diagonalCubic_eq_curried]
  exact (((rightCurried P).hasFDerivAt (diagonalEmbeddingTwo (E := E) x)).comp x
    (diagonalEmbeddingTwo (E := E)).hasFDerivAt).const_smul (3 : ℝ)

theorem hasFDerivAt_fderiv_diagonalCubic_actual (P : SymmetricTrilinearForm E) (x : E) :
    HasFDerivAt (fun z : E => fderiv ℝ (diagonalCubic P.form) z) (cubicHessian P x) x :=
  (hasFDerivAt_fderiv_diagonalCubic P x).congr_fderiv (hasFDerivAt_fderiv_diagonalCubic P x).fderiv.symm

theorem cubicHessian_apply (P : SymmetricTrilinearForm E) (x u v : E) :
    cubicHessian P x u v = 6 * P.form ![x, u, v] := by
  have h0 : Function.update (fun _ : Fin 2 => x) 0 u = ![u, x] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update (fun _ : Fin 2 => x) 1 u = ![x, u] := by ext i; fin_cases i <;> rfl
  rw [cubicHessian, (hasFDerivAt_fderiv_diagonalCubic P x).fderiv]
  change 3 * (((rightCurried P).linearDeriv (fun _ : Fin 2 => x) (fun _ : Fin 2 => u)) v) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply, Fin.sum_univ_two, h0, h1]
  simp only [add_apply, rightCurried_apply, P.swap12 u x v]; ring

theorem cubicHessian_eq_fullyCurried (P : SymmetricTrilinearForm E) (x : E) :
    cubicHessian P x = ((6 : ℝ) • fullyCurried P) x := by
  ext u v; simp only [cubicHessian_apply, smul_apply, smul_eq_mul, fullyCurried_apply]

theorem hasFDerivAt_cubicHessian (P : SymmetricTrilinearForm E) (x : E) :
    HasFDerivAt (cubicHessian P) ((6 : ℝ) • fullyCurried P) x :=
  (((6 : ℝ) • fullyCurried P).hasFDerivAt (x := x)).congr_of_eventuallyEq
    (Eventually.of_forall (cubicHessian_eq_fullyCurried P))

theorem cubicHessian_symm (P : SymmetricTrilinearForm E) (x u v : E) :
    cubicHessian P x u v = cubicHessian P x v u := by
  rw [cubicHessian_apply, cubicHessian_apply, P.swap23]

theorem cubicHessian_radial (P : SymmetricTrilinearForm E) (x u : E) :
    cubicHessian P x x u = 2 * fderiv ℝ (diagonalCubic P.form) x u := by
  rw [cubicHessian_apply, fderiv_diagonalCubic_apply_symmetric]; ring

def logCubic (P : SymmetricTrilinearForm E) (x : E) : ℝ := Real.log (diagonalCubic P.form x)

theorem eventually_positive (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) : ∀ᶠ z in 𝓝 x, 0 < diagonalCubic P.form z :=
  (isOpen_lt continuous_const (differentiable_diagonalCubic P.form).continuous).mem_nhds hx

theorem hasFDerivAt_logCubic (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) :
    HasFDerivAt (logCubic P) ((diagonalCubic P.form x)⁻¹ • fderiv ℝ (diagonalCubic P.form) x) x :=
  ((differentiable_diagonalCubic P.form x).hasFDerivAt).log (ne_of_gt hx)

theorem hasFDerivAt_inverseCubic (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) :
    HasFDerivAt (fun z : E => (diagonalCubic P.form z)⁻¹)
      ((-(diagonalCubic P.form x ^ 2)⁻¹) • fderiv ℝ (diagonalCubic P.form) x) x :=
  (hasDerivAt_inv (ne_of_gt hx)).comp_hasFDerivAt x (differentiable_diagonalCubic P.form x).hasFDerivAt

def logHessian (P : SymmetricTrilinearForm E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun z : E => fderiv ℝ (logCubic P) z) x

def logHessianForm (P : SymmetricTrilinearForm E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (-1 / 3 : ℝ) • logHessian P x

theorem hasFDerivAt_fderiv_logCubic (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) :
    HasFDerivAt (fun z : E => fderiv ℝ (logCubic P) z)
      ((diagonalCubic P.form x)⁻¹ • cubicHessian P x +
        ((-(diagonalCubic P.form x ^ 2)⁻¹) • fderiv ℝ (diagonalCubic P.form) x).smulRight
          (fderiv ℝ (diagonalCubic P.form) x)) x :=
  ((hasFDerivAt_inverseCubic P hx).smul (hasFDerivAt_fderiv_diagonalCubic_actual P x)).congr_of_eventuallyEq
    ((eventually_positive P hx).mono fun _ hz => (hasFDerivAt_logCubic P hz).fderiv)

theorem logHessianForm_apply (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) (u v : E) :
    logHessianForm P x u v = -cubicHessian P x u v / (3 * diagonalCubic P.form x) +
      fderiv ℝ (diagonalCubic P.form) x u * fderiv ℝ (diagonalCubic P.form) x v /
        (3 * diagonalCubic P.form x ^ 2) := by
  simp only [logHessianForm, logHessian, (hasFDerivAt_fderiv_logCubic P hx).fderiv,
    smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem logHessianForm_symm (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) (u v : E) :
    logHessianForm P x u v = logHessianForm P x v u := by
  rw [logHessianForm_apply P hx, logHessianForm_apply P hx, cubicHessian_symm]; ring

theorem logHessianForm_radial_at_one (P : SymmetricTrilinearForm E) (e u : E)
    (he : diagonalCubic P.form e = 1) :
    logHessianForm P e e u = fderiv ℝ (diagonalCubic P.form) e u / 3 := by
  rw [logHessianForm_apply P (by rw [he]; norm_num), he, cubicHessian_radial,
    fderiv_diagonalCubic_at_one P.form e he]; ring

theorem contDiffAt_actual_metric (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) : ContDiffAt ℝ ⊤ (logHessianForm P) x := by
  have h1 : ContDiffAt ℝ ⊤ (fderiv ℝ (logCubic P)) x :=
    ((contDiff_diagonalCubic P.form ⊤).contDiffAt.log (ne_of_gt hx)).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ⊤ (logHessian P) x := h1.fderiv_right (by simp)
  exact h2.const_smul (-1 / 3 : ℝ)

theorem exists_positive_definite_logHessian_neighborhood [FiniteDimensional ℝ E]
    (P : SymmetricTrilinearForm E) (e : E) (hN : 0 < diagonalCubic P.form e)
    (hpos : ∀ u : E, u ≠ 0 → 0 < logHessianForm P e u u) :
    ∃ U : Set E, IsOpen U ∧ e ∈ U ∧ ∀ x ∈ U,
      0 < diagonalCubic P.form x ∧
      (∀ u v : E, logHessianForm P x u v = logHessianForm P x v u) ∧
      ∀ u : E, u ≠ 0 → 0 < logHessianForm P x u u := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨c, hc, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    ((logHessianForm P e).continuous.clm_apply continuous_id).continuousOn fun u hu =>
      hpos u fun h0 => by simp [h0] at hu
  have hbase (u : E) : c * ‖u‖ ^ 2 ≤ logHessianForm P e u u := by
    by_cases hu : u = 0
    · simp [hu]
    · have hm := hmin (NormedSpace.normalize u) (by simp [NormedSpace.norm_normalize hu])
      simp only [id_eq] at hm
      have heq : logHessianForm P e u u = ‖u‖ ^ 2 * logHessianForm P e (NormedSpace.normalize u) (NormedSpace.normalize u) := by
        conv_lhs => rw [← NormedSpace.norm_smul_normalize u]
        simp only [map_smul, smul_apply, smul_eq_mul]; ring
      rw [heq]; nlinarith [sq_nonneg ‖u‖]
  have hcont : ContinuousAt (fun x : E => ‖logHessianForm P x - logHessianForm P e‖) e :=
    (((contDiffAt_actual_metric P hN).continuousAt).sub continuousAt_const).norm
  have hnear : ∀ᶠ x in 𝓝 e, ‖logHessianForm P x - logHessianForm P e‖ < c / 2 :=
    hcont.eventually_lt continuousAt_const (by rw [sub_self, norm_zero]; exact half_pos hc)
  obtain ⟨U, hU, hOpen, heU⟩ := eventually_nhds_iff.mp ((eventually_positive P hN).and hnear)
  refine ⟨U, hOpen, heU, fun x hx => ⟨(hU x hx).1, logHessianForm_symm P (hU x hx).1, fun u hu => ?_⟩⟩
  have hnorm : |logHessianForm P x u u - logHessianForm P e u u| ≤
      ‖logHessianForm P x - logHessianForm P e‖ * ‖u‖ * ‖u‖ := by
    simpa only [sub_apply, Real.norm_eq_abs] using
      (logHessianForm P x - logHessianForm P e).le_opNorm₂ u u
  have hupos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  nlinarith [(abs_le.mp hnorm).1, hbase u, (hU x hx).2]

theorem eval_const_hasFDerivAt
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y →L[ℝ] Z} {f' : X →L[ℝ] Y →L[ℝ] Z} {x : X}
    (hf : HasFDerivAt f f' x) (u : Y) :
    HasFDerivAt (fun y => f y u) (f'.flip u) x :=
  (hf.clm_apply (hasFDerivAt_const u x)).congr_fderiv (by ext w; simp)

def normTrace (P : SymmetricTrilinearForm E) (e : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (diagonalCubic P.form) e

def rawTraceForm (P : SymmetricTrilinearForm E) (e : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (normTrace P e).smulRight (normTrace P e) - cubicHessian P e

@[simp] theorem rawTraceForm_apply (P : SymmetricTrilinearForm E) (e u v : E) :
    rawTraceForm P e u v = normTrace P e u * normTrace P e v - cubicHessian P e u v := by
  simp [rawTraceForm, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

theorem rawTraceForm_eq_three_logMetric (P : SymmetricTrilinearForm E) (e : E)
    (he : diagonalCubic P.form e = 1) (u v : E) :
    rawTraceForm P e u v = 3 * logHessianForm P e u v := by
  rw [rawTraceForm_apply, logHessianForm_apply P (by rw [he]; norm_num), he]; simp only [normTrace]; ring

def rawBilinearForm (P : SymmetricTrilinearForm E) (e : E) : LinearMap.BilinForm ℝ E where
  toFun x := (rawTraceForm P e x).toLinearMap
  map_add' x y := by ext z; simp
  map_smul' t x := by ext z; simp

theorem rawBilinearForm_nondegenerate [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E) (e : E)
    (he : diagonalCubic P.form e = 1) (hpos : ∀ x : E, x ≠ 0 → 0 < logHessianForm P e x x) :
    (rawBilinearForm P e).Nondegenerate := by
  have h1 : ∀ x : E, rawTraceForm P e x x = 0 → x = 0 := fun x hx => by
    by_contra hne; rw [rawTraceForm_eq_three_logMetric P e he] at hx; linarith [hpos x hne]
  exact ⟨fun x hx => h1 x (hx x), fun x hx => h1 x (hx x)⟩

def intrinsicAdjoint [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E) (e : E)
    (hB : (rawBilinearForm P e).Nondegenerate) (x : E) : E :=
  ((rawBilinearForm P e).toDual hB).symm (fderiv ℝ (diagonalCubic P.form) x).toLinearMap

theorem intrinsicAdjoint_pairing [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E) (e : E)
    (hB : (rawBilinearForm P e).Nondegenerate) (x y : E) :
    rawTraceForm P e (intrinsicAdjoint P e hB x) y = fderiv ℝ (diagonalCubic P.form) x y := by
  change rawBilinearForm P e (((rawBilinearForm P e).toDual hB).symm _) y = _
  exact LinearMap.BilinForm.apply_toDual_symm_apply _ y

theorem intrinsicAdjoint_unique [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E) (e : E)
    (hB : (rawBilinearForm P e).Nondegenerate) (x z : E)
    (hz : ∀ y : E, rawTraceForm P e z y = fderiv ℝ (diagonalCubic P.form) x y) :
    z = intrinsicAdjoint P e hB x :=
  ((rawBilinearForm P e).toDual hB).injective <| by ext y; exact (hz y).trans (intrinsicAdjoint_pairing P e hB x y).symm

def intrinsicCross [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E) (e : E)
    (hB : (rawBilinearForm P e).Nondegenerate) (x y : E) : E :=
  intrinsicAdjoint P e hB (x + y) - intrinsicAdjoint P e hB x - intrinsicAdjoint P e hB y

def intrinsicS (P : SymmetricTrilinearForm E) (e x y : E) : ℝ :=
  normTrace P e x * normTrace P e y - rawTraceForm P e x y

def intrinsicProduct [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E) (e : E)
    (hB : (rawBilinearForm P e).Nondegenerate) (x y : E) : E :=
  (1 / 2 : ℝ) • (intrinsicCross P e hB x y + normTrace P e x • y +
    normTrace P e y • x - intrinsicS P e x y • e)

/-! ### Ambient Levi-Civita connection and curvature -/

def ambientMetricD1 (P : SymmetricTrilinearForm E) (x : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (logHessianForm P) x

def ambientKoszulTensor (P : SymmetricTrilinearForm E) (x : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (ambientMetricD1 P x + (ambientMetricD1 P x).flip -
    ((((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv).toContinuousLinearMap :
      (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ).comp (ambientMetricD1 P x).flip))

def ambientGamma (P : SymmetricTrilinearForm E) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) (logHessianForm P x).inverse).comp
    (ambientKoszulTensor P x)

def ambientCovariantDerivative (P : SymmetricTrilinearForm E) (u : E) (Y : E → E) (x : E) : E :=
  fderiv ℝ Y x u + ambientGamma P x u (Y x)

def ambientCurvature (P : SymmetricTrilinearForm E) (x u v w : E) : E :=
  ambientCovariantDerivative P u (ambientCovariantDerivative P v (fun _ : E => w)) x -
    ambientCovariantDerivative P v (ambientCovariantDerivative P u (fun _ : E => w)) x

theorem hasFDerivAt_actual_metric (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) :
    HasFDerivAt (logHessianForm P) (ambientMetricD1 P x) x :=
  ((contDiffAt_actual_metric P hx).differentiableAt (by simp)).hasFDerivAt

theorem ambientMetricD1_swap12 (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) (u v w : E) :
    ambientMetricD1 P x u v w = ambientMetricD1 P x v u w := by
  have hd : ContDiffAt ℝ ⊤ (fderiv ℝ (logCubic P)) x :=
    ((contDiff_diagonalCubic P.form ⊤).contDiffAt.log (ne_of_gt hx)).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ⊤ (logHessian P) x := hd.fderiv_right (by simp)
  have hh := (h2.differentiableAt (by simp)).hasFDerivAt.const_smul (-1 / 3 : ℝ)
  have hs := congrArg (fun L : E →L[ℝ] ℝ => L w) ((hd.isSymmSndFDerivAt le_top).eq u v)
  have hm : fderiv ℝ (logHessianForm P) x = (-1 / 3 : ℝ) • fderiv ℝ (logHessian P) x := hh.fderiv
  change fderiv ℝ (logHessianForm P) x u v w = fderiv ℝ (logHessianForm P) x v u w
  rw [hm]; simp only [smul_apply, smul_eq_mul]
  exact congrArg (fun r : ℝ => (-1 / 3 : ℝ) * r) hs

theorem ambientMetricD1_swap23 (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) (u v w : E) :
    ambientMetricD1 P x u v w = ambientMetricD1 P x u w v := by
  have hG := hasFDerivAt_actual_metric P hx
  have h1 := eval_const_hasFDerivAt (eval_const_hasFDerivAt hG v) w
  have h2 := eval_const_hasFDerivAt (eval_const_hasFDerivAt hG w) v
  have hc : (fun y => logHessianForm P y v w) =ᶠ[𝓝 x] (fun y => logHessianForm P y w v) :=
    (eventually_positive P hx).mono fun _ hy => logHessianForm_symm P hy v w
  simpa only [ContinuousLinearMap.flip_apply] using
    congrArg (fun L : E →L[ℝ] ℝ => L u) (h1.unique (h2.congr_of_eventuallyEq hc))

theorem ambientKoszulTensor_eq_half (P : SymmetricTrilinearForm E) {x : E}
    (hx : 0 < diagonalCubic P.form x) :
    ambientKoszulTensor P x = (1 / 2 : ℝ) • ambientMetricD1 P x := by
  ext u v w
  have happly : ambientKoszulTensor P x u v w =
      (ambientMetricD1 P x u v w + ambientMetricD1 P x v u w - ambientMetricD1 P x w u v) / 2 := by
    have hf : ((((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv).toContinuousLinearMap :
        (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ).comp (ambientMetricD1 P x).flip) u v w =
        ambientMetricD1 P x w u v := rfl
    simp only [ambientKoszulTensor, smul_apply, add_apply, sub_apply, hf,
      ContinuousLinearMap.flip_apply, smul_eq_mul]; ring
  rw [happly, ambientMetricD1_swap12 P hx v u w, ambientMetricD1_swap12 P hx w u v,
    ambientMetricD1_swap23 P hx u w v]
  simp only [smul_apply, smul_eq_mul]; ring

theorem actual_metric_dual_injective (P : SymmetricTrilinearForm E) (x : E)
    (hp : ∀ u : E, u ≠ 0 → 0 < logHessianForm P x u u) :
    Function.Injective (logHessianForm P x) := fun u v huv => by
  by_contra hne
  have h0 : logHessianForm P x (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h0' : logHessianForm P x (u - v) (u - v) = 0 := by rw [h0]; rfl
  linarith [hp (u - v) (sub_ne_zero.mpr hne)]

theorem actual_metric_dual_isInvertible [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E) (x : E)
    (hp : ∀ u : E, u ≠ 0 → 0 < logHessianForm P x u u) :
    (logHessianForm P x).IsInvertible := by
  let d : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let _ : FiniteDimensional ℝ (E →L[ℝ] ℝ) := d.finiteDimensional
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans d.finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (logHessianForm P x).toLinearMap
    (actual_metric_dual_injective P x hp) hdim).toContinuousLinearEquiv, rfl⟩

theorem ambientGamma_koszul [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E) (x : E)
    (hp : ∀ u : E, u ≠ 0 → 0 < logHessianForm P x u u) (u v w : E) :
    logHessianForm P x (ambientGamma P x u v) w = ambientKoszulTensor P x u v w :=
  congrArg (fun L : E →L[ℝ] ℝ => L w)
    ((actual_metric_dual_isInvertible P x hp).self_apply_inverse (ambientKoszulTensor P x u v))

theorem ambientMetricD1_at_one (P : SymmetricTrilinearForm E) (e : E)
    (he : diagonalCubic P.form e = 1) (u v w : E) :
    ambientMetricD1 P e u v w = (-1 / 3 : ℝ) *
      (6 * P.form ![u, v, w] - normTrace P e u * cubicHessian P e v w -
        cubicHessian P e u v * normTrace P e w - normTrace P e v * cubicHessian P e u w +
        2 * normTrace P e u * normTrace P e v * normTrace P e w) := by
  have hN : 0 < diagonalCubic P.form e := by rw [he]; norm_num
  have hG := eval_const_hasFDerivAt (eval_const_hasFDerivAt (hasFDerivAt_actual_metric P hN) v) w
  have hH := eval_const_hasFDerivAt (eval_const_hasFDerivAt (hasFDerivAt_cubicHessian P e) v) w
  have hV := eval_const_hasFDerivAt (hasFDerivAt_fderiv_diagonalCubic_actual P e) v
  have hW := eval_const_hasFDerivAt (hasFDerivAt_fderiv_diagonalCubic_actual P e) w
  have hR := hasFDerivAt_inverseCubic P hN
  have hs := ((hH.mul hR).const_smul (-1 / 3 : ℝ)).add ((((hV.mul hW).mul hR).mul hR).const_smul (1 / 3 : ℝ))
  have hc : (fun y => logHessianForm P y v w) =ᶠ[𝓝 e]
      (fun y => (-1 / 3 : ℝ) * (cubicHessian P y v w * (diagonalCubic P.form y)⁻¹) +
        (1 / 3 : ℝ) * (fderiv ℝ (diagonalCubic P.form) y v * fderiv ℝ (diagonalCubic P.form) y w *
          (diagonalCubic P.form y)⁻¹ * (diagonalCubic P.form y)⁻¹)) :=
    (eventually_positive P hN).mono fun y hy => by
      change logHessianForm P y v w = _; rw [logHessianForm_apply P hy]
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hd := congrArg (fun L : E →L[ℝ] ℝ => L u) (hG.unique (hs.congr_of_eventuallyEq hc))
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, fullyCurried_apply,
    smul_eq_mul, Pi.mul_apply, he, one_pow, inv_one, normTrace] at hd ⊢
  rw [hd]; ring

theorem ambientGamma_at_one_eq_neg_product [FiniteDimensional ℝ E] (P : SymmetricTrilinearForm E)
    (e : E) (he : diagonalCubic P.form e = 1)
    (hp : ∀ u : E, u ≠ 0 → 0 < logHessianForm P e u u) (u v : E) :
    ambientGamma P e u v =
      -intrinsicProduct P e (rawBilinearForm_nondegenerate P e he hp) u v := by
  let hB := rawBilinearForm_nondegenerate P e he hp
  have hN : 0 < diagonalCubic P.form e := by rw [he]; norm_num
  apply actual_metric_dual_injective P e hp; ext w
  rw [ambientGamma_koszul P e hp, ambientKoszulTensor_eq_half P hN]
  have hcross : rawTraceForm P e (intrinsicCross P e hB u v) w = 6 * P.form ![u, v, w] := by
    simp only [intrinsicCross, map_sub, sub_apply, intrinsicAdjoint_pairing,
      fderiv_diagonalCubic_apply_symmetric]
    have hadd : P.form ![u + v, u + v, w] = P.form ![u, u, w] + P.form ![u, v, w] +
        P.form ![v, u, w] + P.form ![v, v, w] := by
      simp only [← fullyCurried_apply, map_add, add_apply]; ring
    rw [hadd, P.swap12 v u w]; ring
  have hunit : rawTraceForm P e e w = normTrace P e w := by
    rw [rawTraceForm_eq_three_logMetric P e he, logHessianForm_radial_at_one P e w he]
    unfold normTrace; ring
  have hprod : rawTraceForm P e (intrinsicProduct P e hB u v) w =
      3 * P.form ![u, v, w] + (normTrace P e u * rawTraceForm P e v w +
        normTrace P e v * rawTraceForm P e u w - intrinsicS P e u v * normTrace P e w) / 2 := by
    simp only [intrinsicProduct, map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply,
      smul_eq_mul, hcross, hunit]; ring
  have hg := rawTraceForm_eq_three_logMetric P e he (intrinsicProduct P e hB u v) w
  rw [hprod] at hg
  simp only [intrinsicS, rawTraceForm_apply] at hg
  simp only [smul_apply, map_neg, neg_apply, smul_eq_mul, ambientMetricD1_at_one P e he]
  linarith

theorem ambientCurvature_at_one_eq_neg_product_commutator [CompleteSpace E] [FiniteDimensional ℝ E]
    (P : SymmetricTrilinearForm E) (e : E) (he : diagonalCubic P.form e = 1)
    (hp : ∀ u : E, u ≠ 0 → 0 < logHessianForm P e u u) (u v w : E) :
    ambientCurvature P e u v w =
      -(intrinsicProduct P e (rawBilinearForm_nondegenerate P e he hp) u
          (intrinsicProduct P e (rawBilinearForm_nondegenerate P e he hp) v w) -
        intrinsicProduct P e (rawBilinearForm_nondegenerate P e he hp) v
          (intrinsicProduct P e (rawBilinearForm_nondegenerate P e he hp) u w)) := by
  have hN : 0 < diagonalCubic P.form e := by rw [he]; norm_num
  have hΓcd : ContDiffAt ℝ ⊤ (ambientGamma P) e := by
    have hG := contDiffAt_actual_metric P hN
    have hi : ContDiffAt ℝ ⊤ (fun y => (logHessianForm P y).inverse) e :=
      ((actual_metric_dual_isInvertible P e hp).contDiffAt_map_inverse (n := ⊤)).fun_comp e hG
    have hDG : ContDiffAt ℝ ⊤ (ambientMetricD1 P) e := hG.fderiv_right (by simp)
    have hK : ContDiffAt ℝ ⊤ (ambientKoszulTensor P) e :=
      (hDG.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
        ((eventually_positive P hN).mono fun _ hy => ambientKoszulTensor_eq_half P hy)
    have hleft : ContDiffAt ℝ ⊤ (fun y => ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (logHessianForm P y).inverse) e :=
      (ContinuousLinearMap.contDiff (n := ⊤) (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E)).contDiffAt.fun_comp e hi
    exact hleft.clm_comp hK
  have hΓ : HasFDerivAt (ambientGamma P) (fderiv ℝ (ambientGamma P) e) e :=
    (hΓcd.differentiableAt (by simp)).hasFDerivAt
  have hcurv : ambientCurvature P e u v w =
      fderiv ℝ (ambientGamma P) e u v w - fderiv ℝ (ambientGamma P) e v u w +
        ambientGamma P e u (ambientGamma P e v w) - ambientGamma P e v (ambientGamma P e u w) := by
    have hconst (a : E) : ambientCovariantDerivative P a (fun _ : E => w) = fun y => ambientGamma P y a w :=
      funext fun y => by simp [ambientCovariantDerivative]
    have hv := eval_const_hasFDerivAt (eval_const_hasFDerivAt hΓ v) w
    have hu := eval_const_hasFDerivAt (eval_const_hasFDerivAt hΓ u) w
    rw [ambientCurvature, hconst v, hconst u]
    simp only [ambientCovariantDerivative, hv.fderiv, hu.fderiv, ContinuousLinearMap.flip_apply]
    abel
  have hDΓ (a b c z : E) :
      logHessianForm P e (fderiv ℝ (ambientGamma P) e a b c) z =
        (1 / 2 : ℝ) * fderiv ℝ (ambientMetricD1 P) e a b c z -
          ambientMetricD1 P e a (ambientGamma P e b c) z := by
    have hD1cd : ContDiffAt ℝ ⊤ (ambientMetricD1 P) e := (contDiffAt_actual_metric P hN).fderiv_right (by simp)
    have hD1 : HasFDerivAt (ambientMetricD1 P) (fderiv ℝ (ambientMetricD1 P) e) e :=
      (hD1cd.differentiableAt (by simp)).hasFDerivAt
    have hpair := eval_const_hasFDerivAt ((hasFDerivAt_actual_metric P hN).clm_apply
      (eval_const_hasFDerivAt (eval_const_hasFDerivAt hΓ b) c)) z
    have hjet := eval_const_hasFDerivAt (eval_const_hasFDerivAt (eval_const_hasFDerivAt hD1 b) c) z
    obtain ⟨U, hU, heU, hgood⟩ := exists_positive_definite_logHessian_neighborhood P e hN hp
    have hc : (fun y => logHessianForm P y (ambientGamma P y b c) z) =ᶠ[𝓝 e]
        (fun y => (1 / 2 : ℝ) * ambientMetricD1 P y b c z) :=
      Filter.mem_of_superset (hU.mem_nhds heU) fun y hy => by
        change logHessianForm P y (ambientGamma P y b c) z = _
        rw [ambientGamma_koszul P y (hgood y hy).2.2, ambientKoszulTensor_eq_half P (hgood y hy).1]
        simp only [smul_apply, smul_eq_mul]
    have hd := congrArg (fun L : E →L[ℝ] ℝ => L a) (hpair.unique ((hjet.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq hc))
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, smul_eq_mul] at hd
    linarith
  have hD1_eq (a b z : E) : ambientMetricD1 P e a b z = 2 * logHessianForm P e (ambientGamma P e a b) z := by
    have h := ambientGamma_koszul P e hp a b z
    rw [ambientKoszulTensor_eq_half P hN] at h
    simp only [smul_apply, smul_eq_mul] at h; linarith
  have hneg : ambientCurvature P e u v w =
      -(ambientGamma P e u (ambientGamma P e v w) - ambientGamma P e v (ambientGamma P e u w)) := by
    apply actual_metric_dual_injective P e hp; ext z
    have hsym : fderiv ℝ (ambientMetricD1 P) e u v w z = fderiv ℝ (ambientMetricD1 P) e v u w z :=
      congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L w z)
        (((contDiffAt_actual_metric P hN).isSymmSndFDerivAt le_top).eq u v)
    rw [hcurv]; simp only [map_sub, map_add, map_neg, sub_apply, add_apply, neg_apply]
    rw [hDΓ u v w z, hDΓ v u w z, hD1_eq u (ambientGamma P e v w) z,
      hD1_eq v (ambientGamma P e u w) z, hsym]; ring
  rw [hneg, ambientGamma_at_one_eq_neg_product P e he hp v w, map_neg,
    ambientGamma_at_one_eq_neg_product P e he hp u, neg_neg,
    ambientGamma_at_one_eq_neg_product P e he hp u w, map_neg,
    ambientGamma_at_one_eq_neg_product P e he hp v, neg_neg]

end
end AlbertGeometry.Cubic

module

public import AlbertGeometry.CubicCalculus
public import AlbertRecognition.CubicFiber
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Module

@[expose] public section

namespace AlbertGeometry.ActualU2NativeGeometry
noncomputable section
open Glennie AlbertRecognition AlbertGeometry.Cubic

def nativeNewtonNorm (x : Albert) : ℝ :=
  (Glennie.trace x ^ 3 - 3 * Glennie.trace x * Glennie.inner x x +
    2 * Glennie.inner x (jordan x x)) / 6

def nativeAdjoint (x : Albert) : Albert :=
  jordan x x - Glennie.trace x • x +
    ((Glennie.trace x ^ 2 - Glennie.inner x x) / 2) • (1 : Albert)

private theorem nativeNewtonNorm_line (x y : Albert) (t : ℝ) :
    nativeNewtonNorm (x + t • y) = nativeNewtonNorm x +
      t * Glennie.inner (nativeAdjoint x) y +
      t ^ 2 * Glennie.inner (nativeAdjoint y) x + t ^ 3 * nativeNewtonNorm y := by
  simp only [nativeNewtonNorm, nativeAdjoint, trace_add, trace_smul,
    jordan_add_left, jordan_add_right, jordan_smul_left, jordan_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_smul_left, inner_smul_right,
    inner_unit_left, jordan_comm y x, inner_comm y x, inner_comm y (jordan x x),
    inner_comm x (jordan y y), inner_jordan_associative x x y, inner_jordan_associative y y x]
  ring

private theorem nativeAdjoint_one : nativeAdjoint (1 : Albert) = 1 := by
  simp only [nativeAdjoint, jordan_unit_left, trace_unit, inner_unit_left]; norm_num

private theorem nativeRecoveredProduct_eq (x y : Albert) :
    (1 / 2 : ℝ) • ((nativeAdjoint (x + y) - nativeAdjoint x - nativeAdjoint y) +
      Glennie.trace x • y + Glennie.trace y • x -
      (Glennie.trace x * Glennie.trace y - Glennie.inner x y) • (1 : Albert)) = jordan x y := by
  simp only [nativeAdjoint, trace_add, jordan_add_left, jordan_add_right,
    inner_add_left, inner_add_right, jordan_comm y x, inner_comm y x]
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

section TangentOps
variable (P : SymmetricTrilinearForm E) (e : E)

def tangentSpace : Submodule ℝ E := (fderiv ℝ (diagonalCubic P.form) e).ker

local notation "W" => tangentSpace P e
local instance : NormedAddCommGroup (W →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (W →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (W →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (W →L[ℝ] W) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup ((W →L[ℝ] ℝ) →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ((W →L[ℝ] ℝ) →L[ℝ] W) := ContinuousLinearMap.toNormedSpace

def tangentMetric : W →L[ℝ] W →L[ℝ] ℝ :=
  (logHessianForm P e).bilinearComp (tangentSpace P e).subtypeL (tangentSpace P e).subtypeL

def tangentRaisedCubic : W →L[ℝ] W →L[ℝ] W :=
  ((ContinuousLinearMap.compL ℝ W (W →L[ℝ] ℝ) W) (tangentMetric P e).inverse).comp
    ((((continuousMultilinearCurryFin1 ℝ W (W →L[ℝ] ℝ)).toContinuousLinearEquiv).toContinuousLinearMap).comp
      ((P.form.compContinuousLinearMap (fun _ : Fin 3 => (tangentSpace P e).subtypeL)).curryRight.curryLeft))

private def frameCubic (F : V ≃ₗ[ℝ] W) : SymmetricCubic where
  form :=
    let f : V →ₗ[ℝ] E := (tangentSpace P e).subtype.comp F.toLinearMap
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => fullyCurried P (f x) (f y) (f z)
              map_add' := fun _ _ => by simp only [map_add]
              map_smul' := fun _ _ => by simp only [map_smul, RingHom.id_apply] }
          map_add' := fun _ _ => by ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_apply]
          map_smul' := fun _ _ => by ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_apply, RingHom.id_apply] }
      map_add' := fun _ _ => by ext y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_apply]
      map_smul' := fun _ _ => by ext y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_apply, RingHom.id_apply] }
  swap12 := fun _ _ _ => by simp only [fullyCurried_apply]; exact P.swap12 _ _ _
  swap23 := fun _ _ _ => by simp only [fullyCurried_apply]; exact P.swap23 _ _ _

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem frameCubic_apply (F : V ≃ₗ[ℝ] W) (x y z : V) :
    (frameCubic P e F).form x y z = P.form ![(F x : E), (F y : E), (F z : E)] :=
  fullyCurried_apply P _ _ _

omit [CompleteSpace E] in
private theorem exists_signed_frame
    (hp : ∀ u : E, u ≠ 0 → 0 < logHessianForm P e u u)
    (F : V ≃ₗ[ℝ] W)
    (hFm : ∀ x y : V, logHessianForm P e (F x : E) (F y : E) = gA x y)
    (hFc : ∀ x y z : V,
      -(tangentMetric P e (F y) (F z)) • (F x) + (tangentMetric P e (F x) (F z)) • (F y) -
        tangentRaisedCubic P e (F x) (tangentRaisedCubic P e (F y) (F z)) +
        tangentRaisedCubic P e (F y) (tangentRaisedCubic P e (F x) (F z)) =
      F (-(gA y z) • x + (gA x z) • y - KA x (KA y z) + KA y (KA x z))) :
    ∃ F1 : V ≃ₗ[ℝ] W,
      (∀ x y : V, logHessianForm P e (F1 x : E) (F1 y : E) = gA x y) ∧
      (∀ x : V, P.form ![(F1 x : E), (F1 x : E), (F1 x : E)] = referenceCubic.form x x x) := by
  have hgW_inj : Function.Injective (tangentMetric P e) := fun u v huv => by
    by_contra hne
    have h0 : tangentMetric P e (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h0' : logHessianForm P e ((u - v : W) : E) ((u - v : W) : E) = 0 := by
      change tangentMetric P e (u - v) (u - v) = 0; rw [h0]; rfl
    linarith [hp ((u - v : W) : E) fun h => hne (sub_eq_zero.mp (Subtype.ext h))]
  have hgW_inv : (tangentMetric P e).IsInvertible := by
    let d : Module.Dual ℝ W ≃ₗ[ℝ] (W →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    let _ : FiniteDimensional ℝ (W →L[ℝ] ℝ) := d.finiteDimensional
    have hdim : Module.finrank ℝ W = Module.finrank ℝ (W →L[ℝ] ℝ) :=
      (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm.trans d.finrank_eq
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (tangentMetric P e).toLinearMap hgW_inj hdim).toContinuousLinearEquiv, rfl⟩
  have hKW_pair (u v w : W) : tangentMetric P e (tangentRaisedCubic P e u v) w = P.form ![(u : E), (v : E), (w : E)] := by
    let c : W →L[ℝ] ℝ :=
      ((((continuousMultilinearCurryFin1 ℝ W (W →L[ℝ] ℝ)).toContinuousLinearEquiv).toContinuousLinearMap).comp
        ((P.form.compContinuousLinearMap (fun _ : Fin 3 => (tangentSpace P e).subtypeL)).curryRight.curryLeft)) u v
    have h : tangentMetric P e ((tangentMetric P e).inverse c) w = c w :=
      congrArg (fun L : W →L[ℝ] ℝ => L w) (hgW_inv.self_apply_inverse c)
    refine h.trans ?_
    change continuousMultilinearCurryFin1 ℝ W (W →L[ℝ] ℝ)
      ((P.form.compContinuousLinearMap (fun _ : Fin 3 => (tangentSpace P e).subtypeL)).curryRight.curryLeft u) v w = _
    rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
    change (P.form.compContinuousLinearMap (fun _ : Fin 3 => (tangentSpace P e).subtypeL))
      (Fin.snoc (α := fun _ => W) (Fin.cons (α := fun _ => W) u (Fin.snoc (α := fun _ => W) (0 : Fin 0 → W) v)) w) = _
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; ext i; fin_cases i <;> simp
  have hKW_frame (x y : V) : tangentRaisedCubic P e (F x) (F y) = F (KB (frameCubic P e F) x y) := by
    apply hgW_inj; ext w; obtain ⟨w, rfl⟩ := F.surjective w
    change tangentMetric P e (tangentRaisedCubic P e (F x) (F y)) (F w) =
      logHessianForm P e (F (KB (frameCubic P e F) x y) : E) (F w : E)
    rw [hKW_pair, hFm, KB_pairing, frameCubic_apply]
  have hq : q (frameCubic P e F) = q referenceCubic := by
    funext x y; apply LinearMap.ext; intro z
    have h := hFc x y z
    have hm1 : tangentMetric P e (F y) (F z) = gA y z := hFm y z
    have hm2 : tangentMetric P e (F x) (F z) = gA x z := hFm x z
    rw [hm1, hm2, hKW_frame, hKW_frame, hKW_frame, hKW_frame] at h
    have hF : F (-(gA y z) • x + (gA x z) • y - KB (frameCubic P e F) x (KB (frameCubic P e F) y z) +
        KB (frameCubic P e F) y (KB (frameCubic P e F) x z)) =
        F (-(gA y z) • x + (gA x z) • y - KA x (KA y z) + KA y (KA x z)) := by
      simpa only [map_add, map_sub, map_smul, map_neg] using h
    have hV := F.injective hF
    change KB (frameCubic P e F) x (KB (frameCubic P e F) y z) -
        KB (frameCubic P e F) y (KB (frameCubic P e F) x z) =
      KB referenceCubic x (KB referenceCubic y z) - KB referenceCubic y (KB referenceCubic x z)
    rw [KB_referenceCubic, ← sub_eq_zero, ← neg_eq_zero]
    rw [← sub_eq_zero] at hV; convert hV using 1; abel
  rcases (q_fiber_reference (frameCubic P e F)).mp hq with hpos | hneg
  · exact ⟨F, hFm, fun x => by rw [← frameCubic_apply P e F, hpos]⟩
  · refine ⟨(LinearEquiv.neg ℝ).trans F, fun x y => ?_, fun x => ?_⟩
    · change logHessianForm P e (F (-x) : E) (F (-y) : E) = gA x y
      rw [hFm, ← neg_one_smul ℝ x, ← neg_one_smul ℝ y, gA_smul_left, gA_smul_right]; ring
    · change P.form ![(F (-x) : E), (F (-x) : E), (F (-x) : E)] = referenceCubic.form x x x
      rw [← frameCubic_apply P e F, hneg, scalarCubic_form]
      simp only [map_neg, LinearMap.neg_apply, neg_neg, neg_mul, one_mul]

end TangentOps

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem exists_norm_equiv
    (P : SymmetricTrilinearForm E) (e : E) (he : diagonalCubic P.form e = 1)
    (F1 : V ≃ₗ[ℝ] tangentSpace P e)
    (hF1m : ∀ x y : V, logHessianForm P e (F1 x : E) (F1 y : E) = gA x y)
    (hF1c : ∀ x : V, P.form ![(F1 x : E), (F1 x : E), (F1 x : E)] = referenceCubic.form x x x) :
    ∃ A : E ≃ₗ[ℝ] Albert, A e = 1 ∧ ∀ x : E, nativeNewtonNorm (A x) = diagonalCubic P.form x := by
  let W := tangentSpace P e
  have hDN_e : fderiv ℝ (diagonalCubic P.form) e e = 3 := fderiv_diagonalCubic_at_one P.form e he
  let proj (x : E) : W := ⟨x - (fderiv ℝ (diagonalCubic P.form) e x / 3) • e, by
    change fderiv ℝ (diagonalCubic P.form) e _ = 0
    rw [map_sub, map_smul, hDN_e, smul_eq_mul]; ring⟩
  have hproj_e : proj e = 0 := Subtype.ext (by change e - (fderiv ℝ (diagonalCubic P.form) e e / 3) • e = 0; rw [hDN_e]; norm_num)
  have hproj_W (u : W) : proj (u : E) = u := Subtype.ext (by
    have hu : fderiv ℝ (diagonalCubic P.form) e (u : E) = 0 := u.2
    change (u : E) - (fderiv ℝ (diagonalCubic P.form) e (u : E) / 3) • e = (u : E)
    rw [hu]; simp)
  have hproj_add (x y : E) : proj (x + y) = proj x + proj y := Subtype.ext (by
    change x + y - (fderiv ℝ (diagonalCubic P.form) e (x + y) / 3) • e =
      (x - (fderiv ℝ (diagonalCubic P.form) e x / 3) • e) + (y - (fderiv ℝ (diagonalCubic P.form) e y / 3) • e)
    rw [map_add]; module)
  have hproj_smul (r : ℝ) (x : E) : proj (r • x) = r • proj x := Subtype.ext (by
    change r • x - (fderiv ℝ (diagonalCubic P.form) e (r • x) / 3) • e =
      r • (x - (fderiv ℝ (diagonalCubic P.form) e x / 3) • e)
    rw [map_smul, smul_eq_mul]; module)
  let A : E ≃ₗ[ℝ] Albert := {
    toFun := fun x => (fderiv ℝ (diagonalCubic P.form) e x / 3) • (1 : Albert) + (F1.symm (proj x) : Albert)
    invFun := fun y => (Glennie.trace y / 3) • e + (F1 (project y) : E)
    left_inv := fun x => by
      dsimp only
      have htr : Glennie.trace ((fderiv ℝ (diagonalCubic P.form) e x / 3) • (1 : Albert) +
          (F1.symm (proj x) : Albert)) = fderiv ℝ (diagonalCubic P.form) e x := by
        rw [trace_add, trace_smul, trace_unit, trace_V]; ring
      have hpr : project ((fderiv ℝ (diagonalCubic P.form) e x / 3) • (1 : Albert) +
          (F1.symm (proj x) : Albert)) = F1.symm (proj x) := Subtype.ext (by
        rw [project_coe, Glennie.traceless, htr]; module)
      rw [htr, hpr, F1.apply_symm_apply]
      change (fderiv ℝ (diagonalCubic P.form) e x / 3) • e + (x - (fderiv ℝ (diagonalCubic P.form) e x / 3) • e) = x
      module
    right_inv := fun y => by
      dsimp only
      have hF0 : fderiv ℝ (diagonalCubic P.form) e (F1 (project y) : E) = 0 := (F1 (project y)).2
      have hdn : fderiv ℝ (diagonalCubic P.form) e ((Glennie.trace y / 3) • e + (F1 (project y) : E)) =
          Glennie.trace y := by
        rw [map_add, map_smul, hDN_e, hF0, smul_eq_mul]; ring
      have hpr : proj ((Glennie.trace y / 3) • e + (F1 (project y) : E)) = F1 (project y) := by
        rw [hproj_add, hproj_smul, hproj_e, hproj_W, smul_zero, zero_add]
      rw [hdn, hpr, F1.symm_apply_apply, project_coe, Glennie.traceless]; module
    map_add' := fun x y => by rw [map_add, hproj_add, map_add, Submodule.coe_add]; module
    map_smul' := fun r x => by rw [map_smul, hproj_smul, map_smul, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]; module }
  refine ⟨A, ?_, fun x => ?_⟩
  · change (fderiv ℝ (diagonalCubic P.form) e e / 3) • (1 : Albert) + (F1.symm (proj e) : Albert) = 1
    rw [hDN_e, hproj_e, map_zero]; norm_num
  · let t : ℝ := fderiv ℝ (diagonalCubic P.form) e x / 3
    let v : V := F1.symm (proj x)
    have hx : x = t • e + (F1 v : E) := by
      have := congrArg Subtype.val (F1.apply_symm_apply (proj x))
      change (F1 v : E) = x - t • e at this; rw [this]; module
    have hAx : A x = t • (1 : Albert) + (v : Albert) := rfl
    have hP_exp : diagonalCubic P.form (t • e + (F1 v : E)) =
        t ^ 3 - (3 / 2 : ℝ) * t * logHessianForm P e (F1 v : E) (F1 v : E) +
          P.form ![(F1 v : E), (F1 v : E), (F1 v : E)] := by
      have hdiag (z : E) : diagonalCubic P.form z = P.form ![z, z, z] := by
        unfold diagonalCubic; congr 1; ext i; fin_cases i <;> rfl
      have h0 : P.form ![e, e, e] = 1 := by rw [← hdiag, he]
      have h1 : P.form ![e, e, (F1 v : E)] = 0 := by
        have h := (F1 v).2; change fderiv ℝ (diagonalCubic P.form) e (F1 v : E) = 0 at h
        rw [fderiv_diagonalCubic_apply_symmetric] at h; linarith
      have h2 : P.form ![e, (F1 v : E), e] = 0 := by rw [P.swap23]; exact h1
      have h3 : P.form ![(F1 v : E), e, e] = 0 := by rw [P.swap12]; exact h2
      have h4 : P.form ![e, (F1 v : E), (F1 v : E)] = -(1 / 2 : ℝ) * logHessianForm P e (F1 v : E) (F1 v : E) := by
        have hpos : 0 < diagonalCubic P.form e := by rw [he]; norm_num
        have h := logHessianForm_apply P hpos (F1 v : E) (F1 v : E)
        have hv0 : fderiv ℝ (diagonalCubic P.form) e (F1 v : E) = 0 := (F1 v).2
        rw [he, hv0, cubicHessian_apply] at h; linarith
      have h5 : P.form ![(F1 v : E), e, (F1 v : E)] = -(1 / 2 : ℝ) * logHessianForm P e (F1 v : E) (F1 v : E) := by
        rw [P.swap12]; exact h4
      have h6 : P.form ![(F1 v : E), (F1 v : E), e] = -(1 / 2 : ℝ) * logHessianForm P e (F1 v : E) (F1 v : E) := by
        rw [P.swap23]; exact h5
      rw [hdiag, ← fullyCurried_apply]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, fullyCurried_apply]
      rw [h0, h1, h2, h3, h4, h5, h6]; ring
    have hN_exp : nativeNewtonNorm (t • (1 : Albert) + (v : Albert)) =
        t ^ 3 - (3 / 2 : ℝ) * t * gA v v + referenceCubic.form v v v := by
      have hC : referenceCubic.form v v v = Glennie.inner (v : Albert) (jordan (v : Albert) (v : Albert)) / 3 := by
        change CA v v v = _; rw [CA_eq_native, inner_comm]
      have hg : gA v v = Glennie.inner (v : Albert) (v : Albert) / 3 := rfl
      rw [hC, hg]
      simp only [nativeNewtonNorm, trace_add, trace_smul, trace_unit, trace_V,
        jordan_add_left, jordan_add_right, jordan_smul_left, jordan_smul_right,
        jordan_unit_left, jordan_unit_right, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, inner_unit_left, inner_unit_right]
      have htv2 : Glennie.trace (jordan (v : Albert) (v : Albert)) = Glennie.inner (v : Albert) (v : Albert) := rfl
      rw [htv2]; ring
    rw [hAx, hN_exp, hx, hP_exp, hF1m, hF1c]

private theorem forward_geometry_of_norm_equiv
    (P : SymmetricTrilinearForm E) (e : E)
    (he : diagonalCubic P.form e = 1)
    (hp : ∀ u : E, u ≠ 0 → 0 < logHessianForm P e u u)
    (A : E ≃ₗ[ℝ] Albert) (hA_unit : A e = 1)
    (hA_norm : ∀ x : E, nativeNewtonNorm (A x) = diagonalCubic P.form x) :
    (∀ x y : E, logHessianForm P e x y = Glennie.inner (A x) (A y) / 3) ∧
    (∀ x y : E, rawTraceForm P e x y = Glennie.inner (A x) (A y)) ∧
    (∀ x : E, normTrace P e x = Glennie.trace (A x)) ∧
    (∀ x y : E, A (intrinsicProduct P e (rawBilinearForm_nondegenerate P e he hp) x y) =
      jordan (A x) (A y)) ∧
    (∀ x y : E, A (ambientGamma P e x y) = -jordan (A x) (A y)) ∧
    (∀ u v w : E, A (ambientCurvature P e u v w) =
      -(jordan (A u) (jordan (A v) (A w)) - jordan (A v) (jordan (A u) (A w)))) := by
  have hDN_eq (x y : E) : fderiv ℝ (diagonalCubic P.form) x y = Glennie.inner (nativeAdjoint (A x)) (A y) := by
    have hline (t : ℝ) : diagonalCubic P.form (x + t • y) =
        nativeNewtonNorm (A x) + t * Glennie.inner (nativeAdjoint (A x)) (A y) +
          t ^ 2 * Glennie.inner (nativeAdjoint (A y)) (A x) + t ^ 3 * nativeNewtonNorm (A y) := by
      rw [← hA_norm, map_add, map_smul, nativeNewtonNorm_line]
    have ha : HasDerivAt (fun s : ℝ => x + s • y) y 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x).congr_deriv (by simp)
    have hact : HasDerivAt (fun s : ℝ => diagonalCubic P.form (x + s • y))
        (fderiv ℝ (diagonalCubic P.form) x y) 0 := by
      simpa only [Function.comp_def, zero_smul, add_zero] using
        ((differentiable_diagonalCubic P.form (x + (0 : ℝ) • y)).hasFDerivAt).comp_hasDerivAt 0 ha
    have hpoly : HasDerivAt (fun s : ℝ => diagonalCubic P.form (x + s • y))
        (Glennie.inner (nativeAdjoint (A x)) (A y)) 0 :=
      (((((hasDerivAt_const (0 : ℝ) (nativeNewtonNorm (A x))).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (Glennie.inner (nativeAdjoint (A x)) (A y)))).add
          ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (Glennie.inner (nativeAdjoint (A y)) (A x)))).add
          ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (nativeNewtonNorm (A y)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hline)).congr_deriv (by ring)
    exact hact.unique hpoly
  have htr (x : E) : normTrace P e x = Glennie.trace (A x) := by
    change fderiv ℝ (diagonalCubic P.form) e x = _; rw [hDN_eq, hA_unit, nativeAdjoint_one, inner_unit_left]
  have hH_diag (u : E) : cubicHessian P e u u = Glennie.trace (A u) ^ 2 - Glennie.inner (A u) (A u) := by
    have hline (t : ℝ) : fderiv ℝ (diagonalCubic P.form) (e + t • u) u =
        Glennie.trace (A u) + t * (Glennie.trace (A u) ^ 2 - Glennie.inner (A u) (A u)) +
          t ^ 2 * Glennie.inner (nativeAdjoint (A u)) (A u) := by
      rw [hDN_eq, map_add, map_smul, hA_unit]
      simp only [nativeAdjoint, trace_add, trace_smul, trace_unit,
        jordan_add_left, jordan_add_right, jordan_smul_left, jordan_smul_right,
        jordan_unit_left, jordan_unit_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_smul_left, inner_smul_right, inner_unit_left, inner_unit_right]
      ring
    have ha : HasDerivAt (fun s : ℝ => e + s • u) u 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add e).congr_deriv (by simp)
    have hDN : HasDerivAt (fun s : ℝ => fderiv ℝ (diagonalCubic P.form) (e + s • u)) (cubicHessian P e u) 0 := by
      simpa only [Function.comp_def] using
        (hasFDerivAt_fderiv_diagonalCubic_actual P e).comp_hasDerivAt_of_eq 0 ha (by simp)
    have hact : HasDerivAt (fun s : ℝ => fderiv ℝ (diagonalCubic P.form) (e + s • u) u) (cubicHessian P e u u) 0 :=
      (hDN.clm_apply (hasDerivAt_const (0 : ℝ) u)).congr_deriv (by simp)
    have hpoly : HasDerivAt (fun s : ℝ => fderiv ℝ (diagonalCubic P.form) (e + s • u) u)
        (Glennie.trace (A u) ^ 2 - Glennie.inner (A u) (A u)) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (Glennie.trace (A u))).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (Glennie.trace (A u) ^ 2 - Glennie.inner (A u) (A u)))).add
          ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (Glennie.inner (nativeAdjoint (A u)) (A u)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hline)).congr_deriv (by ring)
    exact hact.unique hpoly
  have hH_eq (u v : E) : cubicHessian P e u v = Glennie.trace (A u) * Glennie.trace (A v) - Glennie.inner (A u) (A v) := by
    have hsum := hH_diag (u + v)
    simp only [map_add, add_apply, trace_add, inner_add_left, inner_add_right] at hsum
    rw [inner_comm (A v) (A u)] at hsum
    nlinarith [hH_diag u, hH_diag v, cubicHessian_symm P e u v]
  have hraw (x y : E) : rawTraceForm P e x y = Glennie.inner (A x) (A y) := by
    rw [rawTraceForm_apply, htr, htr, hH_eq]; ring
  have hmet (x y : E) : logHessianForm P e x y = Glennie.inner (A x) (A y) / 3 := by
    have h := rawTraceForm_eq_three_logMetric P e he x y; rw [hraw] at h; linarith
  let hB := rawBilinearForm_nondegenerate P e he hp
  have hadj (x : E) : A (intrinsicAdjoint P e hB x) = nativeAdjoint (A x) := by
    have h := intrinsicAdjoint_unique P e hB x (A.symm (nativeAdjoint (A x))) fun y => by
      rw [hraw, A.apply_symm_apply, hDN_eq]
    rw [← h, A.apply_symm_apply]
  have hprod (x y : E) : A (intrinsicProduct P e hB x y) = jordan (A x) (A y) := by
    simp only [intrinsicProduct, intrinsicCross, intrinsicS, map_smul, map_add, map_sub,
      hadj, htr, hraw, hA_unit]
    exact nativeRecoveredProduct_eq (A x) (A y)
  refine ⟨hmet, hraw, htr, hprod, fun x y => ?_, fun u v w => ?_⟩
  · rw [ambientGamma_at_one_eq_neg_product P e he hp, map_neg, hprod]
  · rw [ambientCurvature_at_one_eq_neg_product_commutator P e he hp]
    simp only [map_neg, map_sub, hprod]

theorem exists_native_recognition
    (P : SymmetricTrilinearForm E) (e : E)
    (he : diagonalCubic P.form e = 1)
    (hp : ∀ u : E, u ≠ 0 → 0 < logHessianForm P e u u)
    (F : V ≃ₗ[ℝ] tangentSpace P e)
    (hFm : ∀ x y : V, logHessianForm P e (F x : E) (F y : E) = gA x y)
    (hFc : ∀ x y z : V,
      -(tangentMetric P e (F y) (F z)) • (F x) + (tangentMetric P e (F x) (F z)) • (F y) -
        tangentRaisedCubic P e (F x) (tangentRaisedCubic P e (F y) (F z)) +
        tangentRaisedCubic P e (F y) (tangentRaisedCubic P e (F x) (F z)) =
      F (-(gA y z) • x + (gA x z) • y - KA x (KA y z) + KA y (KA x z))) :
    ∃ A : E ≃ₗ[ℝ] Albert,
      A e = 1 ∧
      (∀ x : E, nativeNewtonNorm (A x) = diagonalCubic P.form x) ∧
      (∀ x y : E, logHessianForm P e x y = Glennie.inner (A x) (A y) / 3) ∧
      (∀ x y : E, rawTraceForm P e x y = Glennie.inner (A x) (A y)) ∧
      (∀ x : E, normTrace P e x = Glennie.trace (A x)) ∧
      (∀ x y : E, A (intrinsicProduct P e (rawBilinearForm_nondegenerate P e he hp) x y) =
        jordan (A x) (A y)) ∧
      (∀ x y : E, A (ambientGamma P e x y) = -jordan (A x) (A y)) ∧
      (∀ u v w : E, A (ambientCurvature P e u v w) =
        -(jordan (A u) (jordan (A v) (A w)) - jordan (A v) (jordan (A u) (A w)))) := by
  obtain ⟨F1, hF1m, hF1c⟩ := exists_signed_frame P e hp F hFm hFc
  obtain ⟨A, hunit, hnorm⟩ := exists_norm_equiv P e he F1 hF1m hF1c
  exact ⟨A, hunit, hnorm, forward_geometry_of_norm_equiv P e he hp A hunit hnorm⟩

end
end AlbertGeometry.ActualU2NativeGeometry

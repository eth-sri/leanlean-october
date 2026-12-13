/- A transverse affine slice. Keep the first frame diagonal and move the two
other encoders. Three redundant marginal directions carry the two
cubic equations and one free coordinate. -/
module
public import Glennie.Measurements
public import Glennie.Compactness
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03.Slice
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

abbrev V := Fin 27 → ℝ
abbrev Tensor := Fin 3 → Fin 3 → Fin 3 → ℝ

def dy : V →L[ℝ] Albert := LinearMap.toContinuousLinearMap {
  toFun v := ⟨v 0, v 1, v 2, octScalar (v 3), (⟨v 4,v 5,0,0⟩,0), octScalar (v 6)⟩
  map_add' := by intros; ext <;> simp [octScalar]
  map_smul' := by intros; ext <;> simp [octScalar] }

def dz : V →L[ℝ] Albert := LinearMap.toContinuousLinearMap {
  toFun v := ⟨v 7,v 8,v 9,(⟨v 10,v 11,v 12,v 13⟩,⟨v 14,v 15,v 16,v 17⟩),
    (⟨v 18,v 19,v 20,v 21⟩,⟨v 22,0,0,0⟩),(⟨v 23,v 24,0,v 25⟩,0)⟩
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp }

def Y (v) := flatY1 + dy v
def Z (v) := witnessZ + dz v
def P := projectorFrame flatXN
def cube (a : Albert) := inner a (jordan a a)
def Q (s : ℝ) (x : Albert) := projectorFrame (s • x)
def raw (s t : ℝ) (a b : Albert) (i j k : Fin 3) :=
  inner (P i) (jordan (Q s a j) (Q t b k))

def book (s t : ℝ) (v : V) : Tensor := fun i j k =>
  raw s t (Y v) (Z v) i j k + ![cube (Y v),cube (Z v),v 26] i

theorem diagonal (a : Albert) (i : Fin 3) : inner (P i) a = ![a.d2,a.d1,a.d0] i := by
  fin_cases i <;> norm_num [P,projectorFrame,flatXN,inner_coordinates,jordan_coord,oct_coord]

private theorem rank (s t : ℝ) (hs : s^2 = 1/3) (ht : t^2=1/3)
    {L : V →L[ℝ] Tensor} (d : HasFDerivAt (book s t) L 0) (v) (h : L v = 0) : v = 0 := by
  have eq i j k : fderiv ℝ (fun v => book s t v i j k) 0 v = 0 := by
    have hj := hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp d i) j) k
    rw [hj.fderiv]; exact congrFun (congrFun (congrFun h i) j) k
  let p := fun a : Fin 3 → ℝ => ![a 0+a 1+a 2,a 2-a 0,a 2+a 0]
  have H (i j k) : p (fun l => p (fun m => fderiv ℝ (fun v => book s t v i l m) 0 v) k) j = 0 := by
    simp only [eq]; fin_cases j <;> fin_cases k <;> simp [p]
  clear h eq d
  simp [-smul_add,Fin.forall_fin_succ,p,book,raw,cube,Q,Y,Z,projectorFrame] at H
  simp only [← nativeInnerContinuous_apply,← jordanContinuous_apply] at H
  have proj := (hasFDerivAt_apply (𝕜 := ℝ) 26 (0:V)).fderiv
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_sub, fderiv_fun_const_smul,
    nativeInnerContinuous.fderiv_of_bilinear, jordanContinuous.fderiv_of_bilinear,
    dy.fderiv, dz.fderiv, proj] at H
  simp only [eval_clm,ContinuousLinearMap.proj_apply,fderiv_const_apply,diagonal] at H
  norm_num [dy,dz,inner_coordinates,flat_coord,jordan_coord,oct_coord] at H
  simp [funext_iff,Fin.forall_fin_succ]
  clear L proj
  grind (splits := 80) (ringSteps := 1000000)

theorem local_inverse {s t : ℝ} (hs : s^2=1/3) (ht : t^2=1/3) :
    ∃ e : OpenPartialHomeomorph V Tensor, ⇑e = book s t ∧ 0 ∈ e.source := by
  have c : ContDiff ℝ 1 (book s t) := by
    simp [contDiff_pi,Fin.forall_fin_succ,book,raw,cube,Q,Y,Z,projectorFrame]
    simp only [← nativeInnerContinuous_apply,← jordanContinuous_apply]
    split_ands <;> fun_prop
  have hL := c.hasStrictFDerivAt (x := 0) one_ne_zero
  let L := fderiv ℝ (book s t) 0
  have hk : L.toLinearMap.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun v hv => rank s t hs ht hL.hasFDerivAt v hv
  have hr := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [V,Tensor,Module.finrank_pi_fintype])).mp (LinearMap.ker_eq_bot.mp hk)
  let e := ContinuousLinearEquiv.ofBijective L hk (LinearMap.range_eq_top.mpr hr)
  have hd : HasStrictFDerivAt (book s t) (e : V →L[ℝ] Tensor) 0 := hL
  exact ⟨hd.toOpenPartialHomeomorph _,rfl,hd.mem_toOpenPartialHomeomorph_source⟩

end Glennie.SubmissionR03.Slice

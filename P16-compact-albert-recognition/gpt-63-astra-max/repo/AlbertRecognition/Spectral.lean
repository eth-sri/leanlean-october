/- Uniqueness of the raised cubic up to sign, via diagonalization.
We only need the common fixed vectors of the complementary rotations,
not their full commutant or a choice of basis for the spin representation. -/
module
public import Glennie.Measurements
public import Glennie.Diagonalization
public import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace Glennie.SubmissionR04Intrinsic
noncomputable section

/- Test five directions on a plane to make the sign uniform,
then recover each mixed value by polarization. -/
section
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
variable {K B : H →ₗ[ℝ] H →ₗ[ℝ] H} (m : ∀ x y, B x y = B y x) (k : ∀ x y, K x y = K y x)
include m k in
private theorem uniform_sign (hp : ∀ x, B x x = K x x ∨ B x x = -K x x) :
    (∀ x y, B x y = K x y) ∨ (∀ x y, B x y = -K x y) := by
  have : IsAddTorsionFree H := .of_isTorsionFree ℝ H
  suffices (∀ x, B x x = K x x) ∨ (∀ x, B x x = -K x x) by
    refine this.imp ?_ ?_ <;> intro h x y <;> have := h (x+y) <;>
      simp only [map_add,LinearMap.add_apply,k y x,m y x,h] at this <;> grind
  by_contra! hn
  obtain ⟨⟨x,hx⟩,y,hy⟩ := hn
  have a := hp (x+y)
  have b := hp (x-y)
  have c := hp (x+(y+y))
  simp only [map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,k y x,m y x] at a b c
  have := hp x; have := hp y; grind only

end

local notation "H" => NativeTangent
local notation "g" => nativeMetric
local notation "R" => nativeCurvature
local notation "J" => jordan

@[simp] theorem trace_H (x : H) : trace x = 0 := x.property

private def project : Albert →ₗ[ℝ] H where
  toFun := nativeProject
  map_add' x y := Subtype.ext (by simp [nativeProject, add_div, add_smul]; abel)
  map_smul' r x := Subtype.ext (by simp [nativeProject, smul_sub, smul_smul, mul_div_assoc])

private def K : H →ₗ[ℝ] H →ₗ[ℝ] H :=
  (jordanLinear.compl₁₂ NativeTangent.subtype NativeTangent.subtype).compr₂ project

private theorem K_def (x y : H) : K x y = nativeK x y := by simp [K]; rfl

private theorem K_comm (x y : H) : K x y = K y x := by
  rw [K_def, K_def, nativeK, nativeK, jordan_comm]

theorem K_pairing (x y z : H) : g (nativeK x y) z = inner (J x y) z / 3 := by
  simp [nativeMetric, nativeK, nativeProject, inner_sub_left, inner_smul_left,
    show inner 1 z = 0 by simp [inner]]

private theorem curvature_coe (x y z : H) :
    (R x y z : Albert) = J y (J x z) - J x (J y z) := by
  have h : inner x (J y z) = inner y (J x z) := by
    rw [← inner_jordan_associative,← inner_jordan_associative,jordan_comm (x:Albert)]
  unfold inner at h
  simp only [nativeCurvature, nativeK, nativeMetric, inner, nativeProject,
    Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, jordan_sub_right,
    jordan_smul_right, jordan_unit_right, trace_sub, trace_smul, trace_H, h]
  module

/-- The raised cubic pulled back by a metric/curvature matching. -/
structure Matching (B : H →ₗ[ℝ] H →ₗ[ℝ] H) : Prop where
  comm : ∀ x y, B x y = B y x
  adj : ∀ x y z, g (B x y) z = g y (B x z)
  curvature : ∀ x y z, R x y z = -(g y z) • x + g x z • y - B x (B y z) + B y (B x z)

namespace Matching
variable {B : H →ₗ[ℝ] H →ₗ[ℝ] H} (m : Matching B)

include m in
/-- Jacobi for endomorphisms; the wedge terms cancel by symmetry. -/
private theorem jacobi (x y z w : H) :
    B x (R y z w) + B y (R z x w) + B z (R x y w) =
      R y z (B x w) + R z x (B y w) + R x y (B z w) := by
  simp only [m.curvature, map_sub, map_add, map_smul, ← m.adj]
  rw [m.comm x y, m.comm y z, m.comm x z]
  module

private def rotate (A : CompactAutomorphism) : H ≃ₗ[ℝ] H :=
  A.equiv.ofSubmodules _ _ (by
    ext x; rw [Submodule.mem_map_equiv]
    change trace (A.symm.equiv x) = 0 ↔ trace x = 0
    rw [A.symm.map_trace])

private theorem rotate_coe (A : CompactAutomorphism) (x : H) :
    (rotate A x : Albert) = A.equiv x := rfl

private theorem rotate_K (A : CompactAutomorphism) (x y : H) :
    rotate A (K x y) = K (rotate A x) (rotate A y) := by
  apply Subtype.ext
  simp [K_def, rotate_coe, nativeK, nativeProject, A.map_unit, ← A.map_jordan, A.map_trace]

include m in
private theorem pull (A : CompactAutomorphism) :
    Matching ((B.compl₁₂ (rotate A) (rotate A)).compr₂ (rotate A).symm) := by
  let f := rotate A
  have hg : ∀ x y, g (f x) (f y) = g x y := fun x y => congrArg (· / 3) (A.inner_map x y)
  have hr (x y z) : f (R x y z) = R (f x) (f y) (f z) := by
    apply Subtype.ext
    simp only [f, rotate_coe, curvature_coe, map_sub, A.map_jordan]
  constructor
  · intro x y
    exact congrArg f.symm (m.comm (f x) (f y))
  · intro x y z
    rw [← hg, ← hg y]
    simpa [f] using m.adj (f x) (f y) (f z)
  · intro x y z
    apply f.injective
    rw [hr, m.curvature, hg, hg]
    simp [f]

private def a : H := ⟨⟨-2,1,1,0,0,0⟩, by change (-2:ℝ)+1+1=0; norm_num⟩
private def b : H := ⟨⟨1,-2,1,0,0,0⟩, by change (1:ℝ)+ -2+1=0; norm_num⟩
private def o (u : Octonion) : H := ⟨⟨0,0,0,0,0,u⟩, by change (0:ℝ)+0+0=0; norm_num⟩

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

local macro "slots" : tactic => `(tactic| (
  apply Subtype.ext; rw [curvature_coe]
  ext <;> norm_num [a,b,o,jordan_coord,oct_coord] <;> ring))

include m in
private theorem axis : ∃ c : ℝ, B a a = c • a := by
  let x := B a a
  have hx (u : Octonion) : R b (o u) x = 0 := by
    have h₁ (z : H) : R a b z = 0 := by slots
    have h₂ (z : H) : R (o u) a z = 0 := by slots
    have h₃ : R b (o u) a = 0 := by slots
    simpa only [h₁, h₂, h₃, map_zero, zero_add, add_zero] using (m.jacobi a b (o u) a).symm
  have eq u := congrArg Subtype.val (hx u)
  simp only [curvature_coe,Submodule.coe_zero] at eq
  have h := eq (octScalar 1)
  have e := congrArg Albert.d1 (eq (x:Albert).o12)
  have h12 : (x:Albert).o12 = 0 := by
    apply (octNormSq_eq_zero _).mp
    norm_num [a,b,o,jordan_coord,oct_coord] at e ⊢
    linarith
  norm_num [a,b,o,jordan_coord,oct_coord,octScalar,h12,Albert.ext_iff,Prod.ext_iff,
    Quaternion.ext_iff] at h
  have ht := trace_H x
  unfold trace at ht
  refine ⟨(x:Albert).d1, ?_⟩
  change x = _
  apply Subtype.ext; ext <;> simp [a,h12] <;> linarith only [h,ht]

include m in
private theorem axis_image (A : CompactAutomorphism) :
    ∃ c : ℝ, B (rotate A a) (rotate A a) = c • rotate A a := by
  obtain ⟨c,h⟩ := (m.pull A).axis
  exact ⟨c, by simpa using congrArg (rotate A) h⟩

include m in
/-- Trace symmetry on the three axes fixes a common coefficient;
curvature on the diagonal plane fixes its square. -/
private theorem on_diagonal (x : H) (hx : IsDiagonal x) :
    B x x = K x x ∨ B x x = -K x x := by
  obtain ⟨r, ha⟩ := m.axis
  obtain ⟨s, hb⟩ := m.axis_image realSwap01Automorphism
  obtain ⟨t, hc⟩ := m.axis_image realSwap02Automorphism
  rw [show rotate realSwap01Automorphism a = b by
        apply Subtype.ext
        change swap01 a = _
        simp [swap01,a,b,octConj]] at hb
  rw [show rotate realSwap02Automorphism a = -(a+b) by
        apply Subtype.ext
        change swap02 a = _
        unfold swap02; rw [Submodule.coe_neg, eq_neg_iff_add_eq_zero]
        apply Albert.ext <;> norm_num [a, b, octConj]] at hc
  simp only [map_neg, LinearMap.neg_apply, neg_neg, map_add, LinearMap.add_apply,
    ha, hb, m.comm b a] at hc
  have hab : B a b = (-((t+r)/2)) • a - ((t+s)/2) • b := by
    linear_combination (norm := module) (1/2:ℝ) • hc
  have h₁ := m.adj a b a
  have h₂ := m.adj b a b
  simp only [ha,hb,m.comm b a,hab] at h₁ h₂
  norm_num [-neg_smul, nativeMetric, inner_sub_left, inner_smul_left, inner_smul_right, inner_coordinates,
    a, b, oct_coord] at h₁ h₂
  have hr : r = t := by linarith
  have hs : s = t := by linarith
  subst r s
  have h : B a b = -t • (a + b) := by rw [hab]; module
  have h0 : R a b a = 0 := by slots
  rw [m.curvature, ha, m.comm b a, h, map_smul, map_add, ha, h, map_smul, m.comm b a, h] at h0
  have ht := congrArg (fun v : H => (v:Albert).d1) h0
  norm_num [-neg_smul, nativeMetric, inner_coordinates, a, b, oct_coord] at ht
  have ht' : t^2 = 1 := by linarith
  have hx' : x = ((x.val.d2 - x.val.d0)/3) • a + ((x.val.d2 - x.val.d1)/3) • b := by
    have htr := trace_H x
    unfold trace at htr
    apply Subtype.ext; apply Albert.ext <;> simp [a, b, hx.1, hx.2.1, hx.2.2] <;> linarith
  have hxB : B x x = -t • K x x := by
    conv_lhs => rw [hx']
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,m.comm b a,ha,hb,h]
    rw [K_def]
    have hx0 := trace_H x
    unfold trace at hx0
    apply Subtype.ext
    ext <;> norm_num [-neg_smul,a,b,nativeK,nativeProject,trace,hx.1,hx.2.1,hx.2.2,jordan_coord,oct_coord] <;> grind
  rw [hxB]
  rcases sq_eq_one_iff.mp ht' with rfl | rfl <;> simp

include m in
private theorem pointwise (x : H) : B x x = K x x ∨ B x x = -K x x := by
  obtain ⟨A, h⟩ := native_diagonalization x
  have e := (m.pull A.symm).on_diagonal (rotate A x) h
  simpa [show rotate A.symm = (rotate A).symm from rfl,← rotate_K,← map_neg] using e

include m in
theorem sign : (∀ x y, B x y = nativeK x y) ∨ (∀ x y, B x y = -nativeK x y) :=
  by simpa only [K_def] using uniform_sign m.comm K_comm m.pointwise

end Matching
end
end Glennie.SubmissionR04Intrinsic

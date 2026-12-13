/- A metric/curvature matching first fixes the restriction of the cubic up to
sign. The radial coefficients are already fixed by the metric and trace. -/
module
public import AlbertGeometry.Cubic
public import AlbertRecognition.Spectral

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR04Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] {P : BasedCubic E} {e : E}
variable (hp : ∀ y, y ≠ 0 → 0 < metric P e y y)

local notation "H" => NativeTangent
local notation "W" => tangent P e
local notation "T" => traceAt P e
local notation "G" => metric P e
local notation "B" => rawPair P e
local notation "J" => jordan
local notation "c" => polar P

section
variable (F : NativeTangent ≃ₗ[ℝ] tangent P e)
  (hg : ∀ x y, metric P e (F x) (F y) = nativeMetric x y)
  (hr : ∀ x y z, independentCurvature P e (F x) (F y) (F z) = F (nativeCurvature x y z))

include hp hg hr in
private theorem matched :
    ∃ f : H ≃ₗ[ℝ] W, (∀ x y, G (f x) (f y) = inner x y / 3) ∧
      ∀ x y z, c (f x) (f y) (f z) = inner (J x y) z / 3 := by
  let L := independentRaisedCubic P e
  let M := (((ContinuousLinearMap.coeLM ℝ).comp L.toLinearMap).compl₁₂ F.toLinearMap F.toLinearMap).compr₂ F.symm.toLinearMap
  have hM (x y) : F (M x y) = L (F x) (F y) := F.apply_symm_apply _
  have hi : (tangentMetricDual P e).IsInvertible :=
    pos_inv fun x hx => hp x (fun h => hx (Subtype.ext h))
  have hl (u v w : W) : G (L u v) w = c u v w := by
    change tangentMetricDual P e ((tangentMetricDual P e).inverse (tangentCubicCurried P e u v)) w = _
    rw [hi.self_apply_inverse, polar_apply]
    simp [tangentCubicCurried, tangentCubicForm, continuousMultilinearCurryFin1_apply]
    congr 1; ext i; fin_cases i <;> rfl
  have hm (x y z) : nativeMetric (M x y) z = c (F x) (F y) (F z) := by
    rw [← hg, hM, hl]
  have m : Matching M := by
    constructor
    · intro x y
      apply F.injective
      rw [hM, hM]
      apply hi.injective
      ext z
      exact (hl _ _ z).trans ((swap P _ _ _).trans (hl _ _ z).symm)
    · intro x y z
      rw [show nativeMetric y (M x z) = nativeMetric (M x z) y by
        rw [nativeMetric, nativeMetric, inner_comm]]
      rw [hm, hm, flip_last]
    · intro x y z
      apply F.injective
      simp only [← hr, independentCurvature, map_add, map_sub, map_smul, hM, ← hg]
      rfl
  rcases m.sign with h | h
  · exact ⟨F, hg, fun x y z => by rw [← hm, h, K_pairing]⟩
  · refine ⟨(LinearEquiv.neg ℝ).trans F, ?_, ?_⟩
    · intro x y; simp [hg,nativeMetric]
    · intro x y z
      simp [← hm,h,← K_pairing,nativeMetric,neg_div]
end

private def splitAt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (t : V →ₗ[ℝ] ℝ) (u : V) (h : t u = 3) : (ℝ × t.ker) ≃ₗ[ℝ] V where
  toFun p := p.1 • u + p.2
  invFun v := (t v / 3, ⟨v - (t v / 3) • u, by
    simp [LinearMap.mem_ker, h]⟩)
  left_inv p := by ext <;> simp [h,show t p.2 = 0 from p.2.property]
  right_inv v := add_sub_cancel _ _
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_add, smul_smul]

structure Identifies (P : BasedCubic E) (e : E) (A : E ≃ₗ[ℝ] Albert) : Prop where
  unit : A e = 1
  tr : ∀ x, traceAt P e x = trace (A x)
  pair : ∀ x y, rawPair P e x y = inner (A x) (A y)
  mul : ∀ x y, A (product P e x y) = J (A x) (A y)

open ContinuousLinearMap
set_option maxHeartbeats 600000

include hp
variable (he : cubic P e = 1)
include he

theorem identify (F : H ≃ₗ[ℝ] W)
    (hg : ∀ x y, G (F x) (F y) = nativeMetric x y)
    (hr : ∀ x y z, independentCurvature P e (F x) (F y) (F z) = F (nativeCurvature x y z)) :
    ∃ A, Identifies P e A := by
  obtain ⟨f,hf,h₃⟩ := matched hp F hg hr
  let p := splitAt (traceAt P e).toLinearMap e (trace_base he)
  let q := splitAt nativeTraceLinear 1 trace_unit
  let A := (p.symm.trans ((LinearEquiv.refl ℝ ℝ).prodCongr f.symm)).trans q
  have lift (r : ℝ) (x : H) : A (r • e + (f x : E)) = r • (1:Albert) + x := by
    change q (((LinearEquiv.refl ℝ ℝ).prodCongr f.symm) (p.symm (p (r,f x)))) = q (r,x)
    simp; exact Prod.ext rfl (f.symm_apply_apply x)
  have split (x : E) : ∃ (r : ℝ) (u : H), x = r • e + (f u : E) := by
    obtain ⟨⟨r,y⟩, rfl⟩ := p.surjective x
    obtain ⟨u,rfl⟩ := f.surjective y
    exact ⟨r,u,rfl⟩
  have hT (u : H) : T (f u) = 0 := (f u).property
  have htrace (x) : T x = trace (A x) := by
    obtain ⟨r,u,rfl⟩ := split x
    simp [lift, hT, trace_base he]
  have hB (u v : H) : B (f u) (f v) = inner u v := by
    have h := hf u v
    rw [metric_raw he] at h; linarith
  have one z : inner 1 z = trace z := by simp [inner]
  have hpair (x y : E) : B x y = inner (A x) (A y) := by
    obtain ⟨r,u,rfl⟩ := split x
    obtain ⟨s,v,rfl⟩ := split y
    have hsym (z) : B z e = T z := by
      rw [raw_eval, flip_last P e z, trace_base he, grad P e z]; ring
    rw [lift, lift]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, raw_unit he, hsym, hB,
      trace_base he, hT, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    simp [inner, trace_H]
  refine ⟨A, by simpa using lift 1 0, htrace, hpair, fun x y => ?_⟩
  apply ext_inner_right ℝ
  rw [A.surjective.forall]
  intro z
  simp only [hilbert_inner_eq_native]
  rw [← hpair, product_lower he hp, hpair, hpair, hpair]
  obtain ⟨r,u,rfl⟩ := split x
  obtain ⟨s,v,rfl⟩ := split y
  obtain ⟨t,w,rfl⟩ := split z
  have h₂ (u v : H) : c e (f u) (f v) = -inner u v / 6 := by
    have h := hB u v
    rw [raw_eval, hT] at h; linarith
  have h₁ (u : H) : c e e (f u) = 0 := by have h := hT u; rw [grad] at h; linarith
  rw [lift, lift, lift]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hT, trace_base he,
    jordan_add_left, jordan_add_right, jordan_smul_left, jordan_smul_right,
    jordan_unit_left, jordan_unit_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_unit_right,
    one, trace_H, trace_unit, trace_add, trace_smul,
    swap P (f u) e, flip_last P _ (f v) e, flip_last P e (f u) e, h₁, h₂, h₃, ← cubic_eval, he]
  unfold inner
  ring

namespace Identifies
variable {A : E ≃ₗ[ℝ] Albert} (i : Identifies P e A)
include i

theorem norm (x : E) : nativeCubic (A x) = cubic P x := by
  rw [nativeCubic, inner_comm (A x) (J _ _), ← i.mul, ← i.tr, ← i.pair, ← i.pair,
    product_lower he hp, cubic_eval]
  ring

theorem conn (x y : E) : A (ambientConnection P e x y) = -J (A x) (A y) := by
  rw [connection he hp, map_neg, i.mul]

theorem curv [CompleteSpace E] (u v w : E) : A (ambientCurvature P e u v w) =
    -(J (A u) (J (A v) (A w)) - J (A v) (J (A u) (A w))) := by
  simp [curvature_eq (he ▸ one_ne_zero : cubic P e ≠ 0) (pos_inv hp), i.conn hp he]
end Identifies
end Glennie.SubmissionR04Intrinsic

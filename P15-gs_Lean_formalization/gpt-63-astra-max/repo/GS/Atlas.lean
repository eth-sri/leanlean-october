module
public import GS.Geometry
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Realizing embedded geometry

The atlas only needs immersions covering neighbourhoods and a smooth family of
steps with the right first derivative. Differentiating the step in its ambient
input gives *both* the projector and the lift to the actual tangent bundle. -/
noncomputable section
open Set Filter GSPalomar
open scoped Topology Manifold ContDiff
namespace GS
set_option backward.isDefEq.respectTransparency false

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Form (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] := A →ₗ[ℝ] Module.Dual ℝ A

lemma coords {f : E → A} {d : E →L[ℝ] A} (hf : ContDiffAt ℝ ⊤ f 0)
    (hd : HasFDerivAt f d 0) (hi : Function.Injective d) :
    ∃ c : A → E, ContDiffAt ℝ ⊤ c (f 0) ∧ ∀ᶠ z in 𝓝 0, c (f z) = z := by
  obtain ⟨j,hj⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have h : ContDiffAt ℝ ⊤ (j ∘ f) 0 := j.contDiff.contDiffAt.comp _ hf
  have h' : HasFDerivAt (j ∘ f) (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap 0 :=
    (j.hasFDerivAt.comp _ hd).congr_fderiv (ContinuousLinearMap.ext hj)
  have := FiniteDimensional.complete ℝ E
  refine ⟨h.localInverse h' (by simp) ∘ j, h.to_localInverse h' (by simp) |>.comp (f 0) (f := j)
    j.contDiff.contDiffAt, ?_⟩
  exact (h.hasStrictFDerivAt' h' (by simp)).eventually_left_inverse

/-- Immersions with the subspace topology, rather than an abstract quotient topology. -/
structure Patch (S : Set A) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : A → A → Prop) (x : S) where
  f : E → S
  center : f 0 = x
  smooth : ContDiff ℝ ⊤ (fun z => (f z).val)
  cover : ∀ V ∈ 𝓝 (0 : E), f '' V ∈ 𝓝 x
  d : E →L[ℝ] A
  derivative : HasFDerivAt (fun z => (f z).val) d 0
  inj : Function.Injective d
  image : ∀ v, D x v ↔ ∃ z, d z = v

variable {S : Set A} {D : A → A → Prop}

lemma Patch.chart {x : S} (p : Patch S E D x) :
    ∃ e : OpenPartialHomeomorph S E, x ∈ e.source ∧ e x = 0 ∧ (⇑e.symm = p.f) ∧
      ∃ c : A → E, (∀ y, e y = c y.val) ∧ ∀ y ∈ e.source, ContDiffAt ℝ ⊤ c y.val := by
  obtain ⟨c,hc,h⟩ := coords p.smooth.contDiffAt p.derivative p.inj
  rw [p.center] at hc
  obtain ⟨V,hv,ov,zv⟩ := mem_nhds_iff.mp h
  obtain ⟨U,hu,ou,xu⟩ := mem_nhds_iff.mp (inter_mem (p.cover _ (ov.mem_nhds zv))
    (continuous_subtype_val.continuousAt (hc.eventually (by simp))))
  have inv {y : S} (hy : y ∈ U) : c y.val ∈ V ∧ p.f (c y.val) = y := by
    obtain ⟨z,hz,rfl⟩ := (hu hy).1
    rw [show c (p.f z).val = z from hv hz]
    exact ⟨hz,rfl⟩
  have cf : Continuous p.f := p.smooth.continuous.subtype_mk _
  let e : OpenPartialHomeomorph S E := {
    toFun y := c y.val
    invFun := p.f
    source := U
    target := V ∩ p.f ⁻¹' U
    left_inv' _ hy := (inv hy).2
    right_inv' _ hz := hv hz.1
    map_source' _ hy := ⟨(inv hy).1, by rwa [mem_preimage,(inv hy).2]⟩
    map_target' _ hz := hz.2
    open_source := ou
    open_target := ov.inter (ou.preimage cf)
    continuousOn_toFun y hy := ((show ContDiffAt ℝ ⊤ c y.val from (hu hy).2).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
    continuousOn_invFun := cf.continuousOn }
  exact ⟨e,xu,p.center ▸ h.self_of_nhds,rfl,c,fun _ => rfl,fun _ hy => (hu hy).2⟩

local notation "ME" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, A)

set_option maxHeartbeats 800000 in
lemma realize (B : Form A) (hB : ∀ x, B x x = 0 → x = 0)
    (p : ∀ x : S, Patch S E D x) (R : S × A → S)
    (hR : ∀ x : S, ContDiff ℝ ⊤ (fun t : E × A => (R ((p x).f t.1,t.2)).val))
    (zero : ∀ x, R (x,0) = x)
    (norm : ∀ x z y, D x.val y → B (z - fderiv ℝ (fun v => (R (x,v)).val) 0 z) y = 0) :
    EmbeddedGeometry (fun x y => B x y) S D := by
  choose e he h0 hs c hc hsc using fun x => (p x).chart
  let _ : ChartedSpace E S := ⟨range e,e,he,fun x => ⟨x,rfl⟩⟩
  have hm : IsManifold ME ⊤ S := by
    apply isManifold_of_contDiffOn
    rintro a b ⟨x,rfl⟩ ⟨y,rfl⟩
    intro z hz
    change ContDiffWithinAt ℝ ⊤ (fun w => e y ((e x).symm w)) _ z
    simp_rw [hc,hs]
    exact ((hsc y _ (by rw [← hs]; exact hz.1.2)).comp z
      (p x).smooth.contDiffAt).contDiffWithinAt
  have hi : ContMDiff ME J ⊤ (Subtype.val : S → A) := by
    intro x
    apply contMDiffAt_iff_source.mpr
    change ContMDiffWithinAt ME J ⊤ (fun y => ((e x).symm y).val) _ _
    rw [hs]
    exact (p x).smooth.contMDiff.contMDiffAt.contMDiffWithinAt
  let d (x : S) := (p x).d
  have hd (x) : mfderiv ME J Subtype.val x = d x := by
    rw [mfderiv, ite_eq_left (hi.mdifferentiable (by simp) x)]
    change fderivWithin ℝ (fun y => ((e x).symm y).val) (range id) (e x x) = _
    rw [range_id, fderivWithin_univ, h0, hs]
    exact (p x).derivative.fderiv
  have hR : ContMDiff ((ME).prod J) ME ⊤ R := by
    intro z
    have h : ContMDiffAt ((ME).prod J) J ⊤ (fun y => (R y).val) z := by
      apply contMDiffAt_iff_source.mpr
      change ContMDiffWithinAt 𝓘(ℝ,E × A) J ⊤ (fun t : E × A => (R ((e z.1).symm t.1,t.2)).val) _ _
      rw [hs]
      exact (hR z.1).contMDiff.contMDiffAt.contMDiffWithinAt
    apply contMDiffAt_iff_target.mpr
    refine ⟨h.continuousAt.codRestrict (fun y => (R y).property), ?_⟩
    change ContMDiffAt _ _ _ (fun y => e (R z) (R y)) z
    simp_rw [hc]
    exact (hsc _ _ (he (R z))).comp_contMDiffAt (f := fun y => (R y).val) h
  have im (x) := (p x).image
  let l (x : S) : A →L[ℝ] E := mfderiv J ME (fun v => R (x,v)) 0
  have diff (x : S) : MDifferentiableAt J ME (fun v => R (x,v)) 0 :=
    (hR.mdifferentiable (by simp) _).comp 0 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have vert : ContMDiff ((ME).prod J) (ME).tangent ⊤ (fun p : S × A =>
      (⟨p.1,l p.1 p.2⟩ : TangentBundle ME S)) := by
    intro y
    refine Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_fst, ?_⟩
    refine ((hR (y.1,0)).mfderiv_apply (fun x v => R (x,v)) (fun _ => (0:A))
      Prod.fst Prod.snd contMDiffAt_const contMDiffAt_fst contMDiffAt_snd
      le_top).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt ((chartAt E y.1).open_source.mem_nhds (mem_chart_source ..))] with p hp
    rw [inTangentCoordinates_eq _ _ _ (by trivial) (by rw [zero,zero]; exact hp),
      tangentBundleCore_coordChange_model_space, ContinuousLinearMap.comp_id]
    simp only [zero]
    rfl
  have normal (x : S) (z y : A) (hy : D x y) : B (z - d x (l x z)) y = 0 := by
    have h := mfderiv_comp_apply_of_eq 0 (hi.mdifferentiable (by simp) x) (diff x) (zero x) z
    rw [hd, mfderiv_eq_fderiv] at h
    erw [← h]
    exact norm x z y hy
  have amb : ContMDiff (ME).tangent J ⊤ (fun p : TangentBundle ME S => d p.proj p.2) := by
    simp_rw [← hd]
    exact (contMDiff_snd_tangentBundle_modelSpace A J).comp (hi.contMDiff_tangentMap (by simp))
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hi, by simpa only [hd] using! fun x => (p x).inj, by simpa only [hd],
    ⟨_,amb.comp vert, fun x z => ⟨(im x _).mpr ⟨l x z,rfl⟩, normal x z⟩⟩,
    ⟨_,hR.comp ((Bundle.contMDiff_proj (TangentSpace ME)).prodMk amb), ?_, ?_⟩, ?_⟩
  · simpa using zero
  · intro x
    ext v
    have h := mfderiv_comp_apply_of_eq 0 (diff x) (d x).mdifferentiableAt (map_zero _) v
    rw [ContinuousLinearMap.mfderiv_eq] at h
    erw [h]
    symm
    exact (p x).inj (sub_eq_zero.mp (hB _ (normal x _ _ ((im x _).mpr
      ⟨(show E from v) - l x (d x v),map_sub ..⟩))))
  · intro f hf
    let j : A ≃ₗ[ℝ] Module.Dual ℝ A := .ofInjectiveOfFinrankEq B
      ((injective_iff_map_eq_zero _).mpr fun x e => hB x (by rw [e]; rfl)) Subspace.dual_finrank_eq.symm
    let k := ((j.symm.toLinearMap).comp LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap
    let g := k ∘ fderiv ℝ f
    have hg : ContDiff ℝ ∞ g := k.contDiff.comp (hf.fderiv_right (by simp))
    refine ⟨fun x => l x (g x), (vert.of_le le_top).comp
      (contMDiff_id.prodMk (hg.comp_contMDiff (hi.of_le le_top))), fun x v => ?_⟩
    have h := normal x (g x) (d x v) ((im x _).mpr ⟨v,rfl⟩)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
    have h' := mfderiv_comp_apply x (hf.contMDiff.mdifferentiable (by simp) _)
      (hi.mdifferentiable (by simp) x) v
    rw [hd, mfderiv_eq_fderiv] at h'
    rw [hd]
    refine h.symm.trans ?_
    exact (DFunLike.congr_fun (j.apply_symm_apply (fderiv ℝ f x.val).toLinearMap) (d x v)).trans h'.symm

end GS

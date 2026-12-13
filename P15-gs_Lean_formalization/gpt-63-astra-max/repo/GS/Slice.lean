module
public import GS.Orbit
public import GS.Gauge
public import Mathlib.Analysis.Calculus.Implicit

@[expose] public section

/-! # Local coordinates for the normalized factors

Only local injectivity and coverage will matter. The derivative of the
anchor constraints is onto: infinitesimal phase changes on the rows and
columns give a right inverse. The implicit function theorem then removes
exactly those directions. -/
noncomputable section
open Set Filter Matrix Module
open scoped Topology ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
namespace GS
set_option backward.isDefEq.respectTransparency false

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma slice {A : Type} [TopologicalSpace A] {P T : A → Prop} {x : A} {f : E → A}
    (hf : Param P x f) (sub : ∀ y, T y → P y) {g : E → F} {d : E →L[ℝ] F}
    (hd : HasStrictFDerivAt g d 0) (sur : d.range = ⊤) (h₀ : g 0 = 0)
    (cut : ∀ᶠ z in 𝓝 0, T (f z) ↔ g z = 0)
    (dim : finrank ℝ F + finrank ℝ V = finrank ℝ E) : ∃ p : V → A, Param T x p := by
  have := FiniteDimensional.complete ℝ E
  have dim' := d.toLinearMap.finrank_range_add_finrank_ker
  rw [show LinearMap.range d.toLinearMap = ⊤ from sur,finrank_top] at dim'
  let j : V ≃L[ℝ] d.ker := .ofFinrankEq (Nat.add_left_cancel (dim.trans dim'.symm))
  let e := hd.implicitToOpenPartialHomeomorph g d sur
  have a : 0 ∈ e.source := hd.mem_implicitToOpenPartialHomeomorph_source sur
  have b : e 0 = (0,0) := by simp [e,h₀]
  let m (v : V) := ((0:F),j v)
  have cm : Continuous m := by unfold m; fun_prop
  have m0 : m 0 = e 0 := by simp [m,b]
  refine ⟨f ∘ e.symm ∘ m,by rw [Function.comp_apply,Function.comp_apply,m0,e.left_inv a,hf.center],?_,?_⟩
  · obtain ⟨U,hU,inj,h⟩ := hf.good
    have t := cm.tendsto' _ _ m0
    have he := (e.tendsto_symm a).comp t
    refine ⟨_,inter_mem (t (e.open_target.mem_nhds (e.map_source a))) (inter_mem (he hU) (he cut)),?_,?_⟩
    · intro u hu v hv eq
      exact j.injective (congrArg Prod.snd (e.symm.injOn hu.1 hv.1 (inj hu.2.1 hv.2.1 eq)))
    · intro v hv
      exact ⟨hv.2.2.mpr (by simpa [e,m] using congrArg Prod.fst (e.right_inv hv.1)),
        (h _ hv.2.1).2.comp (f := e.symm ∘ m) ((e.continuousAt_symm hv.1).comp cm.continuousAt)⟩
  · intro U hU
    have t := j.symm.continuousAt.comp (e.continuousAt a).snd |>.tendsto
    simp [b,Function.comp_def] at t
    filter_upwards [hf.cover _ (inter_mem (e.open_source.mem_nhds a) (inter_mem cut (t hU)))] with y hy
    intro h
    obtain ⟨z,⟨hz,kz,uz⟩,rfl⟩ := hy (sub y h)
    refine ⟨_,uz,?_⟩
    have l : m (j.symm (e z).2) = e z := by simp [m,e,Prod.ext_iff,kz.mp h]
    simp only [Function.comp_apply,l,e.left_inv hz]

variable {K : Type} [RCLike K] {q : ℕ} {o : Fin q}

attribute [local instance] matrixAlgebra

abbrev Phases (K : Type) [RCLike K] (o : Fin q) := (Fin q → Sk K) × (Rest o → Sk K)

def jets (o : Fin q) (Q : M K q) : M K q →L[ℝ] Phases K o :=
  LinearMap.toContinuousLinearMap {
    toFun A := (fun i => skewAdjointPart ℝ (A i o / Q i o),
      fun j => skewAdjointPart ℝ (A o j / Q o j))
    map_add' := by intros; simp [add_div]; exact ⟨rfl,rfl⟩
    map_smul' := by intros; simp [smul_div_assoc]; exact ⟨rfl,rfl⟩ }

lemma jets_surj {Q : M K q} (o : Fin q) (u : IsU Q) (h : Full Q) :
    ((jets o Q).comp (Q • (Sk (M K q)).subtypeL)).range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  rintro ⟨x,y⟩
  let b (j : Fin q) : Sk K := if e : j = o then 0 else y ⟨j,e⟩ - x o
  let D (v : Fin q → Sk K) := diagonal (fun i => (v i).val)
  have k (v) : D v ∈ skewAdjoint (M K q) := by
    unfold D; rw [skewAdjoint.mem_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_neg]
    congr 1; exact funext fun i => (v i).property
  let z : Sk (M K q) := ⟨Qᴴ * D x * Q + D b,(skewAdjoint _).add_mem (skewAdjoint.conjugate' (k x) Q) (k b)⟩
  refine ⟨z,?_⟩
  have m (i j) : skewAdjointPart ℝ ((Q * z.val) i j / Q i j) = x i + b j := by
    have v : (Q * z.val) i j / Q i j = (x i + b j).val := by
      simp only [z,Matrix.mul_add,Matrix.mul_assoc,u.cancel',Matrix.add_apply,D,mul_diagonal,diagonal_mul]
      rw [div_eq_iff (h i j),Submodule.coe_add,add_mul,mul_comm (b j).val]
    rw [v]; exact DFunLike.congr_fun (skewAdjointPart_comp_subtype_skewAdjoint ℝ) (x i + b j)
  change (jets o Q) (Q * z.val) = _
  simp +contextual [jets,Prod.ext_iff,funext_iff,m,b,Subtype.forall]

open RCLike
lemma clean_param {Q : M K q} (o : Fin q) (hQ : IsU Q) (h : Full Q)
    (dim : finrank ℝ (Phases K o) + finrank ℝ V = finrank ℝ (Sk (M K q))) :
    ∃ p : V → M K q, Param (Clean o Q) Q p := by
  let J := jets o Q
  obtain ⟨F,u,c,fu,d⟩ := unit_chart (G := M K q) hQ
  have d := J.hasFDerivAt.comp _ d
  have s := (J.contDiff.comp c).contDiffAt.hasStrictFDerivAt' d (by simp)
  have t : ∀ᶠ z in 𝓝 (0 : Sk (M K q)), Clean o Q (F z) ↔ (J ∘ F) z = 0 := by
    have k : ∀ᶠ z in 𝓝 0, ∀ i j, 0 < re (F z i j / Q i j) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      have l : Continuous fun z => re (F z i j / Q i j) := by have := c.continuous; fun_prop
      exact l.continuousAt.eventually (lt_mem_nhds (by simp [u.center,div_self (h i j)]))
    filter_upwards [k] with z hz
    have phase (z : K) : skewAdjointPart ℝ z = 0 ↔ im z = 0 := by
      simp [Subtype.ext_iff,skewAdjointPart_apply_coe,invOf_eq_inv,sub_eq_zero,
        star_def,eq_comm (a := z),conj_eq_iff_im]
    simp [Clean,show IsU (F z) from fu z,Prod.ext_iff,funext_iff,J,jets,Subtype.forall,Rest,
      nonneg_iff,(hz _ _).le,phase]
    grind
  have clean : Clean o Q (F 0) := by
    rw [u.center]; exact ⟨hQ,fun i j _ => by simp [div_self (h i j)]⟩
  exact slice u (fun _ a => a.1) s (jets_surj o hQ h) (t.self_of_nhds.mp clean) t dim
end GS

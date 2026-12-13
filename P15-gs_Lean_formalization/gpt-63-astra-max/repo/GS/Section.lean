module
public import GS.Basic
public import GS.Box
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-! # The isolated fibre obstruction

A local section of a continuous map to a vector space must fill a neighbourhood
of any isolated fibre in a Euclidean chart. Indeed, translate the section a
little in chart coordinates. Its composite with the map still hits zero, by
Brouwer. This rules out a thin section directly, with no dimension, sphere
or homology calculations. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology
namespace GS
variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [TopologicalSpace P]

lemma section_open {s : C(E,F)} {r : C(F,E)} {V : Set E} {U J : Set F} {x : F}
    (hv : V ∈ 𝓝 0) (hu : U ∈ 𝓝 x) (le : J ⊆ U)
    (h : ∀ y ∈ V, r (s y) = y ∧ s y ∈ J) (h₀ : ∀ y ∈ U, r y = 0 → y = x) : J ∈ 𝓝 x := by
  obtain ⟨e0,m⟩ := h 0 (mem_of_mem_nhds hv)
  obtain rfl := h₀ _ (le m) e0
  let M := Fin (Module.finrank ℝ E) → ℝ
  let j : M ≃L[ℝ] E := .ofFinrankEq (Module.finrank_fin_fun ℝ)
  obtain ⟨e,he,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (j.continuous.tendsto' _ _ (map_zero j) (inter_mem hv (s.continuous.continuousAt (interior_mem_nhds.mpr hu))))
  let w (p : F × M) := s (j p.2) - p.1 + s 0
  have c : Continuous w := by unfold w; fun_prop
  have all : ∀ᶠ y in 𝓝 (s 0), ∀ z ∈ closedBall (0:M) e,
      w (y,z) ∈ U ∧ ‖z - j.symm (r (w (y,z)))‖ < e := by
    have cw : Continuous fun p => ‖p.2 - j.symm (r (w p))‖ := by fun_prop
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro z hz
    obtain ⟨v,u⟩ : j z ∈ V ∩ s ⁻¹' interior U := sub hz
    exact ((c.tendsto' (s 0,z) (s (j z)) (by simp [w])).eventually (mem_interior_iff_mem_nhds.mp u)).and
      (cw.continuousAt.eventually_lt continuousAt_const (by simp [w,(h _ v).1,he]))
  filter_upwards [all] with y hy
  obtain ⟨z,hz,k⟩ := Box.hit he (fun z => j.symm (r (w (y,z)))) (by fun_prop) fun z h => (hy z h).2
  have e : s (j z) = y := by simpa [w,sub_eq_zero] using h₀ _ (hy z hz).1 (by simpa using k)
  exact e ▸ (h _ (sub hz).1).2

lemma descend {K : Set P} (k : IsCompact K) {f : P → F} {g : P → E}
    (cf : ContinuousOn f K) (cg : ContinuousOn g K)
    (h : ∀ x ∈ K, ∀ y ∈ K, f x = f y → g x = g y) :
    ∃ r : C(F,E), ∀ x ∈ K, r (f x) = g x := by
  have := isCompact_iff_compactSpace.mp k
  let j : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := .ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have : TietzeExtension.{0} E := .of_homeo j.toHomeomorph
  let p : C(K,f '' K) := ⟨imageFactorization f K,(continuousOn_iff_continuous_domRestrict.mp cf).subtype_mk _⟩
  let q : C(K,E) := ⟨_,continuousOn_iff_continuous_domRestrict.mp cg⟩
  have u : Topology.IsQuotientMap p := .of_surjective_continuous imageFactorization_surjective p.continuous
  have v : FactorsThrough q p := fun x y e => h _ x.property _ y.property (congrArg Subtype.val e)
  obtain ⟨r,er⟩ := (u.lift q v).exists_restrict_eq (k.image_of_continuousOn cf).isClosed
  exact ⟨r,fun x hx => congr($er (p ⟨x,hx⟩)).trans congr($(u.lift_comp q v) ⟨x,hx⟩)⟩

variable {X : Type} [TopologicalSpace X] {S : Set X} {x : X}

lemma chart_coords (h : EuclideanAtSubset S x) :
    ∃ (n : ℕ) (c : X → EuclideanSpace ℝ (Fin n)) (U : Set X), U ∈ 𝓝 x ∧
      ContinuousOn c (S ∩ U) ∧ InjOn c (S ∩ U) ∧ Filter.map c (𝓝[S] x) = 𝓝 (c x) := by
  obtain ⟨hx,W,hw,hxw,n,V,hv,⟨e⟩⟩ := h
  let y : ↥(S ∩ W) := ⟨x,hx,hxw⟩
  let c := extend Subtype.val (Subtype.val ∘ e) (fun _ => 0)
  have hc : (S ∩ W).domRestrict c = Subtype.val ∘ e := funext fun t =>
    Subtype.val_injective.extend_apply (Subtype.val ∘ e) (fun _ => 0) t
  have hw' : W ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hxw)
  refine ⟨n,c,W,hw.mem_nhds hxw,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,hc]
    exact continuous_subtype_val.comp e.continuous
  · rw [injOn_iff_injective,hc]
    exact Subtype.val_injective.comp e.injective
  · rw [← nhdsWithin_inter_of_mem' hw',← map_nhds_subtype_val y,Filter.map_map]
    change Filter.map ((S ∩ W).domRestrict c) _ = 𝓝 ((S ∩ W).domRestrict c y)
    rw [hc,← Filter.map_map,e.map_nhds_eq,map_nhds_subtype_val]
    exact nhdsWithin_eq_nhds.mpr (hv.mem_nhds (e y).property)
end GS

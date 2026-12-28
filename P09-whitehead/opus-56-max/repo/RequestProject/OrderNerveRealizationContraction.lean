module

public import RequestProject.OrderNerveCellularSingularChains
public import RequestProject.UniversalOrderChainBridge
public import RequestProject.PresPosetConnected

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v
namespace FiniteChains.Comb
open CategoryTheory Simplicial Topology
open scoped Classical
/-- Vertices comparable with a chosen vertex; their induced nerve is its closed star. -/
def orderNerveVertexStar (P : Type) [PartialOrder P] (v : P) : Set P :=
  {a | a ≤ v ∨ v ≤ a}

/-- Identity vertex maps induce identity maps of the actual realization. -/
theorem orderNerveRealizationMap_id (P : Type) [PartialOrder P]
    (x : orderNerveRealization P) : orderNerveRealizationMap id monotone_id x = x := by
  change SSet.toTop.map (𝟙 _) x = x
  aesop

/-- Every order isomorphism induces a homeomorphism of the actual realizations. -/
def orderNerveRealizationOrderIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : orderNerveRealization P ≃ₜ orderNerveRealization Q where
  toFun := orderNerveRealizationMap e e.monotone
  invFun := orderNerveRealizationMap e.symm e.symm.monotone
  left_inv x := by
    rw [orderNerveRealizationMap_comp]
    have he : e.symm ∘ e = id := by
      aesop
    grind [orderNerveRealizationMap_id]
  right_inv x := by
    rw [orderNerveRealizationMap_comp]
    have he : e ∘ e.symm = id := by
      aesop
    grind [orderNerveRealizationMap_id]
  continuous_toFun := (orderNerveRealizationMap e e.monotone).hom.continuous
  continuous_invFun := (orderNerveRealizationMap e.symm e.symm.monotone).hom.continuous

namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A poset covering reflects order among vertices comparable with one fixed vertex. -/
theorem le_of_le_vertexStar (hf : IsPosetCover f) {a b v : P}
    (ha : a ∈ orderNerveVertexStar P v) (hb : b ∈ orderNerveVertexStar P v)
    (h : f a ≤ f b) : a ≤ b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hf.le_of_le_below ha hb h
  · exact ha.trans hb
  · have hia  := hf.up_inj ha (le_refl v) (le_antisymm (h.trans (hf.mono hb)) (hf.mono ha))
    have hib  := hf.down_inj hb (le_refl v) (le_antisymm (hf.mono hb) ((hf.mono ha).trans h))
    grind
  · exact hf.le_of_le_above ha hb h

/-- The covering projection restricts to the comparable-vertex star. -/
def vertexStarMap (hf : IsPosetCover f) (v : P) :
    orderNerveVertexStar P v → orderNerveVertexStar Q (f v) :=
  fun a => ⟨f a.val, a.property.elim (fun h => Or.inl (hf.mono h))
    (fun h => Or.inr (hf.mono h))⟩

/-- The actual comparable-vertex stars of a poset cover are order isomorphic. -/
def vertexStarOrderIso (hf : IsPosetCover f) (v : P) :
    orderNerveVertexStar P v ≃o orderNerveVertexStar Q (f v) where
  toEquiv := Equiv.ofBijective (hf.vertexStarMap v) (by
    constructor
    · intro a b h
      have he  := congrArg Subtype.val h
      apply Subtype.ext
      exact le_antisymm (hf.le_of_le_vertexStar a.property b.property he.le)
        (hf.le_of_le_vertexStar b.property a.property he.symm.le)
    · intro q
      rcases q.property with hq | hq
      · obtain ⟨a, ⟨hav, hfa⟩, _⟩ := hf.down v q.val hq
        exact ⟨⟨a, Or.inl hav⟩, Subtype.ext hfa⟩
      · obtain ⟨a, ⟨hva, hfa⟩, _⟩ := hf.up v q.val hq
        exact ⟨⟨a, Or.inr hva⟩, Subtype.ext hfa⟩)
  map_rel_iff' := by
    intro a b
    exact ⟨fun h => hf.le_of_le_vertexStar a.property b.property h, fun h => hf.mono h⟩

/-- The closed vertex stars have genuinely homeomorphic actual realizations. -/
def vertexStarRealizationHomeomorph (hf : IsPosetCover f) (v : P) :
    orderNerveRealization (orderNerveVertexStar P v) ≃ₜ
      orderNerveRealization (orderNerveVertexStar Q (f v)) :=
  orderNerveRealizationOrderIso (hf.vertexStarOrderIso v)

end IsPosetCover
/-- The actual open vertex star, defined by positivity of its global coordinate. -/
def orderNerveRealizationOpenStar (P : Type) [PartialOrder P] (v : P) :
    Set (orderNerveRealization P) := {x | 0 < orderNerveRealizationCoordinates P x v}

/-- Coordinate positivity defines an open subset of the actual realization. -/
theorem orderNerveRealizationOpenStar_isOpen (P : Type) [PartialOrder P] (v : P) :
    IsOpen (orderNerveRealizationOpenStar P v) := isOpen_Ioi.preimage ((continuous_apply v).comp
    (orderNerveRealizationCoordinates P).continuous)

/-- On simplex interiors, open-star membership is exactly vertex membership. -/
theorem orderNerveRealizationSimplex_mem_openStar_iff {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj n) (hz : ∀ i, 0 < z.down.weights i) (v : P) :
    orderNerveRealizationSimplex P s z ∈ orderNerveRealizationOpenStar P v ↔
      v ∈ Set.range s.obj := by
  have he := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun p => if p = v then 1 else 0) s)
  change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) v =
    orderNerveAffineSimplex (fun p => if p = v then 1 else 0) s z at he
  change 0 < _ ↔ _
  rw [he]
  exact orderNerveAffineSimplex_indicator_pos_iff s z hz v

/-- Actual open vertex stars cover the whole realization. -/
theorem orderNerveRealizationOpenStar_cover (P : Type) [PartialOrder P]
    (x : orderNerveRealization P) : ∃ v, x ∈ orderNerveRealizationOpenStar P v := by
  obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
  refine ⟨s.val.obj 0, ?_⟩
  grind [orderNerveRealizationSimplex_mem_openStar_iff]

/-- Every point of an open star lies in the genuine comparable-vertex CW carrier. -/
theorem orderNerveRealizationOpenStar_subset_subcomplex {P : Type} [PartialOrder P]
    (v : P) : orderNerveRealizationOpenStar P v ⊆
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
        Set (orderNerveRealization P)) := by
  intro x hx
  obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
  rw [← he] at hx ⊢
  obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz v).mp hx
  apply orderNerveRealizationSimplex_supported _ s.val _ ⟨z, rfl⟩
  intro j
  rcases le_total j i with h | h
  · exact Or.inl (hi ▸ leOfHom (s.val.map (homOfLE h)))
  · exact Or.inr (hi ▸ leOfHom (s.val.map (homOfLE h)))

/-- Open stars over distinct lifts of one vertex are disjoint. -/
theorem IsPosetCover.realizationOpenStar_disjoint {P Q : Type}
    [PartialOrder P] [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)
    {a b : P} (hab : a ≠ b) (he : f a = f b) :
    Disjoint (orderNerveRealizationOpenStar P a) (orderNerveRealizationOpenStar P b) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  rw [← hx] at hxa hxb
  obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz a).mp hxa
  obtain ⟨j, hj⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz b).mp hxb
  have hij : f (s.val.obj i) = f (s.val.obj j) := by grind
  rcases le_total i j with h | h
  · have hs := hf.up_inj (le_refl _)
      (leOfHom (s.val.map (homOfLE h))) hij
    grind
  · have hs := hf.up_inj (le_refl _)
      (leOfHom (s.val.map (homOfLE h))) hij.symm
    grind

/-- The preimage of an open star is exactly the union of stars at its lifted vertices. -/
theorem orderNerveRealizationMap_mem_openStar_iff {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) (hf : Monotone f)
    (x : orderNerveRealization P) (q : Q) :
    orderNerveRealizationMap f hf x ∈ orderNerveRealizationOpenStar Q q ↔
      ∃ p : P, f p = q ∧ x ∈ orderNerveRealizationOpenStar P p := by
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  rw [← hx]
  have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s.val)
  change orderNerveRealizationMap f hf (orderNerveRealizationSimplex P s.val z) =
    _ at hn
  rw [hn, orderNerveRealizationSimplex_mem_openStar_iff _ z hz]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨s.val.obj i, hi, ?_⟩
    grind [orderNerveRealizationSimplex_mem_openStar_iff]
  · rintro ⟨p, hp, hxp⟩
    obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz p).mp hxp <;> aesop

/-- Viewing a subset inside a containing carrier preserves its actual subspace topology. -/
def orderNerveNestedCarrierHomeomorph {X : Type} [TopologicalSpace X]
    (S C : Set X) (h : S ⊆ C) : S ≃ₜ {x : C // x.val ∈ S} where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- The actual supported closed-star carriers are homeomorphic under a poset cover. -/
def vertexStarCarrierHomeomorph (hf : IsPosetCover f) (v : P) :
    (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
      Set (orderNerveRealization P)) ≃ₜ
    (orderNerveRealizationSubcomplex Q (orderNerveVertexStar Q (f v)) :
      Set (orderNerveRealization Q)) :=
  (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v)).symm.trans
    ((hf.vertexStarRealizationHomeomorph v).trans
      (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar Q (f v))))

/-- The closed-star carrier homeomorphism agrees with the actual realized projection. -/
theorem vertexStarCarrierHomeomorph_coe (hf : IsPosetCover f) (v : P)
    (x : (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
      Set (orderNerveRealization P))) :
    (hf.vertexStarCarrierHomeomorph v x).val = orderNerveRealizationMap f hf.mono x.val := by
  obtain ⟨y, rfl⟩ := (orderNerveRealizationSubtypeHomeomorph
    _).surjective x
  change (orderNerveRealizationSubtypeHomeomorph _
    (hf.vertexStarRealizationHomeomorph v
      ((orderNerveRealizationSubtypeHomeomorph _).symm
        _))).val = _
  erw [Homeomorph.symm_apply_apply, orderNerveRealizationSubtypeHomeomorph_coe]
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

/-- On a lifted closed star, the center coordinate is preserved by the projection. -/
theorem vertexStarCarrier_coordinate (hf : IsPosetCover f) (v : P)
    (x : (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
      Set (orderNerveRealization P))) :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf.mono x.val) (f v) =
      orderNerveRealizationCoordinates P x.val v := by
  obtain ⟨y, rfl⟩ := (orderNerveRealizationSubtypeHomeomorph
    _).surjective x
  change orderNerveAffineRealization _
    _ =
    orderNerveAffineRealization _
      _
  erw [orderNerveAffineRealization_natural, orderNerveAffineRealization_natural,
    orderNerveAffineRealization_natural]
  have hv : (((fun q => if q = f v then 1 else 0) ∘ f) ∘
      (Subtype.val : orderNerveVertexStar P v → P)) =
      ((fun p => if p = v then (1 : ℝ) else 0) ∘ Subtype.val) := by
    funext p
    have he : f p.val = f v ↔ p.val = v := by
      constructor
      · intro h
        rcases p.property with hp | hp
        · exact hf.down_inj hp (le_refl v) h
        · exact hf.up_inj hp (le_refl v) h
      grind
    grind
  grind

/-- Each lifted open star is genuinely homeomorphic to its target open star. -/
def vertexOpenStarHomeomorph (hf : IsPosetCover f) (v : P) :
    orderNerveRealizationOpenStar P v ≃ₜ orderNerveRealizationOpenStar Q (f v) :=
  (orderNerveNestedCarrierHomeomorph _ _
    (orderNerveRealizationOpenStar_subset_subcomplex v)).trans
    (((hf.vertexStarCarrierHomeomorph v).subtype (p := fun x =>
      x.val ∈ orderNerveRealizationOpenStar P v) (q := fun x =>
      x.val ∈ orderNerveRealizationOpenStar Q (f v)) (by
        intro x
        change (0 < orderNerveRealizationCoordinates P x.val v) ↔
          (0 < _)
        erw [hf.vertexStarCarrierHomeomorph_coe, hf.vertexStarCarrier_coordinate])).trans
      (orderNerveNestedCarrierHomeomorph _ _
        (orderNerveRealizationOpenStar_subset_subcomplex (f v))).symm)

/-- The open-sheet homeomorphism is the actual realized projection. -/
theorem vertexOpenStarHomeomorph_coe (hf : IsPosetCover f) (v : P)
    (x : orderNerveRealizationOpenStar P v) :
    (hf.vertexOpenStarHomeomorph v x).val = orderNerveRealizationMap f hf.mono x.val := hf.vertexStarCarrierHomeomorph_coe v
    ⟨x.val, orderNerveRealizationOpenStar_subset_subcomplex v x.property⟩

end IsPosetCover
end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Simplicial
open scoped unitInterval Classical
/-- Compact parameter families are continuous on a realization exactly when they
are continuous on each of its simplices. -/
theorem orderNerveRealization_continuous_prod_iff (P : Type) [PartialOrder P]
    {T X : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [TopologicalSpace X]
    (f : T × orderNerveRealization P → X) :
    Continuous f ↔ ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
      Continuous (fun p : T × SimplexCategory.toTop.obj n =>
        f (p.1, orderNerveRealizationSimplex P s p.2)) := by
  constructor
  · fun_prop
  · intro h
    let g : orderNerveRealization P → C(T, X) := fun x => ⟨_, (by
      intro x
      obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
      exact (h n s).comp (continuous_id.prodMk continuous_const) : ∀ x, Continuous (fun t  => f (t, x))) x⟩
    exact (ContinuousMap.continuous_uncurry_of_continuous ⟨g, (by
      apply (orderNerveRealization_continuous_iff P g).mpr
      intro n s
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (h n s).comp continuous_swap)⟩).comp continuous_swap

/-- Two simplices whose vertices are pairwise cross-comparable lie in an actual
common simplex, with explicit simplex operators for both inclusions. -/
theorem orderNerveSimplex_common {P : Type} [PartialOrder P] {n k : SimplexCategory}
    (s : (nerve P).obj (Opposite.op n)) (t : (nerve P).obj (Opposite.op k))
    (hc : ∀ i j, s.obj i ≤ t.obj j ∨ t.obj j ≤ s.obj i) :
    ∃ (m : SimplexCategory) (u : (nerve P).obj (Opposite.op m))
      (a : n ⟶ m) (b : k ⟶ m),
      (nerve P).map a.op u = s ∧ (nerve P).map b.op u = t := by
  classical
  let A : Set P := Set.range s.obj ∪ Set.range t.obj
  have hA : IsChain (· ≤ ·) A := by
    intro x hx y hy _
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases le_total i j with h | h
        · exact Or.inl (leOfHom (s.map (homOfLE h)))
        · exact Or.inr (leOfHom (s.map (homOfLE h)))
      · exact hc i j
    · rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (hc j i).symm
      · rcases le_total i j with h | h
        · exact Or.inl (leOfHom (t.map (homOfLE h)))
        · exact Or.inr (leOfHom (t.map (homOfLE h)))
  letI : Fintype A := ((Set.finite_range s.obj).union (Set.finite_range t.obj)).fintype
  letI : LinearOrder A :=
    { Subtype.partialOrder _ with
      le_total := fun x y => hA.total x.property y.property
      toDecidableLE := Subtype.decidableLE
      toDecidableLT := Subtype.decidableLT
      toDecidableEq := Subtype.instDecidableEq }
  letI : Nonempty A := ⟨⟨s.obj 0, Or.inl ⟨0, rfl⟩⟩⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := A)))
  let e : A ≃o Fin (r + 1) := (Fintype.orderIsoFinOfCardEq A hr).symm
  let u : (nerve P).obj (Opposite.op ⦋r⦌) :=
    (show Monotone (fun i : Fin (r + 1) => (e.symm i).val) from
      fun _ _ h => e.symm.monotone h).functor
  let a : n ⟶ ⦋r⦌ := SimplexCategory.mkHom
    ⟨fun i => e ⟨s.obj i, Or.inl ⟨i, rfl⟩⟩,
      fun _ _ h => e.monotone (leOfHom (s.map (homOfLE h)))⟩
  let b : k ⟶ ⦋r⦌ := SimplexCategory.mkHom
    ⟨fun i => e ⟨t.obj i, Or.inr ⟨i, rfl⟩⟩,
      fun _ _ h => e.monotone (leOfHom (t.map (homOfLE h)))⟩
  refine ⟨⦋r⦌, u, a, b, ?_, ?_⟩
  · exact CategoryTheory.Functor.ext (fun i =>
      congrArg Subtype.val (e.symm_apply_apply ⟨s.obj i, Or.inl ⟨i, rfl⟩⟩))
  · exact CategoryTheory.Functor.ext (fun i =>
      congrArg Subtype.val (e.symm_apply_apply ⟨t.obj i, Or.inr ⟨i, rfl⟩⟩))

/-- Adjoining a vertex comparable with every vertex of a simplex gives a larger
simplex, together with a simplex operator containing the original one. -/
theorem orderNerveSimplex_extend_vertex {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) (v : P)
    (hv : ∀ i, s.obj i ≤ v ∨ v ≤ s.obj i) :
    ∃ (m : SimplexCategory) (u : (nerve P).obj (Opposite.op m))
      (a : n ⟶ m) (j : Fin (m.len + 1)),
      (nerve P).map a.op u = s ∧ u.obj j = v := by
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common s (ComposableArrows.mk₀ v)
    (fun i _ => hv i)
  exact ⟨m, u, a, b.toOrderHom 0, ha, congrArg (fun t : ComposableArrows P 0 => t.obj 0) hb⟩

/-- Straight-line interpolation inside a topological simplex. -/
def topologicalSimplexBlend {n : SimplexCategory}
    (t : I) (z w : SimplexCategory.toTop.obj n) : SimplexCategory.toTop.obj n :=
  ULift.up ((TopologicalSingular.simplexCoordinates n.len).symm
    ⟨(1 - (t : ℝ)) • (TopologicalSingular.simplexCoordinates n.len z.down).val +
      (t : ℝ) • (TopologicalSingular.simplexCoordinates n.len w.down).val,
      convex_stdSimplex ℝ _ (TopologicalSingular.simplexCoordinates n.len z.down).property
        (TopologicalSingular.simplexCoordinates n.len w.down).property
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩)

theorem topologicalSimplexBlend_continuous {n : SimplexCategory} :
    Continuous (fun p : I × (SimplexCategory.toTop.obj n × SimplexCategory.toTop.obj n) =>
      topologicalSimplexBlend p.1 p.2.1 p.2.2) := by
  unfold topologicalSimplexBlend
  fun_prop

theorem orderNerveAffineSimplex_blend {P : Type} [PartialOrder P] (v : P → ℝ)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (t : I) (z w : SimplexCategory.toTop.obj n) :
    orderNerveAffineSimplex v s (topologicalSimplexBlend t z w) =
      (1 - (t : ℝ)) * orderNerveAffineSimplex v s z +
        (t : ℝ) * orderNerveAffineSimplex v s w := by
  simp  [orderNerveAffineSimplex, topologicalSimplexBlend,
    add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

/-- The affine interpolation formula in global coordinates. -/
theorem orderNerveRealizationCoordinates_blend {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (t : I) (z w : SimplexCategory.toTop.obj n) (p : P) :
    orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s (topologicalSimplexBlend t z w)) p =
      (1 - (t : ℝ)) * orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s z) p +
      (t : ℝ) * orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s w) p := by
  have h z := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s)
  change ∀ z, orderNerveAffineRealization _
    (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z at h
  change orderNerveAffineRealization _ _ =
    _ * orderNerveAffineRealization _ _ +
    t * orderNerveAffineRealization _ _
  grind [orderNerveAffineSimplex_blend]

/-- A vertex comparable with the whole poset can be joined affinely to every
realization point, with a uniquely prescribed global coordinate vector. -/
theorem orderNerveRealization_cone_exists {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (t : I) (x : orderNerveRealization P) :
    ∃ y : orderNerveRealization P, ∀ p,
      orderNerveRealizationCoordinates P y p =
        (1 - (t : ℝ)) * orderNerveRealizationCoordinates P x p +
        (t : ℝ) * (if v = p then 1 else 0) := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨m, u, a, j, hs, hj⟩ := orderNerveSimplex_extend_vertex s v (fun i => hv (s.obj i))
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex u j
  rw [hj] at hw
  have hz := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a u)
  change orderNerveRealizationSimplex P u (SimplexCategory.toTop.map a z) =
    orderNerveRealizationSimplex P ((nerve P).map a.op u) z at hz
  rw [hs] at hz
  refine ⟨orderNerveRealizationSimplex P u
    (topologicalSimplexBlend t (SimplexCategory.toTop.map a z) w), fun p => ?_⟩
  rw [orderNerveRealizationCoordinates_blend, hz, hw,
    orderNerveRealizationCoordinates_vertex]

/-- The affine cone towards a universally comparable vertex. -/
def orderNerveRealizationCone {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (t : I) (x : orderNerveRealization P) :
    orderNerveRealization P := (orderNerveRealization_cone_exists v hv t x).choose

theorem orderNerveRealizationCone_coordinates {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (t : I) (x : orderNerveRealization P) (p : P) :
    orderNerveRealizationCoordinates P (orderNerveRealizationCone v hv t x) p =
      (1 - (t : ℝ)) * orderNerveRealizationCoordinates P x p +
      (t : ℝ) * (if v = p then 1 else 0) :=
  (orderNerveRealization_cone_exists v hv t x).choose_spec p

/-- The affine cone is jointly continuous in the weak CW topology, without any
local finiteness hypothesis on the poset. -/
theorem orderNerveRealizationCone_continuous {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) :
    Continuous (fun tx : I × orderNerveRealization P =>
      orderNerveRealizationCone v hv tx.1 tx.2) := by
  apply (orderNerveRealization_continuous_prod_iff P _).mpr
  intro n s
  obtain ⟨m, u, a, j, hs, hj⟩ := orderNerveSimplex_extend_vertex s v (fun i => hv (s.obj i))
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex u j
  rw [hj] at hw
  have hz (z : SimplexCategory.toTop.obj n) := congrArg (fun k => k z)
    (orderNerveRealizationSimplex_operator P a u)
  have he : (fun tx : I × SimplexCategory.toTop.obj n =>
      orderNerveRealizationCone v hv tx.1 (orderNerveRealizationSimplex P s tx.2)) =
      (fun tx => orderNerveRealizationSimplex P u
        (topologicalSimplexBlend tx.1 (SimplexCategory.toTop.map a tx.2) w)) := by
    funext tx
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_blend, hw,
      orderNerveRealizationCoordinates_vertex]
    have hz' := hz tx.2
    change orderNerveRealizationSimplex P u (SimplexCategory.toTop.map a tx.2) =
      orderNerveRealizationSimplex P ((nerve P).map a.op u) tx.2 at hz'
    rw [hs] at hz'
    rw [hz']
  rw [he]
  exact (orderNerveRealizationSimplex P u).hom.continuous.comp
    (topologicalSimplexBlend_continuous.comp
      (continuous_fst.prodMk (((SimplexCategory.toTop.map a).hom.continuous.comp
        continuous_snd).prodMk continuous_const)))

@[simp] theorem orderNerveRealizationCone_zero {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (x : orderNerveRealization P) :
    orderNerveRealizationCone v hv 0 x = x := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRealizationCone_one {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (x : orderNerveRealization P) :
    orderNerveRealizationCone v hv 1 x = orderNerveRealizationVertex v := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_vertex]

/-- A poset with a universally comparable vertex has contractible realization. -/
theorem orderNerveRealization_contractible_of_comparable {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) : ContractibleSpace (orderNerveRealization P) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨orderNerveRealizationVertex v, ⟨?_⟩⟩
  exact
    { toFun := _
      continuous_toFun := orderNerveRealizationCone_continuous v hv
      map_zero_left := fun x => orderNerveRealizationCone_zero v hv x
      map_one_left := fun x => orderNerveRealizationCone_one v hv x }

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
/-- Closed vertex-star carriers are contractible in the actual CW topology. -/
theorem orderNerveRealization_closedStar_contractible {P : Type} [PartialOrder P] (v : P) :
    ContractibleSpace (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
      Set (orderNerveRealization P)) := by
  let a : orderNerveVertexStar P v := ⟨v, Or.inl le_rfl⟩
  letI := orderNerveRealization_contractible_of_comparable a (fun p => p.property)
  exact (orderNerveRealizationSubtypeHomeomorph _).symm.contractibleSpace

open Simplicial
/-- Paths lying in a simply connected subspace are homotopic in the ambient
space, with their endpoints fixed. -/
theorem paths_homotopic_of_range_subset {X : Type} [TopologicalSpace X]
    {A : Set X} (hA : IsSimplyConnected A) {a b : X} (p q : Path a b)
    (hp : Set.range p ⊆ A) (hq : Set.range q ⊆ A) : p.Homotopic q := by
  letI : SimplyConnectedSpace A := hA
  have ha  := hp p.source_mem_range
  have hb  := hp p.target_mem_range
  let p' : Path (⟨a, ha⟩ : A) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let q' : Path (⟨a, ha⟩ : A) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic p' q').map
    ⟨Subtype.val, continuous_subtype_val⟩

/-- Two vertices of a canonical simplex can be joined inside that simplex. -/
theorem orderNerveRealizationSimplex_exists_path {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (i j : Fin (n.len + 1)) :
    ∃ p : Path (orderNerveRealizationVertex (s.obj i))
        (orderNerveRealizationVertex (s.obj j)),
      Set.range p ⊆ Set.range (orderNerveRealizationSimplex P s) := by
  obtain ⟨z, hz⟩ := orderNerveRealizationVertex_mem_simplex s i
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s j
  let p := (PathConnectedSpace.joined z w).somePath.map
    (orderNerveRealizationSimplex P s).hom.continuous
  refine ⟨p.cast hz.symm hw.symm, ?_⟩
  rintro x ⟨t, rfl⟩
  aesop

/-- A realized comparable edge, chosen inside its canonical one-simplex. -/
def orderNerveRealizationEdgePath {P : Type} [PartialOrder P]
    {a b : P} (h : a ≤ b) : Path (orderNerveRealizationVertex a)
      (orderNerveRealizationVertex b) :=
  (orderNerveRealizationSimplex_exists_path (n := ⦋1⦌) (ComposableArrows.mk₁ (homOfLE h))
    (0 : Fin 2) (1 : Fin 2)).choose

/-- A comparable edge stays in any closed vertex star containing its endpoints. -/
theorem orderNerveRealizationEdgePath_supported {P : Type} [PartialOrder P]
    {a b : P} (h : a ≤ b) (v : P) (ha : a ≤ v ∨ v ≤ a) (hb : b ≤ v ∨ v ≤ b) :
    Set.range (orderNerveRealizationEdgePath h) ⊆
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
        Set (orderNerveRealization P)) := by
  apply (orderNerveRealizationSimplex_exists_path  _
      0 1).choose_spec.trans
  apply orderNerveRealizationSimplex_supported _
  simp_all [orderNerveVertexStar]

theorem orderNerveRealizationVertex_mem_closedStar {P : Type} [PartialOrder P]
    {p v : P} (hp : p ≤ v ∨ v ≤ p) :
    orderNerveRealizationVertex p ∈
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
        Set (orderNerveRealization P)) := by
  classical
  intro q hq
  by_cases he : p = q
  · subst q
    exact (hq hp).elim
  · simp  [orderNerveRealizationCoordinates_vertex, if_neg he]

/-- A chain of three vertices gives the actual topological triangle relation. -/
theorem orderNerveRealizationEdgePath_trans {P : Type} [PartialOrder P]
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    (orderNerveRealizationEdgePath (hab.trans hbc)).Homotopic
      ((orderNerveRealizationEdgePath hab).trans (orderNerveRealizationEdgePath hbc)) := by
  letI := orderNerveRealization_closedStar_contractible b
  apply paths_homotopic_of_range_subset
    (A := orderNerveRealizationSubcomplex P (orderNerveVertexStar P b)) (by
        change SimplyConnectedSpace _
        infer_instance)
  · grind [orderNerveRealizationEdgePath_supported]
  · rw [Path.trans_range]
    exact Set.union_subset
      (orderNerveRealizationEdgePath_supported hab b (Or.inl hab) (Or.inl le_rfl))
      (orderNerveRealizationEdgePath_supported hbc b (Or.inl le_rfl) (Or.inr hbc))

/-- Comparable vertices and their canonical edge paths form a functor to the
actual topological fundamental groupoid of the realization. -/
def orderNerveRealizationFundamentalFunctor (P : Type) [PartialOrder P] :
    P ⥤ FundamentalGroupoid (orderNerveRealization P) where
  obj p := FundamentalGroupoid.mk (orderNerveRealizationVertex p)
  map h := Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath (leOfHom h))
  map_id a := Quotient.sound (by
    letI := orderNerveRealization_closedStar_contractible a
    apply paths_homotopic_of_range_subset
      (A := orderNerveRealizationSubcomplex P (orderNerveVertexStar P a)) (by
          change SimplyConnectedSpace _
          infer_instance)
    all_goals grind [orderNerveRealizationEdgePath_supported, orderNerveRealizationVertex_mem_closedStar])
  map_comp f g := Quotient.sound (orderNerveRealizationEdgePath_trans (leOfHom f) (leOfHom g))

open scoped Classical

/-- All open vertex stars that contain the entire singular simplex. -/
def orderNerveSingularStarIndices {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) : Set P :=
  {v | ∀ z, σ z ∈ orderNerveRealizationOpenStar P v}

/-- Every star containing a simplex also contains each of its faces. -/
theorem orderNerveSingularStarIndices_face {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) (n + 1))
    (i : Fin (n + 2)) :
    orderNerveSingularStarIndices σ ⊆
      orderNerveSingularStarIndices (TopologicalSingular.face i σ) := fun v hv z => hv _

/-- The common closed-star subposet of every star containing a singular simplex.
Taking all such stars makes this carrier monotone under passage to faces. -/
def orderNerveSingularCarrier {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) : Set P :=
  {p | ∀ v ∈ orderNerveSingularStarIndices σ, p ≤ v ∨ v ≤ p}

theorem orderNerveSingularCarrier_face {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) (n + 1))
    (i : Fin (n + 2)) :
    orderNerveSingularCarrier (TopologicalSingular.face i σ) ⊆ orderNerveSingularCarrier σ := by
  grind [orderNerveSingularStarIndices_face, orderNerveSingularCarrier]

theorem orderNerveSingularStarIndices_subset_carrier {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) :
    orderNerveSingularStarIndices σ ⊆ orderNerveSingularCarrier σ := fun p hp v hv => ((by
        obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P (σ (stdSimplex.vertex 0))
        rw [(by
          ext v
          rw [← he]
          exact orderNerveRealizationSimplex_mem_openStar_iff s.val z hz v : {v | _} = Set.range s.val.obj)]
        refine ⟨Set.finite_range s.val.obj, ?_⟩
        rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ _
        rcases le_total i j with hij | hij
        · exact Or.inl (leOfHom (s.val.map (homOfLE hij)))
        · exact Or.inr (leOfHom (s.val.map (homOfLE hij))) : {v | (σ (stdSimplex.vertex 0)) ∈ orderNerveRealizationOpenStar P v}.Finite ∧
          IsChain (· ≤ ·) {v | (σ (stdSimplex.vertex 0)) ∈ orderNerveRealizationOpenStar P v}).2.mono
        (fun _ h => h (stdSimplex.vertex 0)) : IsChain (· ≤ ·) (orderNerveSingularStarIndices σ)).total hp hv

/-- The whole singular simplex lies in its genuine supported CW carrier. -/
theorem orderNerveSingularSimplex_mem_carrier {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    (z : TopologicalSingular.Domain n) :
    σ z ∈ (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ) :
      Set (orderNerveRealization P)) := by
  intro p hp
  by_contra he
  apply hp
  intro v hv
  by_contra hcomp
  exact he (orderNerveRealizationOpenStar_subset_subcomplex v (hv z) p hcomp)

theorem orderNerveSingularCarrier_subcomplex_contractible {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) :
    ContractibleSpace (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ) :
      Set (orderNerveRealization P)) := by
  letI := (by
    obtain ⟨v, hv⟩ := hσ
    let a : orderNerveSingularCarrier σ :=
      ⟨v, orderNerveSingularStarIndices_subset_carrier σ hv⟩
    exact orderNerveRealization_contractible_of_comparable a (fun p => p.property v hv) : ContractibleSpace (orderNerveRealization (orderNerveSingularCarrier σ)))
  exact (orderNerveRealizationSubtypeHomeomorph _).symm.contractibleSpace

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology TopologicalSingular SingularSubdivision
/-- Every positive-dimensional singular cycle is homologous to one whose
individual simplices each lie in an open vertex star. -/
theorem orderNerveRealization_exists_small_cycle (P : Type) [PartialOrder P]
    (n : ℕ) (c : Chain (orderNerveRealization P) (n + 1)) (hc : boundary n c = 0) :
    ∃ d : Chain (orderNerveRealization P) (n + 1),
      d ∈ smallChains (orderNerveRealizationOpenStar P) (n + 1) ∧
      boundary n d = 0 ∧ d - c ∈ LinearMap.range (boundary (n + 1)) :=
  exists_small_cycle_representative _
    (orderNerveRealizationOpenStar_isOpen P) (orderNerveRealizationOpenStar_cover P) n c hc

end FiniteChains.Comb
namespace FiniteChains.Comb
open scoped Classical
/-- The lower of a vertex and a fixed comparable center. -/
def orderComparableLower {P : Type*} [PartialOrder P] (v p : P) : P :=
  if p ≤ v then p else v

/-- A universally comparable vertex gives explicit augmented nerve fillings
in every degree via the already proved prism contraction. -/
theorem orderNerve_cycle_bounds_of_comparable {P : Type*} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p)
    {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) (hcycle : Nerve.bdry c = 0) :
    ∃ b ∈ Nerve.Inc P, Nerve.bdry b = c :=
  Nerve.exists_bdry_eq_of_cycle _ v
    (by
      intro a b hab
      all_goals grind [orderComparableLower] : Monotone (orderComparableLower v)) fun p => by
      all_goals grind [orderComparableLower]
    fun p => by
      grind [orderComparableLower] hc hcycle

open TopologicalSingular SingularSubdivision
/-- Singular simplices whose whole image is contained in an open vertex star. -/
abbrev OrderSmallSimplex (P : Type) [PartialOrder P] (n : ℕ) :=
  {σ : TopologicalSingular.Simplex (orderNerveRealization P) n //
    (orderNerveSingularStarIndices σ).Nonempty}

/-- The small-chain submodule is genuinely free on the small singular simplices. -/
def orderSmallChainEquiv (P : Type) [PartialOrder P] (n : ℕ) :
    smallChains (orderNerveRealizationOpenStar P) n ≃ₗ[ℤ] (OrderSmallSimplex P n →₀ ℤ) :=
  Finsupp.supportedEquivFinsupp _

def orderSmallSimplexFace {P : Type} [PartialOrder P] {n : ℕ}
    (i : Fin (n + 2)) (σ : OrderSmallSimplex P (n + 1)) : OrderSmallSimplex P n :=
  ⟨TopologicalSingular.face i σ.val, by
    obtain ⟨v, hv⟩ := σ.property
    exact ⟨v, orderNerveSingularStarIndices_face σ.val i hv⟩⟩

def orderSmallSingle {P : Type} [PartialOrder P] {n : ℕ}
    (σ : OrderSmallSimplex P n) (r : ℤ) : smallChains (orderNerveRealizationOpenStar P) n :=
  ⟨Finsupp.single σ.val r, Finsupp.single_mem_supported ℤ r σ.property⟩

theorem orderSmallChainEquiv_symm_single {P : Type} [PartialOrder P] {n : ℕ}
    (σ : OrderSmallSimplex P n) (r : ℤ) :
    (orderSmallChainEquiv P n).symm (Finsupp.single σ r) = orderSmallSingle σ r := by
  apply Subtype.ext
  exact Finsupp.supportedEquivFinsupp_symm_single _ σ r

/-- The free small-chain basis has the actual alternating singular differential. -/
theorem orderSmallSingle_boundary {P : Type} [PartialOrder P] {n : ℕ}
    (σ : OrderSmallSimplex P (n + 1)) (r : ℤ) :
    smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • orderSmallSingle (orderSmallSimplexFace i σ) r := by
  apply Subtype.ext
  change TopologicalSingular.boundary n (Finsupp.single σ.val r) = _
  simp only [TopologicalSingular.boundary_single, Submodule.coe_sum]
  rfl

theorem orderSmallSingle_spans {P : Type} [PartialOrder P] {n : ℕ}
    {M : Type*} [AddCommMonoid M] [Module ℤ M]
    (f g : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] M)
    (h : ∀ σ : OrderSmallSimplex P n, f (orderSmallSingle σ 1) = g (orderSmallSingle σ 1)) :
    f = g := by
  ext c
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  have he : f.comp (orderSmallChainEquiv P n).symm.toLinearMap =
      g.comp (orderSmallChainEquiv P n).symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro σ r
    rw [(by simp : Finsupp.single σ r = r • Finsupp.single σ 1), map_smul, map_smul]
    congr 1
    simpa  [orderSmallChainEquiv_symm_single] using h σ
  simp_all

def orderSmallChosenVertex {P : Type} [PartialOrder P] {n : ℕ}
    (σ : OrderSmallSimplex P n) : P := σ.property.choose

theorem orderSmallChosenVertex_mem {P : Type} [PartialOrder P] {n : ℕ}
    (σ : OrderSmallSimplex P n) :
    orderSmallChosenVertex σ ∈ orderNerveSingularCarrier σ.val :=
  orderNerveSingularStarIndices_subset_carrier σ.val σ.property.choose_spec

/-- The comparison begins by choosing a vertex of a star containing each point. -/
def orderSmallToNerve0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Nerve.Ch P :=
  (Finsupp.linearCombination ℤ (fun σ : OrderSmallSimplex P 0 =>
    FreeAbelianGroup.of [orderSmallChosenVertex σ])).comp (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallToNerve0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) (r : ℤ) :
    orderSmallToNerve0 (orderSmallSingle σ r) = r • FreeAbelianGroup.of [orderSmallChosenVertex σ] := by
  rw [← orderSmallChainEquiv_symm_single]
  simp  [orderSmallToNerve0]

theorem orderSmallToNerve0_length {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    Nerve.lengthProjection 1 (orderSmallToNerve0 c) = orderSmallToNerve0 c := DFunLike.congr_fun (by
    apply orderSmallSingle_spans
    intro σ
    simp [orderSmallToNerve0_single] : (Nerve.lengthProjection 1).toIntLinearMap.comp orderSmallToNerve0 =
      (orderSmallToNerve0 : _ →ₗ[ℤ] Nerve.Ch P)) c

theorem orderSmallToNerve0_boundary {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    Nerve.bdry (orderSmallToNerve0 c) = augmentation c.val • FreeAbelianGroup.of ([] : List P) := DFunLike.congr_fun (by
    apply orderSmallSingle_spans
    intro σ
    change Nerve.bdry _ =
      augmentation (Finsupp.single σ.val 1) • FreeAbelianGroup.of ([] : List P)
    rw [orderSmallToNerve0_single, augmentation_single]
    rfl : Nerve.bdry.toIntLinearMap.comp orderSmallToNerve0 =
      (augmentation.comp (smallChains (orderNerveRealizationOpenStar P) 0).subtype).smulRight
        (FreeAbelianGroup.of ([] : List P))) c

variable {P : Type} [PartialOrder P]

/-- Restrict the comparable-vertex carrier to vertices that actually occur
at some point of the singular simplex. This restriction preserves acyclicity
and makes the carrier respect every vertex subcomplex. -/
def orderNerveTightCarrier {n : ℕ} (σ : Simplex (orderNerveRealization P) n) : Set P :=
  {p | (∃ z, σ z ∈ orderNerveRealizationOpenStar P p) ∧ p ∈ orderNerveSingularCarrier σ}

theorem orderNerveTightCarrier_face {n : ℕ} (σ : Simplex (orderNerveRealization P) (n + 1))
    (i : Fin (n + 2)) : orderNerveTightCarrier (face i σ) ⊆ orderNerveTightCarrier σ := by
  rintro p ⟨⟨z, hz⟩, hp⟩
  exact ⟨⟨_, hz⟩, orderNerveSingularCarrier_face σ i hp⟩

theorem orderNerveStarIndices_subset_tight {n : ℕ} (σ : Simplex (orderNerveRealization P) n) :
    orderNerveSingularStarIndices σ ⊆ orderNerveTightCarrier σ := by
  intro p hp
  exact ⟨⟨stdSimplex.vertex 0, hp _⟩, orderNerveSingularStarIndices_subset_carrier σ hp⟩

theorem orderNerveTightCarrier_acyclic {n : ℕ} (σ : OrderSmallSimplex P n) :
    Nerve.AcyclicIn (orderNerveTightCarrier σ.val) := by
  obtain ⟨v, hv⟩ := σ.property
  have hv' := orderNerveStarIndices_subset_tight σ.val hv
  apply Nerve.acyclicIn_of_subtype _ ⟨v, hv'⟩
  intro c hc hz
  exact orderNerve_cycle_bounds_of_comparable
    (⟨v, hv'⟩ : orderNerveTightCarrier σ.val) (fun p => p.property.2 v hv) hc hz

theorem orderNerveTightCarrier_subset {n : ℕ} (σ : Simplex (orderNerveRealization P) n)
    (A : Set P) (hσ : ∀ z, σ z ∈ orderNerveRealizationSubcomplex P A) :
    orderNerveTightCarrier σ ⊆ A := by
  rintro p ⟨⟨z, hz⟩, _⟩
  by_contra hp
  have he := hσ z p hp
  change 0 < orderNerveRealizationCoordinates P (σ z) p at hz
  rw [he] at hz
  exact lt_irrefl _ hz

/-- The data needed to extend a carried approximation by one degree. -/
structure OrderTightNerveStage (P : Type) [PartialOrder P] (n : ℕ) where
  map : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P
  carrier : ∀ σ : OrderSmallSimplex P n,
    map (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveTightCarrier σ.val)
  homogeneous : ∀ c, Nerve.lengthProjection (n + 1) (map c) = map c
  closed_boundary : ∀ c : smallChains (orderNerveRealizationOpenStar P) (n + 1),
    Nerve.bdry (map (smallBoundary (orderNerveRealizationOpenStar P) n c)) = 0

def orderTightNerveStageZero : OrderTightNerveStage P 0 where
  map := orderSmallToNerve0
  carrier := fun σ => by
    rw [orderSmallToNerve0_single, one_smul]
    apply Nerve.of_mem_incOn (by simp)
    intro p hp
    have hp' : p = orderSmallChosenVertex σ := by simpa using hp
    rw [hp']
    exact orderNerveStarIndices_subset_tight σ.val σ.property.choose_spec
  homogeneous := orderSmallToNerve0_length
  closed_boundary c := by
    rw [orderSmallToNerve0_boundary]
    change augmentation (boundary 0 c.val) • _ = 0
    rw [augmentation_boundary, zero_smul]

/-- Every new simplex can be filled in its own acyclic order carrier. -/
theorem orderTightNerveStage_fill {n : ℕ} (s : OrderTightNerveStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (orderNerveTightCarrier σ.val) ∧
      Nerve.lengthProjection (n + 2) b = b ∧ Nerve.bdry b =
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) := by
  obtain ⟨b, hb, he⟩ := orderNerveTightCarrier_acyclic σ _
    (by
      rw [orderSmallSingle_boundary, map_sum]
      apply AddSubgroup.sum_mem
      intro i _
      rw [map_smul]
      apply AddSubgroup.zsmul_mem
      exact Nerve.incOn_mono (fun _ hp => orderNerveTightCarrier_face σ.val i hp)
        (s.carrier (orderSmallSimplexFace i σ))) (s.closed_boundary _)
  refine ⟨Nerve.lengthProjection (n + 2) b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact s.homogeneous _

def orderTightNerveStageNextMap {n : ℕ} (s : OrderTightNerveStage P n) :
    smallChains (orderNerveRealizationOpenStar P) (n + 1) →ₗ[ℤ] Nerve.Ch P :=
  (Finsupp.linearCombination ℤ (fun σ => (orderTightNerveStage_fill s σ).choose)).comp
    (orderSmallChainEquiv P (n + 1)).toLinearMap

theorem orderTightNerveStageNextMap_single {n : ℕ} (s : OrderTightNerveStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    orderTightNerveStageNextMap s (orderSmallSingle σ 1) =
      (orderTightNerveStage_fill s σ).choose := by
  have he := (orderSmallChainEquiv P (n + 1)).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ (fun τ : OrderSmallSimplex P (n + 1) =>
    (orderTightNerveStage_fill s τ).choose))
      ((orderSmallChainEquiv P (n + 1)) (orderSmallSingle σ 1)) = _
  rw [he, Finsupp.linearCombination_single, one_smul]

theorem orderTightNerveStageNextMap_boundary {n : ℕ} (s : OrderTightNerveStage P n)
    (c : smallChains (orderNerveRealizationOpenStar P) (n + 1)) :
    Nerve.bdry (orderTightNerveStageNextMap s c) =
      s.map (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  have he : Nerve.bdry.toIntLinearMap.comp (orderTightNerveStageNextMap s) =
      s.map.comp (smallBoundary (orderNerveRealizationOpenStar P) n) := by
    apply orderSmallSingle_spans
    intro σ
    change Nerve.bdry (orderTightNerveStageNextMap s (orderSmallSingle σ 1)) = _
    rw [orderTightNerveStageNextMap_single]
    exact (orderTightNerveStage_fill s σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderTightNerveStageNext {n : ℕ} (s : OrderTightNerveStage P n) :
    OrderTightNerveStage P (n + 1) where
  map := orderTightNerveStageNextMap s
  carrier σ := by
    rw [orderTightNerveStageNextMap_single]
    exact (orderTightNerveStage_fill s σ).choose_spec.1
  homogeneous c := by
    have he : (Nerve.lengthProjection (n + 2)).toIntLinearMap.comp
        (orderTightNerveStageNextMap s) = orderTightNerveStageNextMap s := by
      apply orderSmallSingle_spans
      intro σ
      change Nerve.lengthProjection (n + 2)
        (orderTightNerveStageNextMap s (orderSmallSingle σ 1)) = _
      rw [orderTightNerveStageNextMap_single]
      exact (orderTightNerveStage_fill s σ).choose_spec.2.1
    exact DFunLike.congr_fun he c
  closed_boundary c := by
    rw [orderTightNerveStageNextMap_boundary]
    have hd := DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) n) c
    change smallBoundary (orderNerveRealizationOpenStar P) n
      (smallBoundary (orderNerveRealizationOpenStar P) (n + 1) c) = 0 at hd
    rw [hd, map_zero]

/-- A carried approximation exists simultaneously in all dimensions. -/
def orderTightNerveStage (P : Type) [PartialOrder P] :
    (n : ℕ) → OrderTightNerveStage P n
  | 0 => orderTightNerveStageZero
  | n + 1 => orderTightNerveStageNext (orderTightNerveStage P n)

def orderTightToNerve (P : Type) [PartialOrder P] (n : ℕ) :
    smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P :=
  (orderTightNerveStage P n).map

theorem orderTightToNerve_carrier (n : ℕ) (σ : OrderSmallSimplex P n) :
    orderTightToNerve P n (orderSmallSingle σ 1) ∈
      Nerve.IncOn (orderNerveTightCarrier σ.val) :=
  (orderTightNerveStage P n).carrier σ

theorem orderTightToNerve_length (n : ℕ)
    (c : smallChains (orderNerveRealizationOpenStar P) n) :
    Nerve.lengthProjection (n + 1) (orderTightToNerve P n c) = orderTightToNerve P n c :=
  (orderTightNerveStage P n).homogeneous c

theorem orderTightToNerve_boundary (n : ℕ)
    (c : smallChains (orderNerveRealizationOpenStar P) (n + 1)) :
    Nerve.bdry (orderTightToNerve P (n + 1) c) =
      orderTightToNerve P n (smallBoundary (orderNerveRealizationOpenStar P) n c) :=
  orderTightNerveStageNextMap_boundary (orderTightNerveStage P n) c

theorem orderTightToNerve_mem_inc (n : ℕ)
    (c : smallChains (orderNerveRealizationOpenStar P) n) :
    orderTightToNerve P n c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simpa only [map_add] using (Nerve.Inc P).add_mem hd he
  | single σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [hr, map_smul, map_smul, orderSmallChainEquiv_symm_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderTightToNerve_carrier n σ)) r

/-- The tightened approximation respects every induced vertex subcomplex. -/
theorem orderTightToNerve_supported (n : ℕ) (A : Set P)
    (c : smallChains (orderNerveRealizationOpenStar P) n)
    (hc : c.val ∈ subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) n) :
    orderTightToNerve P n c ∈ Nerve.IncOn A := by
  classical
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  have hd : d ∈ Finsupp.supported ℤ ℤ {σ : OrderSmallSimplex P n |
      ∀ z, σ.val z ∈ orderNerveRealizationSubcomplex P A} := by
    rw [subChains_eq_supported, Finsupp.mem_supported] at hc
    rw [Finsupp.mem_supported]
    intro σ hσ
    apply hc
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hσ ⊢
    have he := congrArg (fun e : OrderSmallSimplex P n →₀ ℤ => e σ)
      ((orderSmallChainEquiv P n).apply_symm_apply d)
    change ((orderSmallChainEquiv P n).symm d).val σ.val = d σ at he
    rwa [he]
  exact VertexChains.map_mem_of_supported _ (Nerve.IncOn A).toIntSubmodule
    ((orderTightToNerve P n).comp (orderSmallChainEquiv P n).symm.toLinearMap)
    (by
      intro σ hσ
      change orderTightToNerve P n ((orderSmallChainEquiv P n).symm (Finsupp.single σ 1)) ∈ _
      rw [orderSmallChainEquiv_symm_single]
      exact Nerve.incOn_mono (fun _ hp => orderNerveTightCarrier_subset σ.val A hσ hp)
        (orderTightToNerve_carrier n σ)) hd

end FiniteChains.Comb
namespace FiniteChains.PathReplacement
open Set
open scoped Classical unitInterval
section
/-! Paths can be moved into an open core when its complementary charts are
disjoint simply connected sets with path-connected intersections with the
core. This is the concrete open-cover step for removing two-cell centers.
Pending Lean verification. -/

variable {X ι : Type} [TopologicalSpace X]

theorem range_trans_subset {x y z : X} (p : Path x y) (q : Path y z) {A : Set X}
    (hp : Set.range p ⊆ A) (hq : Set.range q ⊆ A) : Set.range (p.trans q) ⊆ A := by
  grind

theorem range_symm_subset {x y : X} (p : Path x y) {A : Set X}
    (hp : Set.range p ⊆ A) : Set.range p.symm ⊆ A := by
  grind

variable (A : Set X) (U : ι → Set X)
  (hcover : A ∪ ⋃ i, U i = Set.univ)
  (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
  (hpath : ∀ i, IsPathConnected (A ∩ U i))
  (hsc : ∀ i, IsSimplyConnected (U i))

include hcover in
omit [TopologicalSpace X] in
theorem exists_chart {x : X} (hx : x ∉ A) : ∃ i, x ∈ U i := Set.mem_iUnion.mp ((by grind : x ∈ A ∪ ⋃ i, U i).resolve_left hx)

def corePoint (x : X) : X :=
  if hx : x ∈ A then x
  else Classical.choose (hpath (Classical.choose (exists_chart A U hcover hx))).nonempty

theorem corePoint_mem (x : X) : corePoint A U hcover hpath x ∈ A := by
  all_goals grind [corePoint]

theorem corePoint_eq {x : X} (hx : x ∈ A) : corePoint A U hcover hpath x = x :=
  dif_pos hx

include hsc in
theorem point_joined_corePoint {x : X} (hx : x ∉ A) :
    JoinedIn (U (Classical.choose (exists_chart A U hcover hx))) x
      (corePoint A U hcover hpath x) := by
  let i := Classical.choose (exists_chart A U hcover hx)
  exact (hsc i).isPathConnected.joinedIn _ (Classical.choose_spec (exists_chart A U hcover hx)) _ (by
    grind [corePoint])

def coreConnector (x : X) : Path x (corePoint A U hcover hpath x) :=
  if hx : x ∈ A then (Path.refl x).cast rfl (corePoint_eq A U hcover hpath hx)
  else (point_joined_corePoint A U hcover hpath hsc hx).somePath

theorem coreConnector_cast {x : X} (hx : x ∈ A) :
    (coreConnector A U hcover hpath hsc x).cast rfl
      (corePoint_eq A U hcover hpath hx).symm = Path.refl x := by
  apply Path.ext
  simp  [coreConnector, dif_pos hx]

theorem coreConnector_range_of_mem {x : X} (hx : x ∈ A) :
    Set.range (coreConnector A U hcover hpath hsc x) ⊆ A := by
  rintro _ ⟨t, rfl⟩
  simpa  [coreConnector, dif_pos hx] using hx

include hdisj in
theorem coreConnector_range_chart (i : ι) {x : X} (hx : x ∈ U i) :
    Set.range (coreConnector A U hcover hpath hsc x) ⊆ U i := by
  by_cases hxA : x ∈ A
  · rintro _ ⟨t, rfl⟩
    simpa  [coreConnector, dif_pos hxA] using hx
  · let k := Classical.choose (exists_chart A U hcover hxA)
    have hki : k = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec (exists_chart A U hcover hxA)) hx
    rintro _ ⟨t, rfl⟩
    rw [coreConnector]
    aesop

include hcover hdisj hpath hsc in
theorem path_into_core (hA : IsOpen A) (hU : ∀ i, IsOpen (U i))
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (p : Path x y) :
    ∃ q : Path x y, Set.range q ⊆ A ∧ Path.Homotopic p q := by
  let V : Option ι → Set X
    | none => A
    | some i => U i
  have hV : ∀ i, IsOpen (V i) := by
    rintro (_ | i)
    · exact hA
    · exact hU i
  have hcov : Set.univ ⊆ ⋃ i, V i := by
    intro z _
    have hz : z ∈ A ∪ ⋃ i, U i := by rw [hcover]; trivial
    rcases hz with hz | hz
    · exact Set.mem_iUnion.mpr ⟨none, hz⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
  have hlocal : ∀ i {b c : X} (v : Path b c), Set.range v ⊆ V i →
      ∃ w : Path (corePoint A U hcover hpath b) (corePoint A U hcover hpath c),
        Set.range w ⊆ A ∧ Path.Homotopic
          (((coreConnector A U hcover hpath hsc b).symm.trans v).trans
            (coreConnector A U hcover hpath hsc c)) w := by
    rintro (_ | i) b c v hv
    · refine ⟨_, ?_, Path.Homotopic.refl _⟩
      exact range_trans_subset _ _
        (range_trans_subset _ _
          (range_symm_subset _ (coreConnector_range_of_mem A U hcover hpath hsc
            (hv v.source_mem_range))) hv)
        (coreConnector_range_of_mem A U hcover hpath hsc (hv v.target_mem_range))
    · have hb := coreConnector_range_chart A U hcover hdisj hpath hsc i (hv v.source_mem_range)
      have hc := coreConnector_range_chart A U hcover hdisj hpath hsc i (hv v.target_mem_range)
      have hab : corePoint A U hcover hpath b ∈ A ∩ U i :=
        ⟨corePoint_mem A U hcover hpath b,
          hb (coreConnector A U hcover hpath hsc b).target_mem_range⟩
      have hac : corePoint A U hcover hpath c ∈ A ∩ U i :=
        ⟨corePoint_mem A U hcover hpath c,
          hc (coreConnector A U hcover hpath hsc c).target_mem_range⟩
      let hw := (hpath i).joinedIn _ hab _ hac
      refine ⟨hw.somePath, ?_, ?_⟩
      · rintro _ ⟨t, rfl⟩
        exact (hw.somePath_mem t).1
      · apply Comb.paths_homotopic_of_range_subset (hsc i)
        · exact range_trans_subset _ _ (range_trans_subset _ _ (range_symm_subset _ hb) hv) hc
        · rintro _ ⟨t, rfl⟩
          exact (hw.somePath_mem t).2
  obtain ⟨q, hqA, hq⟩ := replace_of_open_cover V hV hcov A
    (corePoint A U hcover hpath) (corePoint_mem A U hcover hpath)
    (coreConnector A U hcover hpath hsc) hlocal p
  let hx' := corePoint_eq A U hcover hpath hx
  let hy' := corePoint_eq A U hcover hpath hy
  refine ⟨q.cast hx'.symm hy'.symm, hqA, ?_⟩
  have h := hq.pathCast hx'.symm hy'.symm
  rw [Path.cast_trans _ _ hx'.symm rfl hy'.symm,
    Path.cast_trans _ _ hx'.symm rfl rfl, Path.cast_symm,
    coreConnector_cast A U hcover hpath hsc hx,
    coreConnector_cast A U hcover hpath hsc hy, Path.cast_rfl_rfl] at h
  have hnorm : Path.Homotopic (((Path.refl x).symm.trans p).trans (Path.refl y)) p :=
    (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p)
  exact hnorm.symm.trans h

end
end FiniteChains.PathReplacement
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Finite one- and two-cycle fillings in the actual covered punctured cube boundaries. -/
variable {V P : Type} [DecidableEq V] [PartialOrder P]

theorem puncturedCubeBoundary_cover_fillings (t : Cube V) (j : V) (b z : CubeCoord)
    (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free) (hbz : b ≠ z)
    (ht : t j = CubeCoord.free) {f : P → PuncturedCubeFace t j b} (hf : IsPosetCover f) :
    (∀ c : StrictOrdEdge P →₀ ℤ, Comb.bdry1 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) d = c) ∧
    (∀ c : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 d = c) := by
  have hupper : ∀ c ,
      c ≤ punctureOpen t j b z hb hz hbz ht c :=
    fun c => coordinate_face_open j z c.1
  have hmiddle : ∀ c ,
      punctureProject t j b z hz hbz ht c ≤ punctureOpen t j b z hb hz hbz ht c :=
    fun c => coordinate_fix_face_open j z c.1
  have hend : ∀ c ,
      punctureProject t j b z hz hbz ht c ≤ punctureOpposite t j b z hz hbz ht :=
    fun c => Davis.coordinateFix_face_mono j z c.2.1
  exact ⟨strict_oneCycle_cover_zigzag hf _ _
    (punctureProject_monotone t j b z hz hbz ht)
    (punctureOpen_monotone t j b z hb hz hbz ht) hupper hmiddle _ hend,
    strict_twoCycle_cover_zigzag hf _ _
    (punctureProject_monotone t j b z hz hbz ht)
    (punctureOpen_monotone t j b z hb hz hbz ht) hupper hmiddle _ hend⟩

/-- A genuine facet puncture supplies its own contraction, with no filling input. -/
theorem ordinary_puncturedCubeBoundary_cover_fillings (t : Cube V) (j : V) (b : CubeCoord)
    (hb : b ≠ CubeCoord.free) (ht : t j = CubeCoord.free)
    {f : P → PuncturedCubeFace t j b} (hf : IsPosetCover f) :
    (∀ c : StrictOrdEdge P →₀ ℤ, Comb.bdry1 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) d = c) ∧
    (∀ c : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) c = 0 →
      ∃ d : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 d = c) := by
  cases b with
  | free => grind
  | pos =>
      exact puncturedCubeBoundary_cover_fillings t j .pos .neg hb
        (by decide) (by decide) ht hf
  | neg =>
      exact puncturedCubeBoundary_cover_fillings t j .neg .pos hb
        (by decide) (by decide) ht hf

variable [Fintype V] {A : CommRel V}

end FiniteChains.Davis
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb Nerve
/-!
# The chosen geometric collapse of the truncated block

`CollapseStep` is the local picture of one elementary collapse in a poset: a free face `f` of a
maximal cell `t` whose punctured boundary is connected, simply connected and has the homology
fillings needed in every cover. `CollapseEquiv` bundles the three comparisons used later: null
homotopies are reflected, loops are represented, and second homology of every poset cover is
unchanged. Every step is an equivalence, equivalences compose, and the actual collapse of the
truncated genus block consists of such steps; so the surviving spine is equivalent to the block.
-/

section General
variable {Q : Type} [PartialOrder Q]

/-- Deleting `f` and then `t` from `C` is an elementary collapse with contractible link. -/
structure CollapseStep (C D : Q → Prop) (f t : Q) : Prop where
  step : ∀ c, D c ↔ (C c ∧ c ≠ f) ∧ c ≠ t
  top : C t
  face : f ≤ t
  ne : t ≠ f
  unique : ∀ x, C x → f ≤ x → x ≠ f → x = t
  maximal : ∀ x, t ≤ x → x = t
  boundary : ∀ x < t, C x
  nonempty : ∃ x, x ≠ f ∧ x < t
  conn : ConnectedIn fun x => x ≠ f ∧ x < t
  simply : SimplyConnectedIn fun x => x ≠ f ∧ x < t
  fills : ∀ {P : Type} [PartialOrder P] {g : P → Q}, IsPosetCover g → ∀ v, g v = t →
    ∀ n, n = 2 ∨ n = 3 → ∀ c ∈ Inc {p // p < v ∧ g p ≠ f}, lengthProjection n c = c →
      Nerve.bdry c = 0 → ∃ y ∈ Inc {p // p < v ∧ g p ≠ f}, Nerve.bdry y = c

/-- The comparisons between two subposets that survive a collapse. -/
structure CollapseEquiv (C D : Q → Prop) : Prop where
  sub : ∀ x, D x → C x
  inj : InjIn C D
  surj : SurjIn C D
  cover : ∀ {P : Type} [PartialOrder P] {g : P → Q}, IsPosetCover g →
    GeneratesDegreeIn (C ∘ g) (D ∘ g) 3 ∧ ReflectsBoundsIn (C ∘ g) (D ∘ g) 3

theorem CollapseEquiv.refl (C : Q → Prop) : CollapseEquiv C C where
  sub _ := id
  inj := .refl C
  surj := .refl C
  cover _ := ⟨fun z hz _ h => ⟨z, hz, 0, zero_mem _, h, by simp⟩, fun _ _ _ h => h⟩

theorem CollapseEquiv.trans {C D E : Q → Prop} (h : CollapseEquiv C D) (k : CollapseEquiv D E) :
    CollapseEquiv C E where
  sub x hx := h.sub x (k.sub x hx)
  inj := .trans k.sub h.inj k.inj
  surj := .trans k.sub h.surj k.surj
  cover hg := ⟨generatesDegreeIn_trans (fun _ => h.sub _) (h.cover hg).1 (k.cover hg).1,
    reflectsBoundsIn_trans (fun _ => k.sub _) (h.cover hg).2 (k.cover hg).2⟩

theorem CollapseStep.equiv {C D : Q → Prop} {f t : Q} (S : CollapseStep C D f t) :
    CollapseEquiv C D := by
  classical
  obtain rfl : D = _ := funext fun c => propext (S.step c)
  have hJ : (fun x => (C x ∧ x ≠ f) ∧ x ≤ t ∧ x ≠ t) = fun x => x ≠ f ∧ x < t :=
    funext fun x => propext ⟨fun h => ⟨h.1.2, h.2.1.lt_of_ne h.2.2⟩,
      fun h => ⟨⟨S.boundary x h.2, h.1⟩, h.2.le, h.2.ne⟩⟩
  let r x := if x = f then t else x
  have ⟨_, h1, h2, h3, h4, h5, _, h6, h7, h8, _⟩ := S
  have hr x y (hx : C x) (hy : C y) (h : x ≤ y) : r x ≤ r y := by grind [h4 y hy]
  have hB x (hx : C x) : C (r x) ∧ r x ≠ f := by grind
  have hfix x (hx : C x ∧ x ≠ f) : r x = x := ite_eq_right hx.2
  have hle x : x ≤ r x := by grind
  refine ⟨fun _ h => h.1.1, .trans (fun _ h => h.1) (.of_retraction r hr hB hfix) (.union
    (B := (· ≤ t)) (fun x y h hx hy => ?_) ?_), .trans (fun _ h => h.1)
    (.of_retraction r hr hB hfix hle) (.of_maximal (fun x _ => h5 x) (hJ ▸ h6) (hJ ▸ h7)),
    fun {P} _ g hg => ?_⟩
  · by_cases h' : y = t
    · exact .inr ⟨h' ▸ h, h'.le⟩
    · exact .inl ⟨⟨hx, fun i => h' (h5 y (i ▸ h))⟩, hy, h'⟩
  · have : (fun x => ((C x ∧ x ≠ f) ∧ x ≠ t) ∧ x ≤ t) = _ :=
      .trans (funext fun x => propext (by tauto)) hJ
    exact this ▸ h8
  · have hf := cover_freeFace_homology hg S.top S.face S.ne S.unique
    have hlink n (hn : n = 2 ∨ n = 3) v (hv : g v = t) :
        FillsDegreeIn (fun p => (C (g p) ∧ g p ≠ f) ∧ p < v) n := by
      obtain ⟨x, hxf, hxt⟩ := S.nonempty
      exact fillsDegreeIn_congr
        (fun p => ⟨fun h => ⟨⟨S.boundary _ (hv ▸ hg.strictMono h.1), h.2⟩, h.1⟩,
          fun h => ⟨h.2, h.1.2⟩⟩)
        (fillsDegreeIn_of_subtype
          ⟨_, ((hg.puncturedLowerOrderIso v f).symm ⟨x, hv ▸ hxt, hxf⟩).2⟩ (S.fills hg v hv n hn))
    have ht := maximalFamily_homology (C := fun p => C (g p) ∧ g p ≠ f) (T := fun p => g p = t)
      (fun _ h => h ▸ ⟨S.top, S.ne⟩)
      (fun p hp x _ hx => (hg.up_inj le_rfl hx
        (hp.trans (S.maximal _ (hp ▸ hg.mono hx)).symm)).symm) (hlink 2 (.inl rfl))
      (hlink 3 (.inr rfl))
    exact ⟨generatesDegreeIn_trans (fun _ h => h.1) (generatesDegreeIn_of_acyclicRelIn hf.1) ht.1,
      reflectsBoundsIn_trans (fun _ h => h.1) (hf.2 3) ht.2⟩

end General

variable (q : ℕ) [NeZero q]

abbrev GenusCollapsePair := Cube (GenusVertex q) ×
  (Cube (GenusVertex q) ⊕ Finset (GenusVertex q))

/-- The cells surviving the recorded pairs `left`. -/
def genusCollapseStage (left : List (GenusCollapsePair q)) (c : GenusTruncatedCell q) : Prop :=
  truncatedFaceIndex c ∉ left.map Prod.snd ∧
    match c with
    | .inl d => qCubeToCoordinate d.1 ∉ left.map Prod.fst
    | .inr _ => True

/-- Every admissible coordinate cube of positive dimension is an actual retained cell. -/
theorem exists_oldCell_of_coordinate (c : Cube (GenusVertex q))
    (hc : freeSet c ∈ (ASC.orderComplex (GenusVertex q)).faces) (hne : (freeSet c).Nonempty) :
    ∃ d : QOld (cmpRel (GenusVertex q)), qCubeToCoordinate d.1 = c := by
  have hs : IsSimplex (cmpRel (GenusVertex q)) (freeSet c) :=
    isSimplex_cmpRel_iff.mpr fun a ha b hb => by
      by_cases hab : a = b
      · exact .inl hab.le
      · exact hc ha hb hab
  have hd : qCubeToCoordinate (coordinateToQCube ⟨c, hs⟩) = c := coordinateToQCube_toCoordinate _
  exact ⟨⟨_, fun h => hne.ne_empty h.1⟩, hd⟩

variable {q}

variable (q) in
/-- A top cube has a genuine old vertex on its boundary different from any deleted two-face.
Use the negative value on every free coordinate, so the removed positive vertex is avoided. -/
theorem genus_top_boundary_nonempty (f : GenusTruncatedCell q)
    (hf : truncatedCellDimension f = 2) (t : QOld (cmpRel (GenusVertex q)))
    (ht : t.1.spx.card = 3) :
    ∃ x : GenusTruncatedCell q, x ≠ f ∧ x < Sum.inl t := by
  classical
  let v : QCube (cmpRel (GenusVertex q)) := {
    spx := ∅
    sgn := fun j => if j ∈ t.1.spx then 1 else t.1.sgn j
    isSimplex := isSimplex_empty
    sgn_eq_zero := by simp }
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < t.1.spx.card)
  have hv : ¬ (v.spx = ∅ ∧ v.sgn = 0) := by
    rintro ⟨_, hs⟩
    have hh := congrFun hs j
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if j ∈ t.1.spx then (1 : ZMod 2) else t.1.sgn j) = 0 at hh
    rw [if_pos hj] at hh
    exact h10 hh
  let w : QOld (cmpRel (GenusVertex q)) := ⟨v, hv⟩
  have hw : (Sum.inl w : GenusTruncatedCell q) ≤ Sum.inl t := by
    refine ⟨Finset.empty_subset _, ?_⟩
    intro k hk
    simp [w, v, hk]
  have hdim : truncatedCellDimension (Sum.inl w : GenusTruncatedCell q) = 0 := rfl
  refine ⟨Sum.inl w, ?_, lt_of_le_of_ne hw ?_⟩
  · intro he
    have hh := congrArg truncatedCellDimension he
    omega
  · intro he
    have hh := congrArg truncatedCellDimension he
    change truncatedCellDimension (Sum.inl w : GenusTruncatedCell q) = t.1.spx.card at hh
    omega

theorem genus_collapse_equiv (right left : List (GenusCollapsePair q))
    (hl : genusChainCollapse q = left ++ right) :
    CollapseEquiv (genusCollapseStage q left) (genusCollapseStage q (left ++ right)) := by
  induction right generalizing left with
  | nil => simpa using CollapseEquiv.refl _
  | cons p right ih =>
    obtain ⟨f, t, S⟩ := (by
      have hp : p ∈ genusChainCollapse q := by simp [hl]
      obtain ⟨t, f, rfl⟩ := (by
        classical
        have hc := genusChainCollapse_isPairCollapse q
        have ht := mem_topCubes.mp (hc.top_mem hp)
        obtain ⟨t, htc⟩ := exists_oldCell_of_coordinate q p.1 ht.1
          (Finset.card_pos.mp (by have := ht.2; omega))
        have hi := hc.pair_inc hp
        obtain ⟨p, g | σ⟩ := p <;> simp only [spineInc] at hi <;> split at hi
        · next hg =>
          obtain ⟨j, _, hjL, _⟩ := mem_cofaces.mp hi
          obtain ⟨f, hfc⟩ := exists_oldCell_of_coordinate q g
            (fun a ha b hb => hjL (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb))
            (Finset.card_pos.mp (by omega))
          exact ⟨t, .inl f, by simp [truncatedFaceIndex, htc, hfc]⟩
        · simp at hi
        · next hσ =>
          exact ⟨t, .inr ⟨σ, Finset.card_pos.mp (by have := hσ.2; omega),
            isSimplex_cmpRel_iff.mpr fun a ha b hb => by
              by_cases hab : a = b
              · exact .inl hab.le
              · exact hσ.1 ha hb hab⟩, by simp [truncatedFaceIndex, htc]⟩
        · simp at hi : ∃ (t : QOld (cmpRel (GenusVertex q))) (f : GenusTruncatedCell q),
          p = (qCubeToCoordinate t.1, truncatedFaceIndex f))
      have hC := genusChainCollapse_isPairCollapse q
      have h2 := genus_removedFace_dimension q f (List.mem_map.mpr ⟨_, hp, rfl⟩)
      have h3 {d : QOld (cmpRel (GenusVertex q))} {r} (hr : (qCubeToCoordinate d.1, r) ∈
          genusChainCollapse q) : d.1.spx.card = 3 :=
        (genus_oldCell_removed_iff_dimension_three q d).mp (List.mem_map.mpr ⟨_, hr, rfl⟩)
      have h3t : truncatedCellDimension (.inl t : GenusTruncatedCell q) = 3 := h3 hp
      have hS := (hl ▸ hC).suffix
      have inj : Function.Injective fun d : QOld (cmpRel (GenusVertex q)) => qCubeToCoordinate d.1 :=
        fun d e h => Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext h))
      obtain ⟨h4, h5, h6⟩ := (by
        have h3 : t.1.spx.card = 3 := (genus_oldCell_removed_iff_dimension_three q t).mp
          (List.mem_map.mpr ⟨_, hp, rfl⟩)
        have hi := (genusChainCollapse_isPairCollapse q).pair_inc hp
        cases f with
        | inl s =>
          have ho : t.1.sgn ≠ 0 := fun hs => genusChainCollapse_old_face_nonpositive q _ _ hp
            (by simpa using qCubeToCoordinate_sgn_zero t.1 hs)
          refine ⟨ordinaryTruncatedBoundary_connectedIn ho hi,
            ordinaryTruncatedBoundary_simplyConnectedIn ho hi, fun {P} _ g hg v hv n hn => ?_⟩
          have key : ∀ x, x = Sum.inl t → ∀ {R : Type} [PartialOrder R]
              {h : R → {c : GenusTruncatedCell q // c < x ∧ c ≠ .inl s}}, IsPosetCover h →
              (∀ c, Comb.bdry1 (strictOrderCx R) c = 0 → ∃ d, Comb.bdry2 (strictOrderCx R) d = c) ∧
              ∀ c, Comb.bdry2 (strictOrderCx R) c = 0 → ∃ d, strictOrdBoundary3 d = c := by
            rintro _ rfl R _ h hh
            obtain ⟨j, b, hb, htj, hs⟩ := exists_facet_coordinates_of_inc s t hi
            exact ordinary_puncturedCubeBoundary_cover_fillings _ j b hb htj
              (hh.postcomp_orderIso (ordinaryTruncatedBoundaryOrderIso ho j b hs))
          have hk := key _ hv (hg.puncturedLower_isPosetCover v _)
          rcases hn with rfl | rfl
          · exact nerve_oneCycle_filling_of_strict hk.1
          · exact nerve_twoCycle_filling_of_strict hk.2
        | inr σ =>
          have he : qCubeToCoordinate t.1 = posCube σ.1 := by
            simp only [spineInc, truncatedFaceIndex] at hi
            split at hi
            · exact Finset.mem_singleton.mp hi
            · simp at hi
          have hs : t.1.spx = σ.1 := by simpa using congrArg freeSet he
          have h0 : t.1.sgn = 0 := by
            funext v
            have := qCubeToCoordinate_parity t.1 v
            by_cases hv : v ∈ σ.1 <;> simp_all [posCube]
          have hne : t.1.spx.Nonempty := hs ▸ σ.2.1
          obtain rfl : σ = fullCutCell t hne := Subtype.ext hs.symm
          refine ⟨positiveCutPuncturedBoundary_connectedIn t hne h0 h3,
            positiveCutPuncturedBoundary_simplyConnectedIn t hne h0 h3,
            fun {P} _ g hg v hv n _ c hc _ h => ?_⟩
          have key : ∀ x, x = Sum.inl t → ∀ c ∈ Inc {c : GenusTruncatedCell q //
              c < x ∧ c ≠ .inr (fullCutCell t hne)}, Nerve.bdry c = 0 → ∃ y ∈ Inc _, Nerve.bdry y = c := by
            rintro _ rfl
            exact positiveCutPuncturedBoundary_acyclic t hne h0 h3
          exact exists_bdry_eq_of_cycle_of_orderIso (hg.puncturedLowerOrderIso v _) (key _ hv) c hc h : ConnectedIn (fun x : GenusTruncatedCell q => x ≠ f ∧ x < .inl t) ∧
        SimplyConnectedIn (fun x : GenusTruncatedCell q => x ≠ f ∧ x < .inl t) ∧
        ∀ {P : Type} [PartialOrder P] {g : P → GenusTruncatedCell q}, IsPosetCover g → ∀ v,
          g v = .inl t → ∀ n, n = 2 ∨ n = 3 → ∀ c ∈ Inc {p // p < v ∧ g p ≠ f},
            lengthProjection n c = c → Nerve.bdry c = 0 →
              ∃ y ∈ Inc {p // p < v ∧ g p ≠ f}, Nerve.bdry y = c)
      have hle {c} (hc : c ≤ Sum.inl t) : truncatedFaceIndex c ∉ left.map Prod.snd := fun hm => by
        obtain ⟨⟨r, _⟩, hr, rfl⟩ := List.mem_map.mp hm
        exact (hl ▸ hC).prefix_faces_avoid_suffix_tops hr List.mem_cons_self
          (truncatedCell_inc_of_le c t hc
            (genus_removedFace_dimension q c (List.mem_map.mpr ⟨(r, truncatedFaceIndex c), by simp [hl, hr], rfl⟩)) (h3 hp)
            (genus_simplex_mem_faces q t.1.isSimplex))
      have hmax (x : GenusTruncatedCell q) (hx : .inl t ≤ x) : x = .inl t := by
        have := genusTruncatedCell_dimension_le_three q x
        have := truncatedCellDimension_monotone hx
        exact (truncatedCell_eq_of_le_of_dimension_eq hx (by omega)).symm
      refine ⟨f, .inl t, fun c => ?_, ⟨hle le_rfl, ((Collapse.mem_remainingTops _ _ _).mp hS.1).2⟩,
        truncatedCell_le_of_inc f t (hC.pair_inc hp), fun h => by simp [← h, h3t] at h2,
        fun x hx hfx hxf => ?_, hmax, fun c hc => ⟨hle hc.le, ?_⟩,
        genus_top_boundary_nonempty q f h2 t (h3 hp), h4, h5, h6⟩
      · cases c <;> simp [genusCollapseStage, truncatedFaceIndex_injective.eq_iff, inj.eq_iff] <;> tauto
      · have h7 := truncatedCellDimension_strictMono (lt_of_le_of_ne hfx hxf.symm)
        have h8 := genusTruncatedCell_dimension_le_three q x
        cases x with
        | inr σ => have := genus_cutCell_dimension_le_two q σ; omega
        | inl d =>
          have hd : d.1.spx.card = 3 := show truncatedCellDimension (.inl d) = 3 by omega
          have hL := genus_simplex_mem_faces q d.1.isSimplex
          have := hS.2.1 ▸ Finset.mem_inter.mpr ⟨truncatedCell_inc_of_le f d hfx h2 hd hL,
            (Collapse.mem_remainingTops _ _ _).mpr ⟨mem_topCubes.mpr ⟨by simpa, by simpa⟩, hx.2⟩⟩
          exact congrArg _ (inj (Finset.mem_singleton.mp this))
      · cases c with
        | inr σ => trivial
        | inl d =>
          intro hm
          obtain ⟨⟨_, r⟩, hr, rfl⟩ := List.mem_map.mp hm
          have := truncatedCellDimension_strictMono hc
          have : truncatedCellDimension (.inl d : GenusTruncatedCell q) = 3 := h3 (r := r) (by simp [hl, hr])
          omega : ∃ f t, CollapseStep (genusCollapseStage q left) (genusCollapseStage q (left ++ [p])) f t)
    simpa using S.equiv.trans (ih (left ++ [p]) (by simpa using hl))

variable (q)

/-- The actual surviving spine is equivalent to the whole truncated block. -/
theorem genusSpine_equiv : CollapseEquiv (fun _ : GenusTruncatedCell q => True)
    (· ∈ genusSpineCellSet q) := by
  convert genus_collapse_equiv (genusChainCollapse q) [] rfl using 1
  · funext c; cases c <;> simp [genusCollapseStage]
  · exact funext fun c => propext (genusSpineCellSet_iff_survives q c)

/-- The spine and the block have the same H2 in every poset cover, with arbitrary sheets. -/
theorem genusSpine_cover_homology {P : Type} [PartialOrder P] {f : P → GenusTruncatedCell q}
    (hf : IsPosetCover f) :
    GeneratesDegreeIn (fun _ : P => True) (fun p => f p ∈ genusSpineCellSet q) 3 ∧
    ReflectsBoundsIn (fun _ : P => True) (fun p => f p ∈ genusSpineCellSet q) 3 :=
  (genusSpine_equiv q).cover hf

theorem genusSpineToOld_pi1 : ⇑(pi1Map (genusSpineToOld q) (spineBase q)) =
    pi1Map (orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)) (spineBase q) ∘
      strictOrderPi1Equiv (P := GenusSpineCell q) (spineBase q) := by
  funext z
  obtain ⟨p⟩ := z
  exact congrArg Pi1.mk (by simp [genusSpineToOld, mapPath, Hom.comp, Loop])

theorem genusSpineToOld_pi1_injective :
    Function.Injective (pi1Map (genusSpineToOld q) (spineBase q)) := by
  classical
  rw [genusSpineToOld_pi1]
  refine (pi1Map_injective_of_cocycles (D := fun _ _ => True) (fun _ => .of_forall fun _ => trivial)
    _ (fun G _ c => ?_) _).comp (MulEquiv.injective _)
  let g (x : GenusTruncatedCell q) : GenusSpineCell q :=
    if h : x ∈ genusSpineCellSet q then ⟨x, h⟩ else spineBase q
  have hg x y (hx : x ∈ genusSpineCellSet q) (hy : y ∈ genusSpineCellSet q) (h : x ≤ y) :
      g x ≤ g y := by simp only [g, hx, hy, dite_true]; exact h
  obtain ⟨d, hd, h⟩ := (genusSpine_equiv q).inj (fun x y => c.val (g x) (g y))
    fun x y z hx hy hz h h' => c.comp (hg x y hx hy h) (hg y z hy hz h')
  have hi (x : GenusSpineCell q) : x.1 ≤ oldCellIncl (genusSpineCellToOld q x) :=
    truncatedCell_le_retraction x.1
  refine ⟨fun _ x y => d (oldCellIncl x) (oldCellIncl y),
    fun x => d x.1 (oldCellIncl (genusSpineCellToOld q x)), fun _ x y z _ _ _ h h' =>
      hd trivial trivial trivial (oldCellIncl_monotone h) (oldCellIncl_monotone h'), fun _ x y hxy => ?_⟩
  change d x.1 _ * d _ _ = _ * d y.1 _
  rw [hd trivial trivial trivial (hi x) (oldCellIncl_monotone (genusSpineCellToOld_monotone q hxy)),
    ← hd trivial trivial trivial (show x.1 ≤ y.1 from hxy) (hi y), h _ _ x.2 y.2 hxy]
  simp [g]

def genusSpineToOldPi1Equiv :
    Pi1 (genusSpineCx q) (spineBase q) ≃*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q)))) ((genusSpineToOld q).onV (spineBase q)) :=
  MulEquiv.ofBijective (pi1Map (genusSpineToOld q) (spineBase q))
    ⟨genusSpineToOld_pi1_injective q, by
      classical
      rw [genusSpineToOld_pi1]
      refine (pi1Map_surjective_of_flat (genusSpine_orderCx_isConnected q)
        _ (fun G Ω _ _ c s hs => ?_) _).comp (MulEquiv.surjective _)
      obtain ⟨t, ht, h⟩ := (genusSpine_equiv q).surj (c.comap _ truncatedCellRetraction_monotone)
        (fun x => if h : x ∈ genusSpineCellSet q then s ⟨x, h⟩ else s (spineBase q))
        fun x y hx hy h => by simp only [hx, hy, dite_true]; exact hs ⟨x, hx⟩ ⟨y, hy⟩ h
      refine ⟨fun x => t (oldCellIncl x), fun x y hxy => ht trivial trivial (oldCellIncl_monotone hxy),
        fun x => ?_⟩
      refine .trans ?_ (((ht trivial trivial (truncatedCell_le_retraction x.1)).trans
        (h x.1 x.2)).trans (dite_eq_left x.2))
      exact ((congrArg (· • _) (c.val_refl _)).trans (one_smul G _)).symm⟩

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb Nerve
/-! A covered two-dimensional spine has no nonzero two-chain bounding in its block. -/
variable (q : ℕ) [NeZero q]
  {P : Type} [PartialOrder P] {f : P → GenusTruncatedCell q}

/-- A filling in the entire covering block is reflected to its actual spine;
normalization then makes it zero because that spine has no three-flags.
The input is an actual boundary, with no asphericity or relative-homology premise. -/
theorem genus_covered_spine_chain_zero_of_boundary (hf : IsPosetCover f)
    (c : StrictOrdTri {p : P // f p ∈ genusSpineCellSet q} →₀ ℤ)
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y =
      cmap (Subtype.val : {p : P // f p ∈ genusSpineCellSet q} → P)
        (ordNerveChain2 (ordStrictInclusion2 c))) : c = 0 := by
  let B := fun p : P => f p ∈ genusSpineCellSet q
  let z := ordNerveChain2 (ordStrictInclusion2 c)
  have hz : z ∈ Inc {p : P // B p} := ordNerveChain2_mem_inc _
  have hd : lengthProjection 3 (cmap (Subtype.val : {p : P // B p} → P) z) =
      cmap (Subtype.val : {p : P // B p} → P) z := by
    rw [lengthProjection_cmap, ordNerveChain2_lengthProjection]
  have hbound' : ∃ y ∈ IncOn (fun _ : P => True), Nerve.bdry y = cmap Subtype.val z := by
    obtain ⟨y, hy, hdy⟩ := hbound
    refine ⟨y, ?_, hdy⟩
    simpa only [cmap_id] using
      cmap_mem_incOn_of_maps (f := id) monotone_id (fun _ => True.intro) hy
  obtain ⟨y, hy, hdy⟩ := (genusSpine_cover_homology q hf).2
    _ (cmap_val_mem_incOn B hz) hd hbound'
  have hne : ∃ p : P, B p := by
    obtain ⟨p, hp⟩ := hf.surj (spineBase q).1
    refine ⟨p, ?_⟩
    change f p ∈ genusSpineCellSet q
    rw [hp]
    exact (spineBase q).2
  obtain ⟨b, hb, hby⟩ := exists_preimage_of_mem_incOn B hy
  have hdb : Nerve.bdry b = z := by
    apply cmap_val_injective B hne
    rw [cmap_bdry, hby]
    exact hdy
  have he : ordBoundary3 (decodeOrdNerve3 b) = ordStrictInclusion2 c := by
    apply ordNerveChain2_injective
    rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hb,
      ← lengthProjection_bdry, hdb, ordNerveChain2_lengthProjection]
  haveI := (by
    refine ⟨fun t => ?_⟩
    have h01 := truncatedCellDimension_strictMono (hf.strictMono t.2.1)
    have h12 := truncatedCellDimension_strictMono (hf.strictMono t.2.2.1)
    have h23 := truncatedCellDimension_strictMono (hf.strictMono t.2.2.2)
    have hmax := genusSpineCell_dimension_le_two q ⟨f t.1.2.2.2.1, t.1.2.2.2.2⟩
    grind : IsEmpty (StrictOrdTet {p : P // f p ∈ genusSpineCellSet q}))
  have hzero : normalizeOrdChain3 (decodeOrdNerve3 b) = 0 := by
    ext t
    exact isEmptyElim t
  have hn := congrArg normalizeOrdChain2 he
  rw [normalizeOrdChain2_ordBoundary3, hzero, map_zero] at hn
  have hi : normalizeOrdChain2 (ordStrictInclusion2 c) = c := normalizeOrdChain2_inclusion c
  exact (hn.trans hi).symm

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb Nerve
/-! Actual covered-spine cycles are detected in the old cubical block. -/
variable (q : ℕ) [NeZero q]
  {P : Type} [PartialOrder P] (f : P → QOld (cmpRel (GenusVertex q)))

abbrev OldCoveredSpine :=
  {p : TruncatedCover f // truncatedCoverProjection f p ∈ genusSpineCellSet q}

def oldCoveredSpineToOld (p : OldCoveredSpine q f) : P := truncatedCoverRetraction f p.1

theorem oldCoveredSpineToOld_monotone : Monotone (oldCoveredSpineToOld q f) :=
  fun _ _ h => h.1

/-- The comparison is constructed in the pullback of the actual covering.
It detects a boundary after projecting to old cells, without assuming an
isomorphism of covered chain complexes. -/
theorem genus_old_cover_spine_chain_zero_of_boundary (hf : IsPosetCover f)
    (c : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) c = 0)
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y =
      cmap (oldCoveredSpineToOld q f) (ordNerveChain2 (ordStrictInclusion2 c))) : c = 0 := by
  apply genus_covered_spine_chain_zero_of_boundary q (truncatedCoverProjection_isPosetCover f hf) c
  let z := cmap Subtype.val
    (ordNerveChain2 (ordStrictInclusion2 c))
  apply truncatedCoverRetraction_reflects_boundaries f hf.mono z (cmap_mem_inc_of_monotone monotone_subtypeVal (ordNerveChain2_mem_inc _)) (by
    rw [← cmap_bdry, (ordNerveChain2_cycle_iff _).mpr (by
    change Comb.bdry2 _ (chain2 (strictOrderIncl _) c) = 0
    rw [bdry2_chain2, hc, map_zero]), map_zero])
  change ∃ y ∈ Inc P, Nerve.bdry y =
    cmap (fun x  => truncatedCoverRetraction f x.val)
      (ordNerveChain2 (ordStrictInclusion2 c)) at hbound
  simpa  [z, cmap_comp, Function.comp_def] using hbound

/-!
Actual chain generation and reference-filling adjustment in every old-cell
cover. The cycle-generation hypothesis is supplied by the proved geometric
collapse of the truncated block, rather than assumed of the old cover.

Written proof terms; no verification has been run under the current workflow.
-/

/-- The preceding geometric representative can be made strictly cellular.
Degenerate flags are removed with the explicit normalization three-chain. -/
theorem genus_old_cover_spine_cycle_generation (hf : IsPosetCover f)
    (z : Ch P) (hz : z ∈ Inc P) (hd : lengthProjection 3 z = z)
    (hcyc : Nerve.bdry z = 0) :
    ∃ c : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) c = 0 ∧
      ∃ y ∈ Inc P, z = cmap (oldCoveredSpineToOld q f)
        (ordNerveChain2 (ordStrictInclusion2 c)) + Nerve.bdry y := by
  obtain ⟨b, hb, hbd, hbc, y, hy, he⟩ :=
    (by
      let B := fun p  => truncatedCoverProjection f p ∈ genusSpineCellSet q
      let s := truncatedCoverSection f
      let r := truncatedCoverRetraction f
      let z' := cmap s z
      have hd' : lengthProjection 3 z' = z' := by
        erw [lengthProjection_cmap, hd]
      obtain ⟨c₀, hc₀, y₀, hy₀, hcc₀, he₀⟩ :=
        (genusSpine_cover_homology q (truncatedCoverProjection_isPosetCover f hf)).1
          z' (cmap_mem_incOn_of_maps (truncatedCoverSection_monotone f hf.mono) (fun _ => True.intro) hz) hd' (by
        erw [← cmap_bdry, hcyc, map_zero])
      let b := lengthProjection 3 c₀
      let y := lengthProjection 4 y₀
      have hb : b ∈ IncOn B := lengthProjection_mem_incOn _ hc₀
      have hne : ∃ p : TruncatedCover f, B p := by
        obtain ⟨p, hp⟩ := (truncatedCoverProjection_isPosetCover f hf).surj (spineBase q).1
        refine ⟨p, ?_⟩
        aesop
      obtain ⟨c, hc, hcb⟩ := exists_preimage_of_mem_incOn B hb
      refine ⟨c, hc, (by
        apply cmap_val_injective B hne
        erw [← lengthProjection_cmap, hcb, (lengthProjection_idempotent _ _)]), (by
        apply cmap_val_injective B hne
        erw [cmap_bdry, hcb, (by
        erw [← lengthProjection_bdry, hcc₀, map_zero] : Nerve.bdry b = 0), map_zero]), cmap r y, cmap_mem_inc_of_monotone (posetPullbackOriginal_monotone f truncatedCellRetraction) (lengthProjection_mem_inc _ (incOn_le_inc _ hy₀)), ?_⟩
      have hp := congrArg (cmap r) (by
        erw [← hd', he₀, map_add, lengthProjection_bdry] : z' = b + Nerve.bdry y)
      erw [(by
        erw [cmap_comp]
        change cmap id z = z
        simp : cmap r z' = z), map_add, cmap_bdry, ← hcb, cmap_comp] at hp
      exact hp : ∃ c ∈ Inc (OldCoveredSpine q f), lengthProjection 3 c = c ∧
      Nerve.bdry c = 0 ∧ ∃ y ∈ Inc P,
        z = cmap (oldCoveredSpineToOld q f) c + Nerve.bdry y)
  let a := decodeOrdNerve2 b
  have ha : ordNerveChain2 a = b := by
    erw [ordNerveChain2_decode hb, hbd]
  have hac : Comb.bdry2 (orderCx _) a = 0 :=
    (ordNerveChain2_cycle_iff a).mp (by simp_all)
  let w := ordNerveChain3 (ordNormalizationHomotopy2 a)
  refine ⟨normalizeOrdChain2 a, normalizeOrdChain2_cycle a hac,
    _, (Inc _).add_mem (cmap_mem_inc_of_monotone (oldCoveredSpineToOld_monotone q f) (ordNerveChain3_mem_inc _ : w ∈ Inc _)) hy, ?_⟩
  erw [map_add, ← cmap_bdry, ← (by
    erw [← ha]
    exact ordNerve_normalization_cycle a hac : b - _ =
      Nerve.bdry w), map_sub, he]
  abel

/-- Any spine filling can be adjusted by an actual spine cycle so that its
old-cover realization represents a prescribed geometric filling of the same
boundary. This is the normalization needed when choosing the marked reference
filling before arbitrary substitutions. -/
theorem genus_old_cover_spine_adjust_filling (hf : IsPosetCover f)
    (d : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ)
    (z : Ch P) (hz : z ∈ Inc P) (hd : lengthProjection 3 z = z)
    (hb : Nerve.bdry z = Nerve.bdry (cmap (oldCoveredSpineToOld q f)
      (ordNerveChain2 (ordStrictInclusion2 d)))) :
    ∃ d' : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) d' =
        Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) d ∧
      ∃ y ∈ Inc P, z = cmap (oldCoveredSpineToOld q f)
        (ordNerveChain2 (ordStrictInclusion2 d')) + Nerve.bdry y := by
  let g := oldCoveredSpineToOld q f
  let b := cmap g (ordNerveChain2 (ordStrictInclusion2 d))
  have hbi : b ∈ Inc P := cmap_mem_inc_of_monotone
    (oldCoveredSpineToOld_monotone q f) (ordNerveChain2_mem_inc _)
  have hbd : lengthProjection 3 b = b := by
    erw [lengthProjection_cmap, ordNerveChain2_lengthProjection]
  have hzd : lengthProjection 3 (z - b) = z - b := by
    erw [map_sub, hd, hbd]
  have hzc : Nerve.bdry (z - b) = 0 := by
    erw [map_sub, hb, sub_self]
  obtain ⟨c, hc, y, hy, he⟩ := genus_old_cover_spine_cycle_generation q f hf
    (z - b) ((Inc _).sub_mem hz hbi) hzd hzc
  refine ⟨d + c, ?_, y, hy, ?_⟩
  · erw [map_add, hc, add_zero]
  · simp only [map_add]
    have he' := congrArg (fun x : Ch P => x + b) he
    simp only [sub_add_cancel] at he'
    erw [he']
    dsimp only [b]
    abel

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
/-! The canonical surface relation fills in the actual surviving genus spine. -/
variable (q : ℕ) [NeZero q]

/-! A finite presentation read from the actual connected marked genus spine. -/

def markedSpineTree : SpanningTree (markedSpineCx q) :=
  Classical.choose (markedSpine_exists_tree q)

theorem markedSpineTree_root : (markedSpineTree q).root = markedSpineBase q :=
  Classical.choose_spec (markedSpine_exists_tree q)

abbrev SpinePresentationGen := SpanningTree.NonTree (markedSpineTree q)
abbrev SpinePresentationRel := (markedSpineCx q).F

instance : Finite (SpinePresentationGen q) := inferInstance
instance : Finite (SpinePresentationRel q) := inferInstance

def spinePresentation : SpinePresentationRel q → FreeGroup (SpinePresentationGen q) :=
  SpanningTree.treeRel (markedSpineTree q)

def spinePresentationPi1Equiv :
    Pi1 (markedSpineCx q) (markedSpineTree q).root ≃* PresGroup (spinePresentation q) :=
  SpanningTree.pi1EquivPres (markedSpineTree q)

def spinePresentationMarkedWord (x : Fin q × Bool) :
    FreeGroup (SpinePresentationGen q) :=
  SpanningTree.pathWord (markedSpineTree q) (markedSpineLoop q x).1

/-- Reading a surface path in the genuine spanning-tree presentation preserves its word. -/
theorem pathWord_surfacePath {X : Complex2} {a : X.V} {ι : Type}
    (T : SpanningTree X) (f : ι → Loop X a) (ps : List (ι × ι)) :
    SpanningTree.pathWord T (surfacePath f ps) =
      commWord (fun i => SpanningTree.pathWord T (f i).1) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [surfacePath, SpanningTree.pathWord_append, SpanningTree.pathWord_revPath,
      ih, commWord_cons]

/-- Attach a disk along each of the genuine marked words. -/
def cappedSpinePresentation :
    SpinePresentationRel q ⊕ (Fin q × Bool) → FreeGroup (SpinePresentationGen q)
  | .inl f => spinePresentation q f
  | .inr x => spinePresentationMarkedWord q x

/-! The finite marked block presentation of the actual surviving genus spine. -/
abbrev NamedSpineGen := SpinePresentationGen q ⊕ (Fin q × Bool)
abbrev NamedSpineRel := SpinePresentationRel q ⊕ (Fin q × Bool)

instance : Finite (NamedSpineGen q) := inferInstance
instance : Finite (NamedSpineRel q) := inferInstance

def namedSpinePresentation : NamedSpineRel q → FreeGroup (NamedSpineGen q) :=
  NamedPresentation.rel (spinePresentation q) (spinePresentationMarkedWord q)

def namedSpineGroupEquiv :
    PresGroup (spinePresentation q) ≃* PresGroup (namedSpinePresentation q) :=
  NamedPresentation.groupEquiv (spinePresentation q) (spinePresentationMarkedWord q)

/-- Each distinguished generator represents its actual geometric marking word. -/
theorem namedSpine_generator (x : Fin q × Bool) :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr x)) : PresGroup (namedSpinePresentation q)) =
      namedSpineGroupEquiv q
        (QuotientGroup.mk (spinePresentationMarkedWord q x)) :=
  NamedPresentation.name_eq_word _ _ x

/-- The formal surface word fills in the genuine finite marked block presentation. -/
theorem namedSpine_surface_filling :
    commWord (fun x : Fin q × Bool =>
      (QuotientGroup.mk (FreeGroup.of (Sum.inr x)) : PresGroup (namedSpinePresentation q)))
      (finitePairs q) = 1 := by
  rw [commWord_congr (namedSpine_generator q)]
  change commWord (fun x => (namedSpineGroupEquiv q).toMonoidHom
    _) _ = 1
  rw [← map_commWord]
  exact (congrArg _
    (by
      have h := SpanningTree.wordClass_htpy (markedSpineTree q)
        (surfacePath_nullhomotopic _ _ (by
            apply markedSpine_inclusion_pi1_injective q
            rw [map_commWord,
              commWord_congr (markedSpineLoop_inclusion_class q)]
            apply genusSpineToOld_pi1_injective q
            rw [map_one, map_commWord, commWord_congr (spineMarkedLoop_toOld_class q)]
            have h := congrArg (pi1Map (surfCx _) _)
              (finite_hfilling q)
            rw [map_commWord] at h
            exact h))
      change (QuotientGroup.mk' _)
          _ = 1 at h
      rw [pathWord_surfacePath, map_commWord] at h
      exact h)).trans (map_one _)

def namedSpinePi1Equiv :
    Pi1 (markedSpineCx q) (markedSpineTree q).root ≃* PresGroup (namedSpinePresentation q) :=
  (spinePresentationPi1Equiv q).trans (namedSpineGroupEquiv q)

/-! The genuine finite complex obtained by capping the marked surviving spine. -/
def cappedSpineCx : Complex2 where
  V := (markedSpineCx q).V
  E := (markedSpineCx q).E
  F := (markedSpineCx q).F ⊕ (Fin q × Bool)
  src := (markedSpineCx q).src
  tgt := (markedSpineCx q).tgt
  base := Sum.elim (markedSpineCx q).base (fun _ => markedSpineBase q)
  att := Sum.elim (markedSpineCx q).att (fun x => (markedSpineLoop q x).1)
  att_isLoop := by
    rintro (f | x)
    · exact (markedSpineCx q).att_isLoop f
    grind

instance : Finite (cappedSpineCx q).V := inferInstanceAs (Finite (markedSpineCx q).V)
instance : Finite (cappedSpineCx q).E := inferInstanceAs (Finite (markedSpineCx q).E)
instance : Finite (cappedSpineCx q).F :=
  inferInstanceAs (Finite ((markedSpineCx q).F ⊕ (Fin q × Bool)))

def cappedSpineTree : SpanningTree (cappedSpineCx q) where
  root := (markedSpineTree q).root
  ht := (markedSpineTree q).ht
  isTree := (markedSpineTree q).isTree
  up := (markedSpineTree q).up
  ht_root := (markedSpineTree q).ht_root
  ht_eq_zero := (markedSpineTree q).ht_eq_zero
  up_src := (markedSpineTree q).up_src
  up_ht := (markedSpineTree q).up_ht
  isTree_iff := (markedSpineTree q).isTree_iff

/-- The capped presentation is precisely the cell presentation of the capped complex. -/
theorem cappedSpineTree_rel :
    SpanningTree.treeRel (cappedSpineTree q) = cappedSpinePresentation q := by
  funext f
  cases f <;> rfl

def cappedSpineIncl : Hom (markedSpineCx q) (cappedSpineCx q) where
  onV := id
  onE := id
  onF := Sum.inl
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := by
    aesop

/-! The actual surviving-spine marking contracts in the full cube quotient. -/
def oldToFullCube :
    Hom (orderCx (QOld (cmpRel (GenusVertex q))))
      (orderCx (QCube (cmpRel (GenusVertex q)))) :=
  orderCxMap Subtype.val (fun _ _ h => h)

def markedSpineToFullCube :
    Hom (markedSpineCx q) (orderCx (QCube (cmpRel (GenusVertex q)))) :=
  Hom.comp (oldToFullCube q)
    (Hom.comp (genusSpineToOld q) (componentIncl (genusSpineCx q) (spineBase q)))

/-- The constructed map sends each actual capping loop to a null-homotopic loop. -/
theorem markedSpineToFullCube_mark_null (x : Fin q × Bool) :
    Htpy (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineBase q))
      ((markedSpineToFullCube q).onV (markedSpineBase q))
      (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) [] := by
  erw [← mapPath_comp, ← mapPath_comp, markedSpineLoop_inclusion]
  exact ((mapPath_htpy (oldToFullCube q) (spineMarkedLoop_toOld_htpy q x)).trans (surfaceFullCube_loop_null _
    (isPath_gSig q (x.1.val, x.2))))

def spineFreeToFullCube :
    FreeGroup (SpinePresentationGen q) →*
      Pi1 (orderCx (QCube (cmpRel (GenusVertex q))))
        ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  (pi1Map (markedSpineToFullCube q) (markedSpineTree q).root).comp
    (SpanningTree.freeToPi1 (markedSpineTree q))

/-- The genuine capped presentation maps to the full-cube fundamental group. -/
def cappedPresentationToFullCube :
    PresGroup (cappedSpinePresentation q) →*
      Pi1 (orderCx (QCube (cmpRel (GenusVertex q))))
        ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  QuotientGroup.lift _ (spineFreeToFullCube q) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    cases m with
    | inl f =>
        change pi1Map _ _
          _ = 1
        erw [SpanningTree.freeToPi1_treeRel, map_one]
    | inr x =>
        change pi1Map _ _
          (SpanningTree.freeToPi1 _
            (SpanningTree.pathWord _ _)) = 1
        erw [SpanningTree.freeToPi1_pathWord _ (markedSpineLoop q x).2]
        change pi1Map _ _
          (pi1Conj ((markedSpineTree q).treePath_isPath _)
            (Pi1.mk _)) = 1
        erw [pi1Map_pi1Conj]
        have hz : pi1Map _ _
            (Pi1.mk _) = 1 :=
          Quotient.sound (markedSpineToFullCube_mark_null q x)
        grind)

@[simp] theorem cappedPresentationToFullCube_mk (w : FreeGroup (SpinePresentationGen q)) :
    cappedPresentationToFullCube q (QuotientGroup.mk w) = spineFreeToFullCube q w := rfl

/-! Exact lifted path translations for the genuine capped presentation group. -/
def rootedCappedFullVertex (g : PresGroup (cappedSpinePresentation q))
    (a : (markedSpineCx q).V) :
    UV (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  deckV (cappedPresentationToFullCube q g)
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q) a)

theorem rootedCappedFullVertex_end (g : PresGroup (cappedSpinePresentation q))
    (a : (markedSpineCx q).V) :
    endV (rootedCappedFullVertex q g a) = (markedSpineToFullCube q).onV a := by
  rw [rootedCappedFullVertex, endV_deckV, SpanningTree.mappedTreeReference_end]

/-- Traversing any genuine spine path updates the comparison vertex by its capped-group word. -/
theorem rootedCappedFullVertex_path (g : PresGroup (cappedSpinePresentation q))
    {a b : (markedSpineCx q).V} {p : List ((markedSpineCx q).E × Bool)}
    (hp : IsPath (markedSpineCx q).src (markedSpineCx q).tgt p a b) :
    extendList (mapPath (markedSpineToFullCube q) p) (rootedCappedFullVertex q g a) =
      rootedCappedFullVertex q
        (g * QuotientGroup.mk (SpanningTree.pathWord (markedSpineTree q) p)) b := by
  unfold rootedCappedFullVertex
  rw [extendList_deckV, SpanningTree.mappedTreeReference_path _ _ hp,
    map_mul, deckV_mul]
  rfl

/-- Comparison edges are actual edges in the full path-class universal cover. -/
def rootedCappedFullEdge (g : PresGroup (cappedSpinePresentation q))
    (e : (markedSpineCx q).E) :
    UE (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  ⟨(rootedCappedFullVertex q g ((markedSpineCx q).src e),
    (markedSpineToFullCube q).onE e), by
      rw [rootedCappedFullVertex_end, (markedSpineToFullCube q).src_onE]⟩

/-! Exact lifted-path comparison between the capped tree cover and the full cube cover. -/
def rootedCappedEdgeGerm
    (z : (PresGroup (cappedSpinePresentation q) × (markedSpineCx q).E) × Bool) :
    UE (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineTree q).root) × Bool :=
  (rootedCappedFullEdge q z.1.1 z.1.2, z.2)

/-- The comparison sends the entire genuine tree-cover lift to the actual path-class lift. -/
theorem rootedCapped_liftPath (g : PresGroup (cappedSpinePresentation q))
    {a b : (markedSpineCx q).V} {p : List ((markedSpineCx q).E × Bool)}
    (hp : IsPath (markedSpineCx q).src (markedSpineCx q).tgt p a b) :
    (SpanningTree.liftK (cappedSpineTree q) (relSub (cappedSpinePresentation q)) p g).map
      (rootedCappedEdgeGerm q) =
      uLiftPath (mapPath (markedSpineToFullCube q) p) (rootedCappedFullVertex q g a) := by
  induction p generalizing a g with
  | nil => rfl
  | cons eb p ih =>
      obtain ⟨ha, hp⟩ := hp
      subst a
      change rootedCappedEdgeGerm q (SpanningTree.liftGerm _ _ g eb) :: _ =
        uLiftPath ((_, eb.2) ::
          mapPath _ p) _
      rw [uLiftPath_cons (by
        rw [rootedCappedFullVertex_end, germSrc_onE]), (by
        simpa  [mapPath, SpanningTree.pathWord_cons] using (rootedCappedFullVertex_path q g (isPath_single  eb)) : extend ((markedSpineToFullCube q).onE eb.1, eb.2)
          (rootedCappedFullVertex q g
            (germSrc (markedSpineCx q).src (markedSpineCx q).tgt eb)) =
          rootedCappedFullVertex q
            (g * QuotientGroup.mk (SpanningTree.germWord (markedSpineTree q) eb))
            (germTgt (markedSpineCx q).src (markedSpineCx q).tgt eb))]
      apply congrArg₂ List.cons
      · obtain ⟨e, b⟩ := eb
        cases b with
        | true => rfl
        | false =>
            have he : extend ((markedSpineToFullCube q).onE e, false)
                (rootedCappedFullVertex q g ((markedSpineCx q).tgt e)) =
                rootedCappedFullVertex q
                  (g * QuotientGroup.mk (SpanningTree.germWord (markedSpineTree q) (e, false)))
                  ((markedSpineCx q).src e) := by
              simpa  [mapPath, SpanningTree.pathWord_cons] using (rootedCappedFullVertex_path q g
              (isPath_single  (e, false)))
            all_goals aesop
      · exact ih _ hp

end FiniteChains.Davis.Genus
section
/-! The genuine finite marked presentation compared with the previously verified block. -/
namespace FiniteChains.Comb
variable {X : Complex2} {a b : X.V}

def pi1BaseEqEquiv (h : a = b) : Pi1 X a ≃* Pi1 X b := by
  subst b
  exact MulEquiv.refl _

theorem pi1BaseEqEquiv_mk (h : a = b) (p : Loop X a) (q : Loop X b)
    (hpq : p.1 = q.1) : pi1BaseEqEquiv h (Pi1.mk p) = Pi1.mk q := by
  subst b
  have he  := Subtype.ext hpq
  subst q
  rfl
end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

def namedSpineToOldEquiv :
    PresGroup (namedSpinePresentation q) ≃*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q))))
        ((genusSpineToOld q).onV (spineBase q)) :=
  (namedSpinePi1Equiv q).symm.trans
    ((pi1BaseEqEquiv (markedSpineTree_root q)).trans
      ((markedSpinePi1Equiv q).trans (genusSpineToOldPi1Equiv q)))

def treeMarkedSpineLoop (x : Fin q × Bool) :
    Loop (markedSpineCx q) (markedSpineTree q).root :=
  ⟨(markedSpineLoop q x).1, by rw [markedSpineTree_root]
                               grind⟩

theorem namedSpinePi1Equiv_marked (x : Fin q × Bool) :
    namedSpinePi1Equiv q (Pi1.mk (treeMarkedSpineLoop q x)) =
      (QuotientGroup.mk (FreeGroup.of (Sum.inr x)) : PresGroup (namedSpinePresentation q)) := (namedSpine_generator q x).symm

/-- The distinguished names correspond exactly to the verified old block marking. -/
theorem namedSpineToOld_marked (x : Fin q × Bool) :
    namedSpineToOldEquiv q (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x)) := by
  rw [← namedSpinePi1Equiv_marked q x]
  change (genusSpineToOldPi1Equiv q)
    ((markedSpinePi1Equiv q)
      (pi1BaseEqEquiv _
        ((namedSpinePi1Equiv q).symm
          _))) = _
  rw [MulEquiv.symm_apply_apply,
    pi1BaseEqEquiv_mk _ (treeMarkedSpineLoop q x)
      (markedSpineLoop q x) rfl]
  change pi1Map _ (spineBase q)
    (pi1Map (componentIncl _ _) _
      (Pi1.mk (markedSpineLoop q x))) = _
  rw [markedSpineLoop_inclusion_class]

end FiniteChains.Davis.Genus

end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
/-! Genuine finite spine relators in the distinguished/internal order used by substitution. -/
variable (q : ℕ) [NeZero q]

abbrev MarkedSpineGen := (Fin q × Bool) ⊕ SpinePresentationGen q

def markedSpineBeta (m : NamedSpineRel q) : FreeGroup (MarkedSpineGen q) :=
  FreeGroup.map Sum.swap (namedSpinePresentation q m)

/-- The surface word is a consequence of the actual reordered finite spine relators. -/
theorem markedSpine_surface_mem :
    commWord (fun x : Fin q × Bool => FreeGroup.of (Sum.inl x : MarkedSpineGen q))
      (finitePairs q) ∈ relSub (markedSpineBeta q) := by
  have hm := map_mem_normalClosure _
    (N := Set.range (markedSpineBeta q)) (fun z hz => by
      obtain ⟨m, rfl⟩ := hz
      exact Subgroup.subset_normalClosure ⟨m, rfl⟩) (by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' _)
      _ = 1
    rw [map_commWord]
    exact namedSpine_surface_filling q : _ ∈
      relSub _)
  simpa  [relSub, map_commWord] using hm

/-- Simultaneous replacement by genuine finite spine relators fills each replaced word. -/
theorem markedSpine_filled {α Jr Sx : Type}
    (ρ : Jr ⊕ Sx → FreeGroup α) (u : Sx → Fin q × Bool → FreeGroup α)
    (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs q)) :
    BlockFamily.FilledF ρ (fun s m =>
      BlockFamily.blockSubst (Zt := fun _ => SpinePresentationGen q) u s
        (markedSpineBeta q m)) := by
  apply BlockFamily.filledF_of_block_consequences
  intro s
  have h := map_mem_normalClosure
    (BlockFamily.blockSubst (Zt := fun _ => SpinePresentationGen q) u s)
    (N := Set.range _)
    (fun z hz => by
      obtain ⟨m, rfl⟩ := hz
      exact Subgroup.subset_normalClosure ⟨m, rfl⟩) (markedSpine_surface_mem q)
  rw [map_commWord] at h
  simp   at h
  rwa [hrho s, map_commWord]

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
section
/-! Structural injectivity for substitution by the actual finite surviving spine. -/
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

/-- Genuine finite spine relators with arbitrary prescribed old words substituted. -/
def finiteSpineWordBlock (s : PUnit.{1}) (m : NamedSpineRel q) :
    FreeGroup (α ⊕ SpinePresentationGen q) :=
  blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen q) (fun _ => u) s
    (markedSpineBeta q m)

variable (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

include hrho in
theorem finiteSpineWordBlock_filled : FilledF ρ (finiteSpineWordBlock q u) :=
  markedSpine_filled q ρ (fun _ => u) (fun s => by cases s; exact hrho)

end
section
/-! Simultaneous substitution by the actual finite surviving two-dimensional spines. -/
variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α)
  (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)

def familyFiniteSpineWordBlock (s : Sx) :
    NamedSpineRel (q s) → FreeGroup (α ⊕ SpinePresentationGen (q s)) :=
  finiteSpineWordBlock (q s) (u s) PUnit.unit

variable (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

include hrho in
theorem familyFiniteSpineWordBlock_filled : FilledF ρ (familyFiniteSpineWordBlock q u) :=
  filledF_of_block_consequences ρ _
    fun s => by
      let φ := blockSubst (Zt := fun _  => SpinePresentationGen (q s))
        (fun _ => u s) PUnit.unit
      have hv : φ (commWord (fun x => FreeGroup.of (Sum.inl x)) (finitePairs _)) =
          FreeGroup.map (Sum.inl ) (ρ (Sum.inr s)) := by
        rw [map_commWord]
        simp  [φ]
        rw [← map_commWord, hrho s]
      rw [← hv]
      apply map_mem_normalClosure φ ?_ (markedSpine_surface_mem _)
      rintro v ⟨m, rfl⟩
      exact Subgroup.subset_normalClosure ⟨m, rfl⟩

end
end FiniteChains.Davis.Genus
section
/-! The actual capped spine and the Fox complex of its genuine presentation agree. -/
namespace FiniteChains.Comb
open scoped Classical

theorem coverCycles_cockcroft_iff {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
    (ρ : J → FreeGroup α) :
    (∀ c : (univCover ρ).F →₀ ℤ, bdry2 (univCover ρ) c = 0 →
      Finsupp.mapDomain Prod.snd c = 0) ↔ _root_.FiniteChains.IsCockcroft ρ := by
  constructor
  · intro h v hv j
    let c := (coords _ J).symm v
    have hcoords : coords _ J c = v := LinearEquiv.apply_symm_apply _ v
    have hcycle  := by
      apply (univCover_bdry2_eq_zero_iff ρ c).mpr
      aesop
    have ha := augQ_coords ρ c j
    simp_all
  · intro h c hc
    have hv := (univCover_bdry2_eq_zero_iff ρ c).mp hc
    ext j
    rw [← augQ_coords ρ c j]
    aesop
end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
open scoped Classical
variable (q : ℕ) [NeZero q]

instance : Fintype (SpinePresentationGen q) := Fintype.ofFinite _
instance : Fintype (SpinePresentationRel q) := Fintype.ofFinite _
instance : Fintype (SpinePresentationRel q ⊕ (Fin q × Bool)) := Fintype.ofFinite _

end FiniteChains.Davis.Genus

end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb BlockFamily
open scoped Classical
section
/-! Exact relative boundary of a genuinely substituted finite genus spine. -/
variable (q₀ : ℕ) [NeZero q₀]

/-- Reordering distinguished and internal generators in the actual presentation. -/
def spineReorderHom : PresGroup (namedSpinePresentation q₀) →*
    PresGroup (markedSpineBeta q₀) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (markedSpineBeta q₀))).comp (FreeGroup.map Sum.swap)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨m, rfl⟩))

theorem spineReorderHom_coeff (x : FreeGroupRing (NamedSpineGen q₀)) :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q₀)
      (quotRingHom ℤ (relSub (namedSpinePresentation q₀)) x) =
    quotRingHom ℤ (relSub (markedSpineBeta q₀)) (freeRingMap Sum.swap x) := by
  change MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ
        _ x) =
    MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ _ x)
  simp only [mapDomainRingHom_comp_apply]
  congr 1

theorem spineReorderHom_fox_internal (z : SpinePresentationGen q₀) (m : NamedSpineRel q₀) :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q₀)
      (foxMatrixPres (namedSpinePresentation q₀) (Sum.inl z) m) =
    foxMatrixPres (markedSpineBeta q₀) (Sum.inr z) m := by
  rw [foxMatrixPres, spineReorderHom_coeff]
  change _ = quotRingHom ℤ _
    (fox (Sum.swap (Sum.inl z)) (FreeGroup.map Sum.swap _))
  rw [fox_map Sum.swap (Equiv.sumComm _ _).injective]

variable {A Jr S : Type} (ρ : Jr ⊕ S → FreeGroup A)
  (q : S → ℕ) [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup A)

/-- The constructed receiver from the genuine named spine into the actual
simultaneously substituted group. No injectivity of this receiver is asserted. -/
def familySpineHom (s : S) : PresGroup (namedSpinePresentation (q s)) →*
    PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  (markedBlockHom ρ u (fun s => markedSpineBeta (q s)) s).comp (spineReorderHom (q s))

/-- The actual internal Fox boundary equals the boundary of the named spine
over precisely the group ring of the simultaneous substitution. -/
theorem familySpine_internalBoundary (s : S)
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))))
    (z : SpinePresentationGen (q s)) :
    (∑ m, β m * foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) =
    NamedPresentation.receivedFoxBoundary (spinePresentation (q s))
      (spinePresentationMarkedWord (q s)) (familySpineHom ρ q u s) β (Sum.inl z) := Finset.sum_congr (by ext; simp) (fun m _ => congrArg _
    (by
      have h := foxMatrix_markedBlock_internal 
        ρ u (fun s => markedSpineBeta _) s z m
      rw [← spineReorderHom_fox_internal] at h
      simp_all [familyFiniteSpineWordBlock, finiteSpineWordBlock, blockSubst, familySpineHom, substPresF] : foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    MonoidAlgebra.mapDomainRingHom ℤ (familySpineHom ρ q u s)
      (foxMatrixPres (namedSpinePresentation (q s)) (Sum.inl z) m)))

end
section
/-! A genuine spine cover with the actual substituted group as its sheet set. -/
variable {A Jr S : Type} (ρ : Jr ⊕ S → FreeGroup A)
  (q : S → ℕ) [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup A)

def receivedSpineWordReceiver (s : S) : PresGroup (spinePresentation (q s)) →*
    PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  (familySpineHom ρ q u s).comp
    (NamedPresentation.inclusion (spinePresentation (q s)) (spinePresentationMarkedWord (q s)))

abbrev receivedSpineCover (s : S) : Complex2 :=
  ReceivedTree.cover (markedSpineTree (q s)) (receivedSpineWordReceiver ρ q u s)

/-- Its word coefficients are exactly the coefficient map in the relative Fox
boundary already proved for the substituted family. -/
theorem receivedSpineWordReceiver_coeff (s : S) (x : FreeGroupRing (SpinePresentationGen (q s))) :
    MonoidAlgebra.mapDomainRingHom ℤ (receivedSpineWordReceiver ρ q u s)
      (quotRingHom ℤ (relSub (spinePresentation (q s))) x) =
    NamedPresentation.receivedWordCoefficientMap (spinePresentation (q s))
      (spinePresentationMarkedWord (q s)) (familySpineHom ρ q u s) x := by
  change MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ
        _ x) =
    MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ
        _
        (MonoidAlgebra.mapDomainRingHom ℤ _ x))
  simp only [mapDomainRingHom_comp_apply]
  congr 1

set_option maxHeartbeats 500000 in
theorem familySpineHom_marked (s : S) (i : Fin (q s) × Bool) :
    familySpineHom ρ q u s (QuotientGroup.mk (FreeGroup.of (Sum.inr i))) =
      QuotientGroup.mk (FreeGroup.map (Sum.inl (β := Σ s, SpinePresentationGen (q s))) (u s i)) := by
  change QuotientGroup.mk (FreeGroup.map (genEmb s)
      (blockSubst u s (FreeGroup.map Sum.swap (FreeGroup.of _)))) = _
  erw [blockSubst_of_inl]
  have h : (FreeGroup.map (genEmb (α := A)  s)).comp
      (FreeGroup.map (Sum.inl )) =
      FreeGroup.map (Sum.inl (β := Σ s, SpinePresentationGen (q s))) := by
    aesop
  exact congrArg QuotientGroup.mk (DFunLike.congr_fun h _)

/-- The old-face part of a named coefficient vector as an actual finite chain
in the constructed cover, with every group coefficient retained. -/
def receivedSpineFaceChain (s : S)
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)))) :
    (receivedSpineCover ρ q u s).F →₀ ℤ :=
  (ReceivedTree.cellCoordinates (SpinePresentationRel (q s))).symm (fun j => β (Sum.inl j))

theorem receivedSpineFaceChain_coefficient (s : S)
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)))) (j : SpinePresentationRel (q s)) :
    ReceivedTree.cellCoefficient j (receivedSpineFaceChain ρ q u s β) = β (Sum.inl j) :=
  ReceivedTree.cellCoefficient_coordinates_symm _ _ _

/-- The actual two-boundary of the old face chain has the prescribed marked-word
coordinates whenever the genuine B2 internal-coordinate condition holds. -/
theorem receivedSpineFaceChain_relative_boundary (s : S)
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen (q s),
      (∑ m, β m * foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
        (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0)
    (z : SpinePresentationGen (q s)) :
    ReceivedTree.cellCoefficient z.1
      (Comb.bdry2 (receivedSpineCover ρ q u s) (receivedSpineFaceChain ρ q u s β)) =
      ∑ i, β (Sum.inr i) * NamedPresentation.receivedWordCoefficientMap
        (spinePresentation (q s)) (spinePresentationMarkedWord (q s))
        (familySpineHom ρ q u s) (fox z (spinePresentationMarkedWord (q s) i)) := by
  erw [ReceivedTree.cellCoefficient_bdry2]
  simp only [receivedSpineFaceChain_coefficient, ReceivedTree.coefficientMap,
    RingHom.comp_apply]
  change (∑ j, _ * MonoidAlgebra.mapDomainRingHom ℤ
    _
    (quotRingHom ℤ _
      _)) = _
  simp only [receivedSpineWordReceiver_coeff]
  exact (by
    simp only [familySpine_internalBoundary]
    exact NamedPresentation.receivedFoxBoundary_internal_zero_iff _ _ _ β : (∀ z : SpinePresentationGen (q s),
      (∑ m, β m * foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
        (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0) ↔
    ∀ z : SpinePresentationGen (q s),
      (∑ j, β (Sum.inl j) * NamedPresentation.receivedWordCoefficientMap
        (spinePresentation (q s)) (spinePresentationMarkedWord (q s))
        (familySpineHom ρ q u s) (fox z (spinePresentation (q s) j))) =
      ∑ i, β (Sum.inr i) * NamedPresentation.receivedWordCoefficientMap
        (spinePresentation (q s)) (spinePresentationMarkedWord (q s))
        (familySpineHom ρ q u s) (fox z (spinePresentationMarkedWord (q s) i))).mp hβ z

end
end FiniteChains.Davis.Genus
section
/-! Construct the old-piece cocycle from the actual finite-spine receiver,
then glue it to a base receiver using only the genuine marked readings.
This source is part of the pending reverse-comparison proof.
-/

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb BlockFamily
variable (q₀ : ℕ) [NeZero q₀] {G : Type v} [Group G]
  (φ : PresGroup (namedSpinePresentation q₀) →* G)

def oldSpineReceiver :
    Pi1 (orderCx (QOld (cmpRel (GenusVertex q₀)))) (posQCube (gBase q₀)) →* G :=
  φ.comp (namedSpineToOldEquiv q₀).symm.toMonoidHom

/-- Given the actual readings of the base, the reverse receiver extends over
the whole geometric quotient and has the prescribed homomorphism on old loops. -/
theorem exists_quotientReceiver {X : Type} [Preorder X]
    (att : NeSpx (cmpRel (GenusVertex q₀)) →o X) (base : OrdCocycle X G)
    (hbase : ∀ x : Fin q₀ × Bool,
      base.readPath (mapPath (orderCxMap att att.monotone) (gSig q₀ (x.1.val, x.2))) =
        φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x)))) :
    ∃ c : OrdCocycle (Qpos (cmpRel (GenusVertex q₀)) X att) G,
      (∀ x y, c.val (qNew x) (qNew y) = base.val x y) ∧
      c.val (qNew (att (gBase q₀))) (qOldIncl (posQCube (gBase q₀))) = 1 ∧
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q₀)))) (posQCube (gBase q₀)),
        c.readPath (mapPath (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) p.1) =
          oldSpineReceiver q₀ φ (Pi1.mk p) := by
  obtain ⟨old, hread, hmark⟩ := (by
    obtain ⟨c, hread⟩ := OrdCocycle.exists_of_monodromy
      (posQCube (gBase q₀))
      (oldSpineReceiver q₀ φ)
    refine ⟨c, hread, ?_⟩
    intro x
    rw [hread ⟨_, _⟩]
    exact (by
      have hm := namedSpineToOld_marked q₀ x
      rw [spineMarkedLoop_toOld_class] at hm
      change φ ((namedSpineToOldEquiv q₀).symm _) = _
      rw [← hm, MulEquiv.symm_apply_apply] : oldSpineReceiver q₀ φ
        (Pi1.mk ⟨mapPath (surfCx (cmpRel (GenusVertex q₀)))
          (gSig q₀ (x.1.val, x.2)),
          isPath_mapPath (surfCx _) (isPath_gSig q₀ (x.1.val, x.2))⟩) =
        φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x)))) : ∃ c : OrdCocycle (QOld (cmpRel (GenusVertex q₀))) G,
      (∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q₀)))) (posQCube (gBase q₀)),
        c.readPath p.1 = oldSpineReceiver q₀ φ (Pi1.mk p)) ∧
      ∀ x : Fin q₀ × Bool,
        c.readPath (mapPath (surfCx (cmpRel (GenusVertex q₀)))
          (gSig q₀ (x.1.val, x.2))) =
          φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))))
  obtain ⟨c, hcold, hcbase, hccyl⟩ := exists_quotientCocycle_of_marked q₀ att old base
    (fun x => (hmark x).trans (hbase x).symm)
  refine ⟨c, hcbase, hccyl, ?_⟩
  intro p
  have he : c.comap (qOldIncl (att := att)) qOldIncl_monotone = old :=
    OrdCocycle.eq_of_val_eq hcold
  rw [← OrdCocycle.comap_readPath, he]
  exact hread p

variable {A Jr S : Type} (ρ : Jr ⊕ S → FreeGroup A)
  (q : S → ℕ) [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup A)

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
  {G : Type v} [Group G] (j : PresGroup ρ →* G)

/-- The receiver on the named base presentation is the original receiver
after the proved elimination of the auxiliary names. -/
def namedBaseReceiver : PresGroup (namedPres ρ q u) →* G :=
  j.comp (SurfaceWordExpansion.elimination ρ u (finitePairs q) hrho)

omit [NeZero q] in
theorem namedBaseReceiver_marked (x : Fin q × Bool) :
    namedBaseReceiver ρ q u hrho j (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      j (QuotientGroup.mk (u x)) := by
  change j (QuotientGroup.mk
    _) = _
  simp [SurfaceWordExpansion.foldNames]

def namedBaseCocycle :
    OrdCocycle (PresPos (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q)
      (namedB (α := α) q) q)) G :=
  (presGroupCocycle (namedPres ρ q u)
    (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)
    (mk_genusNonemptyW _ _ _ _ (namedPres_surface ρ q u))).postcompose
      (namedBaseReceiver ρ q u hrho j)

abbrev namedQuotientPos :=
  Qpos (cmpRel (GenusVertex q))
    (PresPos (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q))
    (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)

abbrev namedQuotientBase : namedQuotientPos ρ q u :=
  qNew (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
    (gBase q))

def namedSpineIntoQuotient :
    PresGroup (namedSpinePresentation q) →*
      Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (quotientOldBasedInclusion (gBase q)).comp (namedSpineToOldEquiv q).toMonoidHom

/-- A reverse homomorphism on the actual geometric fundamental group, with
its full action on the named spine and on the base proved simultaneously.
This is stronger than agreement merely on distinguished marked generators. -/
theorem exists_namedQuotientReading
    (φ : PresGroup (namedSpinePresentation q) →* G)
    (hm : ∀ x : Fin q × Bool,
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x))) :
    ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →* G,
      ψ.comp (namedSpineIntoQuotient ρ q u) = φ ∧
      ψ.comp
        (pi1Map (orderCxMap (qNew (att := genusNonemptyAtt (namedPres ρ q u)
          (namedA (α := α) q) (namedB (α := α) q) q)) qNew_monotone)
          (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
            (gBase q))) =
        (namedBaseCocycle ρ q u hrho j).monodromy
          (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
            (gBase q)) := by
  obtain ⟨c, hb, he, ho⟩ := (by
    apply exists_quotientReceiver q φ _ _
    intro x
    exact (by
      let ep := namedPres ρ q u
      let aa := namedA (α := α) q
      let bb := namedB (α := α) q
      let w := genusNonemptyW ep aa bb q
      have hh := (namedBaseCocycle ρ q u hrho j).readPath_htpy
        (genusNonempty_hread ep aa bb q PUnit.unit.{1} (x.1.val, x.2))
      simp   at hh
      rw [hh]
      have hl : genusLw aa bb q PUnit.unit.{1} (x.1.val, x.2) = _ :=
        namedLw_eq q PUnit.unit x
      rw [hl, namedBaseCocycle, OrdCocycle.postcompose_readPath]
      change namedBaseReceiver ρ q u hrho j
        (reading w _
          _
          (genClass w _)) = _
      rw [reading_genClass]
      grind [namedBaseReceiver_marked] : (namedBaseCocycle ρ q u hrho j).readPath
        (mapPath (orderCxMap
          (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)
          (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q).monotone)
          (gSig q (x.1.val, x.2))) = j (QuotientGroup.mk (u x))).trans (hm x).symm : ∃ c : OrdCocycle (Qpos (cmpRel (GenusVertex q))
        (PresPos (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q))
        (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)) G,
      (∀ x y, c.val (qNew x) (qNew y) = (namedBaseCocycle ρ q u hrho j).val x y) ∧
      c.val
        (qNew (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
          (gBase q))) (qOldIncl (posQCube (gBase q))) = 1 ∧
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q)),
        c.readPath (mapPath
          (orderCxMap (qOldIncl (att := genusNonemptyAtt (namedPres ρ q u)
            (namedA (α := α) q) (namedB (α := α) q) q)) qOldIncl_monotone) p.1) =
          oldSpineReceiver q φ (Pi1.mk p))
  refine ⟨c.monodromy _, ?_, ?_⟩
  · change ((c.monodromy (namedQuotientBase ρ q u)).comp
      (quotientOldBasedInclusion (gBase q))).comp (namedSpineToOldEquiv q).toMonoidHom = φ
    rw [(monodromy_quotientOldBasedInclusion _ c
      _ he ho)]
    apply MonoidHom.ext
    intro z
    change φ ((namedSpineToOldEquiv q).symm ((namedSpineToOldEquiv q) z)) = φ z
    simp
  · exact monodromy_quotientBaseInclusion _ c _ hb

end FiniteChains.Davis.Genus

end

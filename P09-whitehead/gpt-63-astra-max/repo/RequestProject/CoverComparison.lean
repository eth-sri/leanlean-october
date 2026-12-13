module

public import RequestProject.AlgebraicChains
public import RequestProject.Cellulation
public import RequestProject.HomologyComparison
public import RequestProject.TopologicalCovers

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u
open scoped Classical

namespace FiniteChains.Comb.TopologicalOrderCover

open CategoryTheory Topology
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

/-! Recover an actual poset cover from a genuine topological cover of an
order realization. -/

def fibreFunctor :=
  orderNerveRealizationFundamentalFunctor P ⋙ hp.monodromyFunctor

abbrev Cover := LocalSystem.Cover (fibreFunctor p hp)

def projection := LocalSystem.projection (fibreFunctor p hp)

theorem projection_monotone : Monotone (projection p hp) :=
  LocalSystem.projection_monotone (fibreFunctor p hp)

def point (v : Cover p hp) := v.2.val

theorem point_projection v : p (point p hp v) = orderNerveRealizationVertex v.1 :=
  v.2.property

theorem fibreFunctor_map_bijective {a b : P} (h : a ≤ b) :
    Function.Bijective ((fibreFunctor p hp).map (homOfLE h)) :=
  hp.monodromy_bijective (Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath h))

theorem projection_isPosetCover (hs : Function.Surjective p) : IsPosetCover (projection p hp) := by
  apply LocalSystem.projection_isPosetCover (fibreFunctor p hp)
  · exact fun h => fibreFunctor_map_bijective p hp h
  · intro a
    obtain ⟨x, hx⟩ := hs (orderNerveRealizationVertex a)
    tauto

/-- The defining incidence square retains the actual covering lift. -/
theorem comparable_transport {v w : Cover p hp} (h : v ≤ w) :
    hp.monodromy (Path.Homotopic.Quotient.mk
      (orderNerveRealizationEdgePath h.choose)) v.2 = w.2 := h.choose_spec

end FiniteChains.Comb.TopologicalOrderCover

namespace FiniteChains.Comb

open CategoryTheory Simplicial Topology
open scoped unitInterval

/-! Actual continuous covering lifts over each closed vertex star. -/

theorem orderNerveRealizationMap_vertex {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf v :
    orderNerveRealizationMap f hf (orderNerveRealizationVertex v) =
      orderNerveRealizationVertex (f v) := congrArg (fun k : TopCat.of (SimplexCategory.toTop.obj ⦋0⦌) ⟶
      orderNerveRealization Q => k default)
    (orderNerveRealizationSimplex_natural f hf (ComposableArrows.mk₀ v))

theorem orderNerveRealizationCone_vertex {P : Type} [PartialOrder P]
    (v : P) hv t :
    orderNerveRealizationCone v hv t (orderNerveRealizationVertex v) =
      orderNerveRealizationVertex v := by
  apply orderNerveRealizationCoordinates_injective P
  funext q
  rw [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_vertex]
  split_ifs <;> ring

end FiniteChains.Comb

namespace FiniteChains.Comb.TopologicalOrderCover

section

open CategoryTheory Simplicial Topology
open scoped unitInterval
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

def starCenter q : orderNerveVertexStar P q := ⟨q, Or.inl le_rfl⟩

theorem star_comparable (q : P) v :
    v ≤ starCenter q ∨ starCenter q ≤ v := v.property

def starBaseMap q : C(orderNerveRealization (orderNerveVertexStar P q), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap Subtype.val fun _ _ h => h,
    (orderNerveRealizationMap Subtype.val
      fun _ _ h => h).hom.continuous⟩

def starContraction q :
    (ContinuousMap.const (orderNerveRealization (orderNerveVertexStar P q))
      (orderNerveRealizationVertex q)).Homotopy (starBaseMap q) where
  toFun tx := starBaseMap q
    (orderNerveRealizationCone (starCenter q) (star_comparable q) (unitInterval.symm tx.1) tx.2)
  continuous_toFun := (starBaseMap q).continuous.comp
    ((orderNerveRealizationCone_continuous (starCenter q) (star_comparable q)).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  map_zero_left x := by
    rw [unitInterval.symm_zero, orderNerveRealizationCone_one]
    exact orderNerveRealizationMap_vertex ..
  map_one_left x := by simp

def starLiftHomotopy v :=
  hp.liftHomotopy (starContraction v.1).toContinuousMap (ContinuousMap.const _ (point p hp v))
    fun x => ((starContraction v.1).apply_zero x).trans (point_projection p hp v).symm

theorem starLiftHomotopy_projection v t
    x :
    p (starLiftHomotopy p hp v (t, x)) = starContraction v.1 (t, x) :=
  congrFun (hp.liftHomotopy_lifts ..) (t, x)

theorem starLiftHomotopy_zero v
    x :
    starLiftHomotopy p hp v (0, x) = point p hp v := hp.liftHomotopy_zero _ _ _ x

def starLift v :=
  (starLiftHomotopy p hp v).comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩

theorem starLift_projection v
    x :
    p (starLift p hp v x) = starBaseMap v.1 x :=
  (starLiftHomotopy_projection p hp v 1 x).trans ((starContraction v.1).apply_one x)

theorem starLift_center v :
    starLift p hp v (orderNerveRealizationVertex (starCenter v.1)) = point p hp v := by
  let c := orderNerveRealizationVertex (starCenter v.1)
  let L := (starLiftHomotopy p hp v).comp
    ⟨fun t => (t, c), continuous_id.prodMk continuous_const⟩
  have hproj : ∀ t t', p (L t) = p (L t') := by
    intro t t'
    erw [starLiftHomotopy_projection, starLiftHomotopy_projection]
    change starBaseMap v.1 (orderNerveRealizationCone _ _ (unitInterval.symm t) c) =
      starBaseMap v.1 (orderNerveRealizationCone _ _ (unitInterval.symm t') c)
    simp [c, orderNerveRealizationCone_vertex]
  exact (hp.const_of_comp L.continuous hproj 1 0).trans (starLiftHomotopy_zero p hp v c)

/-! The continuous closed-star lift takes every reconstructed vertex to
its actual point in the given covering space. -/

theorem starBaseMap_mem q x :
    starBaseMap q x ∈ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P q)) := by
  have h := (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P q) x).property
  assumption

def starLiftFibre (v : Cover p hp) (w : orderNerveVertexStar P v.1) :
    p ⁻¹' {orderNerveRealizationVertex w.val} :=
  ⟨starLift p hp v (orderNerveRealizationVertex w),
    (starLift_projection p hp v _).trans (orderNerveRealizationMap_vertex _ _ w)⟩

theorem starLiftFibre_center v :
    starLiftFibre p hp v (starCenter v.1) = v.2 :=
  Subtype.ext (starLift_center p hp v)

theorem starLiftFibre_transport (v : Cover p hp)
    (w z : orderNerveVertexStar P v.1) (hwz : w ≤ z) :
    hp.monodromy (Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath (show w.val ≤ z.val from hwz)))
      (starLiftFibre p hp v w) = starLiftFibre p hp v z := by
  let γ := orderNerveRealizationEdgePath hwz
  let β : Path (orderNerveRealizationVertex w.val) (orderNerveRealizationVertex z.val) :=
    { toFun := fun t => starBaseMap v.1 (γ t)
      continuous_toFun := (starBaseMap v.1).continuous.comp γ.continuous
      source' := by rw [γ.source]; exact orderNerveRealizationMap_vertex _ _ w
      target' := by rw [γ.target]; exact orderNerveRealizationMap_vertex _ _ z }
  have hβσ : β.Homotopic (orderNerveRealizationEdgePath (show w.val ≤ z.val from hwz)) := by
    letI := orderNerveRealization_closedStar_contractible v.1
    apply paths_homotopic_of_range_subset
      (A := (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v.1) :
        Set (orderNerveRealization P))) (by
        exact inferInstanceAs (SimplyConnectedSpace
          (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v.1) : Set (orderNerveRealization P))))
    · rintro x ⟨t, rfl⟩
      exact starBaseMap_mem v.1 (γ t)
    · exact orderNerveRealizationEdgePath_supported (P := P) (show w.val ≤ z.val from hwz) v.1 w.property z.property
  rw [← show Path.Homotopic.Quotient.mk β =
    Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath (show w.val ≤ z.val from hwz))
      from Quotient.sound hβσ]
  let Γ : C(I, E) := (starLift p hp v).comp γ.toContinuousMap
  have h₀ : β 0 = p (starLiftFibre p hp v w).val :=
    β.source.trans (starLiftFibre p hp v w).property.symm
  have hΓ : Γ = hp.liftPath β (starLiftFibre p hp v w).val h₀ := by
    apply (hp.eq_liftPath_iff' h₀).mpr
    constructor
    · funext t
      exact starLift_projection p hp v (γ t)
    · exact congrArg (starLift p hp v) γ.source
  apply Subtype.ext
  change hp.liftPath β (starLiftFibre p hp v w).val h₀ 1 =
    starLift p hp v (orderNerveRealizationVertex z)
  rw [← hΓ]
  exact congrArg (starLift p hp v) γ.target

def projectedComparable (v w : Cover p hp) (hw : w ≤ v ∨ v ≤ w) :
    orderNerveVertexStar P v.1 :=
  ⟨w.1, hw.elim (fun h => Or.inl ((projection_monotone p hp) h))
    fun h => Or.inr ((projection_monotone p hp) h)⟩

theorem starLift_vertex v w hw :
    starLift p hp v (orderNerveRealizationVertex (projectedComparable p hp v w hw)) =
      point p hp w := by
  let z := projectedComparable p hp v w hw
  have hz : starLiftFibre p hp v z = w.2 := by
    rcases hw with hwv | hvw
    · have hle := (projection_monotone p hp) hwv
      apply (hp.monodromy_bijective
        (Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath hle))).1
      rw [starLiftFibre_transport p hp v z (starCenter v.1) hle,
        starLiftFibre_center]
      exact (comparable_transport p hp hwv).symm
    · have hle := (projection_monotone p hp) hvw
      have h := starLiftFibre_transport p hp v (starCenter v.1) z hle
      rw [starLiftFibre_center] at h
      exact h.symm.trans (comparable_transport p hp hvw)
  exact congrArg Subtype.val hz

end

open CategoryTheory Topology
open scoped unitInterval
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

/-! Genuine topological deck transformations act on the reconstructed
ordered cover and its strict cells. -/

def deckSubgroup : Subgroup (Equiv.Perm E) where
  carrier := {g | Continuous g ∧ Continuous g.symm ∧ ∀ x, p (g x) = p x}
  one_mem' := ⟨continuous_id, continuous_id, fun _ => rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨hg.1.comp hh.1, hh.2.1.comp hg.2.1, ?_⟩
    simp_all
  inv_mem' {g} hg := by
    refine ⟨hg.2.1, hg.1, ?_⟩
    intro x
    have hh := hg.2.2 (g.symm x)
    convert hh.symm using 1 <;> simp only [Equiv.apply_symm_apply]

def deckHomeomorph (g : deckSubgroup p) : E ≃ₜ E where
  toEquiv := g.val
  continuous_toFun := g.property.1
  continuous_invFun := g.property.2.1

def deckFibre (g : deckSubgroup p) x :
    (p ⁻¹' {x}) ≃ (p ⁻¹' {x}) where
  toFun e := ⟨g.val e.val, (g.property.2.2 e.val).trans e.property⟩
  invFun e := ⟨g.val.symm e.val, by
    have hh := g.property.2.2 (g.val.symm e.val)
    grind⟩
  left_inv e := Subtype.ext (g.val.symm_apply_apply e.val)
  right_inv e := Subtype.ext (g.val.apply_symm_apply e.val)

theorem monodromy_deck g
    {x y : orderNerveRealization P} γ e :
    hp.monodromy γ (deckFibre p g x e) = deckFibre p g y (hp.monodromy γ e) := by
  obtain ⟨γ⟩ := γ
  have h₀ := γ.source.trans e.property.symm
  have h₁ := h₀.trans (g.property.2.2 e.val).symm
  let L := hp.liftPath γ e.val h₀
  let M := (deckHomeomorph p g).toContinuousMap.comp L
  have hM : M = hp.liftPath γ (g.val e.val) h₁ := by
    apply (hp.eq_liftPath_iff' h₁).mpr
    constructor
    · funext t
      change p (g.val (L t)) = γ t
      rw [g.property.2.2]
      exact congrFun (hp.liftPath_lifts γ e.val h₀) t
    · change g.val (hp.liftPath γ e.val h₀ 0) = g.val e.val
      rw [hp.liftPath_zero]
  apply Subtype.ext
  exact (congrArg (fun k : C(unitInterval, E) => k 1) hM).symm

def deck (g : deckSubgroup p) : Cover p hp ≃o Cover p hp where
  toFun v := ⟨v.1, deckFibre p g (orderNerveRealizationVertex v.1) v.2⟩
  invFun v := ⟨v.1, (deckFibre p g (orderNerveRealizationVertex v.1)).symm v.2⟩
  left_inv v := by
    simp
  right_inv v := by
    simp
  map_rel_iff' := by
    intro v w
    constructor
    · rintro ⟨hvw, hval⟩
      refine ⟨hvw, ?_⟩
      apply (deckFibre p g (orderNerveRealizationVertex w.1)).injective
      exact (monodromy_deck p hp g
        (Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath hvw)) v.2).symm.trans hval
    · rintro ⟨hvw, hval⟩
      refine ⟨hvw, ?_⟩
      exact (monodromy_deck p hp g
        (Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath hvw)) v.2).trans
        (congrArg (deckFibre p g (orderNerveRealizationVertex w.1)) hval)

theorem deck_one v : deck p hp 1 v = v := rfl

theorem deck_mul g h v :
    deck p hp (g * h) v = deck p hp g (deck p hp h v) := rfl

def strictDeckAction : DeckAction (strictOrderCx (Cover p hp)) (deckSubgroup p) where
  smulV := fun g => deck p hp g
  smulE g e := ⟨(deck p hp g e.val.1, deck p hp g e.val.2), (deck p hp g).strictMono e.property⟩
  smulF g t := ⟨(deck p hp g t.val.1, deck p hp g t.val.2.1, deck p hp g t.val.2.2),
    (deck p hp g).strictMono t.property.1, (deck p hp g).strictMono t.property.2⟩
  one_smulV := deck_one p hp
  mul_smulV := deck_mul p hp
  one_smulE _ := Subtype.ext (Prod.ext (deck_one p hp _) (deck_one p hp _))
  mul_smulE g h _ := Subtype.ext (Prod.ext (deck_mul p hp g h _) (deck_mul p hp g h _))
  one_smulF _ := Subtype.ext (Prod.ext (deck_one p hp _) (Prod.ext (deck_one p hp _) (deck_one p hp _)))
  mul_smulF g h _ := Subtype.ext (Prod.ext (deck_mul p hp g h _)
    (Prod.ext (deck_mul p hp g h _) (deck_mul p hp g h _)))
  src_smul _ _ := rfl
  tgt_smul _ _ := rfl
  base_smul _ _ := rfl
  att_smul _ _ := rfl

def strictProjection hs := (projection_isPosetCover p hp hs).strictMap

theorem strictProjection_isCovering hs :
    IsCovering (strictProjection p hp hs) := (projection_isPosetCover p hp hs).strictMap_isCovering

theorem strictDeck_edges hs g
    e :
    (strictProjection p hp hs).onE ((strictDeckAction p hp).smulE g e) =
      (strictProjection p hp hs).onE e := rfl

theorem strictDeck_faces hs g
    t :
    (strictProjection p hp hs).onF ((strictDeckAction p hp).smulF g t) =
      (strictProjection p hp hs).onF t := rfl

theorem strictProjection_isRegular [ConnectedSpace E] hs
    (hr : Whitehead.Regular p) : IsRegular (strictProjection p hp hs) (strictDeckAction p hp) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro v w hvw
  have hproj :=
    (point_projection p hp v).trans
      ((congrArg (orderNerveRealizationVertex (P := P)) hvw).trans (point_projection p hp w).symm)
  obtain ⟨e, he, hev⟩ := hr (point p hp v) (point p hp w) hproj
  let g : deckSubgroup p := ⟨e.toEquiv, e.continuous, e.symm.continuous, he⟩
  have hgv : (strictDeckAction p hp).smulV g v = w := by
    rcases v with ⟨v, x⟩
    rcases w with ⟨w, y⟩
    change v = w at hvw
    subst w
    refine Sigma.ext rfl ?_
    exact heq_of_eq (Subtype.ext hev)
  refine ⟨g, hgv, ?_⟩
  intro h hh
  have hpoint :=
    (congrArg (point p hp) hh).trans (congrArg (point p hp) hgv).symm
  apply Subtype.ext
  apply Equiv.ext
  exact congrFun (hp.eq_of_comp_eq h.property.1 g.property.1
    (funext fun x => (h.property.2.2 x).trans (g.property.2.2 x).symm)
    (point p hp v) hpoint)

end FiniteChains.Comb.TopologicalOrderCover

namespace FiniteChains.Comb

open CategoryTheory Simplicial Topology
variable {S : Type} [PartialOrder S] {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  (p : C(E, X)) (hp : IsCoveringMap p) {J : Type} (A : J → Set S)
  (F : C(orderNerveRealization S, X)) (l : ∀ j, C(orderNerveRealization (A j), E)) (v : S → E)
  (hl : ∀ j z, p (l j z) = F (orderNervePieceMap A j z))
  (hv : ∀ j (a : A j), l j (orderNerveRealizationVertex a) = v a.val)

/-! Covering-space lifts on induced subposets glue from their vertex values. -/

include hp hl hv in
theorem orderNerveCoverLifts_agree j k
    z w
    (he : orderNervePieceMap A j z = orderNervePieceMap A k w) : l j z = l k w := by
  let B := A j ∩ A k
  let bj : B → A j := fun b => ⟨b.val, b.property.1⟩
  let bk : B → A k := fun b => ⟨b.val, b.property.2⟩
  have hj : Monotone bj := fun _ _ h => h
  have hk : Monotone bk := fun _ _ h => h
  have hz : orderNervePieceMap A j z ∈ orderNerveRealizationSupported S B := by
    erw [orderNerveRealizationSupported_inter]
    constructor
    · exact (orderNerveRealizationSubtypeHomeomorph (A j) z).property
    · erw [he]
      exact (orderNerveRealizationSubtypeHomeomorph (A k) w).property
  let t := (orderNerveRealizationSubtypeHomeomorph B).symm
    ⟨orderNervePieceMap A j z, hz⟩
  have ht : orderNerveRealizationMap Subtype.val (fun _ _ h => h) t =
      orderNervePieceMap A j z := by
    exact congrArg Subtype.val ((orderNerveRealizationSubtypeHomeomorph B).apply_symm_apply _)
  have htj : orderNerveRealizationMap bj hj t = z := by
    apply orderNerveRealizationMap_injective Subtype.val
      (fun _ _ h => h) Subtype.val_injective
    erw [orderNerveRealizationMap_comp]
    exact ht
  have htk : orderNerveRealizationMap bk hk t = w := by
    apply orderNerveRealizationMap_injective Subtype.val
      (fun _ _ h => h) Subtype.val_injective
    erw [orderNerveRealizationMap_comp]
    exact ht.trans he
  obtain ⟨n, s, r, hr⟩ := orderNerveRealizationSimplex_jointly_surjective B t
  let f := fun a =>
    l j (orderNerveRealizationMap bj hj (orderNerveRealizationSimplex B s a))
  let g := fun a =>
    l k (orderNerveRealizationMap bk hk (orderNerveRealizationSimplex B s a))
  have hf : Continuous f := (l j).continuous.comp
    ((orderNerveRealizationMap bj hj).hom.continuous.comp
      (orderNerveRealizationSimplex B s).hom.continuous)
  have hg : Continuous g := (l k).continuous.comp
    ((orderNerveRealizationMap bk hk).hom.continuous.comp
      (orderNerveRealizationSimplex B s).hom.continuous)
  have hfg : p ∘ f = p ∘ g := by
    funext a
    dsimp [f, g]
    erw [hl, hl]
    congr 1
    change orderNerveRealizationMap Subtype.val _
      (orderNerveRealizationMap bj hj _) =
      orderNerveRealizationMap Subtype.val _
        (orderNerveRealizationMap bk hk _)
    erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
    rfl
  obtain ⟨a, ha⟩ := orderNerveRealizationVertex_mem_simplex s 0
  have hbase : f a = g a := by
    have hleft :=
      (congrArg (fun u : orderNerveRealization B => l j (orderNerveRealizationMap bj hj u)) ha).trans
        ((congrArg (l j) (orderNerveRealizationMap_vertex bj hj (s.obj 0))).trans (hv j (bj (s.obj 0))))
    have hright :=
      (congrArg (fun u : orderNerveRealization B => l k (orderNerveRealizationMap bk hk u)) ha).trans
        ((congrArg (l k) (orderNerveRealizationMap_vertex bk hk (s.obj 0))).trans (hv k (bk (s.obj 0))))
    exact hleft.trans hright.symm
  have h := congrFun (hp.eq_of_comp_eq hf hg hfg a hbase) r
  simpa only [f, g, hr, htj, htk] using h

variable (hc : ∀ (n : SimplexCategory) (s : (nerve S).obj (Opposite.op n)),
  ∃ j, ∀ i, s.obj i ∈ A j)

def coverLiftValue x :=
  let y := (orderNervePieceQuotient_surjective A hc x).choose
  l y.1 y.2

include hp hl hv in
theorem coverLiftValue_piece j z :
    coverLiftValue A l hc (orderNervePieceMap A j z) = l j z := by
  let y := (orderNervePieceQuotient_surjective A hc (orderNervePieceMap A j z)).choose
  apply orderNerveCoverLifts_agree p hp A F l v hl hv y.1 j y.2 z
  exact (orderNervePieceQuotient_surjective A hc (orderNervePieceMap A j z)).choose_spec

def orderNerveCoverLift : C(orderNerveRealization S, E) where
  toFun := coverLiftValue A l hc
  continuous_toFun := by
    apply (orderNervePieceQuotient_isQuotientMap A hc).continuous_iff.mpr
    have he : coverLiftValue A l hc ∘ orderNervePieceQuotient A =
        fun y => l y.1 y.2 := by
      funext y
      exact coverLiftValue_piece p hp A F l v hl hv hc y.1 y.2
    erw [he]
    exact continuous_sigma fun j => (l j).continuous

theorem orderNerveCoverLift_piece j z :
    orderNerveCoverLift p hp A F l v hl hv hc (orderNervePieceMap A j z) = l j z :=
  coverLiftValue_piece p hp A F l v hl hv hc j z

theorem orderNerveCoverLift_projection x :
    p (orderNerveCoverLift p hp A F l v hl hv hc x) = F x := by
  obtain ⟨⟨j, z⟩, rfl⟩ := orderNervePieceQuotient_surjective A hc x
  erw [show orderNervePieceQuotient A ⟨j, z⟩ = orderNervePieceMap A j z from rfl,
    orderNerveCoverLift_piece]
  exact hl j z

end FiniteChains.Comb

namespace FiniteChains.Comb.TopologicalOrderCover

open CategoryTheory Simplicial Topology
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

/-! The actual continuous comparison from the reconstructed poset cover
to the given covering space, commuting with the projection. -/

def realizedProjection : C(orderNerveRealization (Cover p hp), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap (projection p hp) (projection_monotone p hp),
    (orderNerveRealizationMap (projection p hp) (projection_monotone p hp)).hom.continuous⟩

def starProjection v :
    orderNerveVertexStar (Cover p hp) v → orderNerveVertexStar P v.1 :=
  fun w => projectedComparable p hp v w.val w.property

theorem starProjection_monotone v : Monotone (starProjection p hp v) :=
  fun _ _ h => projection_monotone p hp h

def localComparison v :=
  (starLift p hp v).comp
    ⟨orderNerveRealizationMap (starProjection p hp v) (starProjection_monotone p hp v),
      (orderNerveRealizationMap (starProjection p hp v)
        (starProjection_monotone p hp v)).hom.continuous⟩

theorem localComparison_projection v
    z :
    p (localComparison p hp v z) = realizedProjection p hp
      (orderNervePieceMap (orderNerveVertexStar (Cover p hp)) v z) := by
  change p (starLift p hp v _) = _
  erw [starLift_projection]
  change orderNerveRealizationMap Subtype.val _
    (orderNerveRealizationMap (starProjection p hp v) _ z) =
    orderNerveRealizationMap (projection p hp) _
      (orderNerveRealizationMap Subtype.val _ z)
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem localComparison_vertex v
    w :
    localComparison p hp v (orderNerveRealizationVertex w) = point p hp w.val := by
  change starLift p hp v (orderNerveRealizationMap _ _ _) = _
  erw [orderNerveRealizationMap_vertex]
  exact starLift_vertex p hp v w.val w.property

theorem vertexStars_cover_simplices S [PartialOrder S]
    n (s : (nerve S).obj (Opposite.op n)) :
    ∃ v, ∀ i, s.obj i ∈ orderNerveVertexStar S v := by
  refine ⟨s.obj 0, fun i => Or.inr ?_⟩
  exact leOfHom (s.map (homOfLE (Fin.zero_le i)))

def realizationComparison :=
  orderNerveCoverLift p hp (orderNerveVertexStar (Cover p hp))
    (realizedProjection p hp) (localComparison p hp) (point p hp)
    (localComparison_projection p hp) (localComparison_vertex p hp)
    (vertexStars_cover_simplices (Cover p hp))

theorem realizationComparison_projection x :
    p (realizationComparison p hp x) = realizedProjection p hp x :=
  orderNerveCoverLift_projection p hp _ _ _ _ _ _ _ x

theorem realizationComparison_vertex v :
    realizationComparison p hp (orderNerveRealizationVertex v) = point p hp v := by
  let w : orderNerveVertexStar (Cover p hp) v := ⟨v, Or.inl le_rfl⟩
  have he : orderNervePieceMap (orderNerveVertexStar (Cover p hp)) v
      (orderNerveRealizationVertex w) = orderNerveRealizationVertex v :=
    orderNerveRealizationMap_vertex _ _ w
  erw [← he]
  change orderNerveCoverLift p hp _ _ _ _ _ _ _ _ = _
  erw [orderNerveCoverLift_piece]
  exact localComparison_vertex p hp v w

end FiniteChains.Comb.TopologicalOrderCover

namespace FiniteChains.Comb.OrdCocycle

variable {P G : Type u} [PartialOrder P] [Group G] (c : OrdCocycle P G)

/-- Sheet coordinates on an actual fibre of the cocycle covering. -/
def coverFibreEquiv p : {x : c.Cover // x.point = p} ≃ G where
  toFun x := x.val.sheet
  invFun g := ⟨⟨p, g⟩, rfl⟩
  left_inv x := by
    aesop
  right_inv _ := rfl

/-- The genuine universal-cover path class maps to its endpoint and reading. -/
def universalReading a (v : UOrder P a) : c.Cover :=
  ⟨uOrderEnd v, c.readVertex a v⟩

theorem universalReading_monotone a : Monotone (c.universalReading a) := by
  intro v w h
  obtain ⟨h, hw⟩ := h
  refine ⟨h, ?_⟩
  change c.readVertex a v * c.val (uOrderEnd v) (uOrderEnd w) = c.readVertex a w
  have he := c.readVertex_extend a (ordPos h) v rfl
  change c.readVertex a (uOrderStep v (uOrderEnd w) h) =
    c.readVertex a v * c.val (uOrderEnd v) (uOrderEnd w) at he
  simp_all

theorem universalReading_surjective a (hP : IsConnected (orderCx P))
    (hm : Function.Surjective (c.monodromy a)) :
    Function.Surjective (c.universalReading a) := by
  rintro ⟨p, g⟩
  obtain ⟨v, hv⟩ := (uOrderEnd_isPosetCover hP).surj p
  obtain ⟨z, hz, hg⟩ := c.readVertex_fibre_surjective a hm v g
  refine ⟨z, ?_⟩
  change Cover.mk (uOrderEnd z) (c.readVertex a z) = Cover.mk p g
  rw [hg, show uOrderEnd z = p from hz.trans hv]

/-- Surjective monodromy, rather than faithful monodromy, gives a connected cover. -/
theorem cover_isConnected a (hP : IsConnected (orderCx P))
    (hm : Function.Surjective (c.monodromy a)) : IsConnected (orderCx c.Cover) := by
  intro v w
  obtain ⟨v', rfl⟩ := c.universalReading_surjective a hP hm v
  obtain ⟨w', rfl⟩ := c.universalReading_surjective a hP hm w
  obtain ⟨p, hp⟩ := uOrder_complex_isConnected v' w'
  exact ⟨mapPath (orderCxMap (c.universalReading a) (c.universalReading_monotone a)) p,
    isPath_mapPath _ hp⟩

theorem cover_deck_transitive v w (h : v.point = w.point) :
    ∃ e : c.Cover ≃o c.Cover,
      (∀ p, (e p).point = p.point) ∧ e v = w := by
  refine ⟨c.coverDeck (w.sheet * v.sheet⁻¹), fun _ => rfl, ?_⟩
  simp_all [coverDeck]

def coverBase (a : P) : c.Cover := ⟨a, 1⟩

def coverHom :=
  orderCxMap Cover.point c.coverProjection_isPosetCover.mono

theorem coverGerm_sheet e :
    (germSrc (orderCx c.Cover).src (orderCx c.Cover).tgt e).sheet *
        c.readGerm (c.coverHom.onE e.1, e.2) =
      (germTgt (orderCx c.Cover).src (orderCx c.Cover).tgt e).sheet := by
  obtain ⟨e, b⟩ := e
  cases b with
  | true => exact e.property.2
  | false =>
    change e.val.2.sheet * (c.val e.val.1.point e.val.2.point)⁻¹ = e.val.1.sheet
    rw [← e.property.2]
    simp

theorem coverPath_sheet {a b : c.Cover} {p : List ((orderCx c.Cover).E × Bool)}
    (hp : IsPath (orderCx c.Cover).src (orderCx c.Cover).tgt p a b) :
    a.sheet * c.readPath (mapPath c.coverHom p) = b.sheet := by
  induction p generalizing a with
  | nil => cases hp; simp
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    change a.sheet * c.readPath ((c.coverHom.onE e.1, e.2) :: mapPath c.coverHom p) = _
    grind [readPath_cons, c.coverGerm_sheet]

theorem coverPi1_reading a g :
    c.monodromy a (pi1Map c.coverHom (c.coverBase a) g) = 1 := by
  induction g using Quotient.inductionOn with
  | h p =>
    have h := c.coverPath_sheet p.property
    change c.readPath (mapPath c.coverHom p.val) = 1
    simp_all

/-- The fundamental group of the honest cocycle cover maps to the monodromy kernel. -/
def coverPi1KernelHom a :
    Pi1 (orderCx c.Cover) (c.coverBase a) →* (c.monodromy a).ker :=
  (pi1Map c.coverHom (c.coverBase a)).codRestrict _ (c.coverPi1_reading a)

theorem coverPi1KernelHom_injective a :
    Function.Injective (c.coverPi1KernelHom a) := fun g h he => pi1Map_injective_of_isCovering
    (isCovering_orderCxMap c.coverProjection_isPosetCover) (c.coverBase a)
      (congrArg Subtype.val he)

/-- Every kernel class lifts to an actual closed path, since its sheet reading is one. -/
theorem coverPi1KernelHom_surjective a :
    Function.Surjective (c.coverPi1KernelHom a) := by
  intro g
  obtain ⟨p, hp⟩ := Quotient.exists_rep g.val
  change Pi1.mk p = g.val at hp
  have hread : c.readPath p.val = 1 := by
    aesop
  obtain ⟨m, b, hm, he⟩ := exists_liftPathAt
    (isCovering_orderCxMap c.coverProjection_isPosetCover)
    p.val (c.coverBase a) a p.property
  change mapPath c.coverHom m = p.val at he
  have hbpoint :=
    isPath_endpoint_eq (isPath_mapPath c.coverHom hm) (he.symm ▸ p.property)
  have hbsheet : b.sheet = 1 := by
    have h := c.coverPath_sheet hm
    simp_all [coverBase]
  have hb : b = c.coverBase a := by
    cases b <;> aesop
  refine ⟨Pi1.mk ⟨m, hb ▸ hm⟩, ?_⟩
  apply Subtype.ext
  erw [← hp]
  apply congrArg Pi1.mk
  exact Subtype.ext he

def coverPi1KernelEquiv a :=
  MulEquiv.ofBijective (c.coverPi1KernelHom a)
    ⟨c.coverPi1KernelHom_injective a, c.coverPi1KernelHom_surjective a⟩

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.PresModel.PresCocycleCover

open Comb

section
variable {α J G : Type u} [Group G] (w : J → List (α × Bool)) (gen : α → G)
  (hrel : ∀ j, wordVal gen (w j) = 1)

abbrev Coc := presCoc w gen hrel

abbrev Space := (Coc w gen hrel).Cover

abbrev projection : Space w gen hrel → PresPos w := OrdCocycle.Cover.point

abbrev covering :=
  (Coc w gen hrel).coverProjection_isPosetCover

abbrev Cylinder := {p : Space w gen hrel //
  projection w gen hrel p ∈ coneAdjBaseSet}

abbrev cylinderProjection := coneAdjCoverBaseEnd (projection w gen hrel)

abbrev cylinderCovering := coneAdjCoverBaseEnd_isPosetCover
  (projection w gen hrel) (covering w gen hrel)

abbrev RoseSpace := cylinderCoverRoseSet w (cylinderProjection w gen hrel)

abbrev roseProjection := cylinderCoverRoseEnd w (cylinderProjection w gen hrel)

abbrev roseCovering := cylinderCoverRoseEnd_isPosetCover w
  (cylinderProjection w gen hrel) (cylinderCovering w gen hrel)

/-- An actual lifted relator is exactly an apex sheet together with a relator label. -/
def relatorEquiv : PresCoverRelator w (projection w gen hrel) ≃ G × J where
  toFun p := (p.val.1.sheet, p.val.2)
  invFun p := ⟨(⟨apexOf w p.2, p.1⟩, p.2), rfl⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    cases p with
    | mk p hp => cases p with
      | mk v j => cases v <;> grind
  right_inv _ := rfl

def roseFibreEquiv x :=
  (presCoverRoseFibreEquiv w (projection w gen hrel) x).trans
    ((Coc w gen hrel).coverFibreEquiv (iRose w x))

/-- The sheet of an actual lifted midpoint is the initial sheet of its positive generator. -/
def midpointEquiv : roseCoverMidpoints (roseProjection w gen hrel) ≃ G × α where
  toFun p := (roseFibreEquiv w gen hrel (Rose.mid p.val.2) ⟨p.val.1, p.property⟩, p.val.2)
  invFun p := ⟨(((roseFibreEquiv w gen hrel (Rose.mid p.2)).symm p.1).val, p.2),
    ((roseFibreEquiv w gen hrel (Rose.mid p.2)).symm p.1).property⟩
  left_inv p := by
    simp
  right_inv p := rfl

def generatorEquiv :=
  (roseCoverMidpointEdgeEquiv (roseProjection w gen hrel)
    (roseCovering w gen hrel)).symm.trans (midpointEquiv w gen hrel)

theorem generatorEquiv_midpoint p :
    generatorEquiv w gen hrel
      (roseCoverMidpointEdge (roseProjection w gen hrel) (roseCovering w gen hrel) p) =
        (p.val.1.val.val.sheet, p.val.2) := by
  change midpointEquiv w gen hrel
    ((roseCoverMidpointEdgeEquiv ..).symm ((roseCoverMidpointEdgeEquiv ..) p)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The genuine lifted cylinder collapse preserves the cocycle sheet. -/
theorem cylinderCollapse_sheet p :
    (cylinderCoverCollapse w (cylinderCovering w gen hrel) p).val.sheet = p.val.sheet := by
  let r := cylinderCoverCollapse w (cylinderCovering w gen hrel) p
  have hle := (cylinderCovering w gen hrel).le_upTransform
    (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w)) p
  have he := hle.2
  have hp := coneAdjCoverBaseEnd_spec (projection w gen hrel) p
  have hr := coneAdjCoverBaseEnd_spec (projection w gen hrel) r
  change p.val.sheet * (Coc w gen hrel).val p.val.point r.val.point = r.val.sheet at he
  change ConeAdj.inc (cylinderProjection w gen hrel p) = p.val.point at hp
  change ConeAdj.inc (cylinderProjection w gen hrel r) = r.val.point at hr
  have hr2 : cylinderProjection w gen hrel r =
      cylCollapse (aHom w) (cylinderProjection w gen hrel p) :=
    cylinderCoverCollapse_projection w (cylinderCovering w gen hrel) p
  rw [← hp, ← hr, hr2] at he
  change p.val.sheet * roseVal gen
    (cylRetr (aHom w) (cylinderProjection w gen hrel p))
    (cylRetr (aHom w) (cylCollapse (aHom w) (cylinderProjection w gen hrel p))) =
      r.val.sheet at he
  simpa only [cylCollapse, cylRetr, cylIn, Sum.elim_inl, id_eq, roseVal_self, mul_one] using he.symm

/-- The actual cone trivialisation determines every lifted circle sheet. -/
theorem circleInclusion_sheet p
    x :
    (presCoverCircleInclusion w (projection w gen hrel) (covering w gen hrel) p x).sheet =
      p.val.1.sheet * (trivFun w gen p.val.2 (cylOuter (aHom w) x.val))⁻¹ := by
  have hle := (presCoverCircleInclusion_lt_apex w (projection w gen hrel)
    (covering w gen hrel) p x).le
  have he := hle.2
  have hx := presCoverConeCircleOrderIso_symm_projection w (projection w gen hrel)
    (covering w gen hrel) p.val.1 p.val.2 p.property x
  change _ * (Coc w gen hrel).val .. = p.val.1.sheet at he
  change (presCoverCircleInclusion w (projection w gen hrel) (covering w gen hrel) p x).point =
    iCirc w x.val at hx
  have hp : p.val.1.point = apexOf w p.val.2 := p.property
  rw [hx, hp] at he
  change _ * trivFun w gen p.val.2 (cylOuter (aHom w) x.val) = p.val.1.sheet at he
  rw [← he]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Actual midpoint sheet equals the signed-letter Fox prefix, including inverse letters. -/
theorem relatorLetterMidpoint_sheet p
    k :
    generatorEquiv w gen hrel
      (roseCoverMidpointEdge (roseProjection w gen hrel) (roseCovering w gen hrel)
        (presCoverRelatorLetterMidpoint w (projection w gen hrel) (covering w gen hrel) p k)) =
      (p.val.1.sheet * prefixVal w gen p.val.2 k.val *
        (if ((w p.val.2)[k.val]).2 then 1 else (gen ((w p.val.2)[k.val]).1)⁻¹),
        ((w p.val.2)[k.val]).1) := by
  rw [generatorEquiv_midpoint]
  refine Prod.ext ?_ rfl
  erw [cylinderCollapse_sheet]
  erw [circleInclusion_sheet]
  have ha := aFun_pt_cedgL_of_get w (List.getElem?_eq_getElem k.isLt)
  change p.val.1.sheet *
    ((roseVal gen Rose.base (aFun w (TCirc.pt w p.val.2 k.val CPos.cedgL)))⁻¹ *
      (prefixVal w gen p.val.2 k.val)⁻¹)⁻¹ = _
  rw [ha]
  cases hb : ((w p.val.2)[k.val]).2 <;>
    simp [roseVal, mul_inv_rev, mul_assoc]

/-- All coordinate changes are linear equivalences of finitely supported chains. -/
def relatorCoordinates :
    (PresCoverRelator w (projection w gen hrel) →₀ ℤ) ≃ₗ[ℤ] ((G × J) →₀ ℤ) :=
  Finsupp.domLCongr (relatorEquiv w gen hrel)

def generatorCoordinates :
    (roseCoverGeneratorEdges (roseProjection w gen hrel) (roseCovering w gen hrel) →₀ ℤ)
      ≃ₗ[ℤ] ((G × α) →₀ ℤ) := Finsupp.domLCongr (generatorEquiv w gen hrel)

theorem relatorCoordinates_single p n :
    relatorCoordinates w gen hrel (Finsupp.single p n) =
      Finsupp.single (p.val.1.sheet, p.val.2) n :=
  Finsupp.domLCongr_single ..

theorem generatorCoordinates_single
    p n :
    generatorCoordinates w gen hrel (Finsupp.single p n) =
      Finsupp.single (generatorEquiv w gen hrel p) n :=
  Finsupp.domLCongr_single ..

end

variable {α J : Type u}

section
variable [DecidableEq α] (w : J → List (α × Bool)) (N : Subgroup (FreeGroup α)) [N.Normal]

omit [DecidableEq α] in
theorem quotient_wordVal l :
    wordVal (qof N) l = (QuotientGroup.mk (FreeGroup.mk l)) := by
  have h : FreeGroup.lift (qof N) = QuotientGroup.mk' N := by
    apply FreeGroup.ext_hom
    simp [qof]
  exact DFunLike.congr_fun h (FreeGroup.mk l)

variable (hword : ∀ j, FreeGroup.mk (w j) ∈ N)

include hword in
omit [DecidableEq α] in
theorem quotient_relators_close j : wordVal (qof N) (w j) = 1 := by
  simp_all [quotient_wordVal]

abbrev QuotientCover := Space w (qof N) (quotient_relators_close w N hword)

abbrev quotientProjection := projection w (qof N) (quotient_relators_close w N hword)

abbrev quotientCovering := covering w (qof N) (quotient_relators_close w N hword)

/-- The actual geometric attaching boundary is exactly the finitely supported Fox boundary. -/
theorem quotient_relator_boundary_coordinates
    c :
    fsCoords N α
      (generatorCoordinates w (qof N) (quotient_relators_close w N hword)
        (presCoverRelatorGeneratorBoundary w (quotientProjection w N hword)
          (quotientCovering w N hword) c)) =
      coverSecondBoundary N (fun j => FreeGroup.mk (w j))
        (fsCoords N J (relatorCoordinates w (qof N)
          (quotient_relators_close w N hword) c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single p n =>
    have hone : fsCoords N α
        (generatorCoordinates w (qof N) (quotient_relators_close w N hword)
          (presCoverRelatorGeneratorBoundary w (quotientProjection w N hword)
            (quotientCovering w N hword) (Finsupp.single p 1))) =
        coverSecondBoundary N (fun j => FreeGroup.mk (w j))
          (fsCoords N J (relatorCoordinates w (qof N)
            (quotient_relators_close w N hword) (Finsupp.single p 1))) := by
      rw [presCoverRelatorGeneratorBoundary_single]
      simp only [map_sum, map_smul, generatorCoordinates_single, relatorCoordinates_single,
        relatorLetterMidpoint_sheet, fsCoords_single]
      rw [coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply,
        coe_coverFoxGradient, foxVec, smul_eq_mul]
      rw [coverFox_mk_prefix_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hp : prefixVal w (qof N) p.val.2 k.val =
          (QuotientGroup.mk (FreeGroup.mk ((w p.val.2).take k.val)) : FreeGroup α ⧸ N) :=
        quotient_wordVal N _
      rw [hp]
      by_cases hi : i = ((w p.val.2)[k.val]).1
      · cases hb : ((w p.val.2)[k.val]).2 <;>
          simp [hi, qof, MonoidAlgebra.single_mul_single, ← mul_assoc]
      · simp [hi]
    have hs : Finsupp.single p n = n • Finsupp.single p (1 : ℤ) := by simp
    rw [hs]
    simpa only [map_smul, map_zsmul] using congrArg (fun z => n • z) hone

/-- Injectivity of the actual Fox boundary annihilates actual strict cover two-cycles. -/
theorem quotient_two_cycle_zero (hpos : ∀ j, 0 < (w j).length)
    (hinj : Function.Injective (coverSecondBoundary N fun j => FreeGroup.mk (w j)))
    c
    (hc : Comb.bdry2 (strictOrderCx (QuotientCover w N hword)) c = 0) : c = 0 := by
  let r := presCoverRelatorChain w (quotientProjection w N hword)
    (quotientCovering w N hword) hpos c
  have hr :=
    (presCoverCollapsedRelatorBoundary_eq_zero_iff_generator w
      (quotientProjection w N hword) (quotientCovering w N hword) r).mp
      (presCover_cycle_collapsed_relator_boundary_zero w (quotientProjection w N hword)
        (quotientCovering w N hword) hpos c hc)
  have hz : fsCoords N J (relatorCoordinates w (qof N)
      (quotient_relators_close w N hword) r) = 0 := by
    apply hinj
    rw [← quotient_relator_boundary_coordinates, hr, map_zero, map_zero, map_zero]
  have hr0 : r = 0 := by
    apply (relatorCoordinates w (qof N) (quotient_relators_close w N hword)).injective
    apply (fsCoords N J).injective
    rw [map_zero, map_zero]
    exact hz
  exact presCoverRelatorChain_cycle_injective w (quotientProjection w N hword)
    (quotientCovering w N hword) hpos c 0 hc (map_zero _) (by
      erw [map_zero]
      exact hr0)

end

variable (w : J → List (α × Bool)) (N : Subgroup (FreeGroup α)) [N.Normal]
  (hword : ∀ j, FreeGroup.mk (w j) ∈ N)

theorem quotient_monodromy_alphaFree :
    ((Coc w (qof N) (quotient_relators_close w N hword)).monodromy (ptBase w)).comp
      (alphaFree w) = QuotientGroup.mk' N := by
  apply FreeGroup.ext_hom
  intro i
  rfl

theorem quotient_monodromy_surjective : Function.Surjective
    ((Coc w (qof N) (quotient_relators_close w N hword)).monodromy (ptBase w)) := by
  intro g
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N g
  exact ⟨alphaFree w x, (DFunLike.congr_fun
    (quotient_monodromy_alphaFree w N hword) x).trans hx⟩

theorem quotient_isConnected (hpos : ∀ j, 0 < (w j).length) :
    IsConnected (orderCx (QuotientCover w N hword)) :=
  (Coc w (qof N) (quotient_relators_close w N hword)).cover_isConnected (ptBase w)
    (presPos_isConnected w fun j => List.length_pos_iff.mp (hpos j))
    (quotient_monodromy_surjective w N hword)

variable (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
  (H : Subgroup (PresGroup ρ)) [H.Normal]

abbrev subgroupPreimage := H.comap (QuotientGroup.mk' (relSub ρ))

include hw in
omit [H.Normal] in
theorem subgroupPreimage_contains_relators j :
    FreeGroup.mk (w j) ∈ subgroupPreimage ρ H := by
  simp [hw, (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self j))]

abbrev SubgroupCover := QuotientCover w (subgroupPreimage ρ H)
  (subgroupPreimage_contains_relators w ρ hw H)

abbrev subgroupCoc := Coc w (qof (subgroupPreimage ρ H))
  (quotient_relators_close w (subgroupPreimage ρ H)
    (subgroupPreimage_contains_relators w ρ hw H))

include hpos in
/-- Reading identifies the actual monodromy kernel with the specified original subgroup. -/
theorem subgroup_monodromy_kernel_iff z :
    (subgroupCoc w ρ hw H).monodromy (ptBase w) z = 1 ↔ readingPresW ρ w hw z ∈ H := by
  obtain ⟨g, rfl⟩ := alphaHomW_surjective w ρ hw hpos z
  induction g using QuotientGroup.induction_on with
  | _ x =>
    rw [readingPresW_alphaHomW]
    erw [show (subgroupCoc w ρ hw H).monodromy (ptBase w) (alphaFree w x) =
        QuotientGroup.mk x from DFunLike.congr_fun (quotient_monodromy_alphaFree w
          (subgroupPreimage ρ H) (subgroupPreimage_contains_relators w ρ hw H)) x]
    exact QuotientGroup.eq_one_iff x

def subgroupKernelHom :=
  ((readingPresW ρ w hw).comp
    ((subgroupCoc w ρ hw H).monodromy (ptBase w)).ker.subtype).codRestrict H (by
      intro z
      exact (subgroup_monodromy_kernel_iff w ρ hw hpos H z.val).mp z.property)

theorem subgroupKernelHom_bijective : Function.Bijective (subgroupKernelHom w ρ hw hpos H) := by
  constructor
  · intro z t he
    simpa using readingPresW_injective w ρ hw hpos (congrArg Subtype.val he)
  · intro g
    let z := alphaHomW ρ w hw g.val
    have hz :=
      (subgroup_monodromy_kernel_iff w ρ hw hpos H z).mpr (by
        rw [show readingPresW ρ w hw z = g.val from readingPresW_alphaHomW ρ w hw g.val]
        exact g.property)
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    exact readingPresW_alphaHomW ρ w hw g.val

/-- Fundamental group of the genuine covering, with its original subgroup marking. -/
def subgroupCoverPi1Equiv :=
  ((subgroupCoc w ρ hw H).coverPi1KernelEquiv (ptBase w)).trans
    (MulEquiv.ofBijective (subgroupKernelHom w ρ hw hpos H)
      (subgroupKernelHom_bijective w ρ hw hpos H))

section

include hpos

theorem subgroupCover_pi1_perfect (hperf : ⁅H, H⁆ = H) :
    commutator (Pi1 (orderCx (SubgroupCover w ρ hw H))
      ((subgroupCoc w ρ hw H).coverBase (ptBase w))) = ⊤ := by
  have hH : commutator H = ⊤ := by
    apply top_unique
    intro g _
    have hg : g.val ∈ (commutator H).map H.subtype := by
      erw [H.map_subtype_commutator, hperf]
      exact g.property
    obtain ⟨x, hx, he⟩ := hg
    exact (Subtype.ext he) ▸ hx
  let e := (subgroupCoverPi1Equiv w ρ hw hpos H).symm
  have hr : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
  have he := map_commutator_eq H e.toMonoidHom
  erw [hH, Subgroup.map_top_of_surjective _ e.surjective, hr, ← commutator_def] at he
  exact he.symm

/-- Perfectness supplies genuine strict one-cycle fillings, with no finite-cell restriction. -/
theorem subgroupCover_one_cycle_filling (hperf : ⁅H, H⁆ = H)
    c
    (hc : Comb.bdry1 (strictOrderCx (SubgroupCover w ρ hw H)) c = 0) :
    ∃ d : StrictOrdTri (SubgroupCover w ρ hw H) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (SubgroupCover w ρ hw H)) d = c := by
  let C := SubgroupCover w ρ hw H
  have hweak : Comb.bdry1 (orderCx C) (chain1 (strictOrderIncl C) c) = 0 := by
    erw [bdry1_chain1, hc, map_zero]
  obtain ⟨d, hd⟩ := oneCycle_filling_of_perfect_pi1 (orderCx C)
    ((subgroupCoc w ρ hw H).coverBase (ptBase w))
    (quotient_isConnected w (subgroupPreimage ρ H)
      (subgroupPreimage_contains_relators w ρ hw H) hpos)
    (subgroupCover_pi1_perfect w ρ hw hpos H hperf) _ hweak
  exact ⟨normalizeOrdChain2 d, by
    erw [bdry2_normalizeOrdChain2, hd]
    exact normalizeOrdChain1_inclusion c⟩

end

variable [DecidableEq α] in
include hpos in
/-- The specified perfect subgroup and finite-support Fox tests give a genuinely acyclic poset cover. -/
theorem subgroupCover_isAcyclic
    (hsat : ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ), FoxSat (foxMatrixPres ρ) v H)
    (hperf : ⁅H, H⁆ = H) : IsAcyclic (strictOrderCx (SubgroupCover w ρ hw H)) := by
  let N := subgroupPreimage ρ H
  have hR : relSub ρ ≤ N := by
    intro r hr
    change (QuotientGroup.mk r) ∈ H
    simp [(QuotientGroup.eq_one_iff r).mpr hr]
  have hNeq : presSub ρ N = H :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) H
  have hinj : Function.Injective (coverSecondBoundary N ρ) := by
    apply fs_injective_boundary_of_foxSat ρ N hR <;> simp_all
  have hwfun := funext hw
  have hi : Function.Injective (coverSecondBoundary N fun j => FreeGroup.mk (w j)) := by
    simp_all
  refine ⟨?_, subgroupCover_one_cycle_filling w ρ hw hpos H hperf, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    exact quotient_two_cycle_zero w N (subgroupPreimage_contains_relators w ρ hw H) hpos hi
  · exact strict_order_zeroCycle_filling_of_connected (P := SubgroupCover w ρ hw H)
      ((subgroupCoc w ρ hw H).coverBase (ptBase w))
      (quotient_isConnected w N (subgroupPreimage_contains_relators w ρ hw H) hpos)

end FiniteChains.PresModel.PresCocycleCover

namespace FiniteChains.PresModel

open Comb PresCocycleCover CategoryTheory
variable {α J : Type} [DecidableEq α] (w : J → List (α × Bool)) (hpos : ∀ j, 0 < (w j).length)

/-! Realization of the explicit perfect-subgroup cocycle cover. All covering,
regularity and singular-acyclicity data are constructed, not additional inputs. -/

def coveredPresentationTwoComplex : Whitehead.TwoComplex := by
  letI : Nonempty (PresPos w) := ⟨ptBase w⟩
  letI :=
    orderNerve_hasDimensionLE (presPosDimension w) (presPosDimension_strictMono w) 2
      (presPosDimension_le_two w)
  exact orderNerveTwoComplex (PresPos w)
    (presPos_isConnected w fun j => List.length_pos_iff.mp (hpos j))

theorem coveredPresentation_hasAcyclicRegularCover_of_perfect
    ρ (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    (H : Subgroup (PresGroup ρ)) [H.Normal]
    (hsat : ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ), FoxSat (foxMatrixPres ρ) v H)
    (hperf : ⁅H, H⁆ = H) :
    Whitehead.HasAcyclicRegularCover (coveredPresentationTwoComplex w hpos) := by
  letI : Nonempty (PresPos w) := ⟨ptBase w⟩
  letI :=
    orderNerve_hasDimensionLE (presPosDimension w) (presPosDimension_strictMono w) 2
      (presPosDimension_le_two w)
  let N := subgroupPreimage ρ H
  let hr := subgroupPreimage_contains_relators w ρ hw H
  exact (quotientCovering w N hr).hasAcyclicRegularCover
    (quotient_isConnected w N hr hpos)
    (presPos_isConnected w fun j => List.length_pos_iff.mp (hpos j))
    (subgroupCoc w ρ hw H).cover_deck_transitive
    (subgroupCover_isAcyclic w ρ hw hpos H hsat hperf)

/-- The compactness necessity argument produces an actual connected regular
topological cover with vanishing genuine singular homology. -/
theorem coveredPresentation_hasAcyclicRegularCover_of_cellChains
    ρ (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    (hchains : HasCellChainsLift (foxMatrixPres ρ)) :
    Whitehead.HasAcyclicRegularCover (coveredPresentationTwoComplex w hpos) := by
  obtain ⟨H, hn, _, hs, hp⟩ := fs_exists_perfect_normal_of_cellChains ρ hchains
  exact coveredPresentation_hasAcyclicRegularCover_of_perfect w hpos ρ hw H hs hp

theorem coveredPresentation_hasAcyclicRegularCover_of_presChains
    ρ (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    (hchains : ∀ n, Nonempty (PresChainFS ρ n)) :
    Whitehead.HasAcyclicRegularCover (coveredPresentationTwoComplex w hpos) :=
  coveredPresentation_hasAcyclicRegularCover_of_cellChains w hpos ρ hw
    (hasCellChainsLift_of_presChainsFS ρ hchains)

end FiniteChains.PresModel

namespace FiniteChains.Comb.TopologicalOrderCover

section

open CategoryTheory Simplicial Topology
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p) (hs : Function.Surjective p)

section

include hs

/-! The reconstructed poset covering has exactly the original covering
space as its actual geometric realization. -/

theorem realizedProjection_isCoveringMap : IsCoveringMap (realizedProjection p hp) :=
  (projection_isPosetCover p hp hs).realizationMap_isCoveringMap

theorem realizedProjection_vertex_fibre q
    x
    (hx : realizedProjection p hp x = orderNerveRealizationVertex q) :
    ∃ v : Cover p hp, v.1 = q ∧ x = orderNerveRealizationVertex v := by
  let hf := projection_isPosetCover p hp hs
  obtain ⟨v, hxv⟩ := orderNerveRealizationOpenStar_cover (Cover p hp) x
  have himg : realizedProjection p hp x ∈ orderNerveRealizationOpenStar P v.1 :=
    (orderNerveRealizationMap_mem_openStar_iff (projection p hp)
      (projection_monotone p hp) x v.1).mpr ⟨v, rfl, hxv⟩
  have hvq : v.1 = q := by
    rw [hx] at himg
    by_contra h
    have h' := Ne.symm h
    simp only [orderNerveRealizationOpenStar, Set.mem_setOf_eq,
      orderNerveRealizationCoordinates_vertex, if_neg h'] at himg
    exact lt_irrefl _ himg
  refine ⟨v, hvq, hf.realizationMap_injOn_openStar v hxv ?_ ?_⟩
  · simp [orderNerveRealizationOpenStar, orderNerveRealizationCoordinates_vertex]
  · erw [orderNerveRealizationMap_vertex, hx]
    solve_by_elim

theorem comparison_vertex_fibre_bijective q :
    Function.Bijective
      (CoveringComparison.fibreMap (realizedProjection p hp) p
        (realizationComparison p hp) (realizationComparison_projection p hp)
        (orderNerveRealizationVertex q)) := by
  constructor
  · intro x y hxy
    obtain ⟨v, hv, hx⟩ := realizedProjection_vertex_fibre p hp hs q x.val x.property
    obtain ⟨w, hw, hy⟩ := realizedProjection_vertex_fibre p hp hs q y.val y.property
    have hpoint : point p hp v = point p hp w := by
      have h := congrArg Subtype.val hxy
      change realizationComparison p hp x.val = realizationComparison p hp y.val at h
      simpa only [hx, hy, realizationComparison_vertex] using h
    have hvw : v = w := by
      cases v with
      | mk a e =>
        cases w with
        | mk b e' =>
          dsimp at hv hw
          have hab := hv.trans hw.symm
          clear hv hw
          subst b
          refine Sigma.ext rfl ?_
          exact heq_of_eq (Subtype.ext hpoint)
    apply Subtype.ext
    rw [hx, hy, hvw]
  · intro e
    let v : Cover p hp := ⟨q, e⟩
    refine ⟨⟨orderNerveRealizationVertex v, ?_⟩, ?_⟩
    · exact orderNerveRealizationMap_vertex _ _ v
    · apply Subtype.ext
      exact realizationComparison_vertex p hp v

theorem comparison_fibre_bijective x :
    Function.Bijective
      (CoveringComparison.fibreMap (realizedProjection p hp) p
        (realizationComparison p hp) (realizationComparison_projection p hp) x) := by
  obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  have hj := orderNerveRealizationSimplex_joined_vertex s z 0
  rw [hz] at hj
  exact CoveringComparison.fibreMap_bijective_of_joined (realizedProjection p hp) p
    (realizedProjection_isCoveringMap p hp hs) hp (realizationComparison p hp)
    (realizationComparison_projection p hp) hj
    (comparison_vertex_fibre_bijective p hp hs (s.obj 0))

end

def realizationHomeomorph :=
  CoveringComparison.homeomorphOfFibrewise (realizedProjection p hp) p
    (realizedProjection_isCoveringMap p hp hs) hp (realizationComparison p hp)
    (realizationComparison_projection p hp) (comparison_fibre_bijective p hp hs)

end

open CategoryTheory Topology
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p) (hs : Function.Surjective p)

section

include hs

/-! Reverse cover dictionary for the original topological definition. -/

theorem realization_connected [ConnectedSpace E] :
    ConnectedSpace (orderNerveRealization (Cover p hp)) :=
  (realizationHomeomorph p hp hs).symm.surjective.connectedSpace
    (realizationHomeomorph p hp hs).symm.continuous

theorem orderCover_connected [ConnectedSpace E] : IsConnected (orderCx (Cover p hp)) := by
  letI := realization_connected p hp hs
  exact orderCx_isConnected_of_realization

theorem strictCover_connected [ConnectedSpace E] : IsConnected (strictOrderCx (Cover p hp)) :=
  strictOrderCx_isConnected (orderCover_connected p hp hs)

theorem strictCover_acyclic [ConnectedSpace E] [(nerve P).HasDimensionLE 2]
    (hac : Whitehead.Acyclic E) : IsAcyclic (strictOrderCx (Cover p hp)) := by
  letI := realization_connected p hp hs
  obtain ⟨x⟩ := (inferInstance : Nonempty (orderNerveRealization (Cover p hp)))
  obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective (Cover p hp) x
  letI : Nonempty (Cover p hp) := ⟨s.obj 0⟩
  letI := (projection_isPosetCover p hp hs).realization_hasDimensionLE 2
  apply (orderRealization_acyclic_iff_strict_isAcyclic (Cover p hp)
    (orderCover_connected p hp hs)).mp
  exact (Whitehead.acyclic_iff_of_homotopyEquiv
    (realizationHomeomorph p hp hs).toHomotopyEquiv).mpr hac

end

/-- The returned action has the edge and face compatibility needed by
actual regular-cover chain descent, in addition to ordinary regularity. -/
theorem reconstructed_cover_conclusions [ConnectedSpace E] [(nerve P).HasDimensionLE 2]
    (hr : Whitehead.Regular p) (hac : Whitehead.Acyclic E) :
    IsCovering (strictProjection p hp hs) ∧
    IsRegular (strictProjection p hp hs) (strictDeckAction p hp) ∧
    IsConnected (strictOrderCx (Cover p hp)) ∧
    IsAcyclic (strictOrderCx (Cover p hp)) ∧
    (∀ g e, (strictProjection p hp hs).onE ((strictDeckAction p hp).smulE g e) =
      (strictProjection p hp hs).onE e) ∧
    (∀ g t, (strictProjection p hp hs).onF ((strictDeckAction p hp).smulF g t) =
      (strictProjection p hp hs).onF t) :=
  ⟨strictProjection_isCovering p hp hs, strictProjection_isRegular p hp hs hr,
    strictCover_connected p hp hs, strictCover_acyclic p hp hs hac,
    strictDeck_edges p hp hs, strictDeck_faces p hp hs⟩

end FiniteChains.Comb.TopologicalOrderCover

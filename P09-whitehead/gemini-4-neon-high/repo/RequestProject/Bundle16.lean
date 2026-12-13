module

public import RequestProject.Bundle12
public import RequestProject.Bundle15
public import RequestProject.Bundle00
public import RequestProject.Bundle11
public import RequestProject.Bundle04
public import Mathlib.Topology.Homotopy.Lifting
public import RequestProject.Statement
public import RequestProject.Bundle07
public import RequestProject.Bundle05
public import RequestProject.Bundle09
public import RequestProject.Bundle02
public import RequestProject.Bundle13
public import RequestProject.Bundle03
public import RequestProject.Bundle10
public import RequestProject.Bundle01

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace FiniteChains.Comb.StrictNormalized
section
variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
def mapOne (f : P → Q) (hf : Monotone f) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge Q →₀ ℤ) :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap f hf)).comp (chain1 (strictOrderIncl P)))

theorem mapOne_single (f : P → Q) hf e n :
    mapOne f hf (Finsupp.single e n) =
      n • normalizeOrdEdge ⟨(f e.1.1, f e.1.2), hf e.2.le⟩ := by
  change normalizeOrdChain1 (Finsupp.mapDomain (orderCxMap f hf).onE
    (Finsupp.mapDomain (strictOrderIncl P).onE (Finsupp.single e n))) = _
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, normalizeOrdChain1_single]
  rfl

theorem mapOne_strict (f : P → Q) hf (c : StrictOrdEdge P →₀ ℤ) :
    mapOne f hf.monotone c = chain1 (strictOrderCxMap f hf) c := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rw [mapOne_single]
    simp [normalizeOrdEdge, (hf e.2).ne, chain1, strictOrderCxMap]

  | _ => simp_all
theorem mapOne_id (c : StrictOrdEdge P →₀ ℤ) : mapOne id monotone_id c = c :=
  normalizedStrictChain1_id c

theorem mapOne_comp (f : P → Q) hf (g : Q → R) hg
    (c : StrictOrdEdge P →₀ ℤ) :
    mapOne g hg (mapOne f hf c) = mapOne (g ∘ f) (hg.comp hf) c := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rw [mapOne_single, map_smul]
    by_cases h : f e.1.1 = f e.1.2
    · simp [normalizeOrdEdge, h, mapOne_single, Function.comp_def]
    · rw [show normalizeOrdEdge (⟨(f e.1.1, f e.1.2), hf e.2.le⟩ : OrdEdge Q) =
        Finsupp.single ⟨(f e.1.1, f e.1.2), lt_of_le_of_ne (hf e.2.le) h⟩ 1 by
          simp [normalizeOrdEdge, h]]
      rw [mapOne_single, one_smul, mapOne_single]
      rfl

  | _ => simp_all
/-- Exact naturality of normalization under a strict change of coordinates. -/
theorem mapOne_semiconj (e : P → Q) he
    (g : P → P) hg (h : Q → Q) hh
    (hs : ∀ x, e (g x) = h (e x)) (c : StrictOrdEdge P →₀ ℤ) :
    chain1 (strictOrderCxMap e he) (normalizedStrictChain1 g hg c) =
      normalizedStrictChain1 h hh (chain1 (strictOrderCxMap e he) c) := by
  change chain1 (strictOrderCxMap e he) (mapOne g hg c) =
    mapOne h hh (chain1 (strictOrderCxMap e he) c)
  rw [← mapOne_strict e he, ← mapOne_strict e he, mapOne_comp, mapOne_comp]
  have heq := funext hs
  have mapEq (f g : P → Q) (hf : Monotone f) (hg : Monotone g) (he : f = g) :
      mapOne f hf c = mapOne g hg c := by
    subst g
    rfl
  exact mapEq _ _ _ _ heq
end

end FiniteChains.Comb.StrictNormalized

namespace FiniteChains.Comb.OrdCocycle
section
variable {P G : Type u} [PartialOrder P] [Group G] (c : OrdCocycle P G)
def coverBase (a : P) : c.Cover := ⟨a, 1⟩
def coverHom : Hom (orderCx c.Cover) (orderCx P) :=
  orderCxMap Cover.point c.coverProjection_isPosetCover.mono

theorem coverGerm_sheet e :
    (germSrc (orderCx c.Cover).src (orderCx c.Cover).tgt e).sheet *
        c.readGerm ((c.coverHom).onE e.1, e.2) =
      (germTgt (orderCx c.Cover).src (orderCx c.Cover).tgt e).sheet := by
  obtain ⟨e, b⟩ := e
  cases b with
  | true => exact e.property.2
  | false =>
    change e.val.2.sheet * (c.val e.val.1.point e.val.2.point)⁻¹ = e.val.1.sheet
    rw [← e.property.2]
    simp

theorem coverPath_sheet {a b} {p}
    (hp : IsPath (orderCx c.Cover).src (orderCx c.Cover).tgt p a b) :
    a.sheet * c.readPath (mapPath c.coverHom p) = b.sheet := by
  induction p generalizing a with
  | nil => cases hp; simp
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    erw [readPath_cons, ← mul_assoc, ha, c.coverGerm_sheet]
    exact ih hp

theorem coverPi1_reading a g :
    c.monodromy a (pi1Map c.coverHom (c.coverBase a) g) = 1 := by
  induction g using Quotient.inductionOn with
  | h p =>
    have h := c.coverPath_sheet p.property
    aesop

/-- The fundamental group of the honest cocycle cover maps to the monodromy kernel. -/
def coverPi1KernelHom a :
    Pi1 (orderCx c.Cover) (c.coverBase a) →* (c.monodromy a).ker :=
  (pi1Map c.coverHom (c.coverBase a)).codRestrict _ (c.coverPi1_reading a)

theorem coverPi1KernelHom_injective a :
    Function.Injective (c.coverPi1KernelHom a) := by
  intro g h he
  exact pi1Map_injective_of_isCovering
    (isCovering_orderCxMap c.coverProjection_isPosetCover) (c.coverBase a)
      (congrArg Subtype.val he)

/-- Every kernel class lifts to an actual closed path, since its sheet reading is one. -/
theorem coverPi1KernelHom_surjective a :
    Function.Surjective (c.coverPi1KernelHom a) := by
  intro g
  obtain ⟨p, hp⟩ := Quotient.exists_rep g.val
  have hread : c.readPath p.val = 1 := by aesop
  obtain ⟨m, b, hm, he⟩ := exists_liftPathAt
    (isCovering_orderCxMap c.coverProjection_isPosetCover)
    p.val (c.coverBase a) a p.property
  change mapPath c.coverHom m = p.val at he
  have hbpoint :=
    isPath_endpoint_eq (isPath_mapPath c.coverHom hm) (he.symm ▸ p.property)
  have hbsheet : b.sheet = 1 := by
    have h := c.coverPath_sheet hm
    rw [he, hread] at h
    simpa only [coverBase, one_mul] using h.symm
  have hb : b = c.coverBase a := by
    cases b with
    | mk bp bg => aesop
  refine ⟨Pi1.mk ⟨m, hb ▸ hm⟩, ?_⟩
  ext
  rw [← hp]
  apply congrArg Pi1.mk
  exact Subtype.ext he

def coverPi1KernelEquiv a :
    Pi1 (orderCx c.Cover) (c.coverBase a) ≃* (c.monodromy a).ker :=
  MulEquiv.ofBijective (c.coverPi1KernelHom a)
    ⟨c.coverPi1KernelHom_injective a, c.coverPi1KernelHom_surjective a⟩
end

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Comb.TopologicalOrderCover
section
open CategoryTheory
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)
def fibreFunctor : P ⥤ Type :=
  orderNerveRealizationFundamentalFunctor P ⋙ hp.monodromyFunctor

abbrev Cover := LocalSystem.Cover (fibreFunctor p hp)
def projection : Cover p hp → P := LocalSystem.projection (fibreFunctor p hp)

theorem projection_monotone : Monotone (projection p hp) :=
  LocalSystem.projection_monotone (fibreFunctor p hp)

def point (v : Cover p hp) : E := v.2.val

theorem point_projection v : p (point p hp v) = orderNerveRealizationVertex v.1 :=
  v.2.property

theorem fibreFunctor_map_bijective {a b} (h : a ≤ b) :
    Function.Bijective ((fibreFunctor p hp).map (homOfLE h)) :=
  hp.monodromy_bijective (Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath h))

theorem projection_isPosetCover (hs : Function.Surjective p) : IsPosetCover (projection p hp) := by
  apply LocalSystem.projection_isPosetCover (fibreFunctor p hp)
  · simp [fibreFunctor_map_bijective]
  · intro a
    obtain ⟨x, hx⟩ := hs (orderNerveRealizationVertex a)
    exact ⟨⟨x, hx⟩⟩

/-- The defining incidence square retains the actual covering lift. -/
theorem comparable_transport {v w : Cover p hp} (h : v ≤ w) :
    hp.monodromy (Path.Homotopic.Quotient.mk
      (orderNerveRealizationEdgePath h.choose)) v.2 = w.2 := h.choose_spec
end

section
open CategoryTheory
open scoped unitInterval
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)
def deckSubgroup : Subgroup (Equiv.Perm E) where
  carrier := {g | Continuous g ∧ Continuous g.symm ∧ ∀ x, p (g x) = p x}
  one_mem' := ⟨continuous_id, continuous_id, fun _ => rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨hg.1.comp hh.1, hh.2.1.comp hg.2.1, ?_⟩
    intro x
    exact (hg.2.2 (h x)).trans (hh.2.2 x)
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
    rw [g.val.apply_symm_apply] at hh
    exact hh.symm.trans e.property⟩
  left_inv e := Subtype.ext (g.val.symm_apply_apply e.val)
  right_inv e := Subtype.ext (g.val.apply_symm_apply e.val)

theorem monodromy_deck g
    {x y} (γ : Path.Homotopic.Quotient x y) e :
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
  ext
  exact (congrArg (fun k => k 1) hM).symm

def deck (g : deckSubgroup p) : Cover p hp ≃o Cover p hp where
  toFun v := ⟨v.1, deckFibre p g (orderNerveRealizationVertex v.1) v.2⟩
  invFun v := ⟨v.1, (deckFibre p g (orderNerveRealizationVertex v.1)).symm v.2⟩
  left_inv v := by simp
  right_inv v := by simp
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

def strictProjection (hs : Function.Surjective p) :
    Hom (strictOrderCx (Cover p hp)) (strictOrderCx P) := (projection_isPosetCover p hp hs).strictMap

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
    (funext (fun x => (h.property.2.2 x).trans (g.property.2.2 x).symm))
    (point p hp v) hpoint)
end

end FiniteChains.Comb.TopologicalOrderCover

namespace FiniteChains.Comb
section
open CategoryTheory Topology
open scoped unitInterval Classical
theorem orderNerveRealizationMap_vertex {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf v :
    orderNerveRealizationMap f hf (orderNerveRealizationVertex v) =
      orderNerveRealizationVertex (f v) :=
  congrArg (fun k => k default)
    (orderNerveRealizationSimplex_natural f hf (ComposableArrows.mk₀ v))

theorem orderNerveRealizationCone_vertex {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (t : I) :
    orderNerveRealizationCone v hv t (orderNerveRealizationVertex v) =
      orderNerveRealizationVertex v := by
  apply orderNerveRealizationCoordinates_injective P
  funext q
  rw [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_vertex]
  split_ifs <;> ring

namespace TopologicalOrderCover
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

def starCenter (q : P) : orderNerveVertexStar P q := ⟨q, Or.inl le_rfl⟩

theorem star_comparable (q : P) (v : orderNerveVertexStar P q) :
    v ≤ starCenter q ∨ starCenter q ≤ v := v.property

def starBaseMap q : C(orderNerveRealization (orderNerveVertexStar P q), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap Subtype.val (fun _ _ h => h),
    (orderNerveRealizationMap (Subtype.val : orderNerveVertexStar P q → P)
      (fun _ _ h => h)).hom.continuous⟩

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
    exact orderNerveRealizationMap_vertex _ _ _
  map_one_left x := by rw [unitInterval.symm_one, orderNerveRealizationCone_zero]

def starLiftHomotopy (v : Cover p hp) :
    C(I × orderNerveRealization (orderNerveVertexStar P v.1), E) :=
  hp.liftHomotopy (starContraction v.1).toContinuousMap (ContinuousMap.const _ (point p hp v))
    (fun x => ((starContraction v.1).apply_zero x).trans (point_projection p hp v).symm)

theorem starLiftHomotopy_projection v t
    x :
    p (starLiftHomotopy p hp v (t, x)) = starContraction v.1 (t, x) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) (t, x)

theorem starLiftHomotopy_zero v
    x :
    starLiftHomotopy p hp v (0, x) = point p hp v := hp.liftHomotopy_zero _ _ _ x

def starLift (v : Cover p hp) : C(orderNerveRealization (orderNerveVertexStar P v.1), E) :=
  (starLiftHomotopy p hp v).comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩

theorem starLift_projection v
    x :
    p (starLift p hp v x) = starBaseMap v.1 x :=
  (starLiftHomotopy_projection p hp v 1 x).trans ((starContraction v.1).apply_one x)

theorem starLift_center (v : Cover p hp) :
    starLift p hp v (orderNerveRealizationVertex (starCenter v.1)) = point p hp v := by
  let c := orderNerveRealizationVertex (starCenter v.1)
  let L := (starLiftHomotopy p hp v).comp
    ⟨fun t => (t, c), continuous_id.prodMk continuous_const⟩
  have hproj : ∀ t t', p (L t) = p (L t') := by
    intro t t'
    erw [starLiftHomotopy_projection, starLiftHomotopy_projection]
    change starBaseMap v.1 (orderNerveRealizationCone _ _ (unitInterval.symm t) c) =
      starBaseMap v.1 (orderNerveRealizationCone _ _ (unitInterval.symm t') c)
    rw [orderNerveRealizationCone_vertex, orderNerveRealizationCone_vertex]
  exact (hp.const_of_comp L.continuous hproj 1 0).trans (starLiftHomotopy_zero p hp v c)

end TopologicalOrderCover
end

end FiniteChains.Comb

namespace FiniteChains.Comb.TopologicalOrderCover
section
open CategoryTheory Topology
open scoped unitInterval Classical
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)
theorem starBaseMap_mem q x :
    starBaseMap q x ∈ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P q) :
      Set (orderNerveRealization P)) := by
  have h := (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P q) x).property
  rw [orderNerveRealizationSubtypeHomeomorph_coe] at h
  exact h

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
    · change starLift p hp v (γ 0) = starLift p hp v (orderNerveRealizationVertex w)
      rw [γ.source]
  ext
  change hp.liftPath β (starLiftFibre p hp v w).val h₀ 1 =
    starLift p hp v (orderNerveRealizationVertex z)
  rw [← hΓ]
  change starLift p hp v (γ 1) = _
  rw [γ.target]

def projectedComparable (v w : Cover p hp) (hw : w ≤ v ∨ v ≤ w) :
    orderNerveVertexStar P v.1 :=
  ⟨w.1, hw.elim (fun h => Or.inl ((projection_monotone p hp) h))
    (fun h => Or.inr ((projection_monotone p hp) h))⟩

theorem starLift_vertex (v w : Cover p hp) (hw : w ≤ v ∨ v ≤ w) :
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

end FiniteChains.Comb.TopologicalOrderCover

namespace FiniteChains.Comb
section
open CategoryTheory Topology
open scoped Classical
variable {S : Type} [PartialOrder S] {X E : Type}
  [TopologicalSpace X] [TopologicalSpace E]
  (p : C(E, X)) (hp : IsCoveringMap p)
  {J : Type} (A : J → Set S) (F : C(orderNerveRealization S, X))
  (l : ∀ j, C(orderNerveRealization (A j), E)) (v : S → E)
  (hl : ∀ j z, p (l j z) = F (orderNervePieceMap A j z))
  (hv : ∀ j (a : A j), l j (orderNerveRealizationVertex a) = v a.val)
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
    rw [orderNerveRealizationSupported_inter]
    constructor
    · exact (orderNerveRealizationSubtypeHomeomorph (A j) z).property
    · rw [he]
      exact (orderNerveRealizationSubtypeHomeomorph (A k) w).property
  let t := (orderNerveRealizationSubtypeHomeomorph B).symm
    ⟨orderNervePieceMap A j z, hz⟩
  have ht : orderNerveRealizationMap (Subtype.val : B → S) (fun _ _ h => h) t =
      orderNervePieceMap A j z := by
    exact congrArg Subtype.val ((orderNerveRealizationSubtypeHomeomorph B).apply_symm_apply _)
  have htj : orderNerveRealizationMap bj hj t = z := by
    apply orderNerveRealizationMap_injective (Subtype.val : A j → S)
      (fun _ _ h => h) Subtype.val_injective
    rw [orderNerveRealizationMap_comp]
    exact ht
  have htk : orderNerveRealizationMap bk hk t = w := by
    apply orderNerveRealizationMap_injective (Subtype.val : A k → S)
      (fun _ _ h => h) Subtype.val_injective
    rw [orderNerveRealizationMap_comp]
    exact ht.trans he
  obtain ⟨n, s, r, hr⟩ := orderNerveRealizationSimplex_jointly_surjective B t
  let f : SimplexCategory.toTop.obj n → E := fun a =>
    l j (orderNerveRealizationMap bj hj (orderNerveRealizationSimplex B s a))
  let g : SimplexCategory.toTop.obj n → E := fun a =>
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
    rw [hl, hl]
    congr 1
    change orderNerveRealizationMap (Subtype.val : A j → S) _
      (orderNerveRealizationMap bj hj _) =
      orderNerveRealizationMap (Subtype.val : A k → S) _
        (orderNerveRealizationMap bk hk _)
    rw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
    rfl
  obtain ⟨a, ha⟩ := orderNerveRealizationVertex_mem_simplex s 0
  have hbase : f a = g a := by
    have hleft : f a = v (s.obj 0).val :=
      (congrArg (fun u => l j (orderNerveRealizationMap bj hj u)) ha).trans
        ((congrArg (l j) (orderNerveRealizationMap_vertex bj hj (s.obj 0))).trans (hv j (bj (s.obj 0))))
    have hright : g a = v (s.obj 0).val :=
      (congrArg (fun u => l k (orderNerveRealizationMap bk hk u)) ha).trans
        ((congrArg (l k) (orderNerveRealizationMap_vertex bk hk (s.obj 0))).trans (hv k (bk (s.obj 0))))
    exact hleft.trans hright.symm
  have h := congrFun (hp.eq_of_comp_eq hf hg hfg a hbase) r
  grind

variable (hc : ∀ (n : SimplexCategory) (s : (nerve S).obj (Opposite.op n)),
  ∃ j, ∀ i, s.obj i ∈ A j)

def coverLiftValue (x : orderNerveRealization S) : E :=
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
    rw [he]
    exact continuous_sigma (fun j => (l j).continuous)

theorem orderNerveCoverLift_piece j z :
    orderNerveCoverLift p hp A F l v hl hv hc (orderNervePieceMap A j z) = l j z :=
  coverLiftValue_piece p hp A F l v hl hv hc j z

theorem orderNerveCoverLift_projection x :
    p (orderNerveCoverLift p hp A F l v hl hv hc x) = F x := by
  obtain ⟨⟨j, z⟩, rfl⟩ := orderNervePieceQuotient_surjective A hc x
  rw [show orderNervePieceQuotient A ⟨j, z⟩ = orderNervePieceMap A j z from rfl,
    orderNerveCoverLift_piece]
  exact hl j z
end

end FiniteChains.Comb

namespace FiniteChains.Comb.TopologicalOrderCover
section
open CategoryTheory Topology
open scoped Classical
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)
def realizedProjection : C(orderNerveRealization (Cover p hp), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap (projection p hp) (projection_monotone p hp),
    (orderNerveRealizationMap (projection p hp) (projection_monotone p hp)).hom.continuous⟩

def starProjection (v : Cover p hp) :
    orderNerveVertexStar (Cover p hp) v → orderNerveVertexStar P v.1 :=
  fun w => projectedComparable p hp v w.val w.property

theorem starProjection_monotone v : Monotone (starProjection p hp v) :=
  fun _ _ h => projection_monotone p hp h

def localComparison (v : Cover p hp) :
    C(orderNerveRealization (orderNerveVertexStar (Cover p hp) v), E) :=
  (starLift p hp v).comp
    ⟨orderNerveRealizationMap (starProjection p hp v) (starProjection_monotone p hp v),
      (orderNerveRealizationMap (starProjection p hp v)
        (starProjection_monotone p hp v)).hom.continuous⟩

theorem localComparison_projection v
    z :
    p (localComparison p hp v z) = realizedProjection p hp
      (orderNervePieceMap (orderNerveVertexStar (Cover p hp)) v z) := by
  erw [starLift_projection]
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem localComparison_vertex v
    w :
    localComparison p hp v (orderNerveRealizationVertex w) = point p hp w.val := by
  change starLift p hp v (orderNerveRealizationMap _ _ _) = _
  rw [orderNerveRealizationMap_vertex]
  exact starLift_vertex p hp v w.val w.property

theorem vertexStars_cover_simplices (S : Type) [PartialOrder S]
    n (s : (nerve S).obj (Opposite.op n)) :
    ∃ v, ∀ i, s.obj i ∈ orderNerveVertexStar S v := by
  refine ⟨s.obj 0, fun i => Or.inr ?_⟩
  exact leOfHom (s.map (homOfLE (Fin.zero_le i)))

def realizationComparison : C(orderNerveRealization (Cover p hp), E) :=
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
  rw [← he]
  erw [orderNerveCoverLift_piece]
  exact localComparison_vertex p hp v w
end

section
open CategoryTheory Topology
open scoped Classical
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p) (hs : Function.Surjective p)
include hs in
theorem realizedProjection_isCoveringMap : IsCoveringMap (realizedProjection p hp) :=
  (projection_isPosetCover p hp hs).realizationMap_isCoveringMap

include hs in
theorem realizedProjection_vertex_fibre q
    x
    (hx : realizedProjection p hp x = orderNerveRealizationVertex q) :
    ∃ v, v.1 = q ∧ x = orderNerveRealizationVertex v := by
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
  · change realizedProjection p hp x = orderNerveRealizationMap _ _ _
    rw [orderNerveRealizationMap_vertex, hx]
    exact (congrArg (orderNerveRealizationVertex (P := P)) hvq).symm

include hs in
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
    ext
    rw [hx, hy, hvw]
  · intro e
    let v : Cover p hp := ⟨q, e⟩
    refine ⟨⟨orderNerveRealizationVertex v, ?_⟩, ?_⟩
    · exact orderNerveRealizationMap_vertex _ _ v
    · apply Subtype.ext
      exact realizationComparison_vertex p hp v

include hs in
theorem comparison_fibre_bijective x :
    Function.Bijective
      (CoveringComparison.fibreMap (realizedProjection p hp) p
        (realizationComparison p hp) (realizationComparison_projection p hp) x) := by
  obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  have hj := orderNerveRealizationSimplex_joined_vertex s z (0 : Fin (n.len + 1))
  grind [CoveringComparison.fibreMap_bijective_of_joined, realizedProjection_isCoveringMap, realizationComparison_projection, comparison_vertex_fibre_bijective]

def realizationHomeomorph : orderNerveRealization (Cover p hp) ≃ₜ E :=
  CoveringComparison.homeomorphOfFibrewise (realizedProjection p hp) p
    (realizedProjection_isCoveringMap p hp hs) hp (realizationComparison p hp)
    (realizationComparison_projection p hp) (comparison_fibre_bijective p hp hs)
end

end FiniteChains.Comb.TopologicalOrderCover

namespace FiniteChains.Davis
section
open RACG Comb
open scoped Classical
variable {P : Type u} [PartialOrder P] [DecidableEq P]
  {G : Type v} [Group G] (c : OrdCocycle (NeSpx (cmpRel P)) G)
theorem edgeHop_comp_htpy {a b d} (hab : a ≤ b) (hbd : b ≤ d) :
    Htpy (orderCx (NeSpx (cmpRel P))) (spx1 a) (spx1 d)
      (edgeHop hab ++ edgeHop hbd) (edgeHop (hab.trans hbd)) := by
  apply htpy_of_loop_nil ((isPath_edgeHop hab).append (isPath_edgeHop hbd))
    (isPath_edgeHop (hab.trans hbd))
  apply htpy_nil_of_star d (starCh_spx1 (hab.trans hbd))
  · exact ((isPath_edgeHop hab).append (isPath_edgeHop hbd)).append
      (isPath_revPath (isPath_edgeHop (hab.trans hbd)))
  · grind [pathIn_append, pathIn_edgeHop, hab.trans, le_rfl, pathIn_revPath]

def barycentricCocycle : OrdCocycle P G where
  val a b := if h : a ≤ b then c.readPath (edgeHop h) else 1
  comp hab hbd := by
    simp only [dif_pos hab, dif_pos hbd, dif_pos (hab.trans hbd)]
    exact (c.readPath_append _ _).symm.trans (c.readPath_htpy (edgeHop_comp_htpy hab hbd))

theorem barycentricCocycle_val {a b} (h : a ≤ b) :
    (barycentricCocycle c).val a b = c.readPath (edgeHop h) := by
  simp [barycentricCocycle, dif_pos h]

theorem edgeHop_read_via {a b} (hab : a ≤ b) (σ : NeSpx (cmpRel P))
    (ha : a ∈ σ.1) (hb : b ∈ σ.1) :
    c.readPath (edgeHop hab) = c.val (spx1 a) σ * (c.val (spx1 b) σ)⁻¹ := by
  have hσ : spx2 hab ≤ σ := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    exacts [ha, hb]
  rw [← c.comp (spx1_le_spx2_left hab) hσ,
    ← c.comp (spx1_le_spx2_right hab) hσ]
  simp only [edgeHop, hop, OrdCocycle.readPath_cons, OrdCocycle.readPath_nil,
    OrdCocycle.readGerm_ordPos, OrdCocycle.readGerm_ordNeg, mul_one]
  group

variable {Ω : Type w} [MulAction G Ω]

def barycentricSection (s : P → Ω) (σ : NeSpx (cmpRel P)) : Ω :=
  (c.val (spx1 (chainMax σ)) σ)⁻¹ • s (chainMax σ)

/-- A flat section on the original face poset gives a flat section on the
actual subdivision, not merely an agreement on selected generators. -/
theorem barycentricSection_flat (s : P → Ω)
    (hs : (barycentricCocycle c).IsFlatSection s) :
    c.IsFlatSection (barycentricSection c s) := by
  intro σ τ hστ
  have hm : spx1 (chainMax σ) ≤ σ := by
    intro x hx
    simp at hx
    subst x
    exact chainMax_mem σ
  have hread := hs (chainMax_monotone hστ)
  rw [barycentricCocycle_val c (chainMax_monotone hστ),
    edgeHop_read_via c (chainMax_monotone hστ) τ
      (hστ (chainMax_mem σ)) (chainMax_mem τ)] at hread
  unfold barycentricSection
  rw [← c.comp hm hστ, mul_smul] at hread
  grind [mul_smul, inv_smul_smul]

theorem barycentricSection_spx1 (s : P → Ω) a :
    barycentricSection c s (spx1 a) = s a := by
  simp [barycentricSection]
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}
instance zposPartialOrder : PartialOrder (Zpos A X M att) where
  toPreorder := zposPreorder
  le_antisymm s t hst hts := by
    cases s with
    | inl p =>
      cases t with
      | inl q => exact congrArg Sum.inl (Subtype.ext (le_antisymm hst hts))
      | inr y => exact hst.elim
    | inr wx =>
      cases t with
      | inl p => exact hts.elim
      | inr vy => exact congrArg Sum.inr (Prod.ext hst.1 (le_antisymm hst.2 hts.2))
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [Preorder X] [Nonempty X] {M : CayGroup A → Prop}
  {att : NeSpx A →o X}
theorem zChamber_reachable (hc : IsConnected (orderCx X)) (w : CayGroup A)
    {p q : Zpos A X M att} (hp : InZChamber w p) (hq : InZChamber w q) :
    Reach (orderCx (Zpos A X M att)) p q := by
  apply (orderComponentLabel_eq_iff p q).mp
  by_cases hw : M w
  · let rp := zChamberRetr hw ⟨p, hp⟩
    let rq := zChamberRetr hw ⟨q, hq⟩
    obtain ⟨x, hx⟩ := zChamberRetr_mem hw ⟨p, hp⟩
    obtain ⟨y, hy⟩ := zChamberRetr_mem hw ⟨q, hq⟩
    have hpx := orderComponentLabel_eq_of_le
      (show rp.1 ≤ p from zChamberRetr_le hw ⟨p, hp⟩)
    have hqy := orderComponentLabel_eq_of_le
      (show rq.1 ≤ q from zChamberRetr_le hw ⟨q, hq⟩)
    have hm : Monotone (zNew (A := A) (att := att) ⟨w, hw⟩) :=
      fun _ _ h => ⟨rfl, h⟩
    obtain ⟨l, hl⟩ := hc x y
    have hr : Reach (orderCx (Zpos A X M att))
        (zNew (att := att) ⟨w, hw⟩ x) (zNew (att := att) ⟨w, hw⟩ y) :=
      ⟨_, isPath_mapPath (orderCxMap _ hm) hl⟩
    have hxy := (orderComponentLabel_eq_iff _ _).mpr hr
    have hx' := hx
    have hy' := hy
    rw [hx'] at hpx
    rw [hy'] at hqy
    exact hpx.symm.trans (hxy.trans hqy)
  · exact (orderComponentLabel_eq_of_le (zApex_le hw hp)).symm.trans
      (orderComponentLabel_eq_of_le (zApex_le hw hq))

theorem exists_zChamber_vertex w :
    ∃ p : Zpos A X M att, InZChamber w p := by
  by_cases hw : M w
  · exact ⟨zNew ⟨w, hw⟩ (Classical.choice inferInstance), rfl⟩
  · exact ⟨zApex (X := X) (att := att) hw, inZChamber_zApex hw⟩

/-- Connectivity follows from the connected base and the actual nonempty attaching
intersections, by induction on chamber word length. -/
theorem zpos_isConnected (hc : IsConnected (orderCx X)) :
    IsConnected (orderCx (Zpos A X M att)) := by
  obtain ⟨b, hb⟩ := exists_zChamber_vertex (A := A) (X := X) (M := M) (att := att) 1
  have hr : ∀ n (w : CayGroup A), RACG.clen A w = n → ∀ p : Zpos A X M att,
      InZChamber w p → orderComponentLabel _ p = orderComponentLabel _ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw p hp
      by_cases hw1 : w = 1
      · grind [orderComponentLabel_eq_iff, zChamber_reachable]
      · obtain ⟨j, hj⟩ := exists_zJSet (X := X) (M := M) (att := att) hw1
        have hjw := zJSet_imp_inZChamber hj
        obtain ⟨y, hy, hjy⟩ := (mem_shorter_zchamber_iff hjw).2 hj
        have hnj : RACG.clen A y < n := by omega
        exact ((orderComponentLabel_eq_iff _ _).mpr
          (zChamber_reachable hc w hp hjw)).trans (ih _ hnj y rfl j hjy)
  intro p q
  obtain ⟨w, hw⟩ := exists_inZChamber p
  obtain ⟨v, hv⟩ := exists_inZChamber q
  exact (orderComponentLabel_eq_iff _ _).mp
    ((hr _ w rfl p hw).trans (hr _ v rfl q hv).symm)
end

section
open RACG Comb Nerve
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}
theorem acyclicRelIn_cover_marked_chamber [Nonempty X] (hf : IsPosetCover f)
    w (hw : M w) :
    AcyclicRelIn (fun p => InZChamber w (f p)) (fun p => InZBase (f p)) := by
  let S : Set (Zpos A X M att) := {z | InZChamber w z}
  let fc := posetCoverRestriction f S
  have hfc := IsPosetCover.restriction f S hf
  let g := zChamberRetr (att := att) hw
  have hgle : ∀ q, g q ≤ q := zChamberRetr_le hw
  let ρ := hfc.downTransform g hgle
  have hmono := hfc.downTransform_monotone g (zChamberRetr_monotone hw) hgle
  have hρle : ∀ q, ρ q ≤ q := hfc.downTransform_le g hgle
  have hbase : ∀ q, InZBase (f (ρ q).1) := by
    intro q
    have he := congrArg Subtype.val (hfc.downTransform_spec g hgle q).2
    obtain ⟨x, hx⟩ := zChamberRetr_mem hw (fc q)
    have hb : InZBase (g (fc q)).1 := by
      change InZBase (zChamberRetr (att := att) hw (fc q)).1
      rw [hx]
      trivial
    change f (ρ q).1 = (g (fc q)).1 at he
    rw [he]
    exact hb
  have hne : ∃ p, InZChamber w (f p) := by
    let x : X := Classical.choice inferInstance
    obtain ⟨p, hp⟩ := hf.surj (zNew (att := att) ⟨w, hw⟩ x)
    refine ⟨p, ?_⟩
    rw [hp]
    rfl
  exact acyclicRelIn_of_retraction hne ρ hmono hρle hbase
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}
theorem strict_twoCycle_cover_unmarked_chamber (hf : IsPosetCover f)
    w (hw : ¬ M w)
    (c : StrictOrdTri {p : P // InZChamber w (f p)} →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx {p : P // InZChamber w (f p)}) c = 0) :
    ∃ y,
      strictOrdBoundary3 y = c := by
  let S : Set (Zpos A X M att) := {z | InZChamber w z}
  have hfc := IsPosetCover.restriction f S hf
  let b : S := ⟨zApex (X := X) (att := att) hw,
    inZChamber_zApex (X := X) (att := att) hw⟩
  have hb : ∀ q, b ≤ q := fun q => zApex_le hw q.2
  exact strict_twoCycle_cover_lower_cone hfc b hb c hc
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}
theorem strict_oneCycle_cover_attaching_intersection (hf : IsPosetCover f)
    w (hw : w ≠ 1)
    (c : StrictOrdEdge {p : P // ZJSet w (f p)} →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx {p : P // ZJSet w (f p)}) c = 0) :
    ∃ y,
      Comb.bdry2 (strictOrderCx {p : P // ZJSet w (f p)}) y = c := by
  let S : Set (Zpos A X M att) := {z | ZJSet w z}
  let e := zJSetOrderIso (A := A) (X := X) (M := M) (att := att) w
  let g := fun q => e.symm (interRho (e q))
  let b : S := e.symm (interTop hw)
  have hmono : Monotone g := fun _ _ h =>
    e.symm.monotone (interRho_mono (e.monotone h))
  have hg : ∀ q, g q ≤ q := by
    intro q
    simpa [OrderIso.symm_apply_apply] using e.symm.monotone (interRho_le (e q))
  have hb := fun q =>
    e.symm.monotone (interRho_le_top hw (e q))
  exact strict_oneCycle_cover_roof (IsPosetCover.restriction f S hf)
    g hmono hg b hb c hc
end

section
open RACG Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}
theorem fillsDegreeIn_cover_unmarked_chamber (hf : IsPosetCover f)
    w (hw : ¬ M w) :
    FillsDegreeIn (fun p => InZChamber w (f p)) 3 := by
  have hne : ∃ p, InZChamber w (f p) := by
    obtain ⟨p, hp⟩ := hf.surj (zApex (X := X) (att := att) hw)
    refine ⟨p, ?_⟩
    rw [hp]
    exact inZChamber_zApex (X := X) (att := att) hw
  apply fillsDegreeIn_of_subtype hne
  intro c hi hd hc
  exact nerve_twoCycle_filling_of_strict
    (strict_twoCycle_cover_unmarked_chamber hf w hw) c hi hd hc

theorem fillsDegreeIn_cover_attaching_intersection (hf : IsPosetCover f)
    w (hw : w ≠ 1) :
    FillsDegreeIn (fun p => ZJSet w (f p)) 2 := by
  let q := (zJSetOrderIso (A := A) (X := X) (M := M) (att := att) w).symm (interTop hw)
  have hne : ∃ p, ZJSet w (f p) := by
    obtain ⟨p, hp⟩ := hf.surj q.1
    exact ⟨p, hp.symm ▸ q.2⟩
  apply fillsDegreeIn_of_subtype hne
  intro c hi hd hc
  exact nerve_oneCycle_filling_of_strict
    (strict_oneCycle_cover_attaching_intersection hf w hw) c hi hd hc

theorem generatesDegreeIn_cover_chamber [Nonempty X] (hf : IsPosetCover f)
    w :
    GeneratesDegreeIn (fun p => InZChamber w (f p))
      (fun p => InZBase (f p)) 3 := by
  by_cases hw : M w
  · exact generatesDegreeIn_of_acyclicRelIn (acyclicRelIn_cover_marked_chamber hf w hw)
  · exact generatesDegreeIn_of_fillsDegreeIn (fillsDegreeIn_cover_unmarked_chamber hf w hw)
end

section
open RACG Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] [Nonempty X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}
theorem generatesDegreeIn_cover_zupto_insert (hf : IsPosetCover f) n
    (hprev : GeneratesDegreeIn (fun p : P => ZUpto n (f p))
      (fun p => InZBase (f p)) 3) :
    ∀ S : Set (CayGroup A), S.Finite → (∀ y ∈ S, RACG.clen A y = n + 1) →
      GeneratesDegreeIn
        (fun p : P => ZUpto n (f p) ∨ ∃ y ∈ S, InZChamber y (f p))
        (fun p => InZBase (f p)) 3 := by
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => simp_all
  | @insert x S hxS hSfin ih =>
      intro hlen
      have hPrevGen := ih (fun y hy => hlen y (Set.mem_insert_of_mem _ hy))
      have hxlen := hlen x (Set.mem_insert _ _)
      have hx1 : x ≠ 1 := by grind [clen_one]
      let Prev := fun p => ZUpto n (f p) ∨ ∃ y ∈ S, InZChamber y (f p)
      have hup : ∀ p q : P, p ≤ q → Prev p → Prev q := by
        rintro p q hpq (h | ⟨y, hy, hyp⟩)
        · exact Or.inl (zUpto_up (hf.mono hpq) h)
        · exact Or.inr ⟨y, hy, inZChamber_of_le (hf.mono hpq) hyp⟩
      have hinter : ∀ p : P, (Prev p ∧ InZChamber x (f p)) ↔ ZJSet x (f p) := by
        intro p
        constructor
        · rintro ⟨hprev', hpx⟩
          rcases hprev' with ⟨y, hy, hyp⟩ | ⟨y, hyS, hyp⟩
          · exact (mem_shorter_zchamber_iff hpx).1 ⟨y, by omega, hyp⟩
          · refine (mem_earlier_zchamber_iff hpx).1 ⟨y, ?_, ?_, hyp⟩
            · grind
            · rw [hlen y (Set.mem_insert_of_mem _ hyS), hxlen]
        · intro hJ
          have hpx := zJSet_imp_inZChamber hJ
          obtain ⟨y, hylt, hyp⟩ := (mem_shorter_zchamber_iff hpx).2 hJ
          exact ⟨Or.inl ⟨y, by omega, hyp⟩, hpx⟩
      have hmain : GeneratesDegreeIn
          (fun p : P => Prev p ∨ InZChamber x (f p)) (fun p => InZBase (f p)) 3 := by
        refine generatesDegreeIn_union_of_unmixed (n := 2) (A := Prev)
          (B := fun p => InZChamber x (f p)) (fun _ => Iff.rfl) ?_
          hPrevGen (generatesDegreeIn_cover_chamber hf x)
          (fillsDegreeIn_congr (fun p => (hinter p).symm)
            (fillsDegreeIn_cover_attaching_intersection hf x hx1))
        rintro p q hpq (hp | hp) _
        · exact Or.inl ⟨hp, hup p q hpq hp⟩
        · exact Or.inr ⟨hp, inZChamber_of_le (hf.mono hpq) hp⟩
      refine generatesDegreeIn_congr (fun p => ?_) hmain
      constructor
      · grind
      · rintro (h | ⟨y, hy, hyp⟩)
        · exact Or.inl (Or.inl h)
        · grind

theorem generatesDegreeIn_cover_zupto (hf : IsPosetCover f) :
    ∀ n : ℕ, GeneratesDegreeIn (fun p : P => ZUpto n (f p))
      (fun p => InZBase (f p)) 3 := by
  intro n
  induction n with
  | zero => simp_all [zUpto_zero_iff, generatesDegreeIn_cover_chamber]
  | succ n ih =>
      have h := generatesDegreeIn_cover_zupto_insert hf n ih
        {x : CayGroup A | RACG.clen A x = n + 1} (level_finite A (n + 1)) (fun _ hy => hy)
      refine generatesDegreeIn_congr (fun p => ?_) h
      constructor
      · rintro (⟨y, hy, hyp⟩ | ⟨y, hy, hyp⟩)
        · exact ⟨y, by omega, hyp⟩
        · exact ⟨y, le_of_eq hy, hyp⟩
      · rintro ⟨y, hy, hyp⟩
        rcases Nat.lt_or_ge (RACG.clen A y) (n + 1) with h' | h'
        · exact Or.inl ⟨y, by omega, hyp⟩
        · exact Or.inr ⟨y, le_antisymm hy h', hyp⟩

def coverChainBound (c : Nerve.Ch P) : ℕ :=
  c.support.sup (fun l => (l.map (fun p => zlen (f p))).sum)

theorem mem_incOn_cover_bound {c} (hc : c ∈ Nerve.Inc P) :
    c ∈ IncOn (fun p => ZUpto (coverChainBound (f := f) c) (f p)) := by
  rw [mem_incOn_iff]
  intro l hl
  refine ⟨(mem_inc_iff c).1 hc l hl, ?_⟩
  intro p hp
  obtain ⟨y, hy, hyp⟩ := zUpto_zlen (f p)
  refine ⟨y, ?_, hyp⟩
  have h1 : zlen (f p) ≤ (l.map (fun q => zlen (f q))).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)
  exact hy.trans (h1.trans (Finset.le_sup
    (f := fun l => (l.map (fun q => zlen (f q))).sum) hl))

/-- Every homogeneous two-cycle in an actual covering poset is a cycle on the
actual preimage of the inserted bases plus a genuine finite three-boundary. -/
theorem exists_cover_base_twoCycle (hf : IsPosetCover f) {c}
    (hc : c ∈ Nerve.Inc P) (hd : lengthProjection 3 c = c) (hcyc : Nerve.bdry c = 0) :
    ∃ d ∈ IncOn (fun p => InZBase (f p)), ∃ y ∈ Nerve.Inc P,
      Nerve.bdry d = 0 ∧ c = d + Nerve.bdry y := by
  obtain ⟨d, hdb, y, hy, hdd, he⟩ := generatesDegreeIn_cover_zupto hf
    (coverChainBound (f := f) c) c (mem_incOn_cover_bound hc) hd hcyc
  exact ⟨d, hdb, y, incOn_le_inc _ hy, hdd, he⟩
theorem exists_cover_base_cellular_cycle (hf : IsPosetCover f)
    (z : OrdTri P →₀ ℤ) (hz : Comb.bdry2 (orderCx P) z = 0) :
    ∃ c,
      c ∈ Finsupp.supported ℤ ℤ (ordTriOn (fun p => InZBase (f p))) ∧
      Comb.bdry2 (orderCx P) c = 0 ∧
      ∃ y, z = c + ordBoundary3 y := by
  obtain ⟨c₀, hc₀, y₀, hy₀, hdc₀, he₀⟩ := exists_cover_base_twoCycle hf
    (ordNerveChain2_mem_inc z) (ordNerveChain2_lengthProjection z)
    ((ordNerveChain2_cycle_iff z).mpr hz)
  let c := lengthProjection 3 c₀
  let y := lengthProjection 4 y₀
  have hc : c ∈ IncOn (fun p => InZBase (f p)) := lengthProjection_mem_incOn _ hc₀
  have hy : y ∈ Nerve.Inc P := lengthProjection_mem_inc _ hy₀
  have hdc : Nerve.bdry c = 0 := by
    rw [← lengthProjection_bdry, hdc₀, map_zero]
  have he : ordNerveChain2 z = c + Nerve.bdry y := by
    have h := congrArg (lengthProjection 3) he₀
    rw [ordNerveChain2_lengthProjection, map_add, lengthProjection_bdry] at h
    exact h
  have hec : ordNerveChain2 (decodeOrdNerve2 c) = c := by
    rw [ordNerveChain2_decode (incOn_le_inc _ hc)]
    exact lengthProjection_idempotent _ _
  have hey : ordNerveChain3 (decodeOrdNerve3 y) = y := by
    rw [ordNerveChain3_decode hy]
    exact lengthProjection_idempotent _ _
  refine ⟨decodeOrdNerve2 c, decodeOrdNerve2_supported hc, ?_, decodeOrdNerve3 y, ?_⟩
  · apply (ordNerveChain2_cycle_iff _).mp
    rw [hec, hdc]
  · apply ordNerveChain2_injective
    rw [map_add, hec, ordNerveChain2_ordBoundary3, hey]
    exact he

end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] [Nonempty X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}
theorem exists_uCover_base_cellular_cycle a
    (hconn : IsConnected (orderCx (Zpos A X M att)))
    (z : UF (orderCx (Zpos A X M att)) a →₀ ℤ)
    (hz : Comb.bdry2 (uCover (orderCx (Zpos A X M att)) a) z = 0) :
    ∃ c : UF (orderCx (Zpos A X M att)) a →₀ ℤ,
      (∀ t ∈ c.support, InZBase t.1.2.1.1 ∧ InZBase t.1.2.1.2.1 ∧
        InZBase t.1.2.1.2.2) ∧
      Comb.bdry2 (uCover (orderCx (Zpos A X M att)) a) c = 0 ∧
      ∃ y : UOrdTet (Zpos A X M att) a →₀ ℤ, z = c + uOrdBoundary3 y := by
  classical
  obtain ⟨d, ⟨hd, hdc⟩, _⟩ := exists_unique_uOrder_cycle z hz
  obtain ⟨c, hc, hcc, y, he⟩ := exists_cover_base_cellular_cycle
    (uOrderEnd_isPosetCover hconn) d hdc
  refine ⟨Finsupp.mapDomain uOrderFace c, ?_, ?_, Finsupp.mapDomain uOrderTet y, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
    exact (Finsupp.mem_supported ℤ c).mp hc hs
  · exact (uOrderHom_cycle_iff c).mpr hcc
  · have h := congrArg (chain2 uOrderHom) he
    rw [hd, map_add, uOrderHom_ordBoundary3] at h
    exact h
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] [Nonempty X] {att : NeSpx A →o X}
def InQBase (q : Qpos A X att) : Prop := ∃ x : X, qNew (A := A) (att := att) x = q

theorem inQBase_zProj {z : Zpos A X (IsGamma A) att} (hz : InZBase z) :
    InQBase (zProj z) := by
  cases z with
  | inl p => exact hz.elim
  | inr wx => exact ⟨wx.2, rfl⟩

/-- The quotient's actual universal-cover cycles are generated by cycles on the
actual inverse image of its inserted base, modulo genuine lifted three-boundaries. -/
theorem exists_qCover_base_cellular_cycle (a : Zpos A X (IsGamma A) att)
    (hconn : IsConnected (orderCx (Zpos A X (IsGamma A) att)))
    (z : UF (orderCx (Qpos A X att)) (zProj a) →₀ ℤ)
    (hz : Comb.bdry2 (uCover (orderCx (Qpos A X att)) (zProj a)) z = 0) :
    ∃ c : UF (orderCx (Qpos A X att)) (zProj a) →₀ ℤ,
      (∀ t ∈ c.support, InQBase t.1.2.1.1 ∧ InQBase t.1.2.1.2.1 ∧
        InQBase t.1.2.1.2.2) ∧
      Comb.bdry2 (uCover (orderCx (Qpos A X att)) (zProj a)) c = 0 ∧
      ∃ y : UOrdTet (Qpos A X att) (zProj a) →₀ ℤ, z = c + uOrdBoundary3 y := by
  classical
  let p := orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone
  have hp : IsCovering p := isCovering_orderCxMap_zProj
  obtain ⟨d, ⟨hd, hdc⟩, _⟩ := exists_unique_cycle_lift_of_covering hp a z hz
  obtain ⟨c, hc, hcc, y, he⟩ := exists_uCover_base_cellular_cycle a hconn d hdc
  refine ⟨Finsupp.mapDomain (@univLiftF (orderCx (Zpos A X (IsGamma A) att))
    (orderCx (Qpos A X att)) a p) c, ?_, ?_,
    Finsupp.mapDomain (uOrdTetMap zProj zProj_monotone a) y, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
    obtain ⟨h₀, h₁, h₂⟩ := hc s hs
    exact ⟨inQBase_zProj h₀, inQBase_zProj h₁, inQBase_zProj h₂⟩
  · exact (univLift_cycle_iff_of_covering hp a c).mpr hcc
  · have h := congrArg (chain2 (univLift (orderCx (Zpos A X (IsGamma A) att)) p a)) he
    rw [hd, map_add, univLift_uOrdBoundary3] at h
    exact h
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}
def qBaseOrderIso : {q : Qpos A X att // InQBase q} ≃o X where
  toFun q := Classical.choose q.2
  invFun x := ⟨qNew x, ⟨x, rfl⟩⟩
  left_inv q := Subtype.ext (Classical.choose_spec q.2)
  right_inv x := Sum.inr.inj (Classical.choose_spec (show InQBase (qNew x) from ⟨x, rfl⟩))
  map_rel_iff' {q r} := by
    have h : qNew (A := A) (att := att) (Classical.choose q.2) ≤
        qNew (A := A) (att := att) (Classical.choose r.2) ↔ q.1 ≤ r.1 := by
      rw [Classical.choose_spec q.2, Classical.choose_spec r.2]
    exact h

abbrev QLiftedBase (a : Qpos A X att) :=
  {p : UOrder (Qpos A X att) a // InQBase (uOrderEnd p)}

def qBaseCoverEnd (a : Qpos A X att) (p : QLiftedBase a) : X :=
  qBaseOrderIso ⟨uOrderEnd p.1, p.2⟩

theorem qBaseCoverEnd_isPosetCover (a : Qpos A X att)
    (hc : IsConnected (orderCx (Qpos A X att))) : IsPosetCover (qBaseCoverEnd a) := by
  let S : Set (Qpos A X att) := {q | InQBase q}
  have h := IsPosetCover.restriction (uOrderEnd (P := Qpos A X att) (a := a)) S
    (uOrderEnd_isPosetCover hc)
  exact h.postcompose_orderIso qBaseOrderIso

theorem qBaseCoverEnd_spec (a : Qpos A X att) (p : QLiftedBase a) :
    qNew (qBaseCoverEnd a p) = uOrderEnd p.1 := Classical.choose_spec p.2
theorem qBaseCover_path_projection (a : Qpos A X att)
    (hc : IsConnected (orderCx (Qpos A X att)))
    (l : List ((orderCx (QLiftedBase a)).E × Bool)) :
    mapPath (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone)
      (mapPath (orderCxMap (qBaseCoverEnd a) (qBaseCoverEnd_isPosetCover a hc).mono) l) =
    mapPath (orderCxMap (uOrderEnd (P := Qpos A X att) (a := a)) uOrderEnd_monotone)
      (mapPath (orderCxMap (Subtype.val : QLiftedBase a → UOrder (Qpos A X att) a)
        (fun _ _ h => h)) l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [mapPath, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (qBaseCoverEnd_spec a e.1.1.1) (qBaseCoverEnd_spec a e.1.1.2)
    · rfl

/-- All edge loops of the actual full lifted base are null-homotopic. Its
different components are not identified with one another. -/
theorem qLiftedBase_simplyConnected (a : Qpos A X att)
    (hc : IsConnected (orderCx (Qpos A X att))) :
    SimplyConnected (orderCx (QLiftedBase a)) := by
  let beta := orderCxMap (qBaseCoverEnd a) (qBaseCoverEnd_isPosetCover a hc).mono
  have hcov := isCovering_orderCxMap (qBaseCoverEnd_isPosetCover a hc)
  let incl := orderCxMap (Subtype.val : QLiftedBase a → UOrder (Qpos A X att) a)
    (fun _ _ h => h)
  let proj := orderCxMap (uOrderEnd (P := Qpos A X att) (a := a)) uOrderEnd_monotone
  intro b p hp
  have hi := uOrder_complex_simplyConnected (P := Qpos A X att) (a := a)
    b.1 (mapPath incl p) (isPath_mapPath incl hp)
  have hnull := mapPath_htpy proj hi
  have hq : Htpy (orderCx (Qpos A X att)) (qNew (A := A) (att := att) (qBaseCoverEnd (X := X) a b))
      (qNew (A := A) (att := att) (qBaseCoverEnd (X := X) a b))
      (mapPath (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone)
        (mapPath beta p)) [] := by
    rw [qBaseCover_path_projection a hc, qBaseCoverEnd_spec]
    exact hnull
  let l : Loop (orderCx X) (qBaseCoverEnd (X := X) a b) := ⟨mapPath beta p, isPath_mapPath beta hp⟩
  have hcl : Pi1.mk l = 1 := by
    apply pi1Map_qNew_injective (A := A) (att := att) (qBaseCoverEnd (X := X) a b)
    rw [map_one]
    exact Quotient.sound hq
  have hl := Quotient.exact hcl
  obtain ⟨m, _, hmap, hpm⟩ := lift_htpy hcov hp hl
  have hm := List.map_eq_nil_iff.mp hmap
  rwa [hm] at hpm

end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}
def qLiftedBaseTriangleMap a :
    OrdTri (QLiftedBase a) → OrdTri (UOrder (Qpos A X att) a) :=
  fun t => ⟨(t.1.1.1, t.1.2.1.1, t.1.2.2.1), t.2⟩

def qLiftedBaseFaceMap (a : Qpos A X att) :
    OrdTri (QLiftedBase a) → UF (orderCx (Qpos A X att)) a :=
  uOrderFace ∘ qLiftedBaseTriangleMap a

theorem qpos_isConnected_of_zpos
    (hconn : IsConnected (orderCx (Zpos A X (IsGamma A) att))) :
    IsConnected (orderCx (Qpos A X att)) := by
  intro q r
  obtain ⟨v, hv⟩ := zProj_surjective (A := A) (X := X) (att := att) q
  obtain ⟨w, hw⟩ := zProj_surjective (A := A) (X := X) (att := att) r
  obtain ⟨l, hl⟩ := hconn v w
  let p := orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone
  have h := isPath_mapPath p hl
  aesop

theorem exists_qCover_base_cycle_preimage {a}
    (c : UF (orderCx (Qpos A X att)) a →₀ ℤ)
    (hs : ∀ t ∈ c.support, InQBase t.1.2.1.1 ∧ InQBase t.1.2.1.2.1 ∧
      InQBase t.1.2.1.2.2)
    (hc : Comb.bdry2 (uCover (orderCx (Qpos A X att)) a) c = 0) :
    ∃ d,
      Comb.bdry2 (orderCx (QLiftedBase a)) d = 0 ∧
      Finsupp.mapDomain (qLiftedBaseFaceMap a) d = c := by
  classical
  obtain ⟨e, ⟨he, hecyc⟩, _⟩ := exists_unique_uOrder_cycle c hc
  have he' : Finsupp.mapDomain uOrderFace e = c := he
  let S : Set (UOrder (Qpos A X att) a) := {p | InQBase (uOrderEnd p)}
  have hes : ∀ t ∈ e.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have ht' : uOrderFace t ∈ c.support := by
      rw [← he', Finsupp.mapDomain_support_of_injective uOrderFace_injective]
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    exact hs _ ht'
  obtain ⟨d, hd, hdcyc⟩ := exists_ordSubposet_cycle S e hes hecyc
  refine ⟨d, hdcyc, ?_⟩
  erw [Finsupp.mapDomain_comp]
  change Finsupp.mapDomain uOrderFace (chain2 (ordSubposetIncl S) d) = c
  erw [hd, he']

variable [Nonempty X]
end

section
open RACG Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}
theorem qUniversal_generatesDegreeIn_base x (hx : IsConnected (orderCx X)) :
    GeneratesDegreeIn (fun _ : UOrder (Qpos A X att) (qNew x) => True)
      (fun p => InQBase (uOrderEnd p)) 3 := by
  letI : Nonempty X := ⟨x⟩
  let a : Zpos A X (IsGamma A) att := zNew ⟨1, isGamma_one⟩ x
  let S : Set (UOrder (Qpos A X att) (qNew x)) := {p | InQBase (uOrderEnd p)}
  intro c hc hd hcyc
  let z := decodeOrdNerve2 c
  have hz : ordNerveChain2 z = c := by
    rw [ordNerveChain2_decode (incOn_le_inc _ hc), hd]
  have hzc :=
    (ordNerveChain2_cycle_iff z).mp (by rw [hz]; exact hcyc)
  have hgen := exists_qCover_base_cellular_cycle a
    (zpos_isConnected hx) (chain2 uOrderHom z) ((uOrderHom_cycle_iff z).mpr hzc)
  simp only [a, zProj, zNew] at hgen
  obtain ⟨d, hds, hdc, y, he⟩ := hgen
  obtain ⟨b, hbc, hbd⟩ := exists_qCover_base_cycle_preimage d hds hdc
  have hbcN : Nerve.bdry (ordNerveChain2 (P := S) b) = 0 :=
    (ordNerveChain2_cycle_iff (P := S) b).mpr hbc
  obtain ⟨v, hv⟩ := exists_uOrder_three_chain y
  have hbd' : chain2 uOrderHom (chain2 (ordSubposetIncl S) b) = d := by
    change Finsupp.mapDomain uOrderFace (Finsupp.mapDomain (ordSubposetIncl S).onF b) = d
    rw [← Finsupp.mapDomain_comp]
    exact hbd
  let b' : OrdTri (UOrder (Qpos A X att) (qNew x)) →₀ ℤ :=
    chain2 (ordSubposetIncl S) b
  have hb' : chain2 uOrderHom b' = d := hbd'
  have hze : z = b' + ordBoundary3 v := by
    apply uOrderHom_chain2_injective
    rw [map_add, hb', uOrderHom_ordBoundary3, hv]
    exact he
  refine ⟨cmap (Subtype.val : S → UOrder (Qpos A X att) (qNew x)) (ordNerveChain2 b),
    cmap_val_mem_incOn _ (ordNerveChain2_mem_inc b), ordNerveChain3 v, ?_, ?_, ?_⟩
  · simpa using cmap_mem_incOn_of_maps (f := id) monotone_id
      (fun _ => True.intro) (ordNerveChain3_mem_inc v)
  · rw [← cmap_bdry, hbcN, map_zero]
  · rw [← hz, hze, map_add, ordNerveChain2_ordBoundary3]
    congr 1
    exact ordNerveChain2_chain2 Subtype.val monotone_subtypeVal b
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}
def InQOld : Qpos A X att → Prop
  | .inl _ => True
  | .inr _ => False

def InQBaseStar : Qpos A X att → Prop
  | .inl c => c.1.sgn = 0
  | .inr _ => True

theorem inQBase_in_star {p : Qpos A X att} (hp : InQBase p) : InQBaseStar p := by
  obtain ⟨x, rfl⟩ := hp
  trivial

theorem qOld_baseStar_unmixed (p r : Qpos A X att) (h : p ≤ r) :
    (InQOld p ∧ InQOld r) ∨ (InQBaseStar p ∧ InQBaseStar r) := by
  cases p with
  | inl c =>
    cases r with
    | inl d => tauto
    | inr y => exact False.elim h
  | inr x =>
    cases r with
    | inl d => exact Or.inr ⟨trivial, h.1⟩
    | inr y => tauto
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}
abbrev QPositiveOld := {p : Qpos A X att // InQOld p ∧ InQBaseStar p}

def qPositiveOldSimplex (p : QPositiveOld (att := att)) : NeSpx A := by
  rcases p with ⟨p, hp⟩
  cases p with
  | inl c =>
    exact ⟨c.1.spx, Finset.nonempty_iff_ne_empty.mpr (fun h => c.2 ⟨h, hp.2⟩), c.1.isSimplex⟩
  | inr x => exact False.elim hp.1

def qPositiveOldPoint (s : NeSpx A) : QPositiveOld (att := att) :=
  ⟨Sum.inl (posQCube s), trivial, rfl⟩

def qPositiveOldOrderIso : QPositiveOld (att := att) ≃o NeSpx A where
  toFun := qPositiveOldSimplex
  invFun := qPositiveOldPoint
  left_inv p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | inl c =>
      apply Subtype.ext
      apply congrArg Sum.inl
      apply Subtype.ext
      apply QCube.ext'
      · rfl
      · intro v _
        exact (congrFun hp.2 v).symm
    | inr x => exact False.elim hp.1
  right_inv s := rfl
  map_rel_iff' := by
    rintro ⟨p, hp⟩ ⟨r, hr⟩
    cases p with
    | inr x => exact False.elim hp.1
    | inl c =>
      cases r with
      | inr x => exact False.elim hr.1
      | inl d =>
        constructor
        · intro h
          refine ⟨h, ?_⟩
          intro v _
          exact (congrFun hp.2 v).trans (congrFun hr.2 v).symm
        · exact fun h => h.1

abbrev QLiftedAttaching (a : Qpos A X att) :=
  {p : UOrder (Qpos A X att) a // InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)}

def qAttachingCoverEnd (a : Qpos A X att) (p : QLiftedAttaching a) : NeSpx A :=
  qPositiveOldSimplex ⟨uOrderEnd p.1, p.2⟩

variable [Fintype V]

/-- The cycles extracted by the old/star gluing lie on an actual covering of
the original attaching locus; no abstract surface identification is assumed. -/
theorem qAttachingCoverEnd_isPosetCover x (hx : IsConnected (orderCx X)) :
    IsPosetCover (qAttachingCoverEnd (qNew (A := A) (att := att) x)) := by
  letI : Nonempty X := ⟨x⟩
  have hc : IsConnected (orderCx (Qpos A X att)) := qpos_isConnected_of_zpos (zpos_isConnected hx)
  have hf := (uOrderEnd_isPosetCover hc).restriction
    (f := uOrderEnd (P := Qpos A X att) (a := qNew x))
    {p | InQOld p ∧ InQBaseStar p}
  exact hf.postcompose_orderIso qPositiveOldOrderIso
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}
def qOldPartOrderIso : {p : Qpos A X att // InQOld p} ≃o QOld A where
  toFun p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | inl c => exact c
    | inr x => exact False.elim hp
  invFun c := ⟨Sum.inl c, trivial⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | inl c => rfl
    | inr x => exact False.elim hp
  right_inv c := rfl
  map_rel_iff' := by
    rintro ⟨p, hp⟩ ⟨r, hr⟩
    cases p with
    | inr x => exact False.elim hp
    | inl c =>
      cases r with
      | inr x => exact False.elim hr
      | inl d => rfl

abbrev QLiftedOld (a : Qpos A X att) :=
  {p : UOrder (Qpos A X att) a // InQOld (uOrderEnd p)}

def qOldCoverEnd (a : Qpos A X att) (p : QLiftedOld a) : QOld A :=
  qOldPartOrderIso ⟨uOrderEnd p.1, p.2⟩

theorem qOldCoverEnd_spec (a : Qpos A X att) (p : QLiftedOld a) :
    (Sum.inl (qOldCoverEnd a p) : Qpos A X att) = uOrderEnd p.1 :=
  congrArg Subtype.val (qOldPartOrderIso.symm_apply_apply ⟨uOrderEnd p.1, p.2⟩)

variable [Fintype V]

theorem qOldCoverEnd_isPosetCover x (hx : IsConnected (orderCx X)) :
    IsPosetCover (qOldCoverEnd (qNew (A := A) (att := att) x)) := by
  letI : Nonempty X := ⟨x⟩
  have hc : IsConnected (orderCx (Qpos A X att)) :=
    qpos_isConnected_of_zpos (zpos_isConnected hx)
  have hf := IsPosetCover.restriction
    (uOrderEnd (P := Qpos A X att) (a := qNew x)) {p | InQOld p}
    (uOrderEnd_isPosetCover hc)
  exact hf.postcompose_orderIso qOldPartOrderIso
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}
abbrev QBaseStar := {p : Qpos A X att // InQBaseStar p}

def qBaseStarToBase : QBaseStar (att := att) → X
  | ⟨.inl c, hp⟩ => att (qPositiveOldSimplex ⟨.inl c, trivial, hp⟩)
  | ⟨.inr x, _⟩ => x

theorem qBaseStarToBase_monotone : Monotone (qBaseStarToBase (att := att)) := by
  rintro ⟨p, hp⟩ ⟨r, hr⟩ h
  cases p with
  | inl c =>
    cases r with
    | inl d => exact att.monotone h.1
    | inr y => exact False.elim h
  | inr x =>
    cases r with
    | inl d =>
      obtain ⟨_, hn, hh⟩ := h
      exact hh
    | inr y => exact h

def qBaseStarRetraction (p : QBaseStar (att := att)) : Qpos A X att :=
  qNew (qBaseStarToBase p)

theorem qBaseStarRetraction_monotone : Monotone (qBaseStarRetraction (att := att)) :=
  qNew_monotone.comp qBaseStarToBase_monotone

theorem qBaseStarRetraction_le (p : QBaseStar (att := att)) :
    qBaseStarRetraction p ≤ p.1 := by
  rcases p with ⟨p, hp⟩
  cases p with
  | inl c =>
    exact ⟨hp, Finset.nonempty_iff_ne_empty.mpr (fun h => c.2 ⟨h, hp⟩), le_refl _⟩
  | inr x => exact le_refl _

theorem qBaseStarRetraction_mem_base (p : QBaseStar (att := att)) :
    InQBase (qBaseStarRetraction p) := ⟨qBaseStarToBase p, rfl⟩
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}
abbrev QLiftedBaseStar (a : Qpos A X att) :=
  {p : UOrder (Qpos A X att) a // InQBaseStar (uOrderEnd p)}

def qBaseIntoStar (a : Qpos A X att) (p : QLiftedBase a) : QLiftedBaseStar a :=
  ⟨p.1, inQBase_in_star p.2⟩

theorem qBaseIntoStar_monotone (a : Qpos A X att) : Monotone (qBaseIntoStar a) :=
  fun _ _ h => h

variable (a : Qpos A X att) (hc : IsConnected (orderCx (Qpos A X att)))

def qLiftedStarRetraction (p : QLiftedBaseStar a) : QLiftedBase a :=
  ⟨(uOrderEnd_isPosetCover hc).lowerMapLift Subtype.val
    (fun p : QLiftedBaseStar a => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
    (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) p, by
      have h := (uOrderEnd_isPosetCover hc).lowerMapLift_spec Subtype.val
        (fun p : QLiftedBaseStar a => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
        (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) p
      rw [h.2]
      exact qBaseStarRetraction_mem_base _⟩

theorem qLiftedStarRetraction_monotone : Monotone (qLiftedStarRetraction a hc) := by
  intro p r h
  exact (uOrderEnd_isPosetCover hc).lowerMapLift_monotone Subtype.val
    (fun p => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
    monotone_subtypeVal (fun _ _ h => qBaseStarRetraction_monotone (uOrderEnd_monotone h))
    (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) h

theorem qLiftedStarRetraction_le p :
    qBaseIntoStar a (qLiftedStarRetraction a hc p) ≤ p :=
  ((uOrderEnd_isPosetCover hc).lowerMapLift_spec Subtype.val
    (fun p => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
    (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) p).1
end

section
open RACG Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

theorem qUniversal_baseStar_fillsDegree_two (x : X) (hx : IsConnected (orderCx X)) :
    FillsDegreeIn
      (fun p : UOrder (Qpos A X att) (qNew x) => InQBaseStar (uOrderEnd p)) 2 := by
  letI : Nonempty X := ⟨x⟩
  have hc : IsConnected (orderCx (Qpos A X att)) :=
    qpos_isConnected_of_zpos (zpos_isConnected hx)
  apply fillsDegreeIn_of_subtype
  · obtain ⟨p, hp⟩ := (uOrderEnd_isPosetCover (a := qNew x) hc).surj (qNew x)
    exact ⟨p, by rw [hp]; trivial⟩
  · exact (fun a hc c hi hd hcyc => filling_of_lower_composite (qLiftedStarRetraction a hc) (qBaseIntoStar a)
        (qLiftedStarRetraction_monotone a hc) (qBaseIntoStar_monotone a)
        (qLiftedStarRetraction_le a hc) 2
        (nerve_oneCycle_filling_of_simplyConnected (qLiftedBase_simplyConnected a hc))
        c hi hd hcyc) (qNew x) hc
theorem qUniversal_old_relative_chain_from_attaching (x : X)
    (hx : IsConnected (orderCx X)) (σ : NeSpx A)
    (z : Ch (UOrder (Qpos A X att) (qNew x)))
    (hz : z ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hd : lengthProjection 3 z = z)
    (b : Ch (QLiftedAttaching (qNew (A := A) (att := att) x))) (hb : b ∈ Inc _)
    (hbz : Nerve.bdry z = cmap Subtype.val b) :
    ∃ c : Ch (QLiftedAttaching (qNew (A := A) (att := att) x)),
      c ∈ Inc _ ∧ lengthProjection 3 c = c ∧ Nerve.bdry c = b ∧
      ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
        lengthProjection 4 y = y ∧ z = cmap Subtype.val c + Nerve.bdry y := by
  letI : Nonempty X := ⟨x⟩
  let J := fun p : UOrder (Qpos A X att) (qNew x) =>
    InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)
  have hnonempty : ∃ p, J p := by
    obtain ⟨p, hp⟩ := (uOrderEnd_isPosetCover (a := qNew x)
      (qpos_isConnected_of_zpos (zpos_isConnected hx))).surj (Sum.inl (posQCube σ))
    exact ⟨p, by change InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p); rw [hp]; exact ⟨trivial, rfl⟩⟩
  have hgen : GeneratesDegreeIn (fun _ : UOrder (Qpos A X att) (qNew x) => True)
      (fun p => InQBaseStar (uOrderEnd p)) 3 := fun c hc hdc hcyc => by
    obtain ⟨b, hb, y, hy, hbc, he⟩ := qUniversal_generatesDegreeIn_base x hx c hc hdc hcyc
    exact ⟨b, incOn_mono (fun _ h => inQBase_in_star h) hb, y, hy, hbc, he⟩
  obtain ⟨t, ht, htd, hdt, y, hy, hyd, he⟩ := relative_filling_intersection_of_ambient (n := 2)
    (fun _ _ => True.intro) (fun _ _ => True.intro)
    (fun a b hab _ _ => qOld_baseStar_unmixed _ _ (uOrderEnd_monotone hab))
    hgen (qUniversal_baseStar_fillsDegree_two x hx) z hz hd
    (incOn_mono (fun _ h => h.2) (hbz ▸ cmap_val_mem_incOn J hb))
  obtain ⟨c, hc, hct⟩ := exists_preimage_of_mem_incOn J ht
  refine ⟨c, hc, ?_, ?_, y, hy, hyd, hct ▸ he⟩
  · apply cmap_val_injective J hnonempty
    rw [← lengthProjection_cmap, hct, htd]
  · apply cmap_val_injective J hnonempty
    rw [cmap_bdry, hct, hdt, hbz]

end

section
variable {V : Type} [DecidableEq V]
def coordinateFix (j : V) (z : CubeCoord) (c : Cube V) : Cube V :=
  Function.update c j z

/-- Open the selected coordinate, except on the opposite facet, which stays fixed. -/
def coordinateOpen (j : V) (z : CubeCoord) (c : Cube V) : Cube V :=
  if c j = z then c else Function.update c j CubeCoord.free

theorem coordinateFix_face_mono (j : V) (z : CubeCoord) {c d : Cube V}
    (h : CoordinateFace c d) : CoordinateFace (coordinateFix j z c) (coordinateFix j z d) := by
  intro v
  by_cases hv : v = j
  · simp_all [coordinateFix, Function.update_self]
  · simpa [coordinateFix, Function.update_of_ne hv] using h v

theorem coordinateOpen_face_mono (j : V) (z : CubeCoord) (hz : z ≠ CubeCoord.free)
    {c d : Cube V} (h : CoordinateFace c d) :
    CoordinateFace (coordinateOpen j z c) (coordinateOpen j z d) := by
  intro v
  by_cases hv : v = j
  · subst v
    by_cases hd : d j = z
    · have hc : c j = z := by
        rcases h j with hf | he
        · simp_all
        · exact he.trans hd
      right
      simp [coordinateOpen, hc, hd]
    · simp_all [coordinateOpen, Function.update_self]
  · have hc : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      split
      · rfl
      · simp_all
    have hd : coordinateOpen j z d v = d v := by
      unfold coordinateOpen
      split
      · rfl
      · simp_all
    rw [hc, hd]
    exact h v

theorem coordinate_face_open (j : V) (z : CubeCoord) (c : Cube V) :
    CoordinateFace c (coordinateOpen j z c) := by
  intro v
  unfold coordinateOpen
  split
  · exact Or.inr rfl
  · grind

theorem coordinate_fix_face_open (j : V) (z : CubeCoord) (c : Cube V) :
    CoordinateFace (coordinateFix j z c) (coordinateOpen j z c) := by
  intro v
  by_cases hv : v = j
  · subst v
    by_cases hc : c j = z
    · simp_all [coordinateFix, coordinateOpen, Function.update_self]
    · simp_all [coordinateOpen, Function.update_self]
  · have ho : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      split
      · rfl
      · simp_all
    right
    simp [coordinateFix, Function.update_of_ne hv, ho]

theorem coordinateFix_face_opposite_facet (j : V) (z : CubeCoord)
    {c t : Cube V} (h : CoordinateFace c t) :
    CoordinateFace (coordinateFix j z c) (coordinateFix j z t) :=
  coordinateFix_face_mono j z h

theorem coordinateOpen_face_top (j : V) (z : CubeCoord)
    {c t : Cube V} (ht : t j = CubeCoord.free) (h : CoordinateFace c t) :
    CoordinateFace (coordinateOpen j z c) t := by
  intro v
  by_cases hv : v = j
  · simp_all
  · have ho : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      split
      · rfl
      · simp_all
    rw [ho]
    exact h v

theorem cubeCoord_cases_of_opposite b z (hb : b ≠ CubeCoord.free)
    (hz : z ≠ CubeCoord.free) (hbz : b ≠ z) s :
    s = CubeCoord.free ∨ s = b ∨ s = z := by
  cases b <;> cases z <;> cases s <;> simp_all

theorem coordinateOpen_ne_top (j : V) (b z : CubeCoord)
    (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free) (hbz : b ≠ z)
    {c t : Cube V} (ht : t j = CubeCoord.free) (hct : c ≠ t)
    (hcf : c ≠ coordinateFix j b t) : coordinateOpen j z c ≠ t := by
  intro he
  by_cases hc : c j = z
  · simp_all [coordinateOpen]
  · have hrest : ∀ v, v ≠ j → c v = t v := by
      intro v hv
      simpa [coordinateOpen, if_neg hc, Function.update_of_ne hv] using congrFun he v
    rcases cubeCoord_cases_of_opposite b z hb hz hbz (c j) with hfree | hval | hval
    · grind
    · apply hcf
      funext v
      by_cases hv : v = j
      · simp_all [coordinateFix, Function.update_self]
      · simp_all [coordinateFix, Function.update_of_ne]
    · exact hc hval

theorem coordinateFix_ne_top (j : V) (z : CubeCoord) (hz : z ≠ CubeCoord.free)
    {c t : Cube V} (ht : t j = CubeCoord.free) : coordinateFix j z c ≠ t := by
  intro he
  have hh := congrFun he j
  simp_all [coordinateFix, Function.update_self]

theorem coordinateFix_ne_facet (j : V) (b z : CubeCoord) (hbz : b ≠ z)
    (c t : Cube V) : coordinateFix j z c ≠ coordinateFix j b t := by
  intro he
  have hh := congrFun he j
  simp_all [coordinateFix, Function.update_self]

theorem coordinateOpen_ne_facet (j : V) (b z : CubeCoord)
    (hb : b ≠ CubeCoord.free) (hbz : b ≠ z) (c t : Cube V) :
    coordinateOpen j z c ≠ coordinateFix j b t := by
  intro he
  have hh := congrFun he j
  by_cases hc : c j = z
  · simp_all [coordinateOpen, coordinateFix]
  · simp_all [coordinateOpen, coordinateFix]
end

section
open RACG Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V]
theorem exists_cellular_bdry3_of_cycle_davis (A : CommRel V)
    (z : OrdTri (Sph A) →₀ ℤ) (hz : Comb.bdry2 (orderCx (Sph A)) z = 0) :
    ∃ y, ordBoundary3 y = z := by
  obtain ⟨y, hy, hdy⟩ := exists_bdry_eq_of_cycle_davis A (ordNerveChain2_mem_inc z)
    ((ordNerveChain2_cycle_iff z).mpr hz)
  refine ⟨decodeOrdNerve3 y, ?_⟩
  apply ordNerveChain2_injective
  rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hy,
    ← lengthProjection_bdry, hdy, ordNerveChain2_lengthProjection]
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- The actual quotient projection is a poset covering, before removing any chambers. -/
theorem qProjCube_isPosetCover : IsPosetCover (qProjCube (A := A)) where
  mono := (by
      intro p q h
      refine ⟨h.1, fun w hw => ?_⟩
      have hwp := fun hc => hw (h.1 hc)
      rw [qProjCube_sgn_of_not_mem hwp, qProjCube_sgn_of_not_mem hw]
      exact (phi_rep_eq_of_inChamber (inChamber_rep_of_le h) hw).symm)
  surj c := exists_zOld_qProjCube c
  up _ _ h := existsUnique_up_old h
  down _ _ h := existsUnique_down_old h
end

section
open RACG Comb
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The same exactness at every base vertex of the quotient. -/
theorem exists_universal_bdry3_of_cycle_qCube (A : CommRel V) (b : QCube A)
    (z : UF (orderCx (QCube A)) b →₀ ℤ)
    (hz : Comb.bdry2 (uCover (orderCx (QCube A)) b) z = 0) :
    ∃ y, uOrdBoundary3 y = z := by
  obtain ⟨a, rfl⟩ := qProjCube_isPosetCover.surj b
  exact (fun A a z hz => exists_uOrdBoundary3_of_cover_exact qProjCube_isPosetCover a
        (isConnected_davis A) (simplyConnected_davis A)
        (exists_cellular_bdry3_of_cycle_davis A) z hz) A a z hz
theorem fillings_difference_boundary3 (A : CommRel V) (b : QCube A)
    (c d : (uCover (orderCx (QCube A)) b).F →₀ ℤ)
    (h : Comb.bdry2 (uCover (orderCx (QCube A)) b) c =
      Comb.bdry2 (uCover (orderCx (QCube A)) b) d) :
    ∃ y, uOrdBoundary3 y = c - d := by
  apply exists_universal_bdry3_of_cycle_qCube A b
  simp_all

/-- Projected fillings of the same lifted boundary differ by an ordinary three-boundary. -/
theorem projected_fillings_difference_boundary3 (A : CommRel V) (b : QCube A)
    (c d : (uCover (orderCx (QCube A)) b).F →₀ ℤ)
    (h : Comb.bdry2 (uCover (orderCx (QCube A)) b) c =
      Comb.bdry2 (uCover (orderCx (QCube A)) b) d) :
    ∃ y,
      ordBoundary3 y = hurewicz (orderCx (QCube A)) b c -
        hurewicz (orderCx (QCube A)) b d := by
  obtain ⟨y, hy⟩ := fillings_difference_boundary3 A b c d h
  refine ⟨Finsupp.mapDomain (fun t => t.1.2) y, ?_⟩
  rw [← hurewicz_uOrdBoundary3, hy, map_sub]

end

section
open Comb
variable {V : Type} [DecidableEq V]
def PuncturedCubeFace (t : Cube V) (j : V) (b : CubeCoord) :=
  {c : Cube V // CoordinateFace c t ∧ c ≠ t ∧ c ≠ coordinateFix j b t}

instance (t : Cube V) (j : V) (b : CubeCoord) : PartialOrder (PuncturedCubeFace t j b) where
  le c d := CoordinateFace c.1 d.1
  le_refl c v := Or.inr rfl
  le_trans c d e hcd hde v := by
    rcases hde v with he | he
    · exact Or.inl he
    · rcases hcd v with hd | hd
      · exact Or.inl (he.symm.trans hd)
      · exact Or.inr (hd.trans he)
  le_antisymm c d hcd hdc := by
    apply Subtype.ext
    funext v
    rcases hcd v with hd | hd
    · rcases hdc v with hc | hc
      · exact hc.trans hd.symm
      · exact hc.symm
    · exact hd

theorem face_trans {c d e : Cube V} (hcd : CoordinateFace c d)
    (hde : CoordinateFace d e) : CoordinateFace c e := by
  intro v
  rcases hde v with he | he
  · exact Or.inl he
  · rcases hcd v with hd | hd
    · simp_all
    · simp_all

variable (t : Cube V) (j : V) (b z : CubeCoord)
  (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free) (hbz : b ≠ z)
  (ht : t j = CubeCoord.free)

def punctureProject (c : PuncturedCubeFace t j b) : PuncturedCubeFace t j b :=
  ⟨coordinateFix j z c.1,
    face_trans (coordinate_fix_face_open j z c.1)
      (coordinateOpen_face_top j z ht c.2.1),
    coordinateFix_ne_top j z hz ht, coordinateFix_ne_facet j b z hbz c.1 t⟩

def punctureOpen (c : PuncturedCubeFace t j b) : PuncturedCubeFace t j b :=
  ⟨coordinateOpen j z c.1,
    coordinateOpen_face_top j z ht c.2.1,
    coordinateOpen_ne_top j b z hb hz hbz ht c.2.2.1 c.2.2.2,
    coordinateOpen_ne_facet j b z hb hbz c.1 t⟩

def punctureOpposite : PuncturedCubeFace t j b :=
  ⟨coordinateFix j z t,
    face_trans (coordinate_fix_face_open j z t)
      (coordinateOpen_face_top j z ht (fun _ => Or.inr rfl)),
    coordinateFix_ne_top j z hz ht, coordinateFix_ne_facet j b z hbz t t⟩

theorem punctureProject_monotone : Monotone (punctureProject t j b z hz hbz ht) := by
  intro c d h
  exact coordinateFix_face_mono j z h

theorem punctureOpen_monotone : Monotone (punctureOpen t j b z hb hz hbz ht) := by
  intro c d h
  exact coordinateOpen_face_mono j z hz h

include z hb hz hbz ht in
/-- Every based edge loop of the ordinary punctured cube boundary is null homotopic. -/
theorem puncturedCubeBoundary_simplyConnected :
    SimplyConnected (orderCx (PuncturedCubeFace t j b)) := by
  apply simplyConnected_orderCx_of_zigzag
    (punctureProject_monotone t j b z hz hbz ht)
    (punctureOpen_monotone t j b z hb hz hbz ht)
    (fun c => coordinate_face_open j z c.1)
    (fun c => coordinate_fix_face_open j z c.1)
    (punctureOpposite t j b z hz hbz ht)
  intro c
  exact coordinateFix_face_opposite_facet j z c.2.1

include z hb hz hbz ht in
theorem puncturedCubeBoundary_isConnected :
    IsConnected (orderCx (PuncturedCubeFace t j b)) := by
  apply isConnected_orderCx_of_zigzag
    (f := punctureProject t j b z hz hbz ht)
    (g := punctureOpen t j b z hb hz hbz ht)
    (fun c => coordinate_face_open j z c.1)
    (fun c => coordinate_fix_face_open j z c.1)
    (punctureOpposite t j b z hz hbz ht)
  intro c
  exact coordinateFix_face_opposite_facet j z c.2.1

/-- Every genuine facet puncture is connected; no contraction data are assumed. -/
theorem ordinary_puncturedCubeBoundary_connected (t : Cube V) (j : V) (b : CubeCoord)
    (hb : b ≠ CubeCoord.free) (ht : t j = CubeCoord.free) :
    IsConnected (orderCx (PuncturedCubeFace t j b)) := by
  cases b with
  | free => tauto
  | pos => exact puncturedCubeBoundary_isConnected t j .pos .neg hb (by decide) (by decide) ht
  | neg => exact puncturedCubeBoundary_isConnected t j .neg .pos hb (by decide) (by decide) ht

/-- Every genuine facet puncture is simply connected; no homotopy property is assumed. -/
theorem ordinary_puncturedCubeBoundary_simplyConnected (t : Cube V) (j : V) (b : CubeCoord)
    (hb : b ≠ CubeCoord.free) (ht : t j = CubeCoord.free) :
    SimplyConnected (orderCx (PuncturedCubeFace t j b)) := by
  cases b with
  | free => tauto
  | pos => exact puncturedCubeBoundary_simplyConnected t j .pos .neg hb (by decide) (by decide) ht
  | neg => exact puncturedCubeBoundary_simplyConnected t j .neg .pos hb (by decide) (by decide) ht
end

section
open RACG Mirror Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
def qCubeFacet (c : QCube A) (v : V) (s : ZMod 2) : QCube A where
  spx := c.spx.erase v
  sgn := Function.update c.sgn v s
  isSimplex := isSimplex_subset A (Finset.erase_subset _ _) c.isSimplex
  sgn_eq_zero w hw := by
    have h := Finset.mem_erase.mp hw
    rw [Function.update_of_ne h.1]
    exact c.sgn_eq_zero w h.2

theorem qCubeFacet_le (c : QCube A) (v : V) (s : ZMod 2) (hv : v ∈ c.spx) :
    qCubeFacet c v s ≤ c := by
  refine ⟨Finset.erase_subset _ _, ?_⟩
  intro w hw
  have hne : w ≠ v := fun h => hw (h.symm ▸ hv)
  exact Function.update_of_ne hne _ _

theorem qCubeFacet_lt (c : QCube A) (v : V) (s : ZMod 2) (hv : v ∈ c.spx) :
    qCubeFacet c v s < c := by
  apply lt_of_le_of_ne (qCubeFacet_le c v s hv)
  intro h
  have hs := congrArg QCube.spx h
  have hm := hs.symm ▸ hv
  exact (Finset.notMem_erase v c.spx) hm

@[simp] theorem qCubeFacet_sgn_self (c : QCube A) (v : V) (s : ZMod 2) :
    (qCubeFacet c v s).sgn v = s := Function.update_self _ _ _

/-- Fixing two distinct directions gives the same actual face in either order. -/
theorem qCubeFacet_comm (c : QCube A) {v w : V} (hne : v ≠ w) (s t : ZMod 2) :
    qCubeFacet (qCubeFacet c v s) w t = qCubeFacet (qCubeFacet c w t) v s := by
  apply QCube.ext'
  · change (c.spx.erase v).erase w = (c.spx.erase w).erase v
    ext x
    simp [Finset.mem_erase]
    tauto
  · intro x _
    change Function.update (Function.update c.sgn v s) w t x =
      Function.update (Function.update c.sgn w t) v s x
    by_cases hxv : x = v
    · simp_all
    · grind

theorem qCubeFacet_zero_of_singleton (c : QCube A) (v : V) (hs : c.spx = {v}) :
    qCubeFacet c v 0 = cubePositiveVertex c := by
  apply QCube.ext'
  · simp [qCubeFacet, cubePositiveVertex, hs]
  · intro w _
    change Function.update c.sgn v 0 w = c.sgn w
    by_cases h : w = v
    · subst w
      rw [Function.update_self]
      exact (c.sgn_eq_zero v (by rw [hs]; simp)).symm
    · simp_all

theorem qCubeFacet_one_of_singleton (c : QCube A) (v : V) (hs : c.spx = {v}) :
    qCubeFacet c v 1 = cubeNegativeVertex c v := by
  apply QCube.ext'
  · simp [qCubeFacet, cubeNegativeVertex, hs]
  · intro _ _
    rfl

/-- The strict one-cell subdivision agrees with the actual oriented cubical facets. -/
theorem oneCubeSubdivision_facet_boundary (c : QCube A) (v : V) (hs : c.spx = {v}) :
    Comb.bdry1 (strictOrderCx (QCube A)) (oneCubeSubdivision c v hs) =
      Finsupp.single (qCubeFacet c v 0) 1 - Finsupp.single (qCubeFacet c v 1) 1 := by simp_all [oneCubeSubdivision_boundary, qCubeFacet_zero_of_singleton, qCubeFacet_one_of_singleton]


/-- Positive facets are exactly the positive coordinate fixes used by the collapse. -/
theorem qCubeFacet_coordinate_zero (c : QCube A) (v : V) :
    qCubeToCoordinate (qCubeFacet c v 0) =
      Function.update (qCubeToCoordinate c) v CubeCoord.pos := by
  funext w
  by_cases h : w = v
  · subst w
    simp [qCubeToCoordinate, qCubeFacet]
  · simp [qCubeToCoordinate, qCubeFacet, h]

/-- Negative facets are exactly the negative coordinate fixes used by the collapse. -/
theorem qCubeFacet_coordinate_one (c : QCube A) (v : V) :
    qCubeToCoordinate (qCubeFacet c v 1) =
      Function.update (qCubeToCoordinate c) v CubeCoord.neg := by
  funext w
  by_cases h : w = v
  · subst w
    simp [qCubeToCoordinate, qCubeFacet]
  · simp [qCubeToCoordinate, qCubeFacet, h]
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [Fintype V] {A : CommRel V}
theorem qCubeToCoordinate_injective : Function.Injective (qCubeToCoordinate (A := A)) := by
  intro c d h
  apply qCubeCoordinateEquiv.injective
  exact Subtype.ext h

/-- Freeing the fixed coordinate of an actual facet recovers its actual cube. -/
theorem qCubeFacet_coordinate_free (c : QCube A) (v : V) (hv : v ∈ c.spx)
    (s : ZMod 2) :
    Function.update (qCubeToCoordinate (qCubeFacet c v s)) v CubeCoord.free =
      qCubeToCoordinate c := by
  funext x
  by_cases hx : x = v
  · simp_all [qCubeToCoordinate]
  · simp [qCubeToCoordinate, qCubeFacet, hx]

/-- A nonfree coordinate that frees to a given cube lies in that cube's free set. -/
theorem coordinate_update_free_mem (g : Cube V) (c : QCube A) (v : V)
    (he : Function.update g v CubeCoord.free = qCubeToCoordinate c) : v ∈ c.spx := by
  have hval := congrFun he v
  have hfree : qCubeToCoordinate c v = CubeCoord.free := by simpa using hval.symm
  exact (freeSet_qCubeToCoordinate c) ▸ mem_freeSet.mpr hfree

/-- Every nonfree coordinate cube that frees to an actual cube is its actual fixed facet. -/
theorem coordinate_update_free_facet (g : Cube V) (c : QCube A) (v : V)
    (hv : g v ≠ CubeCoord.free)
    (he : Function.update g v CubeCoord.free = qCubeToCoordinate c) :
    ∃ s, g = qCubeToCoordinate (qCubeFacet c v s) := by
  have hother (x : V) (hx : x ≠ v) : g x = qCubeToCoordinate c x := by
    have h := congrFun he x
    simpa [Function.update_of_ne hx] using h
  cases hgv : g v with
  | free => tauto
  | pos =>
      refine ⟨0, ?_⟩
      rw [qCubeFacet_coordinate_zero]
      funext x
      by_cases hx : x = v
      · simp_all
      · simp_all
  | neg =>
      refine ⟨1, ?_⟩
      rw [qCubeFacet_coordinate_one]
      funext x
      by_cases hx : x = v
      · simp_all
      · simp_all

variable [LinearOrder V]

/-- The coefficient of any actual fixed facet in the collapse's cubical boundary is
exactly its coordinate incidence. -/
theorem cubeBdry_actual_facet (c : QCube A) (v : V) (hv : v ∈ c.spx) (s : ZMod 2) :
    cubeBdry (qCubeToCoordinate c) (Sum.inl (qCubeToCoordinate (qCubeFacet c v s))) =
      incid (qCubeToCoordinate (qCubeFacet c v s)) v := by
  let g := qCubeToCoordinate (qCubeFacet c v s)
  have hfixed : g v ≠ CubeCoord.free := by grind [qCubeToCoordinate, qCubeFacet]
  have hmem : v ∈ Finset.univ.filter (fun x => g x ≠ CubeCoord.free) := by simp [hfixed]
  have he := qCubeFacet_coordinate_free c v hv s
  rw [cubeBdry_inl, Finset.sum_eq_single v]
  · simp_all
  · intro k hk hkv
    have hkfixed := (Finset.mem_filter.mp hk).2
    rw [if_neg, mul_zero]
    intro hkfree
    exact hkv (update_free_injective hkfixed (hkfree.trans he.symm))
  · grind

/-- The collapse's ordinary cubical boundary has no coefficient outside actual facets. -/
theorem cubeBdry_zero_off_actual_facets (c : QCube A) (g : Cube V)
    (hg : ∀ v ∈ c.spx, ∀ s, g ≠ qCubeToCoordinate (qCubeFacet c v s)) :
    cubeBdry (qCubeToCoordinate c) (Sum.inl g) = 0 := by
  rw [cubeBdry_inl]
  apply Finset.sum_eq_zero
  intro v hv
  rw [if_neg, mul_zero]
  intro he
  obtain ⟨s, hs⟩ := coordinate_update_free_facet g c v (Finset.mem_filter.mp hv).2 he
  grind [coordinate_update_free_mem]
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
theorem qCube_spx_ne_of_lt {d c : QCube A} (h : d < c) : d.spx ≠ c.spx := by
  intro hs
  apply h.ne
  apply QCube.ext' hs
  intro v hv
  exact h.le.2 v hv

theorem qCube_card_lt_of_lt {d c : QCube A} (h : d < c) : d.spx.card < c.spx.card :=
  Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr
    ⟨h.le.1, qCube_spx_ne_of_lt h⟩)

/-- Fixing the only removed direction reconstructs the actual face, including its sign. -/
theorem qCube_eq_facet_of_spx_erase {d c : QCube A} (h : d ≤ c) (v : V)
    (hs : d.spx = c.spx.erase v) : d = qCubeFacet c v (d.sgn v) := by
  apply QCube.ext' hs
  intro w hw
  by_cases hwv : w = v
  · simp_all
  · change d.sgn w = Function.update c.sgn v (d.sgn v) w
    rw [Function.update_of_ne hwv]
    apply h.2
    intro hc
    apply hw
    exact Finset.mem_erase.mpr ⟨hwv, hc⟩

/-- Every codimension-one face is one of the coordinate facets, with its actual fixed sign. -/
theorem exists_qCube_facet_of_card (d c : QCube A) (h : d ≤ c)
    (hcard : c.spx.card = d.spx.card + 1) :
    ∃ v ∈ c.spx, d = qCubeFacet c v (d.sgn v) := by
  have hdiff : (c.spx \ d.spx).card = 1 := by
    rw [Finset.card_sdiff_of_subset h.1, hcard]
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
  have hm : v ∈ c.spx \ d.spx := by rw [hv]; simp
  obtain ⟨hvc, hvd⟩ := Finset.mem_sdiff.mp hm
  refine ⟨v, hvc, qCube_eq_facet_of_spx_erase h v ?_⟩
  ext w
  constructor
  · intro hw
    exact Finset.mem_erase.mpr ⟨fun he => hvd (he ▸ hw), h.1 hw⟩
  · intro hw
    obtain ⟨hwv, hwc⟩ := Finset.mem_erase.mp hw
    by_contra hwd
    have hm := Finset.mem_sdiff.mpr ⟨hwc, hwd⟩
    rw [hv, Finset.mem_singleton] at hm
    exact hwv hm

/-- The only two signs of a codimension-one face give the two actual coordinate facets. -/
theorem exists_qCube_zero_or_one_facet (d c : QCube A) (h : d ≤ c)
    (hcard : c.spx.card = d.spx.card + 1) :
    ∃ v ∈ c.spx, d = qCubeFacet c v 0 ∨ d = qCubeFacet c v 1 := by
  obtain ⟨v, hv, he⟩ := exists_qCube_facet_of_card d c h hcard
  refine ⟨v, hv, ?_⟩
  generalize d.sgn v = s at he
  fin_cases s
  all_goals simp_all

/-- A vertex strictly below an actual edge is one of that edge's two endpoints. -/
theorem qCube_vertex_below_edge (d c : QCube A) (h : d < c) (v : V)
    (hs : c.spx = {v}) : d = cubePositiveVertex c ∨ d = cubeNegativeVertex c v := by
  have hc : c.spx.card = 1 := by rw [hs]; simp
  have hd : d.spx.card = 0 := by
    have hh := qCube_card_lt_of_lt h
    omega
  obtain ⟨w, hw, he⟩ := exists_qCube_zero_or_one_facet d c h.le (by omega)
  have hwv : w = v := by simpa [hs] using hw
  subst w
  rcases he with he | he
  · simp_all [qCubeFacet_zero_of_singleton]
  · simp_all [qCubeFacet_one_of_singleton]

/-- A genuine triangle below dimension two is necessarily a vertex-edge-square flag. -/
theorem qCube_triangle_dimensions (t : (strictOrderCx (QCube A)).F)
    (ht : t.1.2.2.spx.card ≤ 2) :
    t.1.1.spx.card = 0 ∧ t.1.2.1.spx.card = 1 ∧ t.1.2.2.spx.card = 2 := by
  have h01 := qCube_card_lt_of_lt t.2.1
  have h12 := qCube_card_lt_of_lt t.2.2
  omega

/-- A genuine tetrahedron below dimension three has all four successive cube dimensions. -/
theorem qCube_tetrahedron_dimensions (t : StrictOrdTet (QCube A))
    (ht : t.1.2.2.2.spx.card ≤ 3) :
    t.1.1.spx.card = 0 ∧ t.1.2.1.spx.card = 1 ∧
    t.1.2.2.1.spx.card = 2 ∧ t.1.2.2.2.spx.card = 3 := by
  have h01 := qCube_card_lt_of_lt t.2.1
  have h12 := qCube_card_lt_of_lt t.2.2.1
  have h23 := qCube_card_lt_of_lt t.2.2.2
  omega
end

section
open RACG Mirror Comb
variable {V : Type u} [DecidableEq V] (A : CommRel V)
def positiveCorner : QCube A :=
  ⟨∅, 0, by simp [IsSimplex], fun _ _ => rfl⟩

/-- The actual surface inclusion in the full cube quotient. -/
def surfaceFullCube (σ : NeSpx A) : QCube A := (posQCube σ).val

theorem surfaceFullCube_monotone : Monotone (surfaceFullCube A) :=
  posQCube_monotone

theorem positiveCorner_le_surface (σ : NeSpx A) :
    positiveCorner A ≤ surfaceFullCube A σ :=
  ⟨Finset.empty_subset _, fun _ _ => rfl⟩

/-- Every actual surface loop contracts through the restored positive corner. -/
theorem surfaceFullCube_loop_null {σ : NeSpx A}
    {p}
    (hp : IsPath (orderCx (NeSpx A)).src (orderCx (NeSpx A)).tgt p σ σ) :
    Htpy (orderCx (QCube A)) (surfaceFullCube A σ) (surfaceFullCube A σ)
      (mapPath (orderCxMap (surfaceFullCube A) (surfaceFullCube_monotone A)) p) [] :=
  htpy_nil_mapPath_of_const_le (surfaceFullCube_monotone A) (surfaceFullCube_monotone A)
    (fun _ => le_refl _) (positiveCorner A) (positiveCorner_le_surface A) hp
theorem positiveCorner_le_iff c :
    positiveCorner A ≤ c ↔ c.sgn = 0 := by
  constructor
  · intro h
    funext v
    by_cases hv : v ∈ c.spx
    · exact c.sgn_eq_zero v hv
    · exact (h.2 v hv).symm
  · intro h
    exact ⟨Finset.empty_subset _, fun v _ => by rw [h]; rfl⟩

theorem le_positiveCorner_iff c :
    c ≤ positiveCorner A ↔ c = positiveCorner A := by
  constructor
  · intro h
    apply QCube.ext'
    · exact Finset.Subset.antisymm h.1 (Finset.empty_subset _)
    · exact h.2
  · simp_all

theorem positiveCorner_lt_iff c :
    positiveCorner A < c ↔ c.spx.Nonempty ∧ c.sgn = 0 := by
  rw [lt_iff_le_and_ne, positiveCorner_le_iff]
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨Finset.nonempty_iff_ne_empty.mpr ?_, hs⟩
    intro he
    apply hn
    symm
    apply QCube.ext' he
    intro v _
    exact congrFun hs v
  · rintro ⟨hne, hs⟩
    refine ⟨hs, ?_⟩
    intro he
    have hz := congrArg QCube.spx he
    exact (Finset.nonempty_iff_ne_empty.mp hne) hz.symm

/-- The strict upper interval of the actual restored corner is precisely the surface
simplex poset, with its actual face order. -/
def positiveCornerLinkEquiv : Set.Ioi (positiveCorner A) ≃o NeSpx A where
  toFun c := ⟨c.1.spx, (positiveCorner_lt_iff A c.1).mp c.2 |>.1, c.1.isSimplex⟩
  invFun σ := ⟨surfaceFullCube A σ, (positiveCorner_lt_iff A _).mpr ⟨σ.2.1, rfl⟩⟩
  left_inv c := by
    apply Subtype.ext
    apply QCube.ext' (by rfl)
    intro v _
    exact (congrFun ((positiveCorner_lt_iff A c.1).mp c.2).2 v).symm
  right_inv σ := rfl
  map_rel_iff' := by
    intro c d
    constructor
    · intro h
      refine ⟨h, ?_⟩
      intro v _
      rw [((positiveCorner_lt_iff A c.1).mp c.2).2,
        ((positiveCorner_lt_iff A d.1).mp d.2).2]
    · exact fun h => h.1

def surfaceCornerFan :
    ((orderCx (NeSpx A)).E →₀ ℤ) →ₗ[ℤ] ((orderCx (QCube A)).F →₀ ℤ) :=
  coneEdgeChain (surfaceFullCube A) (surfaceFullCube_monotone A)
    (positiveCorner A) (positiveCorner_le_surface A)

def cornerSurfaceMap : Hom (orderCx (Set.Ioi (positiveCorner A)))
    (orderCx (NeSpx A)) :=
  orderCxMap (positiveCornerLinkEquiv A) (positiveCornerLinkEquiv A).monotone

def cornerSurfaceChain2 :
    ((orderCx (QCube A)).F →₀ ℤ) →ₗ[ℤ] ((orderCx (NeSpx A)).E →₀ ℤ) :=
  (chain1 (cornerSurfaceMap A)).comp (cornerChain2 (positiveCorner A))

def cornerSurfaceChain3 :
    (OrdTet (QCube A) →₀ ℤ) →ₗ[ℤ] ((orderCx (NeSpx A)).F →₀ ℤ) :=
  (chain2 (cornerSurfaceMap A)).comp (cornerChain3 (positiveCorner A))

/-- The extracted corner of a full-cube three-boundary is an actual surface boundary. -/
theorem cornerSurfaceChain2_ordBoundary3 (c : OrdTet (QCube A) →₀ ℤ) :
    cornerSurfaceChain2 A (ordBoundary3 c) =
      -Comb.bdry2 (orderCx (NeSpx A)) (cornerSurfaceChain3 A c) := by
  change chain1 (cornerSurfaceMap A) (cornerChain2 (positiveCorner A) (ordBoundary3 c)) = _
  rw [cornerChain2_ordBoundary3 _ (fun v hv => (le_positiveCorner_iff A v).mp hv), map_neg, cornerSurfaceChain3, LinearMap.comp_apply, bdry2_chain2]

/-- Extracting the explicit cone fan recovers exactly its input surface edge chain. -/
theorem cornerSurfaceChain2_surfaceCornerFan (c : (orderCx (NeSpx A)).E →₀ ℤ) :
    cornerSurfaceChain2 A (surfaceCornerFan A c) = c := by
  induction c using Finsupp.induction_linear with
  | single e n =>
      have hlt : positiveCorner A < surfaceFullCube A e.1.1 :=
        (positiveCorner_lt_iff A _).mpr ⟨e.1.1.2.1, rfl⟩
      rw [surfaceCornerFan, coneEdgeChain, Finsupp.linearCombination_single, map_smul]
      change n • chain1 (cornerSurfaceMap A)
        (cornerChain2 (positiveCorner A)
          (Finsupp.single (coneEdgeTriangle (surfaceFullCube A)
            (surfaceFullCube_monotone A) (positiveCorner A)
            (positiveCorner_le_surface A) e) 1)) = _
      rw [cornerChain2, Finsupp.linearCombination_single, one_smul]
      have h : positiveCorner A = positiveCorner A ∧
          positiveCorner A < surfaceFullCube A e.1.1 := ⟨rfl, hlt⟩
      simp [coneEdgeTriangle, cornerTriangleEdge, dif_pos h]
      simp [chain1, cornerSurfaceMap, orderCxMap, positiveCornerLinkEquiv,
        surfaceFullCube, posQCube]

  | _ => simp_all
end

section
open FreeAbelianGroup
def flagEdge {P : Type} (a b e : P) : Nerve.Ch P := of [a, e] - of [b, e]

def triangleFlagChain {P : Type} (a b c ab bc ca t : P) : Nerve.Ch P :=
  (of [a, ab, t] - of [b, ab, t]) +
  (of [b, bc, t] - of [c, bc, t]) +
  (of [c, ca, t] - of [a, ca, t])

theorem bdry_triangleFlagChain {P : Type} (a b c ab bc ca t : P) :
    Nerve.bdry (triangleFlagChain a b c ab bc ca t) =
      flagEdge a b ab + flagEdge b c bc + flagEdge c a ca := by
  simp [triangleFlagChain, map_add, map_sub, Nerve.bdry_of,
    Nerve.bdryOn_cons, Nerve.bdryOn_nil, map_zero, sub_zero, Nerve.consMap_of]
  unfold flagEdge
  abel

theorem flagTriangle_mem_inc {P : Type} [Preorder P] {a e t}
    (hae : a ≤ e) (het : e ≤ t) : of [a, e, t] ∈ Nerve.Inc P :=
  Nerve.of_mem_inc (by simp [List.isChain_cons_cons, hae, het])

theorem triangleFlagChain_mem_inc {P : Type} [Preorder P] {a b c ab bc ca t}
    (ha : a ≤ ab) (hb : b ≤ ab) (hb' : b ≤ bc) (hc : c ≤ bc)
    (hc' : c ≤ ca) (ha' : a ≤ ca) (hab : ab ≤ t) (hbc : bc ≤ t) (hca : ca ≤ t) :
    triangleFlagChain a b c ab bc ca t ∈ Nerve.Inc P :=
  (Nerve.Inc P).add_mem
    ((Nerve.Inc P).add_mem
      ((Nerve.Inc P).sub_mem (flagTriangle_mem_inc ha hab) (flagTriangle_mem_inc hb hab))
      ((Nerve.Inc P).sub_mem (flagTriangle_mem_inc hb' hbc) (flagTriangle_mem_inc hc hbc)))
    ((Nerve.Inc P).sub_mem (flagTriangle_mem_inc hc' hca) (flagTriangle_mem_inc ha' hca))

variable {κ ι : Type} {M : ℕ} [NeZero M]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
end

section
open Comb Cell
variable {κ ι : Type u} {M : ℕ} [NeZero M]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
abbrev PolygonPoleLink := StrictAbove (cC hc)

def polygonPoleRadius (p : Fin M) : PolygonPoleLink hc :=
  ⟨cR hc p, ctr_lt_rad hc p⟩

def polygonPoleTriangle (p : Fin M) : PolygonPoleLink hc :=
  ⟨cI hc p, ctr_lt_inn hc p⟩

def polygonPoleEdgePlus (p : Fin M) : StrictOrdEdge (PolygonPoleLink hc) :=
  ⟨(polygonPoleRadius hc p, polygonPoleTriangle hc p),
    (lt_inn_iff hc).2 (Or.inr (Or.inl rfl))⟩

def polygonPoleEdgeMinus (p : Fin M) : StrictOrdEdge (PolygonPoleLink hc) :=
  ⟨(polygonPoleRadius hc (p + 1), polygonPoleTriangle hc p),
    (lt_inn_iff hc).2 (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- All edges of the actual upper link are the two radial incidences of an
actual inner triangle; no presentation of the link is assumed. -/
theorem polygonPoleLink_edge_cases e :
    ∃ p, e = polygonPoleEdgePlus hc p ∨ e = polygonPoleEdgeMinus hc p := by
  rcases e with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
  change toS vc ec hc a < toS vc ec hc b at hab
  obtain ⟨p, hp | hp⟩ := (ctr_lt_iff hc).mp ha
  · subst a
    rcases (rad_lt_iff hc).mp hab with hb' | hb'
    · aesop
    · subst b
      refine ⟨fpred p, Or.inr ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        simp [polygonPoleEdgeMinus, polygonPoleRadius, cR, toS, fpred_add_one]
      · rfl
  · grind [plt, lt_iff_plt]

@[simp] theorem polygonPoleRadius_eq_iff p r :
    polygonPoleRadius hc p = polygonPoleRadius hc r ↔ p = r := by
  constructor
  · intro h
    exact Cell.rad.inj (congrArg (fun x => x.val) h)
  · simp_all

@[simp] theorem polygonPoleTriangle_eq_iff p r :
    polygonPoleTriangle hc p = polygonPoleTriangle hc r ↔ p = r := by
  constructor
  · intro h
    exact Cell.inn.inj (congrArg (fun x => x.val) h)
  · simp_all

@[simp] theorem polygonPoleRadius_ne_triangle p r :
    polygonPoleRadius hc p ≠ polygonPoleTriangle hc r := by
  intro he
  have hh := congrArg Subtype.val he
  cases hh

@[simp] theorem polygonPoleTriangle_ne_radius p r :
    polygonPoleTriangle hc p ≠ polygonPoleRadius hc r :=
  (polygonPoleRadius_ne_triangle hc r p).symm

@[simp] theorem polygonPoleEdgePlus_eq_iff p r :
    polygonPoleEdgePlus hc p = polygonPoleEdgePlus hc r ↔ p = r := by
  constructor
  · intro he
    exact (polygonPoleTriangle_eq_iff hc p r).mp
      (congrArg (fun e => e.1.2) he)
  · simp_all

@[simp] theorem polygonPoleEdgeMinus_eq_iff p r :
    polygonPoleEdgeMinus hc p = polygonPoleEdgeMinus hc r ↔ p = r := by
  constructor
  · intro he
    exact (polygonPoleTriangle_eq_iff hc p r).mp
      (congrArg (fun e => e.1.2) he)
  · simp_all

theorem polygonPoleEdgePlus_ne_minus (hM : 2 ≤ M) p r :
    polygonPoleEdgePlus hc p ≠ polygonPoleEdgeMinus hc r := by
  intro he
  have hpr := (polygonPoleTriangle_eq_iff hc p r).mp
    (congrArg (fun e => e.1.2) he)
  subst r
  have hr := (polygonPoleRadius_eq_iff hc p (p + 1)).mp
    (congrArg (fun e => e.1.1) he)
  exact fin_succ_ne_self hM p hr.symm

/-- The two actual incidences at an inner-triangle vertex have their genuine
positive boundary signs. -/
theorem polygonPole_boundary_triangle (hM : 2 ≤ M)
    (d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ) p :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d (polygonPoleTriangle hc p) =
      d (polygonPoleEdgePlus hc p) + d (polygonPoleEdgeMinus hc p) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp [map_add, Finsupp.add_apply, hd, he]; ring
  | single e n =>
    obtain ⟨r, hr | hr⟩ := polygonPoleLink_edge_cases hc e
    · subst e
      rw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc r) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, polygonPoleEdgePlus_ne_minus hc hM]
    · subst e
      have hne := fun r p => (polygonPoleEdgePlus_ne_minus hc hM p r).symm
      rw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc (r + 1)) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, hne]

/-- At a radius, the two actual incidences have their genuine negative signs. -/
theorem polygonPole_boundary_radius (hM : 2 ≤ M)
    (d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ) p :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d (polygonPoleRadius hc (p + 1)) =
      -d (polygonPoleEdgePlus hc (p + 1)) - d (polygonPoleEdgeMinus hc p) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp [map_add, Finsupp.add_apply, hd, he]; ring
  | single e n =>
    obtain ⟨r, hr | hr⟩ := polygonPoleLink_edge_cases hc e
    · subst e
      rw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc r) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, polygonPoleEdgePlus_ne_minus hc hM]
    · subst e
      have hne := fun r p => (polygonPoleEdgePlus_ne_minus hc hM p r).symm
      rw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc (r + 1)) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, hne]

/-- Every integral one-cycle of the actual polygon-centre link has a single
coefficient.  This is the local coefficient rigidity used at each cover pole. -/
theorem polygonPole_cycle_coefficients (hM : 2 ≤ M)
    (d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ)
    (hd : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d = 0) p :
    d (polygonPoleEdgePlus hc p) = d (polygonPoleEdgePlus hc 0) ∧
      d (polygonPoleEdgeMinus hc p) = -d (polygonPoleEdgePlus hc 0) := by
  have hlocal (r : Fin M) :
      d (polygonPoleEdgeMinus hc r) = -d (polygonPoleEdgePlus hc r) ∧
      d (polygonPoleEdgePlus hc (r + 1)) = d (polygonPoleEdgePlus hc r) := by
    have ht := polygonPole_boundary_triangle hc hM d r
    have hr := polygonPole_boundary_radius hc hM d r
    rw [hd, Finsupp.zero_apply] at ht hr
    omega
  have hall : ∀ n (hn : n < M),
      d (polygonPoleEdgePlus hc ⟨n, hn⟩) = d (polygonPoleEdgePlus hc 0) := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have hp : n < M := by omega
      have hs : (⟨n, hp⟩ : Fin M) + 1 = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        rw [fin_succ_val]
        exact Nat.mod_eq_of_lt hn
      grind
  simp_all

/-- Agreement at one actual radial incidence determines the entire pole link. -/
theorem polygonPole_cycle_ext (hM : 2 ≤ M)
    (c d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ)
    (hc' : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) c = 0)
    (hd : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d = 0)
    (he : c (polygonPoleEdgePlus hc 0) = d (polygonPoleEdgePlus hc 0)) : c = d := by
  ext e
  obtain ⟨p, hp | hp⟩ := polygonPoleLink_edge_cases hc e
  · simp_all [polygonPole_cycle_coefficients]
  · simp_all [polygonPole_cycle_coefficients, Neg.neg]

section Cover
variable {P : Type u} [PartialOrder P] (f : P → SCell vc ec hc)
  (hf : IsPosetCover f)

theorem polygonCentre_minimal a (ha : a ≤ cC hc) : a = cC hc := by
  change a = cC hc ∨ plt vc ec a ctr at ha
  rcases ha with ha | ha
  · exact ha
  · simp_all [plt]

include hf in
theorem polygonCoverPole_minimal v (hv : f v = cC hc) :
    ∀ a, a ≤ v → a = v := by
  intro a ha
  have hfa := hf.mono ha
  rw [hv] at hfa
  exact hf.down_inj ha (le_refl v) ((polygonCentre_minimal hc (f a) hfa).trans hv.symm)

/-- The actual upper link at each genuine lifted polygon centre. -/
def polygonCoverPoleOrderIso v (hv : f v = cC hc) :
    StrictAbove v ≃o PolygonPoleLink hc :=
  (hf.upperIntervalOrderIso v).trans (strictAboveCongr hv)

theorem polygonCoverPoleOrderIso_apply_val v (hv : f v = cC hc)
    x :
    (polygonCoverPoleOrderIso hc f hf v hv x).val = f x.val := by
  erw [strictAboveCongr_val]
  rfl

def polygonCoverPoleHom v (hv : f v = cC hc) :
    Hom (strictOrderCx (StrictAbove v)) (strictOrderCx (PolygonPoleLink hc)) :=
  strictOrderCxMap (polygonCoverPoleOrderIso hc f hf v hv)
    (polygonCoverPoleOrderIso hc f hf v hv).strictMono

def polygonCoverPoleLink v (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ) : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ :=
  chain1 (polygonCoverPoleHom hc f hf v hv) (strictBottomLinkChain v c)

/-- A relative chain with boundary on the marked boundary graph gives a cycle
at each lifted pole.  The two-chain itself is not assumed closed. -/
theorem polygonCoverPoleLink_cycle v (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ)
    (hrel : ∀ e,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0) :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc))
      (polygonCoverPoleLink hc f hf v hv c) = 0 := by
  erw [bdry1_chain1]
  have hlink := strictBottomLink_relative_cycle v
    (polygonCoverPole_minimal hc f hf v hv) c (fun e he => hrel e (he.symm ▸ hv))
  rw [hlink, map_zero]

/-- Projection within one lifted upper interval keeps every actual coefficient. -/
theorem polygonCoverPoleLink_apply v (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ) e :
    polygonCoverPoleLink hc f hf v hv c
      ((polygonCoverPoleHom hc f hf v hv).onE e) =
        c (strictBottomConeTriangle v e) :=
  (strictOrderCxMap_chain1_apply
    (polygonCoverPoleOrderIso hc f hf v hv)
    (polygonCoverPoleOrderIso hc f hf v hv).strictMono
    (polygonCoverPoleOrderIso hc f hf v hv).injective
    (strictBottomLinkChain v c) e).trans (strictBottomLinkChain_apply v c e)

def polygonCoverPoleFlagPlus v (hv : f v = cC hc)
    (p : Fin M) : StrictOrdTri P :=
  strictBottomConeTriangle v
    ((strictOrderEdgeEquiv (polygonCoverPoleOrderIso hc f hf v hv)).symm
      (polygonPoleEdgePlus hc p))

theorem polygonCoverPoleFlagPlus_projection v (hv : f v = cC hc) p :
    f (polygonCoverPoleFlagPlus hc f hf v hv p).1.1 = cC hc ∧
    f (polygonCoverPoleFlagPlus hc f hf v hv p).1.2.1 = cR hc p ∧
    f (polygonCoverPoleFlagPlus hc f hf v hv p).1.2.2 = cI hc p := by
  let iso := polygonCoverPoleOrderIso hc f hf v hv
  let eqv := strictOrderEdgeEquiv iso
  let e := eqv.symm (polygonPoleEdgePlus hc p)
  have he : eqv e = polygonPoleEdgePlus hc p := eqv.apply_symm_apply _
  have h₁ := congrArg (fun z => z.1.1.val) he
  have h₂ := congrArg (fun z => z.1.2.val) he
  erw [polygonCoverPoleOrderIso_apply_val] at h₁ h₂
  exact ⟨hv, h₁, h₂⟩

theorem polygonCoverPoleLink_plus v (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ) p :
    polygonCoverPoleLink hc f hf v hv c (polygonPoleEdgePlus hc p) =
      c (polygonCoverPoleFlagPlus hc f hf v hv p) := by
  let e := strictOrderEdgeEquiv (polygonCoverPoleOrderIso hc f hf v hv)
  have hh := polygonCoverPoleLink_apply hc f hf v hv c
    (e.symm (polygonPoleEdgePlus hc p))
  change polygonCoverPoleLink hc f hf v hv c
    (e (e.symm (polygonPoleEdgePlus hc p))) = _ at hh
  rw [e.apply_symm_apply] at hh
  exact hh

/-- The actual finite set of nonzero coefficients is indexed by actual pole
lifts, even for disconnected covers with arbitrarily many sheets. -/
abbrev PolygonCoverPole := {v : P // f v = cC hc}

def polygonCoverPoleFlag (v : PolygonCoverPole hc f) : StrictOrdTri P :=
  polygonCoverPoleFlagPlus hc f hf v.1 v.2 0

theorem polygonCoverPoleFlag_injective :
    Function.Injective (polygonCoverPoleFlag hc f hf) := by
  intro v w h
  ext
  exact congrArg (fun t => t.1.1) h

def polygonCoverPoleCoefficients :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (PolygonCoverPole hc f →₀ ℤ) :=
  (Finsupp.comapDomain.addMonoidHom (polygonCoverPoleFlag_injective hc f hf)).toIntLinearMap

theorem polygonCoverPoleCoefficients_apply (c : StrictOrdTri P →₀ ℤ)
    v :
    polygonCoverPoleCoefficients hc f hf c v = c (polygonCoverPoleFlag hc f hf v) := rfl

/-- Equality of the finitely supported pole coefficients forces equality on
every actual triangle incident to a pole.  This is relative coefficient
rigidity in a genuine cover, rather than an augmented statement on the base. -/
theorem polygonCoverPole_relative_ext (hM : 2 ≤ M)
    (c d : StrictOrdTri P →₀ ℤ)
    (hc' : ∀ e,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0)
    (hd : ∀ e,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) d e = 0)
    (he : polygonCoverPoleCoefficients hc f hf c = polygonCoverPoleCoefficients hc f hf d)
    t (ht : f t.1.1 = cC hc) : c t = d t := by
  let v : PolygonCoverPole hc f := ⟨t.1.1, ht⟩
  have hp : c (polygonCoverPoleFlag hc f hf v) = d (polygonCoverPoleFlag hc f hf v) :=
    congrArg (fun z => z v) he
  have hlink := polygonPole_cycle_ext hc hM
    (polygonCoverPoleLink hc f hf v.1 v.2 c)
    (polygonCoverPoleLink hc f hf v.1 v.2 d)
    (polygonCoverPoleLink_cycle hc f hf v.1 v.2 c hc')
    (polygonCoverPoleLink_cycle hc f hf v.1 v.2 d hd)
    (by simpa [polygonCoverPoleLink_plus, polygonCoverPoleFlag] using hp)
  let e : StrictOrdEdge (StrictAbove v.1) :=
    ⟨(⟨t.1.2.1, t.2.1⟩, ⟨t.1.2.2, t.2.1.trans t.2.2⟩), t.2.2⟩
  have hh := congrArg (fun z => z ((polygonCoverPoleHom hc f hf v.1 v.2).onE e)) hlink
  convert hh using 1 <;> simp [polygonCoverPoleLink_apply] <;> rfl

/-- Reindexing the genuine pole lifts by a group gives a full group-ring
coefficient.  The next formula shows explicitly that no sheet is summed away. -/
def polygonCoverGroupCoefficient {G : Type u} [Group G]
    (e : PolygonCoverPole hc f ≃ G) (c : StrictOrdTri P →₀ ℤ) : MonoidAlgebra ℤ G :=
  MonoidAlgebra.ofCoeff (Finsupp.mapDomain e (polygonCoverPoleCoefficients hc f hf c))

end Cover

/-- The one-dimensional identified boundary of the polygon. -/
def InPolygonBoundary : SCell vc ec hc → Prop
  | .vtx _ => True
  | .bed _ => True
  | _ => False

section BoundarySupport
variable {P : Type u} [PartialOrder P] (f : P → SCell vc ec hc)
  (hf : IsPosetCover f)

/-- The relative hypothesis used above follows directly from actual boundary
support on the polygon marking, without a homology or cycle assumption. -/
theorem polygonCover_boundary_vanishes_at_poles
    (c : StrictOrdTri P →₀ ℤ)
    (hboundary : ∀ e ∈ (Comb.bdry2 (strictOrderCx P) c).support,
      InPolygonBoundary hc (f e.1.1)) :
    ∀ e,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0 := by
  intro e he
  by_contra hn
  have hh := hboundary e (Finsupp.mem_support_iff.mpr hn)
  rw [he] at hh
  exact hh

end BoundarySupport

namespace Genus
variable (q : ℕ) [NeZero q]

variable {P : Type} [PartialOrder P]
  (f : P → SCell (gvc q) (gec q) (gc q)) (hf : IsPosetCover f)

end Genus
end

section
open RACG Mirror
variable {V : Type} [DecidableEq V] {A : CommRel V}
def CutCell (A : CommRel V) := {σ : Finset V // σ.Nonempty ∧ IsSimplex A σ}

/-- Retained (possibly truncated) cubes and the new simplicial cut cells. -/
abbrev TruncatedCell (A : CommRel V) := QOld A ⊕ CutCell A

def TruncatedFace : TruncatedCell A → TruncatedCell A → Prop
  | .inl c, .inl d => c.1 ≤ d.1
  | .inr σ, .inr τ => σ.1 ⊆ τ.1
  | .inr σ, .inl c => σ.1 ⊆ c.1.spx ∧ c.1.sgn = 0
  | .inl _, .inr _ => False

theorem qCube_sgn_zero_of_face {c d : QCube A} (h : c ≤ d) (hc : c.sgn = 0) :
    d.sgn = 0 := by
  funext v
  by_cases hv : v ∈ d.spx
  · exact d.sgn_eq_zero v hv
  · exact (h.2 v hv).symm.trans (congrFun hc v)

instance : PartialOrder (TruncatedCell A) where
  le := TruncatedFace
  le_refl c := by
    cases c with
    | inl c => exact le_refl c.1
    | inr c => exact Finset.Subset.refl c.1
  le_trans c d e hcd hde := by
    cases c with
    | inl c =>
      cases d with
      | inl d =>
        cases e with
        | inl e => exact le_trans hcd hde
        | inr e => exact False.elim hde
      | inr d => exact False.elim hcd
    | inr c =>
      cases d with
      | inl d =>
        cases e with
        | inl e => exact ⟨hcd.1.trans hde.1, qCube_sgn_zero_of_face hde hcd.2⟩
        | inr e => exact False.elim hde
      | inr d =>
        cases e with
        | inl e => exact ⟨hcd.trans hde.1, hde.2⟩
        | inr e => exact hcd.trans hde
  le_antisymm c d hcd hdc := by
    cases c with
    | inl c =>
      cases d with
      | inl d => exact congrArg Sum.inl (Subtype.ext (le_antisymm hcd hdc))
      | inr d => exact False.elim hcd
    | inr c =>
      cases d with
      | inl d => exact False.elim hdc
      | inr d => exact congrArg Sum.inr (Subtype.ext (Finset.Subset.antisymm hcd hdc))

/-- A cut cell meets precisely the positive cubes whose directions contain its simplex. -/
theorem cut_le_old_iff (σ : CutCell A) c :
    (Sum.inr σ : TruncatedCell A) ≤ Sum.inl c ↔
      σ.1 ⊆ c.1.spx ∧ c.1.sgn = 0 := Iff.rfl

/-- Retained cubes embed as their actual truncated cells. -/
def oldCellIncl : QOld A → TruncatedCell A := Sum.inl

theorem oldCellIncl_monotone : Monotone (oldCellIncl (A := A)) := fun _ _ h => h

/-- Project a cut simplex to the positive cube containing it; retained cubes are fixed.
This supplies the comparison with the older cube-poset block model. -/
def truncatedCellRetraction : TruncatedCell A → QOld A
  | .inl c => c
  | .inr σ => posQCube ⟨σ.1, σ.2⟩

theorem truncatedCellRetraction_monotone : Monotone (truncatedCellRetraction (A := A)) := by
  intro c d h
  cases c with
  | inl c =>
    cases d with
    | inl d => exact h
    | inr d => exact False.elim h
  | inr σ =>
    cases d with
    | inl d =>
      refine ⟨h.1, ?_⟩
      intro v _
      erw [h.2]
      rfl
    | inr τ => exact posQCube_monotone h


/-- Every cell is a face of its retained-cube image. Thus the section and retraction
have a pointwise order homotopy, including the cut cells. -/
theorem truncatedCell_le_retraction (c : TruncatedCell A) :
    c ≤ oldCellIncl (truncatedCellRetraction c) := by
  cases c with
  | inl c => exact le_refl _
  | inr σ => tauto

variable [Fintype V]

/-- The cut incidence can also be read directly from the coordinates used by the collapse. -/
theorem cut_le_old_coordinate_iff (σ : CutCell A) c :
    (Sum.inr σ : TruncatedCell A) ≤ Sum.inl c ↔
      σ.1 ⊆ freeSet (qCubeToCoordinate c.1) ∧
        qCubeToCoordinate c.1 = posCube c.1.spx := by
  rw [cut_le_old_iff, freeSet_qCubeToCoordinate]
  constructor
  · simp_all [qCubeToCoordinate_sgn_zero]
  · rintro ⟨hs, hz⟩
    refine ⟨hs, ?_⟩
    funext v
    by_cases hv : v ∈ c.1.spx
    · exact c.1.sgn_eq_zero v hv
    · rw [← qCubeToCoordinate_parity c.1 v, hz]
      simp [posCube, hv]
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
def fullCutCell (t : QOld A) (hne : t.1.spx.Nonempty) : CutCell A :=
  ⟨t.1.spx, hne, t.1.isSimplex⟩

def CutPuncturedBoundary (t : QOld A) (hne : t.1.spx.Nonempty) :=
  {c : TruncatedCell A // c < Sum.inl t ∧ c ≠ Sum.inr (fullCutCell t hne)}

def RetainedProperBoundary (t : QOld A) := {c : QOld A // c < t}

instance (t : QOld A) (hne : t.1.spx.Nonempty) :
    PartialOrder (CutPuncturedBoundary t hne) := Subtype.partialOrder _
instance (t : QOld A) : PartialOrder (RetainedProperBoundary t) := Subtype.partialOrder _

def cutBoundaryRetraction (t : QOld A) (hne : t.1.spx.Nonempty)
    (c : CutPuncturedBoundary t hne) : RetainedProperBoundary t := by
  have hle : truncatedCellRetraction c.1 ≤ t :=
    truncatedCellRetraction_monotone c.2.1.le
  refine ⟨truncatedCellRetraction c.1, lt_of_le_of_ne hle ?_⟩
  intro he
  rcases c with ⟨c, hc⟩
  cases c with
  | inl d => exact hc.1.ne (congrArg Sum.inl he)
  | inr σ =>
    have hs : σ.1 = t.1.spx := congrArg (fun d : QOld A => d.1.spx) he
    exact hc.2 (congrArg Sum.inr (Subtype.ext hs))

def cutBoundarySection (t : QOld A) (hne : t.1.spx.Nonempty)
    (c : RetainedProperBoundary t) : CutPuncturedBoundary t hne :=
  ⟨Sum.inl c.1, lt_of_le_of_ne c.2.le (fun h => c.2.ne (Sum.inl.inj h)), by simp⟩

theorem cutBoundaryRetraction_monotone (t : QOld A) (hne : t.1.spx.Nonempty) :
    Monotone (cutBoundaryRetraction t hne) := by
  intro c d h
  exact truncatedCellRetraction_monotone h

theorem cutBoundarySection_monotone (t : QOld A) (hne : t.1.spx.Nonempty) :
    Monotone (cutBoundarySection t hne) := fun _ _ h => h

theorem cutBoundary_le_section_retraction (t : QOld A) (hne : t.1.spx.Nonempty)
    (c : CutPuncturedBoundary t hne) :
    c ≤ cutBoundarySection t hne (cutBoundaryRetraction t hne c) :=
  truncatedCell_le_retraction c.1

/-- The remaining simple-connectedness problem is exactly the retained proper-face boundary.
The retraction and its order homotopy are constructed, not assumed. -/
theorem cutPuncturedBoundary_simplyConnected_of_retained (t : QOld A)
    (hne : t.1.spx.Nonempty) (hsc : SimplyConnected (orderCx (RetainedProperBoundary t))) :
    SimplyConnected (orderCx (CutPuncturedBoundary t hne)) := by
  intro a p hp
  let r := cutBoundaryRetraction t hne
  let s := cutBoundarySection t hne
  have hr := cutBoundaryRetraction_monotone t hne
  have hs := cutBoundarySection_monotone t hne
  have hn := hsc (r a) (mapPath (orderCxMap r hr) p) (isPath_mapPath (orderCxMap r hr) hp)
  have hpush := mapPath_htpy (orderCxMap s hs) hn
  have hnil : Htpy (orderCx (CutPuncturedBoundary t hne)) (s (r a)) (s (r a))
      (mapPath (orderCxMap (s ∘ r) (hs.comp hr)) p) [] := by
    simpa [mapPath, orderCxMap, List.map_map, Function.comp_def] using hpush
  have hid := (htpy_nil_mapPath_le_iff monotone_id (hs.comp hr)
    (cutBoundary_le_section_retraction t hne) hp).mpr hnil
  simpa [mapPath, orderCxMap] using hid

theorem cutPuncturedBoundary_connected_of_retained (t : QOld A)
    (hne : t.1.spx.Nonempty) (hconn : IsConnected (orderCx (RetainedProperBoundary t))) :
    IsConnected (orderCx (CutPuncturedBoundary t hne)) := by
  intro a b
  obtain ⟨p, hp⟩ := hconn (cutBoundaryRetraction t hne a) (cutBoundaryRetraction t hne b)
  have hs := isPath_mapPath (orderCxMap (cutBoundarySection t hne)
    (cutBoundarySection_monotone t hne)) hp
  exact ⟨[ordPos (cutBoundary_le_section_retraction t hne a)] ++
      mapPath (orderCxMap (cutBoundarySection t hne) (cutBoundarySection_monotone t hne)) p ++
      [ordNeg (cutBoundary_le_section_retraction t hne b)],
    ((isPath_ordPos (cutBoundary_le_section_retraction t hne a)).append hs).append
      (isPath_ordNeg (cutBoundary_le_section_retraction t hne b))⟩
end

section
open RACG
variable {V : Type} [DecidableEq V] {A : CommRel V}
def truncatedCellDimension : TruncatedCell A → ℕ
  | .inl c => c.1.spx.card
  | .inr σ => σ.1.card - 1

/-- Every proper face has strictly smaller dimension, including the new cut faces. -/
theorem truncatedCellDimension_strictMono : StrictMono (truncatedCellDimension (A := A)) := by
  intro c d hcd
  have hle := hcd.le
  have hne := hcd.ne
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      change c.1.spx.card < d.1.spx.card
      have hc := Finset.card_le_card hle.1
      by_contra hnot
      have hs :=
        Finset.eq_of_subset_of_card_le hle.1 (by omega)
      exact hne (congrArg Sum.inl (Subtype.ext (QCube.ext' hs hle.2)))
    | inr σ => exact False.elim hle
  | inr σ =>
    cases d with
    | inl d =>
      change σ.1.card - 1 < d.1.spx.card
      have hc := Finset.card_le_card hle.1
      have hp := Finset.card_pos.mpr σ.2.1
      omega
    | inr τ =>
      change σ.1.card - 1 < τ.1.card - 1
      change σ.1 ⊆ τ.1 at hle
      have hc := Finset.card_le_card hle
      have hσ := Finset.card_pos.mpr σ.2.1
      have hτ := Finset.card_pos.mpr τ.2.1
      by_contra hnot
      have hs := Finset.eq_of_subset_of_card_le hle (by omega)
      exact hne (congrArg Sum.inr (Subtype.ext hs))

theorem truncatedCellDimension_monotone : Monotone (truncatedCellDimension (A := A)) :=
  truncatedCellDimension_strictMono.monotone

theorem truncatedCell_eq_of_le_of_dimension_eq {c d : TruncatedCell A}
    (hcd : c ≤ d) (hd : truncatedCellDimension c = truncatedCellDimension d) : c = d := by
  by_contra hne
  have hlt := truncatedCellDimension_strictMono (lt_of_le_of_ne hcd hne)
  omega

/-- The same indices as the geometric and oriented collapse routines. -/
def truncatedFaceIndex : TruncatedCell A → Cube V ⊕ Finset V
  | .inl c => .inl (qCubeToCoordinate c.1)
  | .inr σ => .inr σ.1

variable [Fintype V]

theorem truncatedFaceIndex_injective : Function.Injective (truncatedFaceIndex (A := A)) := by
  intro c d he
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      have hcoord := Sum.inl.inj he
      have hcube := qCubeCoordinateEquiv.injective (Subtype.ext hcoord)
      exact congrArg Sum.inl (Subtype.ext hcube)
    | inr σ => cases he
  | inr σ =>
    cases d with
    | inl d => cases he
    | inr τ => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
end

section
open RACG
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}
theorem mem_cofaces_of_coordinateFace {L : ASC V} {c d : Cube V}
    (hface : CoordinateFace c d) (hc : (freeSet c).card = 2)
    (hd : (freeSet d).card = 3) (hL : freeSet d ∈ L.faces) : d ∈ cofaces L c := by
  have hsub : freeSet c ⊆ freeSet d := by
    intro v hv
    rcases hface v with h | h
    · exact mem_freeSet.mpr h
    · simp_all
  have hcard : (freeSet d \ freeSet c).card = 1 := by grind
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hjd := (Finset.mem_sdiff.mp
    (hj ▸ Finset.mem_singleton_self j)).1
  have hjc := (Finset.mem_sdiff.mp
    (hj ▸ Finset.mem_singleton_self j)).2
  have hset : freeSet d = insert j (freeSet c) := by
    ext v
    constructor
    · intro hv
      by_cases hvc : v ∈ freeSet c
      · exact Finset.mem_insert_of_mem hvc
      · have hm := Finset.mem_sdiff.mpr ⟨hv, hvc⟩
        rw [hj] at hm
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm))
    · grind
  apply mem_cofaces.mpr
  refine ⟨j, (fun h => hjc (mem_freeSet.mpr h)), hset ▸ hL, ?_⟩
  funext v
  by_cases hvj : v = j
  · subst v
    simpa using mem_freeSet.mp hjd
  · rw [Function.update_of_ne hvj]
    by_cases hvd : v ∈ freeSet d
    · have hvc : v ∈ freeSet c := by
        rw [hset] at hvd
        exact (Finset.mem_insert.mp hvd).resolve_left hvj
      exact (mem_freeSet.mp hvd).trans (mem_freeSet.mp hvc).symm
    · exact ((hface v).resolve_left (fun h => hvd (mem_freeSet.mpr h))).symm

theorem truncatedCell_inc_of_le {L : ASC V} (c : TruncatedCell A) (d : QOld A)
    (hcd : c ≤ Sum.inl d) (hc : truncatedCellDimension c = 2)
    (hd : d.1.spx.card = 3) (hL : d.1.spx ∈ L.faces) :
    qCubeToCoordinate d.1 ∈ spineInc L (truncatedFaceIndex c) := by
  cases c with
  | inl c =>
    have hf := (qCubeToCoordinate_face_iff c.1 d.1).mp hcd
    have hdim : (freeSet (qCubeToCoordinate c.1)).card = 2 := by
      simpa [truncatedCellDimension] using hc
    have hc' := hc
    simp_all [spineInc, truncatedFaceIndex, mem_cofaces_of_coordinateFace]
  | inr σ =>
    have hsub := hcd.1
    have hσ : σ.1.card = 3 := by
      have hp := Finset.card_pos.mpr σ.2.1
      change σ.1.card - 1 = 2 at hc
      omega
    have he :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have ht : IsTri L σ.1 := ⟨he ▸ hL, hσ⟩
    have ht' := he ▸ ht
    have hz := qCubeToCoordinate_sgn_zero d.1 hcd.2
    simp_all [spineInc, truncatedFaceIndex]

theorem truncatedCell_le_of_inc {L : ASC V} (c : TruncatedCell A) (d : QOld A)
    (hi : qCubeToCoordinate d.1 ∈ spineInc L (truncatedFaceIndex c)) :
    c ≤ Sum.inl d := by
  cases c with
  | inl c =>
    have hm : qCubeToCoordinate d.1 ∈ cofaces L (qCubeToCoordinate c.1) := by
      simp only [spineInc, truncatedFaceIndex] at hi
      split at hi
      · exact hi
      · simp at hi
    obtain ⟨j, _, _, he⟩ := mem_cofaces.mp hm
    apply (qCubeToCoordinate_face_iff c.1 d.1).mpr
    intro v
    rw [he]
    by_cases hv : v = j
    · simp_all
    · simp_all
  | inr σ =>
    have he : qCubeToCoordinate d.1 = posCube σ.1 := by
      simp only [spineInc, truncatedFaceIndex] at hi
      split at hi
      · simp_all
      · simp at hi
    have hs : d.1.spx = σ.1 := by
      have hh := congrArg freeSet he
      simpa using hh
    simp_all [cut_le_old_coordinate_iff]
end

section
open RACG Mirror Comb
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}
def OldPuncturedBoundary (f t : QOld A) :=
  {c : TruncatedCell A // c < Sum.inl t ∧ c ≠ Sum.inl f}

instance (f t : QOld A) : PartialOrder (OldPuncturedBoundary f t) := Subtype.partialOrder _

def boundaryOldCell {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (c : OldPuncturedBoundary f t) : QOld A := by
  rcases c with ⟨c, hc⟩
  cases c with
  | inl d => exact d
  | inr σ => exact False.elim (ht hc.1.le.2)

theorem boundaryOldCell_eq {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (c : OldPuncturedBoundary f t) : c.1 = Sum.inl (boundaryOldCell ht c) := by
  rcases c with ⟨c, hc⟩
  cases c with
  | inl d => rfl
  | inr σ => exact False.elim (ht hc.1.le.2)

def ordinaryBoundaryToCoordinate {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (j : V) (b : CubeCoord) (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1))
    (c : OldPuncturedBoundary f t) : PuncturedCubeFace (qCubeToCoordinate t.1) j b := by
  let d := boundaryOldCell ht c
  have hd := boundaryOldCell_eq ht c
  have hle : d.1 ≤ t.1 := by
    have h := c.2.1.le
    rw [hd] at h
    exact h
  refine ⟨qCubeToCoordinate d.1, (qCubeToCoordinate_face_iff d.1 t.1).mp hle, ?_, ?_⟩
  · intro he
    have hdt : d = t := Subtype.ext
      (qCubeCoordinateEquiv.injective (Subtype.ext he))
    exact c.2.1.ne (hd.trans (congrArg Sum.inl hdt))
  · intro he
    have hdf : d = f := Subtype.ext
      (qCubeCoordinateEquiv.injective (Subtype.ext (he.trans hf.symm)))
    exact c.2.2 (hd.trans (congrArg Sum.inl hdf))

def coordinateBoundaryToOrdinary {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (j : V) (b : CubeCoord) (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1))
    (c : PuncturedCubeFace (qCubeToCoordinate t.1) j b) : OldPuncturedBoundary f t := by
  have hs : freeSet c.1 ⊆ t.1.spx := by
    intro v hv
    have hvc := mem_freeSet.mp hv
    have hvt : v ∈ freeSet (qCubeToCoordinate t.1) := by
      rcases c.2.1 v with he | he
      · exact mem_freeSet.mpr he
      · exact mem_freeSet.mpr (he.symm.trans hvc)
    simpa using hvt
  let d : QCube A := coordinateToQCube ⟨c.1, isSimplex_subset A hs t.1.isSimplex⟩
  have hd : qCubeToCoordinate d = c.1 := coordinateToQCube_toCoordinate _
  have hdt : d ≤ t.1 := (qCubeToCoordinate_face_iff d t.1).mpr (hd ▸ c.2.1)
  have hold : ¬ (d.spx = ∅ ∧ d.sgn = 0) := by grind [qCube_sgn_zero_of_face]
  let w : QOld A := ⟨d, hold⟩
  refine ⟨Sum.inl w, lt_of_le_of_ne hdt ?_, ?_⟩
  · intro he
    have hw : w = t := Sum.inl.inj he
    have hh : c.1 = qCubeToCoordinate t.1 := hd.symm.trans
      (congrArg (fun x : QOld A => qCubeToCoordinate x.1) hw)
    exact c.2.2.1 hh
  · intro he
    have hw : w = f := Sum.inl.inj he
    have hh : c.1 = coordinateFix j b (qCubeToCoordinate t.1) := hd.symm.trans
      ((congrArg (fun x : QOld A => qCubeToCoordinate x.1) hw).trans hf)
    exact c.2.2.2 hh

theorem coordinateBoundaryToOrdinary_coordinate {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (j : V) (b : CubeCoord) (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1))
    (c : PuncturedCubeFace (qCubeToCoordinate t.1) j b) :
    qCubeToCoordinate (boundaryOldCell ht (coordinateBoundaryToOrdinary ht j b hf c)).1 = c.1 :=
  coordinateToQCube_toCoordinate _

/-- The actual boundary of a cube away from the cut corner has exactly the ordinary
coordinate faces, with their actual incidence order. -/
def ordinaryTruncatedBoundaryOrderIso {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (j : V) (b : CubeCoord) (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1)) :
    OldPuncturedBoundary f t ≃o PuncturedCubeFace (qCubeToCoordinate t.1) j b where
  toFun := ordinaryBoundaryToCoordinate ht j b hf
  invFun := coordinateBoundaryToOrdinary ht j b hf
  left_inv c := by
    apply Subtype.ext
    rw [boundaryOldCell_eq ht (coordinateBoundaryToOrdinary ht j b hf
      (ordinaryBoundaryToCoordinate ht j b hf c)), boundaryOldCell_eq ht c]
    apply congrArg Sum.inl
    apply Subtype.ext
    apply qCubeCoordinateEquiv.injective
    apply Subtype.ext
    exact coordinateBoundaryToOrdinary_coordinate ht j b hf
      (ordinaryBoundaryToCoordinate ht j b hf c)
  right_inv c := by
    apply Subtype.ext
    exact coordinateBoundaryToOrdinary_coordinate ht j b hf c
  map_rel_iff' := by
    intro c d
    change CoordinateFace (qCubeToCoordinate (boundaryOldCell ht c).1)
      (qCubeToCoordinate (boundaryOldCell ht d).1) ↔ c.1 ≤ d.1
    rw [boundaryOldCell_eq ht c, boundaryOldCell_eq ht d]
    exact (qCubeToCoordinate_face_iff (boundaryOldCell ht c).1 (boundaryOldCell ht d).1).symm

theorem ordinaryTruncatedBoundary_connected {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (j : V) (b : CubeCoord) (hb : b ≠ CubeCoord.free)
    (htj : qCubeToCoordinate t.1 j = CubeCoord.free)
    (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1)) :
    IsConnected (orderCx (OldPuncturedBoundary f t)) :=
  isConnected_orderCx_of_orderIso (ordinaryTruncatedBoundaryOrderIso ht j b hf)
    (ordinary_puncturedCubeBoundary_connected _ j b hb htj)

theorem ordinaryTruncatedBoundary_simplyConnected {f t : QOld A} (ht : t.1.sgn ≠ 0)
    (j : V) (b : CubeCoord) (hb : b ≠ CubeCoord.free)
    (htj : qCubeToCoordinate t.1 j = CubeCoord.free)
    (hf : qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1)) :
    SimplyConnected (orderCx (OldPuncturedBoundary f t)) :=
  simplyConnected_orderCx_of_orderIso (ordinaryTruncatedBoundaryOrderIso ht j b hf)
    (ordinary_puncturedCubeBoundary_simplyConnected _ j b hb htj)

theorem exists_facet_coordinates_of_inc {L} (f t : QOld A)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    ∃ j, ∃ b, b ≠ CubeCoord.free ∧
      qCubeToCoordinate t.1 j = CubeCoord.free ∧
      qCubeToCoordinate f.1 = coordinateFix j b (qCubeToCoordinate t.1) := by
  have hm : qCubeToCoordinate t.1 ∈ cofaces L (qCubeToCoordinate f.1) := by
    simp [spineInc] at hi
    split at hi
    · exact hi
    · simp at hi
  obtain ⟨j, hj, _, he⟩ := mem_cofaces.mp hm
  refine ⟨j, qCubeToCoordinate f.1 j, hj, ?_, ?_⟩
  · simp_all
  · funext v
    by_cases hv : v = j
    · subst v
      exact (Function.update_self j (qCubeToCoordinate f.1 j) (qCubeToCoordinate t.1)).symm
    · simp_all [coordinateFix, Function.update_of_ne]

theorem ordinaryTruncatedBoundary_connected_of_inc {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    IsConnected (orderCx (OldPuncturedBoundary f t)) := by grind [exists_facet_coordinates_of_inc, ordinaryTruncatedBoundary_connected]

theorem ordinaryTruncatedBoundary_simplyConnected_of_inc {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    SimplyConnected (orderCx (OldPuncturedBoundary f t)) := by grind [exists_facet_coordinates_of_inc, ordinaryTruncatedBoundary_simplyConnected]

def swappedBoundaryOrderIso f t :
    {x : TruncatedCell A // x ≠ Sum.inl f ∧ x < Sum.inl t} ≃o OldPuncturedBoundary f t where
  toFun x := ⟨x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

theorem ordinaryTruncatedBoundary_connectedIn {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    ConnectedIn (fun x : TruncatedCell A => x ≠ Sum.inl f ∧ x < Sum.inl t) := by
  apply connectedIn_of_isConnected
  exact isConnected_orderCx_of_orderIso (swappedBoundaryOrderIso f t)
    (ordinaryTruncatedBoundary_connected_of_inc ht hi)

theorem ordinaryTruncatedBoundary_simplyConnectedIn {L : ASC V} {f t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate f.1))) :
    SimplyConnectedIn (fun x : TruncatedCell A => x ≠ Sum.inl f ∧ x < Sum.inl t) := by
  apply simplyConnectedIn_of_simplyConnected
  exact simplyConnected_orderCx_of_orderIso (swappedBoundaryOrderIso f t)
    (ordinaryTruncatedBoundary_simplyConnected_of_inc ht hi)
end

section
open RACG Comb
variable {V P : Type} [DecidableEq V] [PartialOrder P]
theorem puncturedCubeBoundary_cover_fillings (t : Cube V) (j : V) (b z : CubeCoord)
    (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free) (hbz : b ≠ z)
    (ht : t j = CubeCoord.free) {f : P → PuncturedCubeFace t j b} (hf : IsPosetCover f) :
    (∀ c, Comb.bdry1 (strictOrderCx P) c = 0 →
      ∃ d, Comb.bdry2 (strictOrderCx P) d = c) ∧
    (∀ c, Comb.bdry2 (strictOrderCx P) c = 0 →
      ∃ d, strictOrdBoundary3 d = c) := by
  have hupper : ∀ c,
      c ≤ punctureOpen t j b z hb hz hbz ht c :=
    fun c => coordinate_face_open j z c.1
  have hmiddle : ∀ c,
      punctureProject t j b z hz hbz ht c ≤ punctureOpen t j b z hb hz hbz ht c :=
    fun c => coordinate_fix_face_open j z c.1
  have hend : ∀ c,
      punctureProject t j b z hz hbz ht c ≤ punctureOpposite t j b z hz hbz ht :=
    fun c => coordinateFix_face_opposite_facet j z c.2.1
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
    (∀ c, Comb.bdry1 (strictOrderCx P) c = 0 →
      ∃ d, Comb.bdry2 (strictOrderCx P) d = c) ∧
    (∀ c, Comb.bdry2 (strictOrderCx P) c = 0 →
      ∃ d, strictOrdBoundary3 d = c) := by
  cases b with
  | free => tauto
  | pos =>
      exact puncturedCubeBoundary_cover_fillings t j .pos .neg hb
        (by decide) (by decide) ht hf
  | neg =>
      exact puncturedCubeBoundary_cover_fillings t j .neg .pos hb
        (by decide) (by decide) ht hf

variable [Fintype V] {A : CommRel V}

/-- The actual ordinary truncated-cell boundary has the same covered fillings. -/
theorem ordinaryTruncatedBoundary_cover_fillings {L : ASC V} {s t : QOld A}
    (ht : t.1.sgn ≠ 0)
    (hi : qCubeToCoordinate t.1 ∈ spineInc L (Sum.inl (qCubeToCoordinate s.1)))
    {f : P → OldPuncturedBoundary s t} (hf : IsPosetCover f) :
    (∀ c, Comb.bdry1 (strictOrderCx P) c = 0 →
      ∃ d, Comb.bdry2 (strictOrderCx P) d = c) ∧
    (∀ c, Comb.bdry2 (strictOrderCx P) c = 0 →
      ∃ d, strictOrdBoundary3 d = c) := by
  obtain ⟨j, b, hb, htj, hs⟩ := exists_facet_coordinates_of_inc s t hi
  exact ordinary_puncturedCubeBoundary_cover_fillings _ j b hb htj
    (hf.postcomp_orderIso (ordinaryTruncatedBoundaryOrderIso ht j b hs))
end

section
open RACG Comb Nerve
variable {V P : Type} [DecidableEq V] [PartialOrder P] {A : CommRel V}
  (f : P → QOld A)
abbrev TruncatedCover := PosetCoverPullback f (truncatedCellRetraction (A := A))

abbrev truncatedCoverProjection : TruncatedCover f → TruncatedCell A :=
  posetPullbackProjection f truncatedCellRetraction

abbrev truncatedCoverRetraction : TruncatedCover f → P :=
  posetPullbackOriginal f truncatedCellRetraction

theorem truncatedCoverProjection_isPosetCover (hf : IsPosetCover f) :
    IsPosetCover (truncatedCoverProjection f) :=
  hf.pullback truncatedCellRetraction truncatedCellRetraction_monotone

def truncatedCoverSection (p : P) : TruncatedCover f :=
  ⟨(p, oldCellIncl (f p)), rfl⟩

theorem truncatedCoverSection_monotone (hf : Monotone f) :
    Monotone (truncatedCoverSection f) := fun _ _ h => ⟨h, oldCellIncl_monotone (hf h)⟩


theorem truncatedCover_le_section_retraction (p : TruncatedCover f) :
    p ≤ truncatedCoverSection f (truncatedCoverRetraction f p) := by
  refine ⟨le_refl _, ?_⟩
  change p.1.2 ≤ oldCellIncl (f p.1.1)
  rw [p.2]
  exact truncatedCell_le_retraction p.1.2

/-- Actual filling reflection in every old-cell covering, without a homology hypothesis. -/
theorem truncatedCoverRetraction_reflects_boundaries (hf : Monotone f)
    c (hc : c ∈ Inc (TruncatedCover f))
    (hcyc : Nerve.bdry c = 0)
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y = cmap (truncatedCoverRetraction f) c) :
    ∃ y ∈ Inc (TruncatedCover f), Nerve.bdry y = c :=
  boundary_reflection_of_upper_section (truncatedCoverRetraction f) (truncatedCoverSection f)
    (posetPullbackOriginal_monotone f _) (truncatedCoverSection_monotone f hf)
    (truncatedCover_le_section_retraction f) c hc hcyc hbound
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
def truncatedRetractionHom :
    Hom (orderCx (TruncatedCell A)) (orderCx (QOld A)) :=
  orderCxMap truncatedCellRetraction truncatedCellRetraction_monotone

def truncatedSectionHom :
    Hom (orderCx (QOld A)) (orderCx (TruncatedCell A)) :=
  orderCxMap oldCellIncl oldCellIncl_monotone

/-- The retraction also reflects null homotopies at a new cut-cell basepoint. -/
theorem truncatedRetraction_pi1_injective_at (a : TruncatedCell A) :
    Function.Injective (pi1Map truncatedRetractionHom a) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨p⟩ hp
  let g : TruncatedCell A → TruncatedCell A := fun c =>
    oldCellIncl (truncatedCellRetraction c)
  have hg : Monotone g := oldCellIncl_monotone.comp truncatedCellRetraction_monotone
  have hnat := htpy_loop_mapPath_le (f := id) monotone_id hg
    truncatedCell_le_retraction p.2
  have hnull :=
    Quotient.exact hp
  have hsec := mapPath_htpy truncatedSectionHom hnull
  have hgnil : Htpy (orderCx (TruncatedCell A)) (g a) (g a)
      (mapPath (orderCxMap g hg) p.1) [] := by
    simpa [g, truncatedSectionHom, truncatedRetractionHom, mapPath, orderCxMap,
      List.map_map, Function.comp_def] using hsec
  have hconj : Htpy (orderCx (TruncatedCell A)) (g a) (g a)
      ([ordNeg (truncatedCell_le_retraction a)] ++ p.1 ++
        [ordPos (truncatedCell_le_retraction a)]) [] := by
    simpa [mapPath, orderCxMap] using hnat.symm.trans hgnil
  have hstep := hconj.congr_append (isPath_ordPos (truncatedCell_le_retraction a))
    (isPath_ordNeg (truncatedCell_le_retraction a))
  have hc := htpy_ordPos_ordNeg (truncatedCell_le_retraction a)
  have hA := hc.congr_append (isPath_nil' a)
    (p.2.append (show IsPath (orderCx (TruncatedCell A)).src
      (orderCx (TruncatedCell A)).tgt
      [ordPos (truncatedCell_le_retraction a), ordNeg (truncatedCell_le_retraction a)]
      a a from ⟨rfl, rfl, rfl⟩))
  have hB := hc.congr_append p.2 (isPath_nil' a)
  have hstrip : Htpy (orderCx (TruncatedCell A)) a a
      ([ordPos (truncatedCell_le_retraction a)] ++
        ([ordNeg (truncatedCell_le_retraction a)] ++ p.1 ++
          [ordPos (truncatedCell_le_retraction a)]) ++
        [ordNeg (truncatedCell_le_retraction a)]) p.1 := by
    simpa [List.append_assoc] using hA.trans (by simpa using hB)
  have hkill := hstep.trans (by simpa using hc)
  exact Quotient.sound (hstrip.symm.trans hkill)

theorem truncatedRetraction_pi1_surjective_at (a : TruncatedCell A) :
    Function.Surjective (pi1Map truncatedRetractionHom a) := by
  rintro ⟨p⟩
  let e := truncatedCell_le_retraction a
  let lp : Loop (orderCx (TruncatedCell A)) a :=
    ⟨[ordPos e] ++ mapPath truncatedSectionHom p.1 ++ [ordNeg e],
      ((isPath_ordPos e).append (isPath_mapPath truncatedSectionHom p.2)).append
        (isPath_ordNeg e)⟩
  refine ⟨Pi1.mk lp, Quotient.sound ?_⟩
  change Htpy (orderCx (QOld A)) (truncatedCellRetraction a) (truncatedCellRetraction a)
    (mapPath truncatedRetractionHom lp.val) p.val
  have hs := htpy_ordSelf_nil (truncatedCellRetraction a)
  have hn := htpy_revPath (isPath_ordPos (le_refl (truncatedCellRetraction a))) hs
  have hA := hs.congr_append (isPath_nil' (truncatedCellRetraction a))
    (p.2.append (isPath_ordNeg (le_refl (truncatedCellRetraction a))))
  have hB := hn.congr_append p.2 (isPath_nil' (truncatedCellRetraction a))
  simp at hA hB
  have hh := hA.trans hB
  simpa [loopSetoid, ordPos, ordNeg, lp, e, truncatedRetractionHom, truncatedSectionHom, mapPath, orderCxMap,
    truncatedCellRetraction, oldCellIncl, List.map_map, Function.comp_def, revPath, revGerm] using hh
end

section
open Comb
def VertexPuncturedCube :=
  {c : Cube (Fin 3) // c ≠ (fun _ => CubeCoord.free) ∧ c ≠ (fun _ => CubeCoord.pos)}

instance : PartialOrder VertexPuncturedCube where
  le c d := CoordinateFace c.1 d.1
  le_refl c v := Or.inr rfl
  le_trans c d e hcd hde v := by
    rcases hde v with he | he
    · exact Or.inl he
    · rcases hcd v with hd | hd
      · exact Or.inl (he.symm.trans hd)
      · exact Or.inr (hd.trans he)
  le_antisymm c d hcd hdc := by
    apply Subtype.ext
    funext v
    rcases hcd v with hd | hd
    · rcases hdc v with hc | hc
      · exact hc.trans hd.symm
      · exact hc.symm
    · exact hd

def vertexPunctureRight (c : VertexPuncturedCube) : Prop := c.1 0 ≠ CubeCoord.pos

def vertexPunctureRightPole : {c : VertexPuncturedCube // vertexPunctureRight c} :=
  ⟨⟨coordinateFix 0 CubeCoord.neg (fun _ => CubeCoord.free), by
      constructor
      · intro h
        have hh := congrFun h 0
        simp only [coordinateFix, Function.update_self] at hh
        cases hh
      · intro h
        have hh := congrFun h 0
        simp only [coordinateFix, Function.update_self] at hh
        cases hh⟩, by
    change coordinateFix 0 CubeCoord.neg (fun _ : Fin 3 => CubeCoord.free) 0 ≠ CubeCoord.pos
    simp only [coordinateFix, Function.update_self]
    decide⟩

def vertexPunctureRightProjection (c : {c : VertexPuncturedCube // vertexPunctureRight c}) :
    {c : VertexPuncturedCube // vertexPunctureRight c} :=
  ⟨⟨coordinateFix 0 CubeCoord.neg c.1.1, by
      constructor
      · intro h
        have hh := congrFun h 0
        simp only [coordinateFix, Function.update_self] at hh
        cases hh
      · intro h
        have hh := congrFun h 0
        simp only [coordinateFix, Function.update_self] at hh
        cases hh⟩, by
    change coordinateFix 0 CubeCoord.neg c.1.1 0 ≠ CubeCoord.pos
    simp only [coordinateFix, Function.update_self]
    decide⟩

theorem vertexPunctureRightProjection_le
    c :
    vertexPunctureRightProjection c ≤ c := by
  intro v
  by_cases hv : v = 0
  · subst v
    have hc := c.2
    cases he : c.1.1 0 with
    | free => exact Or.inl rfl
    | pos => tauto
    | neg => tauto
  · right
    exact Function.update_of_ne hv _ _

theorem vertexPunctureRightProjection_le_pole
    c :
    vertexPunctureRightProjection c ≤ vertexPunctureRightPole :=
  coordinateFix_face_mono 0 CubeCoord.neg (fun _ => Or.inl rfl)

theorem vertexPunctureRightProjection_monotone : Monotone vertexPunctureRightProjection := by
  intro c d h
  exact coordinateFix_face_mono 0 CubeCoord.neg h


theorem vertexPunctureRight_connected :
    IsConnected (orderCx {c : VertexPuncturedCube // vertexPunctureRight c}) :=
  isConnected_orderCx vertexPunctureRightPole vertexPunctureRightProjection
    vertexPunctureRightProjection_le vertexPunctureRightProjection_le_pole

def vertexPunctureCornerEdge : Cube (Fin 3) := coordinateFix 0 CubeCoord.free (fun _ => CubeCoord.pos)

def vertexPunctureLeft (c : VertexPuncturedCube) : Prop :=
  c.1 0 ≠ CubeCoord.neg ∧ c.1 ≠ vertexPunctureCornerEdge

theorem vertexPunctureLeftProjection_ne_vertex
    (c : {c : VertexPuncturedCube // vertexPunctureLeft c}) :
    coordinateFix 0 CubeCoord.pos c.1.1 ≠ (fun _ => CubeCoord.pos) := by
  intro h
  have hrest (v : Fin 3) (hv : v ≠ 0) :=  by
    simpa [coordinateFix, Function.update_of_ne hv] using congrFun h v
  cases he : c.1.1 0 with
  | neg => exact c.2.1 he
  | pos =>
    apply c.1.2.2
    funext v
    by_cases hv : v = 0
    · grind
    · exact hrest v hv
  | free =>
    apply c.2.2
    funext v
    by_cases hv : v = 0
    · aesop
    · simp_all [vertexPunctureCornerEdge, coordinateFix, Function.update_of_ne]

def vertexPunctureLeftPole : {c : VertexPuncturedCube // vertexPunctureLeft c} :=
  ⟨⟨coordinateFix 0 CubeCoord.pos (fun _ => CubeCoord.free), by
      constructor
      · intro h
        have hh := congrFun h 0
        simp only [coordinateFix, Function.update_self] at hh
        cases hh
      · intro h
        have hh := congrFun h (1 : Fin 3)
        simp only [coordinateFix, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)] at hh
        cases hh⟩, by
    constructor
    · change coordinateFix 0 CubeCoord.pos (fun _ : Fin 3 => CubeCoord.free) 0 ≠ CubeCoord.neg
      simp only [coordinateFix, Function.update_self]
      decide
    · intro h
      have hh := congrFun h 0
      simp only [vertexPunctureCornerEdge, coordinateFix, Function.update_self] at hh
      cases hh⟩

def vertexPunctureLeftProjection (c : {c : VertexPuncturedCube // vertexPunctureLeft c}) :
    {c : VertexPuncturedCube // vertexPunctureLeft c} :=
  ⟨⟨coordinateFix 0 CubeCoord.pos c.1.1, by
      constructor
      · intro h
        have hh := congrFun h 0
        simp only [coordinateFix, Function.update_self] at hh
        cases hh
      · exact vertexPunctureLeftProjection_ne_vertex c⟩, by
    constructor
    · change coordinateFix 0 CubeCoord.pos c.1.1 0 ≠ CubeCoord.neg
      simp only [coordinateFix, Function.update_self]
      decide
    · intro h
      have hh := congrFun h 0
      simp only [vertexPunctureCornerEdge, coordinateFix, Function.update_self] at hh
      cases hh⟩

theorem vertexPunctureLeftProjection_le
    c :
    vertexPunctureLeftProjection c ≤ c := by
  intro v
  by_cases hv : v = 0
  · subst v
    cases he : c.1.1 0 with
    | free => exact Or.inl rfl
    | neg => exact False.elim (c.2.1 he)
    | pos => tauto
  · right
    exact Function.update_of_ne hv _ _

theorem vertexPunctureLeftProjection_le_pole
    c :
    vertexPunctureLeftProjection c ≤ vertexPunctureLeftPole :=
  coordinateFix_face_mono 0 CubeCoord.pos (fun _ => Or.inl rfl)

theorem vertexPunctureLeftProjection_monotone : Monotone vertexPunctureLeftProjection := by
  intro c d h
  exact coordinateFix_face_mono 0 CubeCoord.pos h


theorem vertexPunctureLeft_connected :
    IsConnected (orderCx {c : VertexPuncturedCube // vertexPunctureLeft c}) :=
  isConnected_orderCx vertexPunctureLeftPole vertexPunctureLeftProjection
    vertexPunctureLeftProjection_le vertexPunctureLeftProjection_le_pole

theorem vertexPuncture_positive_mem_left c
    (hc : c.1 0 = CubeCoord.pos) : vertexPunctureLeft c := by
  constructor
  · simp_all
  · intro h
    have hh := congrFun h 0
    simp only [vertexPunctureCornerEdge, coordinateFix, Function.update_self, hc] at hh
    cases hh

theorem vertexPuncture_cover c :
    vertexPunctureLeft c ∨ vertexPunctureRight c := by
  by_cases hc : c.1 0 = CubeCoord.pos
  · simp_all [vertexPuncture_positive_mem_left]
  · exact Or.inr hc

theorem vertexPuncture_positive_not_below_edge (c : VertexPuncturedCube)
    (hc : c.1 0 = CubeCoord.pos) : ¬ CoordinateFace c.1 vertexPunctureCornerEdge := by
  intro h
  apply c.2.2
  funext v
  by_cases hv : v = 0
  · simp_all
  · have he : vertexPunctureCornerEdge v = CubeCoord.pos := by
      simp [vertexPunctureCornerEdge, coordinateFix, Function.update_of_ne hv]
    have hh := h v
    rw [he] at hh
    rcases hh with hh | hh
    · cases hh
    · exact hh

theorem vertexPuncture_unmixed c d (h : c ≤ d) :
    (vertexPunctureLeft c ∧ vertexPunctureLeft d) ∨
      (vertexPunctureRight c ∧ vertexPunctureRight d) := by
  cases hd : d.1 0 with
  | pos =>
    have hc : c.1 0 = CubeCoord.pos := by
      have hh := h 0
      rw [hd] at hh
      rcases hh with hh | hh
      · cases hh
      · exact hh
    simp_all [vertexPuncture_positive_mem_left]
  | neg =>
    have hc : c.1 0 = CubeCoord.neg := by
      have hh := h 0
      rw [hd] at hh
      rcases hh with hh | hh
      · cases hh
      · exact hh
    right
    constructor <;> change _ ≠ CubeCoord.pos
    · simp_all
    · simp_all
  | free =>
    have hdr : vertexPunctureRight d := by
      change d.1 0 ≠ CubeCoord.pos
      rw [hd]
      decide
    by_cases hcr : vertexPunctureRight c
    · tauto
    · have hc := not_ne_iff.mp hcr
      left
      refine ⟨vertexPuncture_positive_mem_left c hc, ?_⟩
      constructor
      · simp_all
      · intro he
        exact vertexPuncture_positive_not_below_edge c hc (he ▸ h)

theorem vertexPuncture_intersection_iff c :
    vertexPunctureLeft c ∧ vertexPunctureRight c ↔
      c.1 0 = CubeCoord.free ∧ c.1 ≠ vertexPunctureCornerEdge := by
  constructor
  · rintro ⟨⟨hn, he⟩, hp⟩
    refine ⟨?_, he⟩
    cases hc : c.1 0 with
    | free => rfl
    | pos => tauto
    | neg => tauto
  · rintro ⟨hf, he⟩
    constructor
    · refine ⟨?_, he⟩
      rw [hf]
      decide
    · change c.1 0 ≠ CubeCoord.pos
      rw [hf]
      decide
def vertexIntersectionCoordinates (i : Fin 7) : Cube (Fin 3) :=
  ![![CubeCoord.free, .neg, .neg], ![CubeCoord.free, .neg, .free],
    ![CubeCoord.free, .neg, .pos], ![CubeCoord.free, .pos, .neg],
    ![CubeCoord.free, .free, .neg], ![CubeCoord.free, .pos, .free],
    ![CubeCoord.free, .free, .pos]] i

def vertexIntersectionCell (i : Fin 7) : VertexPuncturedCube :=
  ⟨vertexIntersectionCoordinates i, by fin_cases i <;> decide⟩

theorem vertexIntersectionCell_mem i :
    vertexPunctureLeft (vertexIntersectionCell i) ∧
      vertexPunctureRight (vertexIntersectionCell i) := by
  unfold vertexPunctureLeft vertexPunctureRight
  fin_cases i <;> decide

theorem vertexIntersection_classify c
    (hc : vertexPunctureLeft c ∧ vertexPunctureRight c) :
    ∃ i, c = vertexIntersectionCell i := by
  obtain ⟨h0, hne⟩ := (vertexPuncture_intersection_iff c).mp hc
  have hv : c.1 = ![CubeCoord.free, c.1 1, c.1 2] := by
    funext v
    fin_cases v
    · exact h0
    · rfl
    · rfl
  cases h1 : c.1 1 <;> cases h2 : c.1 2 <;> rw [h1, h2] at hv
  case free.free =>
    exact False.elim (c.2.1 (hv.trans (by decide)))
  case free.pos => exact ⟨6, Subtype.ext hv⟩
  case free.neg => exact ⟨4, Subtype.ext hv⟩
  case pos.free => exact ⟨5, Subtype.ext hv⟩
  case pos.pos => exact False.elim (hne (hv.trans (by decide)))
  case pos.neg => exact ⟨3, Subtype.ext hv⟩
  case neg.free => exact ⟨1, Subtype.ext hv⟩
  case neg.pos => exact ⟨2, Subtype.ext hv⟩
  case neg.neg => exact ⟨0, Subtype.ext hv⟩

def vertexIntersectionAdjacent (i j : Fin 7) : Prop :=
  CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) ∨
    CoordinateFace (vertexIntersectionCoordinates j) (vertexIntersectionCoordinates i)

instance (i j : Fin 7) : Decidable (vertexIntersectionAdjacent i j) := by
  unfold vertexIntersectionAdjacent CoordinateFace
  infer_instance

/-- A finite, kernel-checked reachability certificate for the seven actual intersection cells. -/
theorem vertexIntersection_links : ∀ i, ∃ j k,
    vertexIntersectionAdjacent i j ∧ vertexIntersectionAdjacent j k ∧
      vertexIntersectionAdjacent k 0 := by decide

theorem intersection_path_of_adjacent i j
    (h : vertexIntersectionAdjacent i j) :
    ∃ p, IsPath (orderCx VertexPuncturedCube).src (orderCx VertexPuncturedCube).tgt
      p (vertexIntersectionCell i) (vertexIntersectionCell j) ∧
      PathIn (fun c => vertexPunctureLeft c ∧ vertexPunctureRight c) p := by
  rcases h with h | h
  · exact ⟨[ordPos h], isPath_ordPos h,
      pathIn_cons ⟨vertexIntersectionCell_mem i, vertexIntersectionCell_mem j⟩ (pathIn_nil _)⟩
  · exact ⟨[ordNeg h], isPath_ordNeg h,
      pathIn_cons ⟨vertexIntersectionCell_mem j, vertexIntersectionCell_mem i⟩ (pathIn_nil _)⟩

theorem vertexPuncture_intersection_connected :
    ConnectedIn (fun c => vertexPunctureLeft c ∧ vertexPunctureRight c) := by
  have reach (i : Fin 7) : ∃ p,
      IsPath (orderCx VertexPuncturedCube).src (orderCx VertexPuncturedCube).tgt
        p (vertexIntersectionCell i) (vertexIntersectionCell 0) ∧
      PathIn (fun c => vertexPunctureLeft c ∧ vertexPunctureRight c) p := by
    obtain ⟨j, k, hij, hjk, hk0⟩ := vertexIntersection_links i
    obtain ⟨p, hp, hpin⟩ := intersection_path_of_adjacent i j hij
    obtain ⟨r, hr, hrin⟩ := intersection_path_of_adjacent j k hjk
    obtain ⟨s, hs, hsin⟩ := intersection_path_of_adjacent k 0 hk0
    exact ⟨p ++ r ++ s, (hp.append hr).append hs,
      pathIn_append (pathIn_append hpin hrin) hsin⟩
  intro a b ha hb
  obtain ⟨i, rfl⟩ := vertexIntersection_classify a ha
  obtain ⟨j, rfl⟩ := vertexIntersection_classify b hb
  obtain ⟨p, hp, hpin⟩ := reach i
  obtain ⟨r, hr, hrin⟩ := reach j
  exact ⟨p ++ revPath r, hp.append (isPath_revPath hr),
    pathIn_append hpin (pathIn_revPath hrin)⟩

theorem vertexPuncturedCube_simplyConnected : SimplyConnected (orderCx VertexPuncturedCube) := by
  have hnull := htpy_nil_of_pathIn_union
    (U := fun _ => True)
    (A := vertexPunctureLeft) (B := vertexPunctureRight)
    (fun c => ⟨fun _ => vertexPuncture_cover c, fun _ => trivial⟩)
    (fun c d h _ _ => vertexPuncture_unmixed c d h)
    (nullIn_of_simplyConnected (simplyConnected_orderCx vertexPunctureLeftPole vertexPunctureLeftProjection
          vertexPunctureLeftProjection_le vertexPunctureLeftProjection_le_pole
          (fun h => vertexPunctureLeftProjection_monotone h)))
    (nullIn_of_simplyConnected (simplyConnected_orderCx vertexPunctureRightPole vertexPunctureRightProjection
          vertexPunctureRightProjection_le vertexPunctureRightProjection_le_pole
          (fun h => vertexPunctureRightProjection_monotone h)))
    (connectedIn_of_isConnected vertexPunctureLeft_connected)
    (connectedIn_of_isConnected vertexPunctureRight_connected)
    vertexPuncture_intersection_connected (vertexIntersectionCell_mem 0)
  intro a p hp
  exact hnull a p trivial hp (fun _ _ => ⟨trivial, trivial⟩)

theorem vertexPuncturedCube_connected : IsConnected (orderCx VertexPuncturedCube) := by
  have reach (c : VertexPuncturedCube) : ∃ p,
      IsPath (orderCx VertexPuncturedCube).src (orderCx VertexPuncturedCube).tgt
        p c (vertexIntersectionCell 0) := by
    rcases vertexPuncture_cover c with hc | hc
    · obtain ⟨p, hp, _⟩ := (connectedIn_of_isConnected vertexPunctureLeft_connected)
        c (vertexIntersectionCell 0) hc (vertexIntersectionCell_mem 0).1
      exact ⟨p, hp⟩
    · obtain ⟨p, hp, _⟩ := (connectedIn_of_isConnected vertexPunctureRight_connected)
        c (vertexIntersectionCell 0) hc (vertexIntersectionCell_mem 0).2
      exact ⟨p, hp⟩
  intro a b
  obtain ⟨p, hp⟩ := reach a
  obtain ⟨r, hr⟩ := reach b
  exact ⟨p ++ revPath r, hp.append (isPath_revPath hr)⟩

end

section
open RACG Mirror Comb
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}
theorem retainedBoundary_coordinate_outside (t : QOld A) (ht : t.1.sgn = 0)
    (c : RetainedProperBoundary t) {v : V} (hv : v ∉ t.1.spx) :
    qCubeToCoordinate c.1.1 v = CubeCoord.pos := by
  have hc : v ∉ c.1.1.spx := fun h => hv (c.2.le.1 h)
  have hs := (c.2.le.2 v hv).trans (congrFun ht v)
  simp [qCubeToCoordinate, hc, hs]

theorem old_coordinate_not_all_positive (c : QOld A) :
    qCubeToCoordinate c.1 ≠ (fun _ => CubeCoord.pos) := by
  intro he
  have hspx : c.1.spx = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hh := congrFun he v
    simp only [qCubeToCoordinate, if_pos hv] at hh
    cases hh
  have hs : c.1.sgn = 0 := by
    funext v
    have hh := qCubeToCoordinate_parity c.1 v
    rw [he] at hh
    exact hh.symm
  grind

def positiveBoundaryRestriction (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : RetainedProperBoundary t) :
    VertexPuncturedCube := by
  let f : Cube (Fin 3) := fun i => qCubeToCoordinate c.1.1 (e i).1
  refine ⟨f, ?_, ?_⟩
  · intro he
    have hc : qCubeToCoordinate c.1.1 = qCubeToCoordinate t.1 := by
      funext v
      by_cases hv : v ∈ t.1.spx
      · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        have hh := congrFun he i
        have hiv : (e i).1 = v := congrArg Subtype.val hi
        change qCubeToCoordinate c.1.1 (e i).1 = CubeCoord.free at hh
        rw [hiv] at hh
        simpa only [qCubeToCoordinate, if_pos hv] using hh
      · rw [retainedBoundary_coordinate_outside t ht c hv]
        simp [qCubeToCoordinate, hv, ht]
    exact c.2.ne (Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext hc)))
  · intro he
    apply old_coordinate_not_all_positive c.1
    funext v
    by_cases hv : v ∈ t.1.spx
    · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have hh := congrFun he i
      have hiv : (e i).1 = v := congrArg Subtype.val hi
      change qCubeToCoordinate c.1.1 (e i).1 = CubeCoord.pos at hh
      rwa [hiv] at hh
    · exact retainedBoundary_coordinate_outside t ht c hv

def extendPositiveCoordinates (t : QOld A)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : Cube (Fin 3)) : Cube V :=
  fun v => if hv : v ∈ t.1.spx then c (e.symm ⟨v, hv⟩) else CubeCoord.pos

theorem extendPositiveCoordinates_inside (t : QOld A)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : Cube (Fin 3)) (i : Fin 3) :
    extendPositiveCoordinates t e c (e i).1 = c i := by simp [extendPositiveCoordinates]

def positiveBoundaryExtension (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : VertexPuncturedCube) :
    RetainedProperBoundary t := by
  classical
  let f := extendPositiveCoordinates t e c.1
  have hsub : freeSet f ⊆ t.1.spx := by
    intro v hv
    by_contra hn
    have hh := mem_freeSet.mp hv
    simp only [f, extendPositiveCoordinates, dif_neg hn] at hh
    cases hh
  let d : QCube A := coordinateToQCube ⟨f, isSimplex_subset A hsub t.1.isSimplex⟩
  have hd : qCubeToCoordinate d = f := coordinateToQCube_toCoordinate _
  have hdt : d ≤ t.1 := by
    apply (qCubeToCoordinate_face_iff d t.1).mpr
    intro v
    rw [hd, qCubeToCoordinate_sgn_zero t.1 ht]
    by_cases hv : v ∈ t.1.spx
    · left
      simp [posCube, hv]
    · right
      simp [f, extendPositiveCoordinates, posCube, hv]
  have hold : ¬ (d.spx = ∅ ∧ d.sgn = 0) := by
    rintro ⟨hspx, hs⟩
    apply c.2.2
    funext i
    have hi := extendPositiveCoordinates_inside t e c.1 i
    change f (e i).1 = c.1 i at hi
    rw [← hd] at hi
    rw [← hi]
    simp [qCubeToCoordinate, hspx, hs]
  let w : QOld A := ⟨d, hold⟩
  refine ⟨w, lt_of_le_of_ne hdt ?_⟩
  intro he
  apply c.2.1
  funext i
  have hi := extendPositiveCoordinates_inside t e c.1 i
  change f (e i).1 = c.1 i at hi
  rw [← hd] at hi
  have hraw : d = t.1 := congrArg Subtype.val he
  rw [hraw] at hi
  rw [← hi]
  simp [qCubeToCoordinate, (e i).2]

theorem positiveBoundaryExtension_coordinates (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) (c : VertexPuncturedCube) :
    qCubeToCoordinate (positiveBoundaryExtension t ht e c).1.1 =
      extendPositiveCoordinates t e c.1 :=
  coordinateToQCube_toCoordinate _

def positiveBoundaryOrderIso (t : QOld A) (ht : t.1.sgn = 0)
    (e : Fin 3 ≃ {v : V // v ∈ t.1.spx}) :
    RetainedProperBoundary t ≃o VertexPuncturedCube where
  toFun := positiveBoundaryRestriction t ht e
  invFun := positiveBoundaryExtension t ht e
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    apply qCubeCoordinateEquiv.injective
    apply Subtype.ext
    funext v
    change qCubeToCoordinate (positiveBoundaryExtension t ht e
      (positiveBoundaryRestriction t ht e c)).1.1 v = qCubeToCoordinate c.1.1 v
    rw [positiveBoundaryExtension_coordinates]
    by_cases hv : v ∈ t.1.spx
    · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have hiv : (e i).1 = v := congrArg Subtype.val hi
      rw [← hiv, extendPositiveCoordinates_inside]
      rfl
    · rw [retainedBoundary_coordinate_outside t ht c hv]
      simp [extendPositiveCoordinates, hv]
  right_inv c := by
    apply Subtype.ext
    funext i
    change qCubeToCoordinate (positiveBoundaryExtension t ht e c).1.1 (e i).1 = c.1 i
    rw [positiveBoundaryExtension_coordinates, extendPositiveCoordinates_inside]
  map_rel_iff' := by
    intro c d
    change CoordinateFace (positiveBoundaryRestriction t ht e c).1
      (positiveBoundaryRestriction t ht e d).1 ↔ c.1.1 ≤ d.1.1
    rw [qCubeToCoordinate_face_iff]
    constructor
    · intro h v
      by_cases hv : v ∈ t.1.spx
      · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        have hh := h i
        have hiv : (e i).1 = v := congrArg Subtype.val hi
        change qCubeToCoordinate d.1.1 (e i).1 = CubeCoord.free ∨
          qCubeToCoordinate c.1.1 (e i).1 = qCubeToCoordinate d.1.1 (e i).1 at hh
        rwa [hiv] at hh
      · right
        rw [retainedBoundary_coordinate_outside t ht c hv,
          retainedBoundary_coordinate_outside t ht d hv]
    · intro h i
      exact h (e i).1

def positiveThreeCubeCoordinates (t : QOld A) (hcard : t.1.spx.card = 3) :
    Fin 3 ≃ {v : V // v ∈ t.1.spx} :=
  (Fintype.equivFinOfCardEq (by simpa using hcard)).symm





def swappedCutBoundaryOrderIso t hne :
    {x : TruncatedCell A // x ≠ Sum.inr (fullCutCell t hne) ∧ x < Sum.inl t} ≃o
      CutPuncturedBoundary t hne where
  toFun x := ⟨x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

theorem positiveCutPuncturedBoundary_connectedIn t
    hne (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    ConnectedIn (fun x : TruncatedCell A =>
      x ≠ Sum.inr (fullCutCell t hne) ∧ x < Sum.inl t) := by
  apply connectedIn_of_isConnected
  exact isConnected_orderCx_of_orderIso (swappedCutBoundaryOrderIso t hne)
    ((fun t hne ht hcard => cutPuncturedBoundary_connected_of_retained t hne
          ((fun t ht hcard => isConnected_orderCx_of_orderIso
             (positiveBoundaryOrderIso t ht (positiveThreeCubeCoordinates t hcard))
             vertexPuncturedCube_connected) t ht hcard)) t hne ht hcard)

theorem positiveCutPuncturedBoundary_simplyConnectedIn (t : QOld A)
    (hne : t.1.spx.Nonempty) (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    SimplyConnectedIn (fun x =>
      x ≠ Sum.inr (fullCutCell t hne) ∧ x < Sum.inl t) := by
  apply simplyConnectedIn_of_simplyConnected
  exact simplyConnected_orderCx_of_orderIso (swappedCutBoundaryOrderIso t hne)
    ((fun t hne ht hcard => cutPuncturedBoundary_simplyConnected_of_retained t hne
          ((fun t ht hcard => simplyConnected_orderCx_of_orderIso
             (positiveBoundaryOrderIso t ht (positiveThreeCubeCoordinates t hcard))
             vertexPuncturedCube_simplyConnected) t ht hcard)) t hne ht hcard)
end

section
open Comb Nerve
abbrev VertexIntersection :=
  {c : VertexPuncturedCube // vertexPunctureLeft c ∧ vertexPunctureRight c}

def vertexIntersectionPoint (i : Fin 7) : VertexIntersection :=
  ⟨vertexIntersectionCell i, vertexIntersectionCell_mem i⟩

theorem vertexIntersectionPoint_injective : Function.Injective vertexIntersectionPoint := by
  have hi : Function.Injective vertexIntersectionCoordinates := by decide
  intro i j h
  exact hi (congrArg (fun c => c.1.1) h)

theorem vertexIntersectionPoint_surjective : Function.Surjective vertexIntersectionPoint := by
  intro c
  obtain ⟨i, hi⟩ := vertexIntersection_classify c.1 c.2
  aesop

def vertexIntersectionIndex (c : VertexIntersection) : Fin 7 :=
  Classical.choose (vertexIntersectionPoint_surjective c)


@[simp] theorem vertexIntersectionIndex_point i :
    vertexIntersectionIndex (vertexIntersectionPoint i) = i :=
  vertexIntersectionPoint_injective ((fun c => Classical.choose_spec (vertexIntersectionPoint_surjective c)) (vertexIntersectionPoint i))

def vertexIntersectionLowerIndex : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 3, 2]
def vertexIntersectionUpperIndex : Fin 7 → Fin 7 := ![0, 1, 1, 4, 4, 4, 1]

def vertexIntersectionLower (c : VertexIntersection) : VertexIntersection :=
  vertexIntersectionPoint (vertexIntersectionLowerIndex (vertexIntersectionIndex c))

def vertexIntersectionUpper (c : VertexIntersection) : VertexIntersection :=
  vertexIntersectionPoint (vertexIntersectionUpperIndex (vertexIntersectionIndex c))

@[simp] theorem vertexIntersectionLower_point i :
    vertexIntersectionLower (vertexIntersectionPoint i) =
      vertexIntersectionPoint (vertexIntersectionLowerIndex i) := by
  simp [vertexIntersectionLower]

@[simp] theorem vertexIntersectionUpper_point i :
    vertexIntersectionUpper (vertexIntersectionPoint i) =
      vertexIntersectionPoint (vertexIntersectionUpperIndex i) := by
  simp [vertexIntersectionUpper]

theorem vertexIntersectionLower_monotone : Monotone vertexIntersectionLower := by
  have h : ∀ i j,
      CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) →
      CoordinateFace (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
        (vertexIntersectionCoordinates (vertexIntersectionLowerIndex j)) := by unfold CoordinateFace; decide
  intro c d hcd
  obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
  obtain ⟨j, rfl⟩ := vertexIntersectionPoint_surjective d
  aesop

theorem vertexIntersectionUpper_monotone : Monotone vertexIntersectionUpper := by
  have h : ∀ i j,
      CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) →
      CoordinateFace (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i))
        (vertexIntersectionCoordinates (vertexIntersectionUpperIndex j)) := by unfold CoordinateFace; decide
  intro c d hcd
  obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
  obtain ⟨j, rfl⟩ := vertexIntersectionPoint_surjective d
  aesop


theorem vertexIntersectionLower_le_upper c :
    vertexIntersectionLower c ≤ vertexIntersectionUpper c := by
  have h : ∀ i, CoordinateFace
      (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
      (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i)) := by unfold CoordinateFace; decide
  obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
  aesop

theorem vertexIntersectionPoint_zero_le_upper c :
    vertexIntersectionPoint 0 ≤ vertexIntersectionUpper c := by
  have h : ∀ i, CoordinateFace (vertexIntersectionCoordinates 0)
      (vertexIntersectionCoordinates (vertexIntersectionUpperIndex i)) := by unfold CoordinateFace; decide
  aesop


theorem vertexPuncture_right_acyclic : AcyclicIn vertexPunctureRight := by
  apply acyclicIn_of_subtype _ ⟨vertexPunctureRightPole.1, vertexPunctureRightPole.2⟩
  intro c hc hcyc
  exact exists_bdry_eq_of_cycle vertexPunctureRightProjection vertexPunctureRightPole
    vertexPunctureRightProjection_monotone vertexPunctureRightProjection_le
    vertexPunctureRightProjection_le_pole hc hcyc

/-- The two actual coordinate pieces glue along the seven-cell path. -/
theorem vertexPuncturedCube_acyclic :
    ∀ c ∈ Inc VertexPuncturedCube, Nerve.bdry c = 0 →
      ∃ y ∈ Inc VertexPuncturedCube, Nerve.bdry y = c := by
  have h :=
    acyclicIn_union_of_unmixed (fun c => ⟨fun _ => vertexPuncture_cover c, fun _ => trivial⟩)
      (fun c d h _ _ => vertexPuncture_unmixed c d h)
      (by
        apply acyclicIn_of_subtype _ ⟨vertexPunctureLeftPole.1, vertexPunctureLeftPole.2⟩
        intro c hc hcyc
        exact exists_bdry_eq_of_cycle vertexPunctureLeftProjection vertexPunctureLeftPole
          vertexPunctureLeftProjection_monotone vertexPunctureLeftProjection_le
          vertexPunctureLeftProjection_le_pole hc hcyc) vertexPuncture_right_acyclic
      (by
        apply acyclicIn_of_subtype _ ⟨vertexIntersectionCell 0, vertexIntersectionCell_mem 0⟩
        intro c hc hcyc
        exact exists_bdry_eq_of_cycle_threeLeg vertexIntersectionLower vertexIntersectionUpper
          (vertexIntersectionPoint 0) vertexIntersectionLower_monotone vertexIntersectionUpper_monotone
          (fun c => by
            have h : ∀ i, CoordinateFace
                (vertexIntersectionCoordinates (vertexIntersectionLowerIndex i))
                (vertexIntersectionCoordinates i) := by unfold CoordinateFace; decide
            obtain ⟨i, rfl⟩ := vertexIntersectionPoint_surjective c
            rw [vertexIntersectionLower_point]
            exact h i) vertexIntersectionLower_le_upper
          vertexIntersectionPoint_zero_le_upper c hc hcyc)
  intro c hc hcyc
  have hc' : c ∈ IncOn (fun _ => True) := by
    simpa using
      cmap_mem_incOn_of_maps (f := id) monotone_id (fun _ => True.intro) hc
  obtain ⟨y, hy, hdy⟩ := h c hc' hcyc
  exact ⟨y, incOn_le_inc _ hy, hdy⟩

end

section
open RACG Mirror Nerve
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}

/-- The order homotopy to the retained proper faces supplies the missing prism. -/
theorem positiveCutPuncturedBoundary_acyclic (t : QOld A)
    (hne : t.1.spx.Nonempty) (ht : t.1.sgn = 0) (hcard : t.1.spx.card = 3) :
    ∀ c ∈ Inc (CutPuncturedBoundary t hne), Nerve.bdry c = 0 →
      ∃ y ∈ Inc (CutPuncturedBoundary t hne), Nerve.bdry y = c := by
  let r := cutBoundaryRetraction t hne
  let s := cutBoundarySection t hne
  have hr := cutBoundaryRetraction_monotone t hne
  have hs := cutBoundarySection_monotone t hne
  intro c hc hcyc
  obtain ⟨y, hy, hdy⟩ := (fun t ht hcard => exists_bdry_eq_of_cycle_of_orderIso
        (positiveBoundaryOrderIso t ht (positiveThreeCubeCoordinates t hcard))
        vertexPuncturedCube_acyclic) t ht hcard
    (cmap r c) (cmap_mem_inc_of_monotone hr hc)
    (by rw [← cmap_bdry, hcyc, map_zero])
  have hp := bdry_prism_add_prism_bdry id (s ∘ r) c
  rw [hcyc, map_zero, add_zero, cmap_id] at hp
  refine ⟨cmap s y - prism id (s ∘ r) c,
    AddSubgroup.sub_mem _ (cmap_mem_inc_of_monotone hs hy)
      (prism_mem_inc monotone_id (hs.comp hr)
        (cutBoundary_le_section_retraction t hne) hc), ?_⟩
  rw [map_sub, ← cmap_bdry, hdy, cmap_comp, hp]
  abel
end

end FiniteChains.Davis


module

public import RequestProject.ConnectedCellularZeroFillings
public import RequestProject.OrderNerveRealizationContraction
public import RequestProject.PresUniversalRelatorGroupCoordinates
public import RequestProject.PresCanonicalWords

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb.TopologicalOrderCover
open CategoryTheory Topology
/-! Recover an actual poset cover from a genuine topological cover of an
order realization. Its vertices are actual points above the original
vertices, and incidence is the endpoint of genuine path lifting.
Unverified source. -/

variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

def fibreFunctor : P ⥤ Type :=
  orderNerveRealizationFundamentalFunctor P ⋙ hp.monodromyFunctor

abbrev Cover := LocalSystem.Cover (fibreFunctor p hp)
def projection : Cover p hp → P := LocalSystem.projection _

theorem projection_monotone : Monotone (projection p hp) :=
  LocalSystem.projection_monotone _

def point (v : Cover p hp) : E := v.2.val

theorem point_projection v : p (point p hp v) = orderNerveRealizationVertex v.1 :=
  v.2.property

theorem fibreFunctor_map_bijective  (h : a ≤ b) :
    Function.Bijective ((fibreFunctor p hp).map (homOfLE h)) :=
  hp.monodromy_bijective (Path.Homotopic.Quotient.mk _)

theorem projection_isPosetCover (hs : Function.Surjective p) : IsPosetCover (projection p hp) := by
  apply LocalSystem.projection_isPosetCover _
  · grind [fibreFunctor_map_bijective]
  · intro a
    obtain ⟨x, hx⟩ := hs _
    exact ⟨⟨x, hx⟩⟩

/-- The defining incidence square retains the actual covering lift. -/
theorem comparable_transport {v w : Cover p hp} (h : v ≤ w) :
    hp.monodromy (Path.Homotopic.Quotient.mk
      (orderNerveRealizationEdgePath h.choose)) v.2 = w.2 := h.choose_spec

open scoped unitInterval
/-! Genuine topological deck transformations act on the reconstructed
ordered cover and its strict cells. Compatibility holds on vertices,
edges and faces, not only on vertices. Unverified source. -/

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
    simp_all

def deckHomeomorph (g : deckSubgroup p) : E ≃ₜ E where
  toEquiv := g.val
  continuous_toFun := g.property.1
  continuous_invFun := g.property.2.1

def deckFibre (g : deckSubgroup p) x :
    p ⁻¹' {x} ≃ p ⁻¹' {x} where
  toFun e := ⟨g.val e.val, (g.property.2.2 e.val).trans e.property⟩
  invFun e := ⟨g.val.symm e.val, by
    have hh := g.property.2.2 (g.val.symm e.val)
    grind⟩
  left_inv e := Subtype.ext (g.val.symm_apply_apply e.val)
  right_inv e := Subtype.ext (g.val.apply_symm_apply e.val)

theorem monodromy_deck g
    {x y} γ e :
    hp.monodromy γ (deckFibre p g x e) = deckFibre p g y (hp.monodromy γ e) := by
  obtain ⟨γ⟩ := γ
  have h₀  := γ.source.trans e.property.symm
  let L := hp.liftPath γ e.val h₀
  let M  := (deckHomeomorph p g).toContinuousMap.comp L
  apply Subtype.ext
  exact (congrArg (fun k  => k 1) (by
    apply (hp.eq_liftPath_iff' (h₀.trans (g.property.2.2 e.val).symm)).mpr
    constructor
    · funext t
      change p (g.val _) = γ t
      rw [g.property.2.2]
      exact congrFun (hp.liftPath_lifts γ e.val h₀) t
    · change g.val _ = g.val e.val
      rw [hp.liftPath_zero] : M = _)).symm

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
    · intro hh
      refine ⟨hh.1, ?_⟩
      apply (deckFibre p g _).injective
      exact (monodromy_deck p hp g
        _ v.2).symm.trans hh.2
    · intro hh
      exact ⟨hh.1, (monodromy_deck p hp g
        (Path.Homotopic.Quotient.mk _) v.2).trans
        (congrArg _ hh.2)⟩

theorem deck_one v : deck p hp 1 v = v := by
  rfl

theorem deck_mul g h v :
    deck p hp (g * h) v = deck p hp g (deck p hp h v) := by
  rfl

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
  obtain ⟨e, he, hev⟩ := hr _ _ ((point_projection p hp v).trans
      ((congrArg _ hvw).trans (point_projection p hp w).symm))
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
  apply Subtype.ext
  apply Equiv.ext
  exact congrFun (hp.eq_of_comp_eq h.property.1 g.property.1
    (funext fun x => (h.property.2.2 x).trans (g.property.2.2 x).symm)
    _ ((congrArg _ hh).trans (congrArg (point p hp) hgv).symm))

end FiniteChains.Comb.TopologicalOrderCover
namespace FiniteChains.Comb
open CategoryTheory Simplicial Topology
open scoped unitInterval Classical
/-! Actual continuous covering lifts over each closed vertex star. They
are obtained by lifting its explicit contraction, so no local path
connectedness or covering-classification hypothesis is added.
Unverified source. -/

theorem orderNerveRealizationMap_vertex  [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf v :
    orderNerveRealizationMap f hf (orderNerveRealizationVertex v) =
      orderNerveRealizationVertex (f v) := congrArg (fun k  => k default)
    (orderNerveRealizationSimplex_natural f hf (ComposableArrows.mk₀ v))

theorem orderNerveRealizationCone_vertex  [PartialOrder P]
    (v : P) hv t :
    orderNerveRealizationCone v hv t (orderNerveRealizationVertex v) =
      orderNerveRealizationVertex v := by
  apply orderNerveRealizationCoordinates_injective P
  funext q
  rw [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_vertex]
  split_ifs <;> ring

namespace TopologicalOrderCover
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

def starCenter q : orderNerveVertexStar P q := ⟨q, Or.inl le_rfl⟩

theorem star_comparable q (v : orderNerveVertexStar P q) :
    v ≤ starCenter q ∨ starCenter q ≤ v := v.property

def starBaseMap q : C(orderNerveRealization (orderNerveVertexStar P q), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap Subtype.val fun _ _ h => h,
    (orderNerveRealizationMap Subtype.val
      fun _ _ h => h).hom.continuous⟩

def starContraction q :
    (ContinuousMap.const (orderNerveRealization (orderNerveVertexStar P q))
      (orderNerveRealizationVertex q)).Homotopy (starBaseMap q) where
  toFun tx := starBaseMap q
    (orderNerveRealizationCone _ (star_comparable q) (unitInterval.symm tx.1) tx.2)
  continuous_toFun := (starBaseMap q).continuous.comp
    ((orderNerveRealizationCone_continuous _ (star_comparable q)).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  map_zero_left x := by
    rw [unitInterval.symm_zero, orderNerveRealizationCone_one]
    exact orderNerveRealizationMap_vertex _ _ _
  map_one_left x := by simp

def starLiftHomotopy (v : Cover p hp) :
    C(I × orderNerveRealization (orderNerveVertexStar P v.1), E) :=
  hp.liftHomotopy (starContraction v.1).toContinuousMap (ContinuousMap.const _ (point p hp v))
    fun x => ((starContraction v.1).apply_zero x).trans (point_projection p hp v).symm

theorem starLiftHomotopy_projection v t
    x :
    p (starLiftHomotopy p hp v (t, x)) = starContraction v.1 (t, x) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) (t, x)

def starLift (v : Cover p hp) : C(orderNerveRealization (orderNerveVertexStar P v.1), E) :=
  (starLiftHomotopy p hp v).comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩

theorem starLift_projection v
    x :
    p (starLift p hp v x) = starBaseMap v.1 x :=
  (starLiftHomotopy_projection p hp v 1 x).trans ((starContraction v.1).apply_one x)

end TopologicalOrderCover
end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Simplicial Topology
open scoped Classical
/-! Connectedness of the actual realization reflects combinatorial
connectedness. Components give clopen induced subcomplexes; the argument
works with arbitrarily many vertices and cells. Unverified source. -/

variable {P : Type} [PartialOrder P]

def orderReach (a : P) : Set P :=
  {b | ∃ p, IsPath (orderCx P).src (orderCx P).tgt p a b}

theorem orderNerveRealizationSubcomplex_isClosed A :
    IsClosed (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) := by
  rw [← orderNerveRealizationSubtype_range A]
  exact (orderNerveRealizationSubtype_isClosedEmbedding A).isClosed_range

theorem orderReach_realization_compl (a : P) :
    (orderNerveRealizationSubcomplex P (orderReach a) : Set (orderNerveRealization P))ᶜ =
      orderNerveRealizationSubcomplex P (orderReach a)ᶜ := by
  let A := orderReach a
  have hdisjoint : ∀ x ,
      x ∈ orderNerveRealizationSubcomplex P A →
      x ∈ orderNerveRealizationSubcomplex P Aᶜ → False := by
    intro x hx hy
    obtain ⟨v, hv⟩ := orderNerveRealizationOpenStar_cover P x
    have hzero : orderNerveRealizationCoordinates P x v = 0 := by
      by_cases h : v ∈ A <;> aesop
    change 0 < orderNerveRealizationCoordinates P x v at hv
    grind
  ext x
  constructor
  · exact ((by
    intro x
    obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
    have hm : ∀ i, s.obj 0 ∈ A ↔ s.obj i ∈ A := fun i =>
      by
        let e : (orderCx P).E := ⟨((s.obj 0), (s.obj i)), (leOfHom (s.map (homOfLE (Fin.zero_le i))))⟩
        constructor
        · rintro ⟨p, hp⟩
          have hs : IsPath (orderCx P).src (orderCx P).tgt [(e, true)] (s.obj 0) (s.obj i) := ⟨rfl, rfl⟩
          exact ⟨p ++ [(e, true)], hp.append hs⟩
        · rintro ⟨p, hp⟩
          have hs : IsPath (orderCx P).src (orderCx P).tgt [(e, false)] (s.obj i) (s.obj 0) := ⟨rfl, rfl⟩
          exact ⟨p ++ [(e, false)], hp.append hs⟩
    by_cases h : s.obj 0 ∈ A
    · exact Or.inl (orderNerveRealizationSimplex_supported A s
        (fun i => (hm i).mp h) ⟨z, rfl⟩)
    · exact Or.inr (orderNerveRealizationSimplex_supported Aᶜ s
        (fun i hi => h ((hm i).mpr hi)) ⟨z, rfl⟩) : ∀ x ,
      x ∈ orderNerveRealizationSubcomplex P A ∨
        x ∈ orderNerveRealizationSubcomplex P Aᶜ) x).resolve_left
  aesop

theorem orderCx_isConnected_of_realization [PreconnectedSpace (orderNerveRealization P)] :
    IsConnected (orderCx P) := by
  intro a b
  change P at a b
  let A := orderNerveRealizationSubcomplex P (orderReach a)
  have hall  :=
    (show IsClopen _ from
      ⟨orderNerveRealizationSubcomplex_isClosed _, by
    apply isClosed_compl_iff.mp
    grind [orderReach_realization_compl, orderNerveRealizationSubcomplex_isClosed]⟩).eq_univ ⟨_, (orderNerveRealizationVertex_mem_subcomplex (orderReach a) a).mpr ⟨[], rfl⟩⟩
  exact (orderNerveRealizationVertex_mem_subcomplex _ b).mp (by
    grind : orderNerveRealizationVertex b ∈ (A : Set _))

end FiniteChains.Comb
namespace FiniteChains.PresModel
open Comb CategoryTheory Simplicial
open scoped Classical
/-! The weak topology and exact intersection rule of an arbitrary realized
rose. Every simplex lies in one four-vertex circle or at the common vertex.
There is no finiteness assumption on the set of generators. -/

variable {α : Type}

def roseCopy (a : α) : Rose PUnit.{1} ↪o Rose α where
  toFun
    | .base => .base
    | .mid _ => .mid a
    | .edg _ b => .edg a b
  inj' := by
    intro p q h
    cases p <;> cases q <;> simp_all
  map_rel_iff' := by
    intro p q
    change Rose.le _ _ ↔ Rose.le p q
    cases p <;> cases q <;> simp [Rose.le, RelEmbedding.coe_mk]

def roseCopyRealization (a : α) : C(orderNerveRealization (Rose PUnit),
    orderNerveRealization (Rose α)) :=
  (orderNerveRealizationMap _ (roseCopy a).monotone).hom

def orderRoseBase α : orderNerveRealization (Rose α) :=
  orderNerveRealizationVertex Rose.base

@[simp] theorem roseCopyRealization_base a :
    roseCopyRealization a (orderRoseBase PUnit) = orderRoseBase α :=
  Comb.orderNerveRealizationMap_vertex _ _ Rose.base

theorem roseCopyRealization_injective (a : α) : Function.Injective (roseCopyRealization a) :=
  orderNerveRealizationMap_injective _ _ (roseCopy a).injective

theorem rose_le_base (p : Rose α) (hp : p ≤ .base) : p = .base := by
  cases p <;> aesop

theorem rose_le_mid_has_copy a (p : Rose α) (hp : p ≤ .mid a) :
    ∃ q, roseCopy a q = p := by
  cases p with
  | base => exact hp.elim
  | mid b => exact ⟨.mid PUnit.unit, congrArg Rose.mid hp.symm⟩
  | edg b s => exact hp.elim

theorem rose_le_edg_has_copy a b (p : Rose α)
    (hp : p ≤ .edg a b) : ∃ q, roseCopy a q = p := by
  cases p with
  | base => exact ⟨.base, rfl⟩
  | mid c => exact ⟨.mid PUnit.unit, congrArg Rose.mid hp.symm⟩
  | edg c s =>
      exact ⟨.edg PUnit.unit s, congrArg (fun c => Rose.edg c s) hp.1.symm⟩

theorem roseSimplex_copy_lift 
    (s : (nerve _).obj _) (a : α)
    (hs : ∀ i, ∃ p, roseCopy a p = s.obj i) :
    ∃ t : (nerve _).obj (Opposite.op n),
      (nerveMap (roseCopy a).monotone.functor).app _ t = s := by
  choose p hp using hs
  let t  :=
    (show Monotone p from fun i j hij =>
      (roseCopy a).le_iff_le.mp (by
        rw [hp i, hp j]
        exact leOfHom (s.map (homOfLE hij)))).functor
  exact ⟨t, CategoryTheory.Functor.ext hp⟩

theorem roseSimplex_cases 
    (s : (nerve _).obj _) :
    (∀ i, s.obj i = .base) ∨
      ∃ (a : α) (t : (nerve _).obj (Opposite.op n)),
        (nerveMap (roseCopy a).monotone.functor).app _ t = s := by
  let last  := Fin.last n.len
  have hle i : s.obj i ≤ s.obj last :=
    leOfHom (s.map (homOfLE (Fin.le_last i)))
  cases he : s.obj last with
  | base => simp_all [rose_le_base]
  | mid a =>
      obtain ⟨t, ht⟩ := roseSimplex_copy_lift s a         fun i => rose_le_mid_has_copy a _ (he ▸ hle i) <;> grind
  | edg a b =>
      obtain ⟨t, ht⟩ := roseSimplex_copy_lift s a         fun i => rose_le_edg_has_copy a b _ (he ▸ hle i) <;> grind

theorem constantSimplex_vertex  [PartialOrder P]
    {n} s p
    (hs : ∀ i, s.obj i = p) (z : SimplexCategory.toTop.obj n) :
    orderNerveRealizationSimplex P s z = orderNerveRealizationVertex p := by
  apply orderNerveRealizationCoordinates_injective P
  funext q
  rw [orderNerveRealizationCoordinates_simplex, orderNerveRealizationCoordinates_vertex]
  simp_all [orderNerveAffineSimplex]

theorem orderRoseRealization_cases x :
    x = orderRoseBase α ∨ ∃ a u, roseCopyRealization a u = x := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective _ x
  rcases roseSimplex_cases s with hs | ⟨a, t, ht⟩
  · grind [constantSimplex_vertex, orderRoseBase]
  · right
    refine ⟨a, orderNerveRealizationSimplex _ t z, ?_⟩
    have h := congrArg (fun k => k z)
      (orderNerveRealizationSimplex_natural _ (roseCopy a).monotone t)
    aesop

theorem smallRose_eq_base x
    (hx : ∀ q, q ≠ .base → orderNerveRealizationCoordinates _ x q = 0) :
    x = orderRoseBase PUnit := by
  letI : Fintype (Rose PUnit) := Fintype.ofFinite _
  have hb  := by
    calc
      _ =
          ∑ q : Rose PUnit, _ :=
        (Fintype.sum_eq_single Rose.base hx).symm
      _ = 1 := orderNerveRealizationCoordinates_sum x
  apply orderNerveRealizationCoordinates_injective _
  funext q
  rw [orderRoseBase, orderNerveRealizationCoordinates_vertex]
  all_goals grind

theorem roseCopyRealization_intersection {a b : α} (hab : a ≠ b)
    (x y : orderNerveRealization (Rose PUnit))
    (h : roseCopyRealization a x = roseCopyRealization b y) :
    x = orderRoseBase PUnit ∧ y = orderRoseBase PUnit := by
  have oneSide {a b : α} (hab : a ≠ b) x y
      (h : roseCopyRealization a x = roseCopyRealization b y)  := by
    apply smallRose_eq_base
    intro q hq
    have hc := congrArg (fun z => orderNerveRealizationCoordinates _ z (roseCopy a q)) h
    dsimp  [roseCopyRealization] at hc
    rw [orderNerveRealizationCoordinates_map_injective _
      _ (roseCopy a).injective] at hc
    exact hc.trans (orderNerveRealizationCoordinates_map_outside
      _ _ y _ (by
        rintro ⟨p, hp⟩
        cases q <;> cases p <;> simp_all [roseCopy]))
  grind

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open scoped Classical
/-! The concrete cyclic order of the four vertices in one rose circle.
This fixes the positive generator orientation before passing to realization. -/

def roseFourVertex : Fin 4 → Rose PUnit :=
  ![.base, .edg PUnit.unit false, .mid PUnit.unit, .edg PUnit.unit true]

theorem roseFourVertex_surjective : Function.Surjective roseFourVertex := by
  intro p
  cases p with
  | base => exact ⟨0, rfl⟩
  | mid a => cases a; exact ⟨2, rfl⟩
  | edg a b =>
      cases a
      cases b
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩

def roseFourVertexEquiv : Fin 4 ≃ Rose PUnit :=
  Equiv.ofBijective roseFourVertex ⟨by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [roseFourVertex], roseFourVertex_surjective⟩

@[simp] theorem roseFourVertex_zero : roseFourVertex 0 = Rose.base := rfl

open Comb RelativeAttachment ClassicalGraphModel Topology
open scoped unitInterval
section
/-! A once-traversed four-vertex order circle gives the exact disk-graph
realization of an arbitrary rose. Continuity of the inverse uses the genuine
weak topology, so the generator set may be infinite. -/

variable (α : Type)
    (L : Path (orderRoseBase PUnit) (orderRoseBase PUnit))
    (hsur : Function.Surjective L)
    (hfiber : ∀ s t : I, L s = L t →
      s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0)

def roseDiskLoopMap : C(DiskFamily α (Fin 1 → ℝ),
    orderNerveRealization (Rose α)) where
  toFun d := roseCopyRealization d.1 (L (graphDiskHomeomorph.symm d.2))
  continuous_toFun := continuous_sigma fun a =>
    (roseCopyRealization a).continuous.comp (L.continuous.comp graphDiskHomeomorph.symm.continuous)

def diskRoseToOrderRose : C(ClassicalGraphModel.Rose α, orderNerveRealization (Rose α)) :=
  desc _ _
    (ContinuousMap.const _ (orderRoseBase α)) (roseDiskLoopMap α L) (by
      rintro ⟨a, b⟩
      rcases graphBoundary_cases b with rfl | rfl
      · change orderRoseBase α = roseCopyRealization a
          (L (graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryNeg)))
        simp
      · change orderRoseBase α = roseCopyRealization a
          (L (graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryPos)))
        simp)

@[simp] theorem diskRoseToOrderRose_vertex :
    diskRoseToOrderRose α L (roseVertex α) = orderRoseBase α := rfl

@[simp] theorem diskRoseToOrderRose_cell a d :
    diskRoseToOrderRose α L (cell _ _ ⟨a, d⟩) =
      roseCopyRealization a (L (graphDiskHomeomorph.symm d)) := desc_cell ..

theorem diskRoseToOrderRose_interval a t :
    diskRoseToOrderRose α L
      (cell _ _ ⟨a, graphDiskHomeomorph t⟩) =
      roseCopyRealization a (L t) := by
  simp

theorem freshParameter_ne_endpoints
    (d : {d : DiskFamily α _ // d ∉ Set.range (boundaryFamilyInclusion α _)}) :
    graphDiskHomeomorph.symm d.val.2 ≠ 0 ∧ graphDiskHomeomorph.symm d.val.2 ≠ 1 := by
  constructor
  · intro ht
    apply d.property
    refine ⟨⟨d.val.1, graphBoundaryNeg⟩, ?_⟩
    change Sigma.mk d.val.1 _ = d.val
    cases d with
    | mk d hd =>
      cases d with
      | mk a x =>
        apply _
        rw [← graphDiskHomeomorph_zero, ← ht, Homeomorph.apply_symm_apply]
  · intro ht
    apply d.property
    refine ⟨⟨d.val.1, graphBoundaryPos⟩, ?_⟩
    change Sigma.mk d.val.1 _ = d.val
    cases d with
    | mk d hd =>
      cases d with
      | mk a x =>
        apply _
        rw [← graphDiskHomeomorph_one, ← ht, Homeomorph.apply_symm_apply]

include hfiber in
theorem traversal_eq_base  (h : L t = orderRoseBase PUnit) : t = 0 ∨ t = 1 := by
  rcases hfiber t 0 (h.trans L.source.symm) with ht | ht | ht
  · exact Or.inl ht
  · exact Or.inl ht.1
  · exact Or.inr ht.1

include hfiber in
theorem freshImage_ne_base
    (d : {d : DiskFamily α _ // d ∉ Set.range (boundaryFamilyInclusion α _)}) :
    roseCopyRealization d.val.1 (L (graphDiskHomeomorph.symm d.val.2)) ≠ orderRoseBase α := by
  intro h
  have he  :=
    roseCopyRealization_injective d.val.1 (h.trans (roseCopyRealization_base d.val.1).symm)
  grind [traversal_eq_base, freshParameter_ne_endpoints]

theorem diskRoseToOrderRose_fresh
    d :
    diskRoseToOrderRose α L (Sum.inr d) =
      roseCopyRealization d.val.1 (L (graphDiskHomeomorph.symm d.val.2)) := by
  aesop

def diskRoseOrderHomeomorphOfTraversal :
    ClassicalGraphModel.Rose α ≃ₜ orderNerveRealization (Rose α) := by
  let e := Equiv.ofBijective (diskRoseToOrderRose α L)
    (by
      constructor
      · intro x y h
        cases x with
        | inl x =>
          cases y with
          | inl y => rfl
          | inr y =>
            have hy : diskRoseToOrderRose α L (Sum.inl x) = orderRoseBase α := rfl
            grind [diskRoseToOrderRose_fresh, freshImage_ne_base]
        | inr x =>
          cases y with
          | inl y =>
            have hy : diskRoseToOrderRose α L (Sum.inl y) = orderRoseBase α := rfl
            simp_all [diskRoseToOrderRose_fresh, freshImage_ne_base]
          | inr y =>
            rw [diskRoseToOrderRose_fresh, diskRoseToOrderRose_fresh] at h
            by_cases ha : x.val.1 = y.val.1
            · rw [← ha] at h
              have ht := roseCopyRealization_injective x.val.1 h
              rcases hfiber _ _ ht with ht | ht | ht
              · aesop
              · simp_all [freshParameter_ne_endpoints]
              simp_all [freshParameter_ne_endpoints]
            · have hx := (roseCopyRealization_intersection ha _ _ h).1
              grind [traversal_eq_base, freshParameter_ne_endpoints]
      · intro x
        rcases orderRoseRealization_cases x with rfl | ⟨a, u, rfl⟩
        · grind [diskRoseToOrderRose_vertex]
        · obtain ⟨t, rfl⟩ := hsur u
          exact ⟨_,
            diskRoseToOrderRose_interval α L a t⟩)
  refine { toEquiv := e
           continuous_toFun := (diskRoseToOrderRose α L).continuous
           continuous_invFun := ?_ }
  apply (by
    constructor
    · fun_prop
    · intro hf
      apply (orderNerveRealization_continuous_iff _ ⇑e.symm).mpr
      intro n s
      rcases roseSimplex_cases s with hs | ⟨a, t, ht⟩
      · rw [(funext (fun z => congrArg ⇑e.symm (constantSimplex_vertex s .base hs z)) : ⇑e.symm ∘ _ =
            _)]
        exact continuous_const
      · rw [← (by
          funext z
          have h := congrArg (fun k => k z)
            (orderNerveRealizationSimplex_natural _ (roseCopy a).monotone t)
          aesop : roseCopyRealization a ∘ orderNerveRealizationSimplex _ t =
            orderNerveRealizationSimplex _ s)]
        exact (hf a).comp (orderNerveRealizationSimplex _ t).hom.continuous : Continuous ⇑e.symm ↔ ∀ a, Continuous (⇑e.symm ∘ roseCopyRealization a)).mpr
  intro a
  have hq : IsQuotientMap L := L.continuous.isClosedMap.isQuotientMap L.continuous hsur
  apply hq.continuous_iff.mpr
  have he : (e.symm ∘ roseCopyRealization a) ∘ L =
      fun t => cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩ := by
    funext t
    apply e.injective
    aesop
  rw [he]
  exact (cell_continuous (roseAttaching α) _).comp
    ((continuous_sigmaMk («σ» := fun _ : α => ClosedUnitBall (Fin 1 → ℝ)) (i := a)).comp
      graphDiskHomeomorph.continuous)

theorem diskRoseOrderHomeomorphOfTraversal_interval a t :
    diskRoseOrderHomeomorphOfTraversal α L hsur hfiber
      (cell _ _ ⟨a, graphDiskHomeomorph t⟩) =
      roseCopyRealization a (L t) := diskRoseToOrderRose_interval α L a t

@[simp] theorem diskRoseOrderHomeomorphOfTraversal_vertex :
    diskRoseOrderHomeomorphOfTraversal α L hsur hfiber (roseVertex α) = orderRoseBase α := rfl

end
end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} {G : Type v} [Group G]
  (w : J → List (α × Bool)) (hpos : ∀ j, 0 < (w j).length)
  (gen : α → G) (hrel : ∀ j, wordVal gen (w j) = 1)

/-- Reading the actual midpoint of an actual lifted relator gives its actual signed prefix. -/
theorem presUniversalRelator_midpoint_reading
    p
    k :
    (presCoc w gen hrel).readVertex _
      (presCoverCircleInclusion (P := UOrder _ _) w uOrderEnd (presUniversalEnd_isPosetCover w hpos) p
        (relatorCirclePoint w p.val.2 k CPos.cmid)) =
      (presCoc w gen hrel).readVertex _ p.val.1 *
        (prefixVal w gen p.val.2 k.val *
          if (w p.val.2)[k.val].2 then 1 else (gen (w p.val.2)[k.val].1)⁻¹) := by
  apply presUniversal_midpoint_reading w gen hrel _ p.val.2 k.val _
    (List.getElem?_eq_getElem k.isLt)
  · grind [presCoverCircleInclusion]
  · apply presCoverConeCircleOrderIso_symm_projection
  · exact p.property

/-- The actual collapse in the universal presentation cover preserves actual vertex reading. -/
theorem presUniversalCylinderCollapse_reading
    p :
    (presCoc w gen hrel).readVertex _
      (presCoverCylinderCollapse w uOrderEnd (presUniversalEnd_isPosetCover w hpos) p).val =
        (presCoc w gen hrel).readVertex _ p.val := by
  let f := uOrderEnd  (a := ptBase w)
  let hf := presUniversalEnd_isPosetCover w hpos
  let q := presCoverCylinderCollapse w f hf p
  change (presCoc w gen hrel).readVertex _ q.val = _
  rw [(presCoc w gen hrel).readVertex_of_le _ p.val q.val ((coneAdjCoverBaseEnd_isPosetCover f hf).le_upTransform
      _ (le_cylIn_cylRetr _) p)]
  change (presCoc w gen hrel).readVertex _ p.val *
    (presCoc w gen hrel).val (f p.val) (f q.val) = _
  rw [← coneAdjCoverBaseEnd_spec f p, ← coneAdjCoverBaseEnd_spec f q]
  have hq : coneAdjCoverBaseEnd f q = cylCollapse _ (coneAdjCoverBaseEnd f p) :=
    cylinderCoverCollapse_projection w _ p
  rw [hq]
  change _ *
    roseVal gen _
      (cylRetr _ (coneAdjCoverBaseEnd f p)) = _
  simp

/-- The actual collapsed lifted-relator midpoint has the same signed prefix reading. -/
theorem presUniversalRelator_collapsed_midpoint_reading
    p
    k :
    (presCoc w gen hrel).readVertex _
      (presCoverCylinderCollapse  w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos)
        (presCoverCircleCylinderInclusion  w uOrderEnd
          (presUniversalEnd_isPosetCover w hpos) p
          (relatorCirclePoint w p.val.2 k CPos.cmid))).val =
      (presCoc w gen hrel).readVertex _ p.val.1 *
        (prefixVal w gen p.val.2 k.val *
          if (w p.val.2)[k.val].2 then 1 else (gen (w p.val.2)[k.val].1)⁻¹) := by
  rw [presUniversalCylinderCollapse_reading w hpos gen hrel]
  apply presUniversalRelator_midpoint_reading <;> assumption

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)

/-- The actual lifted-letter midpoint coordinates are exactly the signed prefix coordinates. -/
theorem presUniversalLetter_midpoint_coordinates
    p
    k :
    presUniversalMidpointGroupEquiv ρ w hw hpos
      (presCoverRelatorLetterMidpoint  w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos) p k) =
      ((presGroupCocycle ρ w hw).readVertex _ p.val.1 *
        (prefixVal w (fun i => QuotientGroup.mk (FreeGroup.of i))
          p.val.2 k.val *
          if (w p.val.2)[k.val].2 then 1 else
            (QuotientGroup.mk (FreeGroup.of (w p.val.2)[k.val].1) : PresGroup ρ)⁻¹),
        (w p.val.2)[k.val].1) := by
  apply Prod.ext
  · apply presUniversalRelator_collapsed_midpoint_reading <;> assumption
  · rfl

/-- The selected incidence of an actual midpoint has that midpoint's group coordinates. -/
theorem presUniversalGeneratorGroupEquiv_midpoint
    m :
    presUniversalGeneratorGroupEquiv ρ w hw hpos
      (roseCoverMidpointEdge _ _ m) =
      presUniversalMidpointGroupEquiv ρ w hw hpos m := by
  change presUniversalMidpointGroupEquiv ρ w hw hpos
    ((roseCoverMidpointEdgeEquiv _ _).symm
      ((roseCoverMidpointEdgeEquiv _ _) m)) = _
  simp

/-- The genuine universal relator boundary expressed in actual group coordinates. -/
def presUniversalGroupBoundary :
    (PresGroup ρ × J →₀ ℤ) →ₗ[ℤ] PresGroup ρ × α →₀ ℤ :=
  (presUniversalGeneratorGroupChainEquiv ρ w hw hpos).toLinearMap.comp
    ((presCoverRelatorGeneratorBoundary  w uOrderEnd
      (presUniversalEnd_isPosetCover w hpos)).comp
        (presUniversalRelatorGroupChainEquiv ρ w hw hpos).symm.toLinearMap)

/-- An actual relator boundary column is the sum of its signed prefix group-generator incidences. -/
theorem presUniversalGroupBoundary_actual_column
    p :
    presUniversalGroupBoundary ρ w hw hpos
      (Finsupp.single (presUniversalRelatorGroupEquiv ρ w hw hpos p) 1) =
      ∑ k : Fin (w p.val.2).length,
        (if (w p.val.2)[k.val].2 then 1 else -1) •
          Finsupp.single
            ((presGroupCocycle ρ w hw).readVertex _ p.val.1 *
              (prefixVal w (fun i => QuotientGroup.mk (FreeGroup.of i))
                p.val.2 k.val *
                if (w p.val.2)[k.val].2 then 1 else
                  (QuotientGroup.mk (FreeGroup.of (w p.val.2)[k.val].1) : PresGroup ρ)⁻¹),
              (w p.val.2)[k.val].1) 1 := by
  classical
  simp only [presUniversalGroupBoundary, LinearMap.comp_apply,
    LinearEquiv.coe_coe, presUniversalRelatorGroupChainEquiv,
    Finsupp.domLCongr_symm, Finsupp.domLCongr_single, Equiv.symm_apply_apply]
  rw [presCoverRelatorGeneratorBoundary_single, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, presUniversalGeneratorGroupChainEquiv, Finsupp.domLCongr_single,
    presUniversalGeneratorGroupEquiv_midpoint, presUniversalLetter_midpoint_coordinates]

/-- The actual universal boundary in group-ring cell coordinates. -/
def presUniversalGroupRingBoundary :
    (J →₀ MonoidAlgebra ℤ (PresGroup ρ)) →ₗ[ℤ]
      α →₀ MonoidAlgebra ℤ (PresGroup ρ) :=
  groupCellChainEquiv.toLinearMap.comp
    ((presUniversalGroupBoundary ρ w hw hpos).comp groupCellChainEquiv.symm.toLinearMap)

/-- Actual geometric columns in generator-indexed group-ring coefficients. -/
theorem presUniversalGroupRingBoundary_actual_column
    (p : PresCoverRelator w (uOrderEnd  )) :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single p.val.2 (MonoidAlgebra.single
        ((presGroupCocycle ρ w hw).readVertex _ p.val.1) 1)) =
      ∑ k : Fin (w p.val.2).length,
        (if (w p.val.2)[k.val].2 then 1 else -1) •
          Finsupp.single (w p.val.2)[k.val].1
            (MonoidAlgebra.single
              ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 *
                (QuotientGroup.mk (FreeGroup.mk ((w p.val.2).take k.val)) *
                  if (w p.val.2)[k.val].2 then 1 else
                    (QuotientGroup.mk (FreeGroup.of (w p.val.2)[k.val].1) : PresGroup ρ)⁻¹)) 1) := by
  classical
  rw [← groupCellChainEquiv_single
    _ p.val.2 1]
  change groupCellChainEquiv (presUniversalGroupBoundary ρ w hw hpos
    (groupCellChainEquiv.symm (groupCellChainEquiv
      (Finsupp.single (presUniversalRelatorGroupEquiv ρ w hw hpos p) 1)))) = _
  rw [LinearEquiv.symm_apply_apply, presUniversalGroupBoundary_actual_column, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, groupCellChainEquiv_single, prefixVal, presGroup_wordVal]

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)

/-- The genuine geometric boundary coefficient is the actual translated projected Fox derivative. -/
theorem presUniversalGroupRingBoundary_actual_fox
    (p : PresCoverRelator w (uOrderEnd  )) i :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single p.val.2 (MonoidAlgebra.single
        ((presGroupCocycle ρ w hw).readVertex _ p.val.1) 1)) i =
      MonoidAlgebra.single ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) 1 *
        proj _ (fox i (ρ p.val.2)) := by
  classical
  rw [presUniversalGroupRingBoundary_actual_column, ← hw p.val.2,
    coverFox_translated_prefix_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finsupp.smul_apply]
  by_cases hi : i = (w p.val.2)[k.val].1
  · subst i
    cases hb : (w p.val.2)[k.val].2 <;>
      simp
  simp_all

/-- Every group-translated geometric basis column is the corresponding Fox column. -/
theorem presUniversalGroupRingBoundary_fox_single g j i :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single j (MonoidAlgebra.single g 1)) i =
      MonoidAlgebra.single g 1 * proj _ (fox i (ρ j)) := by
  let p := (presUniversalRelatorGroupEquiv ρ w hw hpos).symm (g, j)
  have he := (presUniversalRelatorGroupEquiv ρ w hw hpos).apply_symm_apply (g, j)
  have hg : (presGroupCocycle ρ w hw).readVertex _ p.val.1 = g :=
    congrArg Prod.fst he
  have hj : p.val.2 = j := congrArg Prod.snd he
  grind [presUniversalGroupRingBoundary_actual_fox]

/-- Actual relator-chain coordinates in the cell-indexed presentation group ring. -/
def presUniversalRelatorRingEquiv :=
  (presUniversalRelatorGroupChainEquiv ρ w hw hpos).trans
    (groupCellChainEquiv )

/-- Actual generator-chain coordinates in the cell-indexed presentation group ring. -/
def presUniversalGeneratorRingEquiv :=
  (presUniversalGeneratorGroupChainEquiv ρ w hw hpos).trans
    (groupCellChainEquiv )

/-- The actual geometric boundary commutes with the proved Fox coordinate equivalences. -/
theorem presUniversalFox_coordinates_commute
    (c : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) →₀ ℤ) :
    presUniversalGeneratorRingEquiv ρ w hw hpos
      (presCoverRelatorGeneratorBoundary (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos) c) =
      coverSecondBoundary (relSub ρ) ρ (presUniversalRelatorRingEquiv ρ w hw hpos c) := by
  simpa  [presUniversalGroupRingBoundary, presUniversalGroupBoundary,
    presUniversalRelatorRingEquiv, presUniversalGeneratorRingEquiv] using (LinearMap.congr_fun (by
      apply Finsupp.lhom_ext
      intro j r
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r s hr hs => simp_all
      | single g n =>
        rw [(by
          simp : MonoidAlgebra.single g n = n • MonoidAlgebra.single g 1), ← Finsupp.smul_single, map_smul, map_smul]
        congr 1
        ext i
        rw [presUniversalGroupRingBoundary_fox_single]
        simp [coverSecondBoundary, coverFoxGradient] : presUniversalGroupRingBoundary ρ w hw hpos =
      (coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ)
    (presUniversalRelatorRingEquiv ρ w hw hpos c))

/-- The genuine universal geometric generator-boundary kernel is the actual Fox kernel. -/
def presUniversalGeneratorFoxKernelEquiv :
    LinearMap.ker (presCoverRelatorGeneratorBoundary 
      w uOrderEnd (presUniversalEnd_isPosetCover w hpos)) ≃ₗ[ℤ]
    LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ) where
  toFun c := ⟨presUniversalRelatorRingEquiv ρ w hw hpos c.val, by
    change coverSecondBoundary _ ρ _ = 0
    rw [← presUniversalFox_coordinates_commute]
    simp⟩
  invFun c := ⟨(presUniversalRelatorRingEquiv ρ w hw hpos).symm c.val, by
    apply (presUniversalGeneratorRingEquiv ρ w hw hpos).injective
    rw [map_zero, presUniversalFox_coordinates_commute, LinearEquiv.apply_symm_apply]
    exact c.property⟩
  left_inv c := Subtype.ext ((presUniversalRelatorRingEquiv ρ w hw hpos).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((presUniversalRelatorRingEquiv ρ w hw hpos).apply_symm_apply c.val)
  map_add' c d := Subtype.ext (map_add _ c.val d.val)
  map_smul' n c := Subtype.ext (map_smul _ n c.val)

/-- Actual strict universal presentation two-cycles have the genuine algebraic Fox kernel coordinates. -/
def presUniversalTwoCycleFoxKernelEquiv :
    LinearMap.ker (Comb.bdry2 (strictOrderCx (UOrder _ (ptBase w)))) ≃ₗ[ℤ]
      LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ) :=
  (presCoverCycleRelatorGeneratorKernelEquiv w uOrderEnd
    _ hpos).trans
      (presUniversalGeneratorFoxKernelEquiv ρ w hw hpos)

end FiniteChains.PresModel
namespace FiniteChains.Comb.TopologicalOrderCover
open CategoryTheory Simplicial Topology
open scoped unitInterval Classical
/-! The continuous closed-star lift takes every reconstructed vertex to
its actual point in the given covering space. This is the overlap datum
needed to glue the local lifts. Unverified source. -/

variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

def starLiftFibre (v : Cover p hp) (w : orderNerveVertexStar P v.1) :
    p ⁻¹' {orderNerveRealizationVertex w.val} :=
  ⟨starLift p hp v _,
    (starLift_projection p hp v _).trans (orderNerveRealizationMap_vertex _ _ w)⟩

theorem starLiftFibre_center (v : Cover p hp) :
    starLiftFibre p hp v (starCenter v.1) = v.2 :=
  Subtype.ext (by
    let c := orderNerveRealizationVertex (starCenter v.1)
    let L  := (starLiftHomotopy p hp v).comp
      ⟨fun t => (t, c), continuous_id.prodMk continuous_const⟩
    exact (hp.const_of_comp L.continuous (by
      intro t t'
      change p (starLiftHomotopy p hp v (t, c)) = p (starLiftHomotopy p hp v (t', c))
      rw [starLiftHomotopy_projection, starLiftHomotopy_projection]
      change starBaseMap v.1 _ =
        starBaseMap v.1 _
      grind [orderNerveRealizationCone_vertex]) 1 0).trans (hp.liftHomotopy_zero _ _ _ c : starLiftHomotopy p hp v (0, c) = point p hp v))

theorem starLiftFibre_transport (v : Cover p hp)
    (w z : orderNerveVertexStar P v.1) (hwz : w ≤ z) :
    hp.monodromy (Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath (show w.val ≤ z.val from hwz)))
      (starLiftFibre p hp v w) = starLiftFibre p hp v z := by
  let γ := orderNerveRealizationEdgePath hwz
  let β : Path (orderNerveRealizationVertex w.val) (orderNerveRealizationVertex z.val) :=
    { toFun := fun t => starBaseMap v.1 _
      continuous_toFun := (starBaseMap v.1).continuous.comp γ.continuous
      source' := by rw [γ.source]; exact orderNerveRealizationMap_vertex _ _ w
      target' := by rw [γ.target]; exact orderNerveRealizationMap_vertex _ _ z }
  rw [← show Path.Homotopic.Quotient.mk β =
    Path.Homotopic.Quotient.mk _
      from Quotient.sound (by
    letI := orderNerveRealization_closedStar_contractible v.1
    apply paths_homotopic_of_range_subset
      (A := (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v.1) :
        Set (orderNerveRealization P))) (by
        exact inferInstanceAs (SimplyConnectedSpace
          _))
    · rintro x ⟨t, rfl⟩
      apply fun P q x => (orderNerveRealizationSubtypeHomeomorph _ x).property
    · exact orderNerveRealizationEdgePath_supported  _ v.1 w.property z.property)]
  let Γ  := (starLift p hp v).comp γ.toContinuousMap
  have h₀  :=
    β.source.trans (starLiftFibre p hp v w).property.symm
  apply Subtype.ext
  change hp.liftPath β _ h₀ 1 =
    starLift p hp v _
  rw [← (by
    apply (hp.eq_liftPath_iff' h₀).mpr
    constructor
    · funext t
      apply starLift_projection
    aesop : Γ = hp.liftPath β (starLiftFibre p hp v w).val h₀)]
  change starLift p hp v _ = _
  simp

def projectedComparable (v w : Cover p hp) (hw : w ≤ v ∨ v ≤ w) :
    orderNerveVertexStar P v.1 :=
  ⟨w.1, hw.elim (fun h => Or.inl ((projection_monotone p hp) h))
    fun h => Or.inr ((projection_monotone p hp) h)⟩

end FiniteChains.Comb.TopologicalOrderCover
namespace FiniteChains.Comb
open CategoryTheory Simplicial Topology
open scoped Classical
section
/-! Covering-space lifts on induced subposets glue from their vertex values.
The gluing uses the realization quotient topology, with no finiteness
assumption on the family. Unverified source. -/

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
  let B  := A j ∩ A k
  let bj : B → A j := fun b => ⟨b.val, b.property.1⟩
  let bk : B → A k := fun b => ⟨b.val, b.property.2⟩
  have hj : Monotone bj := fun _ _ h => h
  have hk : Monotone bk := fun _ _ h => h
  let t := (orderNerveRealizationSubtypeHomeomorph B).symm
    ⟨orderNervePieceMap A j z, (by
    erw [orderNerveRealizationSupported_inter]
    constructor
    · exact (orderNerveRealizationSubtypeHomeomorph _ z).property
    · erw [he]
      exact (orderNerveRealizationSubtypeHomeomorph _ w).property : orderNervePieceMap A j z ∈ orderNerveRealizationSupported S B)⟩
  have ht : orderNerveRealizationMap Subtype.val _ t =
      orderNervePieceMap A j z := congrArg Subtype.val ((orderNerveRealizationSubtypeHomeomorph B).apply_symm_apply _)
  have htj : orderNerveRealizationMap bj hj t = z := by
    apply orderNerveRealizationMap_injective Subtype.val
      _ Subtype.val_injective
    erw [orderNerveRealizationMap_comp]
    exact ht
  have htk : orderNerveRealizationMap bk hk t = w := by
    apply orderNerveRealizationMap_injective Subtype.val
      (fun _ _ h => h) Subtype.val_injective
    erw [orderNerveRealizationMap_comp]
    exact ht.trans he
  obtain ⟨n, s, r, hr⟩ := orderNerveRealizationSimplex_jointly_surjective B t
  let f  := fun a =>
    l j (orderNerveRealizationMap bj hj (orderNerveRealizationSimplex B s a))
  let g  := fun a =>
    l k (orderNerveRealizationMap bk hk (orderNerveRealizationSimplex B s a))
  obtain ⟨a, ha⟩ := orderNerveRealizationVertex_mem_simplex s 0
  have h := congrFun (hp.eq_of_comp_eq ((l j).continuous.comp
    ((orderNerveRealizationMap bj hj).hom.continuous.comp
      (orderNerveRealizationSimplex B s).hom.continuous) : Continuous f) ((l k).continuous.comp
    ((orderNerveRealizationMap bk hk).hom.continuous.comp
      (orderNerveRealizationSimplex B s).hom.continuous) : Continuous g) (by
    funext a
    dsimp 
    erw [hl, hl]
    erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
    rfl) a (((congrArg (fun u  => l j _) ha).trans
        ((congrArg _ (orderNerveRealizationMap_vertex bj hj _)).trans (hv j _))).trans ((congrArg (fun u  => l k _) ha).trans
        ((congrArg _ (orderNerveRealizationMap_vertex bk hk _)).trans (hv k _))).symm)) r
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
  exact (orderNervePieceQuotient_surjective A hc _).choose_spec

def orderNerveCoverLift : C(orderNerveRealization S, E) where
  toFun := coverLiftValue A l hc
  continuous_toFun := by
    apply (orderNervePieceQuotient_isQuotientMap A hc).continuous_iff.mpr
    erw [(by
      funext y
      exact coverLiftValue_piece p hp A F l v hl hv hc y.1 y.2 : coverLiftValue A l hc ∘ orderNervePieceQuotient A =
        _)]
    exact continuous_sigma fun j => (l j).continuous

theorem orderNerveCoverLift_piece j z :
    orderNerveCoverLift p hp A F l v hl hv hc (orderNervePieceMap A j z) = l j z :=
  coverLiftValue_piece p hp A F l v hl hv hc j z

theorem orderNerveCoverLift_projection x :
    p (orderNerveCoverLift p hp A F l v hl hv hc x) = F x := by
  obtain ⟨⟨j, z⟩, rfl⟩ := orderNervePieceQuotient_surjective A hc x
  erw [show _ = orderNervePieceMap A j z from rfl,
    orderNerveCoverLift_piece]
  grind

end
end FiniteChains.Comb
namespace FiniteChains.Comb.TopologicalOrderCover
open CategoryTheory Simplicial Topology
open scoped Classical
/-! The actual continuous comparison from the reconstructed poset cover
to the given covering space, commuting with the projection. Unverified. -/

variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)

def realizedProjection : C(orderNerveRealization (Cover p hp), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap _ _,
    (orderNerveRealizationMap _ (projection_monotone p hp)).hom.continuous⟩

def starProjection v :
    orderNerveVertexStar (Cover p hp) v → orderNerveVertexStar P v.1 :=
  fun w => projectedComparable p hp v w.val w.property

theorem starProjection_monotone v : Monotone (starProjection p hp v) :=
  fun _ _ h => projection_monotone p hp h

def localComparison v :
    C(orderNerveRealization (orderNerveVertexStar (Cover p hp) v), E) :=
  (starLift p hp v).comp
    ⟨orderNerveRealizationMap _ _,
      (orderNerveRealizationMap _
        (starProjection_monotone p hp v)).hom.continuous⟩

theorem localComparison_projection v
    z :
    p (localComparison p hp v z) = realizedProjection p hp
      (orderNervePieceMap _ v z) := by
  erw [starLift_projection]
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem localComparison_vertex (v : Cover p hp)
    (w : orderNerveVertexStar (Cover p hp) v) :
    localComparison p hp v (orderNerveRealizationVertex w) = point p hp w.val := by
  change starLift p hp v _ = _
  erw [orderNerveRealizationMap_vertex]
  let z := projectedComparable p hp v w.val w.property
  exact congrArg Subtype.val (by
    rcases w.property with hwv | hvw
    · have hle : z ≤ starCenter v.1 := (projection_monotone p hp) hwv
      apply (hp.monodromy_bijective
        _).1
      rw [starLiftFibre_transport p hp v z _ hle,
        starLiftFibre_center]
      exact (comparable_transport p hp hwv).symm
    · have hle : starCenter v.1 ≤ z := (projection_monotone p hp) hvw
      have h := starLiftFibre_transport p hp v _ z hle
      rw [starLiftFibre_center] at h
      exact h.symm.trans (comparable_transport p hp hvw) : starLiftFibre p hp v z = w.val.2)

theorem vertexStars_cover_simplices S [PartialOrder S]
    n (s : (nerve S).obj (Opposite.op n)) :
    ∃ v, ∀ i, s.obj i ∈ orderNerveVertexStar S v := by
  refine ⟨s.obj 0, fun i => Or.inr ?_⟩
  exact leOfHom (s.map (homOfLE (Fin.zero_le i)))

def realizationComparison : C(orderNerveRealization (Cover p hp), E) :=
  orderNerveCoverLift p hp _
    _ _ _
    (localComparison_projection p hp) (localComparison_vertex p hp)
    (vertexStars_cover_simplices _)

theorem realizationComparison_projection x :
    p (realizationComparison p hp x) = realizedProjection p hp x :=
  orderNerveCoverLift_projection p hp _ _ _ _ _ _ _ x

theorem realizationComparison_vertex v :
    realizationComparison p hp (orderNerveRealizationVertex v) = point p hp v := by
  let w : orderNerveVertexStar _ v := ⟨v, Or.inl le_rfl⟩
  erw [← (orderNerveRealizationMap_vertex _ _ w : orderNervePieceMap _ v
      _ = orderNerveRealizationVertex v)]
  erw [orderNerveCoverLift_piece]
  grind [localComparison_vertex]

end FiniteChains.Comb.TopologicalOrderCover
section
end
namespace FiniteChains.Davis
open RACG Mirror Comb
open scoped Classical
/-! Exact finite decomposition of a strict three-chain by its actual top cubes. -/
variable {V : Type} [DecidableEq V] {A : CommRel V}

end FiniteChains.Davis

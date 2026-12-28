module

public import RequestProject.Statement
public import RequestProject.NerveDegree
public import RequestProject.MedianGraphMetric
public import RequestProject.PosetCoverUpTransform

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace FiniteChains.Comb.OrdCocycle
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
  (c : OrdCocycle P G) (a : P)

/-- Read an actual universal-cover vertex from its actual path class. -/
def readVertex : UV (orderCx P) a → G :=
  Quotient.lift (fun p : PathFrom (orderCx P) a => c.readPath p.val)
    (fun _ _ h => c.readPath_htpy h)

@[simp] theorem readVertex_mk (p : PathFrom (orderCx P) a) :
    c.readVertex a (UV.mk p) = c.readPath p.val := rfl

@[simp] theorem readVertex_base : c.readVertex a (UV.base (orderCx P) a) = 1 := rfl

/-- The actual vertex reading is equivariant for the actual path-class deck action. -/
theorem readVertex_deck (g : Pi1 (orderCx P) a) (p : UV (orderCx P) a) :
    c.readVertex a (deckV g p) = c.monodromy a g * c.readVertex a p := by
  induction g using Quotient.inductionOn with
  | h g =>
    induction p using Quotient.inductionOn with
    | h p => exact c.readPath_append g.val p.val

/-- Appending an actual oriented edge multiplies the actual vertex reading by its cocycle value. -/
theorem readVertex_extend (e : (orderCx P).E × Bool) (p : UV (orderCx P) a)
    (h : endV p = germSrc (orderCx P).src (orderCx P).tgt e) :
    c.readVertex a (extend e p) = c.readVertex a p * c.readGerm e := by
  induction p using Quotient.inductionOn with
  | h p =>
    change c.readPath _ = c.readPath p.val * c.readGerm e
    rw [extendP_pos h]
    simp

/-- Faithful monodromy makes actual vertex reading injective on each actual endpoint fibre. -/
theorem readVertex_fibre_injective (hc : Function.Injective (c.monodromy a))
    (p q : UV (orderCx P) a) (he : endV p = endV q)
    (hr : c.readVertex a p = c.readVertex a q) : p = q := by
  obtain ⟨g, hg, _⟩ := (isRegular_univProj  ).simply_transitive p q he
  change deckV g p = q at hg
  have hm := c.readVertex_deck a g p
  rw [hg, ← hr] at hm
  rw [(hc ((mul_right_cancel
    (hm.symm.trans (one_mul _).symm)).trans (map_one _).symm)), deckV_one] at hg
  exact hg

/-- Surjective monodromy makes vertex reading surjective on every inhabited actual endpoint fibre. -/
theorem readVertex_fibre_surjective (hc : Function.Surjective (c.monodromy a))
    (p : UV (orderCx P) a) (z : G) :
    ∃ q : UV (orderCx P) a, endV q = endV p ∧ c.readVertex a q = z := by
  obtain ⟨g, hg⟩ := hc (z * (c.readVertex a p)⁻¹)
  refine ⟨deckV g p, endV_deckV g p, ?_⟩
  rw [c.readVertex_deck, hg]
  simp

end FiniteChains.Comb.OrdCocycle
namespace FiniteChains.Comb.OrdCocycle
/-! Flat sections for arbitrary group actions, retaining nonabelian monodromy. -/
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
  {Ω : Type w} [MulAction G Ω] (c : OrdCocycle P G)

def IsFlatSection (s : P → Ω) : Prop :=
  ∀ {a b}, a ≤ b → c.val a b • s b = s a

end FiniteChains.Comb.OrdCocycle
namespace FiniteChains.Comb.OrdCocycle
/-! Comparing arbitrary nonabelian cocycles by their action on a torsor. -/
variable {P : Type u} [Preorder P] {G : Type v} [Group G]

structure ComparisonPoint (G : Type v) where
  val : G

instance : MulAction (G × G) (ComparisonPoint G) where
  smul g x := ⟨g.1 * x.val * g.2⁻¹⟩
  one_smul x := by
    change ⟨_⟩ = x
    simp
  mul_smul g h x := by
    change (⟨(g.1 * h.1) * x.val * (g.2 * h.2)⁻¹⟩ : ComparisonPoint G) =
      ⟨g.1 * (h.1 * x.val * h.2⁻¹) * g.2⁻¹⟩
    group

def comparisonOne : ComparisonPoint G := ⟨1⟩

theorem comparisonOne_fixed_iff (g h : G) :
    (g, h) • (comparisonOne : ComparisonPoint G) = comparisonOne ↔ g = h := by
  change (⟨g * 1 * h⁻¹⟩ : ComparisonPoint G) = ⟨1⟩ ↔ g = h
  rw [ComparisonPoint.mk.injEq, mul_one, mul_inv_eq_one]

def product (c d : OrdCocycle P G) : OrdCocycle P (G × G) where
  val a b := (c.val a b, d.val a b)
  comp hab hbd := Prod.ext (c.comp hab hbd) (d.comp hab hbd)

end FiniteChains.Comb.OrdCocycle
namespace FiniteChains.Comb
open CategoryTheory
open scoped Classical
variable {P : Type u} [Preorder P] {C : Type v} [Groupoid.{w} C]

/-- A choice of arrows from a base object turns a groupoid-valued order functor
into a cocycle. The opposite group makes multiplication follow path order. -/
def orderFunctorCocycle (F : P ⥤ C) (a : P)
    (d : ∀ p : P, F.obj a ⟶ F.obj p) : OrdCocycle P (End (F.obj a))ᵐᵒᵖ where
  val p q := if h : p ≤ q then
    MulOpposite.op (d p ≫ F.map (homOfLE h) ≫ Groupoid.inv (d q)) else 1
  comp {p q r} hpq hqr := by
    simp only [dif_pos hpq, dif_pos hqr, dif_pos (hpq.trans hqr)]
    apply MulOpposite.unop_injective
    have hc : homOfLE _ = homOfLE hpq ≫ homOfLE hqr := rfl
    rw [hc, F.map_comp]
    simp

/-- Combinatorial simple connectivity makes the arrows to all vertices coherent
with every order morphism, in an arbitrary target groupoid. -/
theorem orderFunctor_exists_coherent_arrows (F : P ⥤ C) (a : P)
    (d : ∀ p : P, F.obj a ⟶ F.obj p)
    (hconn : IsConnected (orderCx P)) (hsc : SimplyConnected (orderCx P)) :
    ∃ k : ∀ p : P, F.obj a ⟶ F.obj p,
      ∀ {p q : P} (h : p ⟶ q), k p ≫ F.map h = k q := by
  obtain ⟨k, _, hk⟩ := (orderFunctorCocycle F a d).exists_potential_of_simplyConnected
    hconn hsc a
  refine ⟨fun p => (k p).unop ≫ d p, ?_⟩
  intro p q h
  have h₁ := congrArg MulOpposite.unop (hk (leOfHom h))
  simp  [orderFunctorCocycle, dif_pos (leOfHom h), (Subsingleton.elim _ _ : _ = h)] at h₁
  simpa using (congrArg (fun e  => e ≫ d q) h₁)

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! The actual fiber product of a poset covering along a monotone map. -/
variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]

def PosetCoverPullback (f : P → Q) (g : R → Q) :=
  {x : P × R // f x.1 = g x.2}

instance (f : P → Q) (g : R → Q) : Preorder (PosetCoverPullback f g) :=
  Subtype.preorder _

instance {P Q R : Type u} [PartialOrder P] [Preorder Q] [PartialOrder R]
    (f : P → Q) (g : R → Q) : PartialOrder (PosetCoverPullback f g) :=
  Subtype.partialOrder _

def posetPullbackProjection (f : P → Q) (g : R → Q) (x : PosetCoverPullback f g) : R := x.1.2

def posetPullbackOriginal (f : P → Q) (g : R → Q) (x : PosetCoverPullback f g) : P := x.1.1

omit [Preorder Q] in
theorem posetPullbackProjection_monotone (f : P → Q) (g : R → Q) :
    Monotone (posetPullbackProjection f g) := fun _ _ h => h.2

omit [Preorder Q] in
theorem posetPullbackOriginal_monotone (f : P → Q) (g : R → Q) :
    Monotone (posetPullbackOriginal f g) := fun _ _ h => h.1

/-- No injectivity assumption on the map used to pull back the covering is needed. -/
theorem IsPosetCover.pullback {f : P → Q} (hf : IsPosetCover f)
    (g : R → Q) (hg : Monotone g) : IsPosetCover (posetPullbackProjection f g) := by
  refine ⟨posetPullbackProjection_monotone f g, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨p, hp⟩ := hf.surj (g r)
    exact ⟨⟨(p, r), hp⟩, rfl⟩
  · intro a r h
    obtain ⟨b, hb, huniq⟩ := hf.up a.1.1 _ (a.2 ▸ hg h)
    refine ⟨⟨(b, r), hb.2⟩, ⟨⟨hb.1, h⟩, rfl⟩, ?_⟩
    intro c hc
    apply Subtype.ext
    exact Prod.ext (huniq c.1.1 ⟨hc.1.1, c.2.trans (congrArg g hc.2)⟩) hc.2
  · intro a r h
    obtain ⟨b, hb, huniq⟩ := hf.down a.1.1 _ (a.2 ▸ hg h)
    refine ⟨⟨(b, r), hb.2⟩, ⟨⟨hb.1, h⟩, rfl⟩, ?_⟩
    intro c hc
    apply Subtype.ext
    exact Prod.ext (huniq c.1.1 ⟨hc.1.1, c.2.trans (congrArg g hc.2)⟩) hc.2

end FiniteChains.Comb
namespace FiniteChains.RACG
/-!
# The Cayley graph of a right-angled Coxeter group is a median graph

This file assembles `RequestProject/RACGMedian.lean` into the interface
`FiniteChains.MedianGraph` used by `RequestProject/CubeMedianGraph.lean`, that is, into the
CAT(0) input of the paper in its standard combinatorial form.

* `FiniteChains.RACG.medianGraph` — for a commutation graph without cliques of four vertices
  (equivalently: for a cube complex of dimension at most three) the Cayley graph of the
  right-angled Coxeter group, with the word metric, is a median graph;
* `FiniteChains.RACG.cycles_bound` — consequently every two-cycle of its cellular chain complex
  bounds, which is exactly the vanishing `H₂(V) = 0` used in the generation lemma of the paper.

Together with `RequestProject/MedianSimplyConnected.lean` (the converse implication: the square
complex of a median graph is simply connected with flag links) this makes Gromov's criterion a
theorem for the cube complexes `C(L)` of the paper: the one-skeleton of the universal cover of
`C(L)` is the Cayley graph above.
-/

variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-- An arbitrary linear order on the group, needed only to orient the cells. -/
instance instLinearOrderCayGroup : LinearOrder (CayGroup A) := by
  classical
  exact linearOrderOfSTO (@WellOrderingRel (CayGroup A))

end FiniteChains.RACG
namespace FiniteChains.ASC
open Relation
/-!
# The dual graph of the order complex of a two-dimensional cell poset

`RequestProject/OrderComplexSurface.lean` verifies the *local* closed surface conditions for the
order complex (barycentric subdivision) of a two-dimensional cell poset.  The collapse of
Lemma 3.2 (ii) (`FiniteChains.exists_spine_collapse_of_surface`) needs one more input, a *global*
one: the dual graph of the triangulation — triangles joined when they share an edge — has to be
connected.

The triangles of the order complex are the flags `v < e < f` (a vertex, an edge through it and a
face through that edge), and two flags which differ in exactly one entry share an edge of the
subdivision.  Connectedness of the dual graph therefore follows from two conditions on the cell
poset itself:

* `FiniteChains.ASC.FaceEdges` — two distinct vertices of a face are joined by an edge of that
  face (true for a face with three vertices, which is the case for the triangulated surfaces used
  here); this makes the flags of a *fixed* face connected;
* `FiniteChains.ASC.FacesConnected` — any two faces are joined by a chain of faces in which
  consecutive ones share an edge.

`FiniteChains.ASC.SurfaceRank.dual_connected` combines them.
-/

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

/-! ### Flags -/

omit [Fintype P] [DecidableEq P] in
/-- The ranks of a two-step chain in a two-dimensional cell poset are `0, 1, 2`. -/
theorem SurfaceRank.rk_flag (S : SurfaceRank P) {x y z : P} (hxy : x < y) (hyz : y < z) :
    S.rk x = 0 ∧ S.rk y = 1 ∧ S.rk z = 2 := by
  have h1 := S.rk_lt_of_lt hxy
  have h2 := S.rk_lt_of_lt hyz
  have h3 := S.rk_le_two z
  omega

omit [Fintype P] in
/-- A flag spans a triangle of the order complex. -/
theorem isTri_of_flag {v e f : P} (hve : v < e) (hef : e < f) :
    IsTri (orderComplex P) ({v, e, f} : Finset P) := by
  refine ⟨?_, ?_⟩
  · have  :=
      isChain_triple (Or.inl hve.le) (Or.inl (hve.trans hef).le) (Or.inl hef.le)
    simp_all
  grind

omit [Fintype P] in
/-- **Every triangle of the order complex is a flag.** -/
theorem orderComplex_exists_flag_of_isTri {σ : Finset P}
    (h : IsTri (orderComplex P) σ) :
    ∃ v e f : P, v < e ∧ e < f ∧ σ = ({v, e, f} : Finset P) := by
  obtain ⟨hface, hcard⟩ := h
  have hchain : IsChain (· ≤ ·) (σ : Set P) := (mem_orderComplex).1 hface
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  have hmem : ∀ x ∈ ({a, b, c} : Finset P), x ∈ (({a, b, c} : Finset P) : Set P) := by
    intro x hx; exact_mod_cast hx
  have cmp : ∀ x ∈ ({a, b, c} : Finset P), ∀ y ∈ ({a, b, c} : Finset P), x ≠ y →
      x < y ∨ y < x := by
    intro x hx y hy hxy
    rcases hchain (hmem x hx) (hmem y hy) hxy with h | h
    · exact Or.inl (lt_of_le_of_ne h hxy)
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm hxy))
  have ha : a ∈ ({a, b, c} : Finset P) := by simp
  have hb : b ∈ ({a, b, c} : Finset P) := by simp
  have hc : c ∈ ({a, b, c} : Finset P) := by simp
  have perm : ∀ x y z : P, ({a, b, c} : Finset P) = {x, y, z} →
      x < y → y < z → ∃ v e f : P, v < e ∧ e < f ∧ ({a, b, c} : Finset P) = {v, e, f} :=
    fun x y z hxyz h1 h2 => ⟨x, y, z, h1, h2, hxyz⟩
  rcases cmp a ha b hb hab with h1 | h1 <;> rcases cmp b hb c hc hbc with h2 | h2 <;>
    rcases cmp a ha c hc hac with h3 | h3
  · exact perm a b c rfl h1 h2
  · exact absurd (h1.trans h2) (asymm h3)
  · exact perm a c b (by ext x; simp; tauto) h3 h2
  · exact perm c a b (by ext x; simp; tauto) h3 h1
  · exact perm b a c (by ext x; simp; tauto) h1 h3
  · exact perm b c a (by ext x; simp; tauto) h2 h3
  · exact absurd (h2.trans h1) (asymm h3)
  · exact perm c b a (by ext x; simp; tauto) h2 h1

/-! ### Adjacent flags -/

omit [Fintype P] in
/-- Two flags over the same vertex and face, with different edges, are adjacent. -/
theorem triAdj_edge {v e e' f : P} (hve : v < e) (hef : e < f) (hve' : v < e') (he'f : e' < f)
    (hee' : e ≠ e') :
    TriAdj (orderComplex P) ({v, e, f} : Finset P) ({v, e', f} : Finset P) := by
  grind [isTri_of_flag, TriAdj]

omit [Fintype P] in
/-- Two flags over the same vertex and edge, with different faces, are adjacent. -/
theorem triAdj_face {v e f f' : P} (hve : v < e) (hef : e < f) (hef' : e < f') (hff' : f ≠ f') :
    TriAdj (orderComplex P) ({v, e, f} : Finset P) ({v, e, f'} : Finset P) := by
  grind [isTri_of_flag, TriAdj]

/-! ### The two global conditions -/

/-- Two faces are adjacent when they share an edge. -/
def FaceAdj (S : SurfaceRank P) (f f' : P) : Prop := ∃ e : P, S.rk e = 1 ∧ e < f ∧ e < f'

/-- **The faces of the cell structure are connected through shared edges.** -/
def FacesConnected (S : SurfaceRank P) : Prop :=
  ∀ f f' : P, S.rk f = 2 → S.rk f' = 2 → ReflTransGen (FaceAdj S) f f'

/-- **Two distinct vertices of a face are joined by an edge of that face.**  This holds for a
face with three vertices; it is what makes the flags of a fixed face connected. -/
def FaceEdges (S : SurfaceRank P) : Prop :=
  ∀ v v' f : P, S.rk v = 0 → S.rk v' = 0 → S.rk f = 2 → v < f → v' < f → v ≠ v' →
    ∃ e : P, v < e ∧ v' < e ∧ e < f

namespace SurfaceRank

variable (S : SurfaceRank P)

omit [Fintype P] [DecidableEq P] in
/-- A face of rank two carries a flag. -/
theorem exists_flag_of_rk_two {f : P} (hf : S.rk f = 2) :
    ∃ v e : P, S.rk v = 0 ∧ v < e ∧ e < f := by
  obtain ⟨v, hv, hvf⟩ := S.exists_vertex f hf
  obtain ⟨e, -, -, ⟨hve, hef⟩, -, -⟩ := S.two_edges v f hv hf hvf <;> grind

omit [Fintype P] in
/-- **The flags of a fixed face are connected in the dual graph.** -/
theorem conn_in_face (hfe : FaceEdges S) {f v e v' e' : P} (hf : S.rk f = 2)
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f : e' < f) :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P) ({v', e', f} : Finset P) := by
  by_cases hvv' : v = v'
  · subst hvv'
    by_cases hee' : e = e'
    · subst hee'; exact ReflTransGen.refl
    · exact ReflTransGen.single (triAdj_edge hve hef hv'e' he'f hee')
  · obtain ⟨e'', hve'', hv'e'', he''f⟩ :=
      hfe v v' f hv hv' hf (hve.trans hef) (hv'e'.trans he'f) hvv'
    have s1 : ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P)
        ({v, e'', f} : Finset P) := by
      by_cases h : e = e''
      · subst h; exact ReflTransGen.refl
      · exact ReflTransGen.single (triAdj_edge hve hef hve'' he''f h)
    have s2 : ReflTransGen (TriAdj (orderComplex P)) ({v, e'', f} : Finset P)
        ({v', e'', f} : Finset P) :=
      ReflTransGen.single (by
        grind [isTri_of_flag, TriAdj])
    have s3 : ReflTransGen (TriAdj (orderComplex P)) ({v', e'', f} : Finset P)
        ({v', e', f} : Finset P) := by
      by_cases h : e'' = e'
      · subst h; exact ReflTransGen.refl
      · exact ReflTransGen.single (triAdj_edge hv'e'' he''f hv'e' he'f h)
    exact (s1.trans s2).trans s3

omit [Fintype P] in
/-- Crossing a shared edge: any flag of `f` is connected to any flag of an adjacent face `f'`. -/
theorem conn_face_step (hfe : FaceEdges S) {f f' v e v' e' : P} (hadj : FaceAdj S f f')
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f' : e' < f') :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P) ({v', e', f'} : Finset P) := by
  obtain ⟨d, hd, hdf, hdf'⟩ := hadj
  obtain ⟨w, -, -, hwd, -, -⟩ := S.two_vertices d hd
  have hw : S.rk w = 0 := by have := S.rk_lt_of_lt hwd; omega
  exact ((S.conn_in_face hfe (by have := S.rk_lt_of_lt hdf; have := S.rk_le_two f; omega) hv hve hef hw hwd hdf).trans (by
    all_goals grind [triAdj_face])).trans (S.conn_in_face hfe (by have := S.rk_lt_of_lt hdf'; have := S.rk_le_two f'; omega) hw hwd hdf' hv' hv'e' he'f')

omit [Fintype P] in
/-- Flags over faces joined by a chain of adjacent faces are connected. -/
theorem conn_along_faces (hfe : FaceEdges S) {f f' : P} (hchain : ReflTransGen (FaceAdj S) f f')
    (hf : S.rk f = 2) {v e v' e' : P}
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f' : e' < f') :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P) ({v', e', f'} : Finset P) := by
  have key : ∀ {b : P}, ReflTransGen (FaceAdj S) f b → ∀ x y : P, S.rk x = 0 → x < y → y < b →
      ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P) ({x, y, b} : Finset P) := by
    intro b hb
    induction hb with
    | refl =>
        intro x y hx hxy hyb
        exact S.conn_in_face hfe hf hv hve hef hx hxy hyb
    | @tail c d hfc hcd ih =>
        intro x y hx hxy hyd
        obtain ⟨g, hg, hgc, -⟩ := id hcd
        obtain ⟨w, d', hw, hwd', hd'c⟩ := S.exists_flag_of_rk_two (by
          have := S.rk_lt_of_lt hgc
          have := S.rk_le_two c
          omega : S.rk c = 2)
        exact (ih w d' hw hwd' hd'c).trans
          (S.conn_face_step hfe hcd hw hwd' hd'c hx hxy hyd)
  grind

omit [Fintype P] in
/-- **The dual graph of the order complex is connected.** -/
theorem dual_connected (hfe : FaceEdges S) (hfc : FacesConnected S) :
    ∀ σ σ' : Finset P, IsTri (orderComplex P) σ → IsTri (orderComplex P) σ' →
      ReflTransGen (TriAdj (orderComplex P)) σ σ' := by
  intro σ σ' hσ hσ'
  obtain ⟨v, e, f, hve, hef, rfl⟩ := orderComplex_exists_flag_of_isTri hσ
  obtain ⟨v', e', f', hv'e', he'f', rfl⟩ := orderComplex_exists_flag_of_isTri hσ'
  obtain ⟨hv, -, hf⟩ := S.rk_flag hve hef
  obtain ⟨hv', -, hf'⟩ := S.rk_flag hv'e' he'f'
  exact S.conn_along_faces hfe (hfc f f' hf hf') hf hv hve hef hv' hv'e' he'f'

end SurfaceRank

end FiniteChains.ASC
namespace FiniteChains
open Finset
section
/-!
# Lemma 3.2 (ii) for the explicit model: the three-cubes of `C(L)` collapse away

`RequestProject/Collapse.lean` proves the combinatorial collapse argument of Lemma 3.2 (ii)
in the abstract: if every codimension one face lies in at most two top cells, the adjacency
graph of the top cells is connected, and one top cell has a free face, then all top cells
can be removed by elementary collapses.  `RequestProject/MomentAngleConnected.lean` proves
the connectivity of the adjacency graph for the cube complex `C(L)`.

This file puts the two together for the truncated complex

  `M = C(L) ∖ (open neighbourhood of the corner (1, …, 1))`,

and so proves the statement of the paper in the model at hand: *all three-cells of `M`
disappear under elementary collapses, leaving a two-dimensional spine.*

The cells are those of `RequestProject/MomentAngle.lean`.  The codimension one faces used
by the collapse are of two kinds:

* the squares of `C(L)`, each of which lies in at most two three-cubes as soon as every
  edge of `L` lies in at most two triangles (`FiniteChains.card_cofaces`);
* the cut faces created by the truncation: the corner `(1, …, 1)` lies exactly in the
  cubes `posCube σ` (`σ` a triangle of `L`), and truncating cuts each of them along one
  new triangular face, which therefore belongs to that cube only.  These are the faces
  "meeting the cut surface" at which the paper roots its spanning tree.

The hypotheses on `L` are the two combinatorial properties of a triangulated closed
surface used in the paper: every edge lies in at most two triangles, the dual graph is
connected, and every vertex lies in a triangle.
-/

instance : Fintype CubeCoord :=
  ⟨{CubeCoord.free, CubeCoord.pos, CubeCoord.neg}, fun x => by cases x <;> decide⟩

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The three-cubes of `C(L)`: the top cells of the complex. -/
def topCubes (L : ASC V) : Finset (Cube V) :=
  univ.filter fun f => IsTri L (freeSet f)

open scoped Classical in
@[simp] theorem mem_topCubes {L : ASC V} {f : Cube V} :
    f ∈ topCubes L ↔ IsTri L (freeSet f) := by
  simp [topCubes]

open scoped Classical in
/-- The codimension one faces used in the collapse of `M`, and the three-cubes containing
each of them: a square `g` lies in its cofaces, and the cut face attached to the truncated
corner cube over a triangle `σ` lies in that cube alone. -/
def spineInc (L : ASC V) : Cube V ⊕ Finset V → Finset (Cube V)
  | Sum.inl g => if (freeSet g).card = 2 then cofaces L g else ∅
  | Sum.inr σ => if IsTri L σ then {posCube σ} else ∅

/-- A move keeps a cube among the three-cubes: it exchanges one free coordinate for
another, so the dimension is unchanged. -/
theorem mem_topCubes_of_move {L : ASC V} {f g : Cube V} (h : Move L f g)
    (hf : f ∈ topCubes L) : g ∈ topCubes L := by
  classical
  obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', hagree, -, hgL⟩ := h
  rw [mem_topCubes] at hf ⊢
  refine ⟨hgL, ?_⟩
  rw [(by
    grind [freeSet] : freeSet g = insert c' ((freeSet f).erase c)), Finset.card_insert_of_notMem (by
    simp_all), Finset.card_erase_of_mem (by simpa using hfc), hf.2]

/-- **A move is an adjacency of the collapse**: the two cubes are distinct and share a
square. -/
theorem adj_of_move {L : ASC V} {f g : Cube V} (h : Move L f g)
    (hf : f ∈ topCubes L) (hg : g ∈ topCubes L) :
    Collapse.Adj (spineInc L) f g := by
  classical
  obtain ⟨s, ⟨j, hsj, hfs⟩, ⟨k, hsk, hgs⟩⟩ := h.shares_square
  have hfree : freeSet f = insert j (freeSet s) := by
    rw [hfs, freeSet_update_free]
  have hjs : j ∉ freeSet s := by simpa using hsj
  have hcard : (freeSet s).card = 2 := by
    have := (mem_topCubes.1 hf).2
    grind
  refine ⟨(by
    obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', -, -, -⟩ := h <;> grind), Sum.inl s, ?_, ?_⟩
  · simp  [spineInc, if_pos hcard]
    exact mem_cofaces.2 ⟨j, hsj, by rw [← hfree]; exact (mem_topCubes.1 hf).1, hfs⟩
  · simp  [spineInc, if_pos hcard]
    refine mem_cofaces.2 ⟨k, hsk, ?_, hgs⟩
    have : freeSet g = insert k (freeSet s) := by rw [hgs, freeSet_update_free]
    rw [← this]
    exact (mem_topCubes.1 hg).1

open scoped Classical in
/-- **Lemma 3.2 (ii) in the explicit model.**  For a simplicial complex `L` each of whose
edges lies in at most two triangles, whose dual graph is connected and each of whose
vertices lies in a triangle, all three-cubes of the truncated complex
`M = C(L) ∖ (neighbourhood of the corner)` can be removed by elementary collapses: the
spanning-tree argument of the paper is carried out, and `M` collapses onto a
two-dimensional spine. -/
theorem exists_spine_collapse {L : ASC V}
    (hedge : ∀ e : Finset V, e.card = 2 →
      ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces).card ≤ 2)
    (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' → Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ)
    {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∃ l : List (Cube V), Collapse.IsCollapse (spineInc L) l (topCubes L) := by
  classical
  refine Collapse.exists_isCollapse_of_connected (fun f => by
    classical
    cases f with
    | inl g =>
        by_cases hg : (freeSet g).card = 2
        · simp  [spineInc, if_pos hg]
          rw [card_cofaces]
          grind
        simp_all [spineInc]
    | inr σ =>
        grind [spineInc])
    (by
      classical
      intro f hf g hg
      have hpath  :=
        reflTransGen_move hdual hcover (mem_topCubes.1 hf) (mem_topCubes.1 hg)
      have key : ∀ {a b : Cube V}, Relation.ReflTransGen (Move L) a b → a ∈ topCubes L →
          b ∈ topCubes L ∧ Relation.ReflTransGen
            (fun x y => x ∈ topCubes L ∧ y ∈ topCubes L ∧ Collapse.Adj (spineInc L) x y) a b := by
        intro a b hab ha
        induction hab <;> grind [mem_topCubes_of_move, adj_of_move]
      grind)  ?_ (by
      classical
      refine ⟨Sum.inr σ₀, ?_⟩
      simp_all [Collapse.IsFree, spineInc] : Collapse.HasFreeFace (spineInc L) (topCubes L) (posCube σ₀))
  simp_all

/-! ### The incidence hypothesis from the closed surface condition -/

open scoped Classical in
/-- **The collapse of Lemma 3.2 (ii) for a closed surface `L`.**  This is
`FiniteChains.exists_spine_collapse` with the incidence hypothesis replaced by the closed
surface condition itself. -/
theorem exists_spine_collapse_of_surface {L : ASC V} (hsurf : ASC.EdgeInTwoTriangles L)
    (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' → Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ)
    {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∃ l : List (Cube V), Collapse.IsCollapse (spineInc L) l (topCubes L) :=
  exists_spine_collapse fun e he => by
    classical
    by_cases hef : e ∈ L.faces
    · obtain ⟨v₁, v₂, -, -, -, huniq⟩ := hsurf e hef he
      refine le_trans (Finset.card_le_card (?_ : _ ⊆ ({v₁, v₂} : Finset V))) (by
        simpa only [Finset.card_singleton] using Finset.card_insert_le v₁ {v₂})
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases huniq j ⟨hj.1, hj.2⟩ with rfl | rfl <;> simp
    · have : ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 ?_
        intro j _ hcon
        exact hef (L.down_closed hcon (Finset.subset_insert _ _))
      rw [this]
      simp hdual hcover hσ₀

/-! ### A nonempty instance: the boundary of the tetrahedron -/

end
end FiniteChains
section
/-! Chosen free faces of geometric collapses, retained alongside their chain retractions. -/

namespace FiniteChains.Collapse
variable {T F : Type*} [DecidableEq T] (inc : F → Finset T)

/-- Each pair records the actual free face at the time its top cell is removed. -/
def IsPairCollapse : List (T × F) → Finset T → Prop
  | [], S => S = ∅
  | (t, f) :: lp, S => t ∈ S ∧ IsFree inc S f t ∧ IsPairCollapse lp (S.erase t)

variable {inc}

/-- The actual top cells left after deleting a prefix of recorded cell pairs. -/
def remainingTops : Finset T → List (T × F) → Finset T
  | S, [] => S
  | S, p :: lp => remainingTops (S.erase p.1) lp

theorem mem_remainingTops (S : Finset T) (lp : List (T × F)) (t : T) :
    t ∈ remainingTops S lp ↔ t ∈ S ∧ t ∉ lp.map Prod.fst := by
  induction lp generalizing S with
  | nil => aesop
  | cons p lp ih =>
    grind [remainingTops]

theorem IsPairCollapse.suffix {left right : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc (left ++ right) S) :
    IsPairCollapse inc right (remainingTops S left) := by
  induction left generalizing S with
  | nil => exact h
  | cons p left ih => exact ih h.2.2

theorem IsPairCollapse.top_mem {lp : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc lp S) {p : T × F} (hp : p ∈ lp) : p.1 ∈ S := by
  induction lp generalizing S with
  | nil => trivial
  | cons q lp ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact Finset.mem_of_mem_erase (ih h.2.2 hp)

theorem IsPairCollapse.pair_inc {lp : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc lp S) {p : T × F} (hp : p ∈ lp) : p.1 ∈ inc p.2 := by
  induction lp generalizing S with
  | nil => trivial
  | cons q lp ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · have hm : p.1 ∈ inc p.2 ∩ S := by
        rw [h.2.1]
        simp
      grind
    · exact ih h.2.2 hp

/-- Earlier deleted faces never occur on the boundary of any later top cell. -/
theorem IsPairCollapse.prefix_faces_avoid_suffix_tops {left right : List (T × F)}
    {S : Finset T} (h : IsPairCollapse inc (left ++ right) S)
    {p r : T × F} (hp : p ∈ left) (hr : r ∈ right) : r.1 ∉ inc p.2 := by
  induction left generalizing S with
  | nil => trivial
  | cons a left ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · intro hi
      have hs := h.2.2.top_mem (List.mem_append.mpr (Or.inr hr))
      have hm := Finset.mem_inter.mpr ⟨hi, Finset.mem_of_mem_erase hs⟩
      rw [h.2.1] at hm
      grind
    · exact ih h.2.2 hp

theorem IsPairCollapse.covers {lp : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc lp S) {t : T} (ht : t ∈ S) : ∃ f, (t, f) ∈ lp := by
  induction lp generalizing S with
  | nil => simp_all [IsPairCollapse]
  | cons p lp ih =>
    by_cases hp : t = p.1
    · exact ⟨p.2, by simp [hp]⟩
    · obtain ⟨f, hf⟩ := ih h.2.2 (Finset.mem_erase.2 ⟨hp, ht⟩)
      exact ⟨f, .tail _ hf⟩

end FiniteChains.Collapse

namespace FiniteChains
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The free faces of a collapse can be recorded so that each positive corner cube is removed
through its cut facet. -/
theorem exists_cut_pairCollapse {L : ASC V} {l : List (Cube V)} {S : Finset (Cube V)}
    (hS : S ⊆ topCubes L) (h : Collapse.IsCollapse (spineInc L) l S) :
    ∃ lp : List (Cube V × (Cube V ⊕ Finset V)), Collapse.IsPairCollapse (spineInc L) lp S ∧
      ∀ p ∈ lp, p.1 = posCube (freeSet p.1) → p.2 = Sum.inr (freeSet p.1) := by
  classical
  induction l generalizing S with
  | nil => exact ⟨[], h, by simp⟩
  | cons t l ih =>
    obtain ⟨ht, ⟨f, hf⟩, hr⟩ := h
    obtain ⟨lp, hp, hc⟩ := ih ((S.erase_subset t).trans hS) hr
    by_cases h' : t = posCube (freeSet t)
    · refine ⟨(t, .inr (freeSet t)) :: lp, ⟨ht, ?_, hp⟩, List.forall_mem_cons.2 ⟨fun _ => rfl, hc⟩⟩
      change spineInc L (Sum.inr (freeSet t)) ∩ S = {t}
      rw [spineInc, ite_eq_left (mem_topCubes.mp (hS ht)), ← h']
      exact Finset.singleton_inter_of_mem ht
    · exact ⟨(t, f) :: lp, ⟨ht, hf, hp⟩, List.forall_mem_cons.2 ⟨fun h => (h' h).elim, hc⟩⟩

end FiniteChains

end
namespace FiniteChains.Nerve
/-! Relative generation in a specified degree needs intersection fillings only
one degree lower, and does not require augmented acyclicity of disconnected pieces. -/
variable {P : Type u} [Preorder P]

/-- All homogeneous increasing cycles of list length `n` supported on `U` bound. -/
def FillsDegreeIn (U : P → Prop) (n : ℕ) : Prop :=
  ∀ z ∈ IncOn U, lengthProjection n z = z → bdry z = 0 →
    ∃ y ∈ IncOn U, bdry y = z

/-- Homogeneous cycles of list length `n` are generated by cycles on `Base`,
modulo genuine full-nerve boundaries supported on `U`. -/
def GeneratesDegreeIn (U Base : P → Prop) (n : ℕ) : Prop :=
  ∀ z ∈ IncOn U, lengthProjection n z = z → bdry z = 0 →
    ∃ c ∈ IncOn Base, ∃ y ∈ IncOn U, bdry c = 0 ∧ z = c + bdry y

theorem generatesDegreeIn_of_acyclicRelIn {U Base : P → Prop} {n : ℕ}
    (h : AcyclicRelIn U Base) : GeneratesDegreeIn U Base n := by
  intro z hz _ hc
  aesop

theorem generatesDegreeIn_of_fillsDegreeIn {U Base : P → Prop} {n : ℕ}
    (h : FillsDegreeIn U n) : GeneratesDegreeIn U Base n := by
  intro z hz hd hc
  obtain ⟨y, hy, hdy⟩ := h z hz hd hc
  exact ⟨0, AddSubgroup.zero_mem _, y, hy, by simp, by grind⟩

theorem generatesDegreeIn_union_of_unmixed {A B U Base : P → Prop} {n : ℕ}
    (hU : ∀ p, U p ↔ (A p ∨ B p))
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hA : GeneratesDegreeIn A Base (n + 1))
    (hB : GeneratesDegreeIn B Base (n + 1))
    (hJ : FillsDegreeIn (fun p => A p ∧ B p) n) :
    GeneratesDegreeIn U Base (n + 1) := by
  intro z hz hdeg hcyc
  obtain ⟨a₀, ha₀, b₀, hb₀, hsplit⟩ := exists_split_of_unmixed hmix hz
  let a := lengthProjection (n + 1) a₀
  let b := lengthProjection (n + 1) b₀
  have ha : a ∈ IncOn A := lengthProjection_mem_incOn _ ha₀
  have hb : b ∈ IncOn B := lengthProjection_mem_incOn _ hb₀
  have had : lengthProjection (n + 1) a = a := lengthProjection_idempotent _ _
  have hbd : lengthProjection (n + 1) b = b := lengthProjection_idempotent _ _
  have hab : z = a + b := by
    rw [← hdeg, hsplit, map_add]
  have hda : bdry a ∈ IncOn A := bdry_mem_incOn ha
  have hdb : bdry b ∈ IncOn B := bdry_mem_incOn hb
  have hsum : bdry a + bdry b = 0 := by rw [← map_add, ← hab]; exact hcyc
  have hdaB : bdry a ∈ IncOn B := by
    have h : bdry a = -bdry b := by linear_combination (norm := abel) hsum
    rw [h]
    exact AddSubgroup.neg_mem _ hdb
  have htJ : bdry a ∈ IncOn (fun p => A p ∧ B p) := by
    rw [← incOn_inf]
    exact ⟨hda, hdaB⟩
  have hdad : lengthProjection n (bdry a) = bdry a := by
    rw [lengthProjection_bdry, had]
  obtain ⟨u₀, hu₀, hdu₀⟩ := hJ (bdry a) htJ hdad (by simp [bdry_bdry])
  let t := lengthProjection (n + 1) u₀
  have ht : t ∈ IncOn (fun p => A p ∧ B p) := lengthProjection_mem_incOn _ hu₀
  have htd : lengthProjection (n + 1) t = t := lengthProjection_idempotent _ _
  have hdt : bdry t = bdry a := by
    dsimp only [t]
    rw [← lengthProjection_bdry, hdu₀, hdad]
  have htA : t ∈ IncOn A := incOn_mono (fun _ h => h.1) ht
  have htB : t ∈ IncOn B := incOn_mono (fun _ h => h.2) ht
  obtain ⟨c₁, hc₁, y₁, hy₁, hdc₁, he₁⟩ := hA (a - t)
    (AddSubgroup.sub_mem _ ha htA) (by rw [map_sub, had, htd])
    (by rw [map_sub, hdt, sub_self])
  obtain ⟨c₂, hc₂, y₂, hy₂, hdc₂, he₂⟩ := hB (b + t)
    (AddSubgroup.add_mem _ hb htB) (by rw [map_add, hbd, htd]) (by
      rw [map_add, hdt]
      linear_combination (norm := abel) hsum)
  refine ⟨c₁ + c₂, AddSubgroup.add_mem _ hc₁ hc₂, y₁ + y₂,
    AddSubgroup.add_mem _ ?_ ?_, ?_, ?_⟩
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inl hr)) hy₁
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inr hr)) hy₂
  · rw [map_add, hdc₁, hdc₂, add_zero]
  · have h : (a - t) + (b + t) = a + b := by abel
    rw [he₁, he₂] at h
    rw [hab, ← h, map_add]
    abel

/-! Compose positive-degree generation while retaining finite homogeneous fillings. -/
theorem generatesDegreeIn_trans {U B C : P → Prop} {n : ℕ}
    (hBU : ∀ p, B p → U p) (hUB : GeneratesDegreeIn U B (n + 1))
    (hBC : GeneratesDegreeIn B C (n + 1)) : GeneratesDegreeIn U C (n + 1) := by
  intro z hz hd hcyc
  obtain ⟨c, hc, y, hy, hdc, he⟩ := hUB z hz hd hcyc
  let c' := lengthProjection (n + 1) c
  let y' := lengthProjection (n + 2) y
  have hc' : c' ∈ IncOn B := lengthProjection_mem_incOn _ hc
  have hdc' : bdry c' = 0 := by
    rw [← lengthProjection_bdry, hdc, map_zero]
  have he' : z = c' + bdry y' := by
    rw [← hd, he, map_add, lengthProjection_bdry]
  obtain ⟨d, hdC, w, hw, hdd, hec⟩ :=
    hBC c' hc' (lengthProjection_idempotent _ _) hdc'
  refine ⟨d, hdC, y' + w, AddSubgroup.add_mem _ (lengthProjection_mem_incOn _ hy)
    (incOn_mono hBU hw), hdd, ?_⟩
  rw [he', hec, map_add]
  abel

/-! Relative chains, whose boundary need only lie in the intersection. -/
/-- Ambient generation and one-degree-lower fillings in the other piece give
actual relative fillings in the first piece. The input is not assumed to be a cycle. -/
theorem relative_filling_intersection_of_ambient {A B U : P → Prop} {n : ℕ}
    (hAU : ∀ p, A p → U p) (hBU : ∀ p, B p → U p)
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hgen : GeneratesDegreeIn U B (n + 1)) (hfill : FillsDegreeIn B n)
    (z : Ch P) (hz : z ∈ IncOn A) (hd : lengthProjection (n + 1) z = z)
    (hdz : bdry z ∈ IncOn B) :
    ∃ t ∈ IncOn (fun p => A p ∧ B p), lengthProjection (n + 1) t = t ∧
      bdry t = bdry z ∧ ∃ y ∈ IncOn A, lengthProjection (n + 2) y = y ∧
        z = t + bdry y := by
  have hdd : lengthProjection n (bdry z) = bdry z := by
    rw [lengthProjection_bdry, hd]
  obtain ⟨v₀, hv₀, hdv₀⟩ := hfill (bdry z) hdz hdd (bdry_bdry z)
  let v := lengthProjection (n + 1) v₀
  have hv : v ∈ IncOn B := lengthProjection_mem_incOn _ hv₀
  have hvd : lengthProjection (n + 1) v = v := lengthProjection_idempotent _ _
  have hdv : bdry v = bdry z := by
    rw [← lengthProjection_bdry, hdv₀, hdd]
  obtain ⟨c, hc, y, hy, _, he⟩ := hgen (z - v)
    (AddSubgroup.sub_mem _ (incOn_mono hAU hz) (incOn_mono hBU hv))
    (by rw [map_sub, hd, hvd]) (by rw [map_sub, hdv, sub_self])
  obtain ⟨a, ha, b, hb, hyab⟩ := exists_split_of_unmixed hmix hy
  let t₀ := z - bdry a
  have htA : t₀ ∈ IncOn A := AddSubgroup.sub_mem _ hz (bdry_mem_incOn ha)
  have htB : t₀ ∈ IncOn B := by
    have ht : t₀ = v + c + bdry b := by
      rw [hyab, map_add] at he
      dsimp only [t₀]
      linear_combination (norm := abel) he
    rw [ht]
    exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ hv hc) (bdry_mem_incOn hb)
  have htJ : t₀ ∈ IncOn (fun p => A p ∧ B p) := by
    rw [← incOn_inf]
    exact ⟨htA, htB⟩
  have hdt : bdry t₀ = bdry z := by simp only [t₀, map_sub, bdry_bdry, sub_zero]
  have he₀ : z = t₀ + bdry a := by dsimp only [t₀]; abel
  refine ⟨lengthProjection (n + 1) t₀, lengthProjection_mem_incOn _ htJ,
    lengthProjection_idempotent _ _, ?_, lengthProjection (n + 2) a,
    lengthProjection_mem_incOn _ ha, lengthProjection_idempotent _ _, ?_⟩
  · rw [← lengthProjection_bdry, hdt, hdd]
  · have h := congrArg (lengthProjection (n + 1)) he₀
    rw [hd, map_add, lengthProjection_bdry] at h
    exact h

end FiniteChains.Nerve
namespace FiniteChains.Nerve
/-! Homogeneous positive-degree fillings transfer from an actual induced subposet. -/
variable {P Q : Type u}

theorem lengthProjection_cmap (f : P → Q) (n : ℕ) (c : Ch P) :
    lengthProjection n (cmap f c) = cmap f (lengthProjection n c) := by
  classical
  refine ext_apply
    (F := (lengthProjection n).comp _)
    (G := (cmap f).comp _) ?_ c
  aesop

variable [Preorder P]

theorem fillsDegreeIn_of_subtype {A : P → Prop} {n : ℕ} (hne : ∃ p, A p)
    (hfill : ∀ c ∈ Inc {p : P // A p}, lengthProjection n c = c → bdry c = 0 →
      ∃ y ∈ Inc {p : P // A p}, bdry y = c) : FillsDegreeIn A n := by
  intro c hc hd hcyc
  obtain ⟨c', hc', he⟩ := exists_preimage_of_mem_incOn A hc
  obtain ⟨y, hy, hdy⟩ := hfill c' hc' (by
    apply cmap_val_injective A hne
    rw [← lengthProjection_cmap, he, hd]) (by
    apply cmap_val_injective A hne
    rw [cmap_bdry, he, hcyc, map_zero])
  exact ⟨cmap Subtype.val y, cmap_val_mem_incOn A hy, by rw [← cmap_bdry, hdy, he]⟩

theorem fillsDegreeIn_congr {A B : P → Prop} {n : ℕ}
    (he : ∀ p, A p ↔ B p) (h : FillsDegreeIn A n) : FillsDegreeIn B n := by
  rwa [funext fun p => propext (he p).symm]

end FiniteChains.Nerve
namespace FiniteChains.Nerve
/-! Reflection of actual fillings under deletion of an acyclic attaching piece. -/
variable {P : Type u} [Preorder P]

/-- A homogeneous chain in `B` that bounds in `U` already bounds in `B`. -/
def ReflectsBoundsIn (U B : P → Prop) (n : ℕ) : Prop :=
  ∀ c ∈ IncOn B, lengthProjection n c = c →
    (∃ y ∈ IncOn U, bdry y = c) → ∃ y ∈ IncOn B, bdry y = c

theorem reflectsBoundsIn_trans {U B C : P → Prop} {n : ℕ}
    (hCB : ∀ p, C p → B p) (hUB : ReflectsBoundsIn U B n)
    (hBC : ReflectsBoundsIn B C n) : ReflectsBoundsIn U C n := fun c hc hd hbound => hBC c hc hd (hUB c (incOn_mono hCB hc) hd hbound)

end FiniteChains.Nerve
namespace FiniteChains.Nerve
/-! Both chain comparisons for a genuine monotone upper retraction. -/
variable {P Q : Type u} [Preorder P]

theorem reflectsBoundsIn_of_retraction {U B : P → Prop}
    (hBU : ∀ p, B p → U p) (ρ : {p : P // U p} → {p : P // U p})
    (hmono : Monotone ρ) (hbase : ∀ p, B (ρ p).1)
    (hfix : ∀ p : {p : P // U p}, B p.1 → ρ p = p) (n : ℕ) :
    ReflectsBoundsIn U B n := by
  classical
  let r : P → P := fun p => if h : U p then (ρ ⟨p, h⟩).1 else p
  have hr p : r p.1 = (ρ p).1 := by grind
  have hrfix p (hp : B p) : r p = p := by
    grind
  rintro c hc _ ⟨y, hy, hdy⟩
  refine ⟨cmap r y, (by
    obtain ⟨y', hy', rfl⟩ := exists_preimage_of_mem_incOn U hy
    rw [cmap_comp, (funext hr : (r ∘ Subtype.val) =
        _)]
    exact cmap_mem_incOn_of_maps
      (f := Subtype.val ∘ ρ) (fun _ _ h => hmono h) hbase hy'), ?_⟩
  rw [← cmap_bdry, hdy]
  simpa using (by
    refine AddSubgroup.closure_induction 
      ?_ ?_ ?_ ?_ hc
    · rintro z ⟨l, hl, rfl⟩
      rw [cmap_of]
      congr 1
      exact List.map_congr_left (fun p hp => hrfix p (hl.2 p hp))
    all_goals simp_all : cmap r c = cmap id c)

/-- Pushing a cycle up to the retract changes it by a finite prism boundary. -/
theorem acyclicRelIn_of_upper_retraction {U B : P → Prop} (hne : ∃ p : P, U p)
    (ρ : {p : P // U p} → {p : P // U p}) (hmono : Monotone ρ)
    (hle : ∀ p, p ≤ ρ p) (hbase : ∀ p, B (ρ p).1) : AcyclicRelIn U B := by
  intro c hc hcyc
  obtain ⟨c', hc', rfl⟩ := exists_preimage_of_mem_incOn U hc
  have hcyc' : bdry c' = 0 := by
    apply cmap_val_injective U hne
    rw [cmap_bdry, hcyc, map_zero]
  have hp := bdry_prism_add_prism_bdry id ρ c'
  rw [hcyc', map_zero, add_zero, cmap_id] at hp
  refine ⟨cmap Subtype.val (cmap ρ c'), ?_, -_,
    AddSubgroup.neg_mem _ (cmap_val_mem_incOn U (prism_mem_inc monotone_id hmono hle hc')), ?_, ?_⟩
  · rw [cmap_comp]
    exact cmap_mem_incOn_of_maps
      (f := Subtype.val ∘ ρ) (fun _ _ h => hmono h) hbase hc'
  · rw [← cmap_bdry, ← cmap_bdry, hcyc', map_zero, map_zero]
  · rw [map_neg, ← cmap_bdry, hp, map_sub]
    abel

end FiniteChains.Nerve
namespace FiniteChains.Nerve
section
/-! Simultaneous deletion of an arbitrary family of maximal cells uses only finite supports. -/
variable {P : Type u} [PartialOrder P]
  {C T : P → Prop} (hTC : ∀ p, T p → C p)
  (hmax : ∀ p, T p → ∀ x, C x → p ≤ x → x = p)
  {n : ℕ}
  (hlink₁ : ∀ v, T v → FillsDegreeIn (fun p => C p ∧ p < v) n)
  (hlink₂ : ∀ v, T v → FillsDegreeIn (fun p => C p ∧ p < v) (n + 1))

include hTC hmax hlink₁ hlink₂ in
theorem maximalFamily_finite (S : Finset P) (hS : ∀ v ∈ S, T v) :
    GeneratesDegreeIn (fun p => (C p ∧ ¬ T p) ∨ p ∈ S)
      (fun p => C p ∧ ¬ T p) (n + 1) ∧
    ReflectsBoundsIn (fun p => (C p ∧ ¬ T p) ∨ p ∈ S)
      (fun p => C p ∧ ¬ T p) (n + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      constructor
      · intro c hc _ hd
        have hb : c ∈ IncOn (fun p => C p ∧ ¬ T p) := by simpa using hc
        exact ⟨c, hb, 0, AddSubgroup.zero_mem _, hd, by simp⟩
      · intro c _ _ hb
        simpa using hb
  | @insert v S hvS ih =>
      have hvT : T v := hS v (Finset.mem_insert_self _ _)
      have hvC : C v := hTC v hvT
      have hS' : ∀ p ∈ S, T p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hprev := ih hS'
      let Prev := fun p => (C p ∧ ¬ T p) ∨ p ∈ S
      let U := fun p => (C p ∧ ¬ T p) ∨ p ∈ insert v S
      let D := fun p => C p ∧ p ≤ v
      have hUC (p : P) (hp : U p) : C p := by
        rcases hp with hp | hp
        · exact hp.1
        · exact hTC p (hS p hp)
      have hprev_of_ne (p : P) (hp : U p) (hne : p ≠ v) : Prev p := by
        rcases hp with hp | hp
        · exact Or.inl hp
        · exact Or.inr ((Finset.mem_insert.mp hp).resolve_left hne)
      have hbelow (p : P) (hpC : C p) (hpv : p < v) : ¬ T p := by
        intro hpT
        exact hpv.ne (hmax p hpT v hvC hpv.le).symm
      have hinter (p : P) : (Prev p ∧ D p) ↔ C p ∧ p < v := by
        constructor
        · rintro ⟨hp, hpC, hpv⟩
          refine ⟨hpC, lt_of_le_of_ne hpv ?_⟩
          intro he
          subst p
          exact hp.elim (fun h => h.2 hvT) hvS
        · rintro ⟨hpC, hpv⟩
          exact ⟨Or.inl ⟨hpC, hbelow p hpC hpv⟩, hpC, hpv.le⟩
      have hunion (p : P) : U p ↔ Prev p ∨ D p := by
        constructor
        · intro hp
          by_cases he : p = v
          · exact Or.inr ⟨he ▸ hvC, he.le⟩
          · exact Or.inl (hprev_of_ne p hp he)
        · rintro (hp | hp)
          · exact hp.elim Or.inl (fun h => Or.inr (Finset.mem_insert_of_mem h))
          · by_cases he : p = v
            · exact Or.inr (Finset.mem_insert.mpr (Or.inl he))
            · exact Or.inl ⟨hp.1, hbelow p hp.1 (lt_of_le_of_ne hp.2 he)⟩
      have hmix : ∀ p r : P, p ≤ r → U p → U r →
          (Prev p ∧ Prev r) ∨ (D p ∧ D r) := by
        intro p r hpr hp hr
        by_cases he : r = v
        · exact Or.inr ⟨⟨hUC p hp, he ▸ hpr⟩, hUC r hr, he.le⟩
        · refine Or.inl ⟨hprev_of_ne p hp ?_, hprev_of_ne r hr he⟩
          intro hpv
          exact he (hmax v hvT r (hUC r hr) (hpv ▸ hpr))
      have hcone : AcyclicIn D := by
        let b : {p : P // D p} := ⟨v, hvC, le_refl _⟩
        apply acyclicIn_of_subtype D ⟨v, hvC, le_refl _⟩
        intro c hc hd
        exact exists_bdry_eq_of_cycle id b monotone_id (fun _ => le_refl _)
          (fun p => p.2.2) hc hd
      constructor
      · exact generatesDegreeIn_union_of_unmixed hunion hmix hprev.1
          (generatesDegreeIn_of_acyclicRelIn (acyclicRelIn_of_acyclicIn hcone))
          (fillsDegreeIn_congr (fun p => (hinter p).symm) (hlink₁ v hvT))
      · exact reflectsBoundsIn_trans (fun _ hp => Or.inl hp)
          (by
            intro c hc hd hbound
            obtain ⟨y, hy, hdy⟩ := hbound
            obtain ⟨a₀, ha₀, b₀, hb₀, hsplit⟩ := exists_split_of_unmixed hmix hy
            let a := lengthProjection ((n + 1) + 1) a₀
            let b := lengthProjection ((n + 1) + 1) b₀
            have ha : a ∈ IncOn (fun x => C x ∧ ¬T x ∨ x ∈ S) := lengthProjection_mem_incOn _ ha₀
            have hb : b ∈ IncOn D := lengthProjection_mem_incOn _ hb₀
            have hsum : bdry a + bdry b = c := by
              rw [← map_add, ← map_add, ← hsplit, ← lengthProjection_bdry, hdy, hd]
            have hdbA : bdry b ∈ IncOn (fun x => C x ∧ ¬T x ∨ x ∈ S) := by
              have he : bdry b = c - bdry a := by rw [← hsum]; abel
              rw [he]
              exact AddSubgroup.sub_mem _ hc (bdry_mem_incOn ha)
            have hdbJ : bdry b ∈ IncOn (fun p => (fun x => C x ∧ ¬T x ∨ x ∈ S) p ∧ D p) := by
              rw [← incOn_inf]
              exact ⟨hdbA, bdry_mem_incOn hb⟩
            have hdbd : lengthProjection (n + 1) (bdry b) = bdry b := by
              rw [lengthProjection_bdry]
              exact congrArg bdry (lengthProjection_idempotent _ _)
            obtain ⟨z, hz, hdz⟩ := (fillsDegreeIn_congr (fun p => Iff.symm (hinter p)) (hlink₂ v hvT)) (bdry b) hdbJ hdbd (by simp [bdry_bdry])
            refine ⟨a + z, AddSubgroup.add_mem _ ha (incOn_mono (fun _ h => h.1) hz), ?_⟩
            rw [map_add, hdz, hsum]) hprev.2

theorem exists_finite_maximal_support (c : Ch P) (hc : c ∈ IncOn C) :
    ∃ S : Finset P, (∀ v ∈ S, T v) ∧ c ∈ IncOn (fun p => (C p ∧ ¬ T p) ∨ p ∈ S) := by
  classical
  let S := (c.support.biUnion (fun l => l.toFinset)).filter T
  refine ⟨S, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  rw [mem_incOn_iff]
  intro l hl
  obtain ⟨hchain, hsupp⟩ := (mem_incOn_iff c).mp hc l hl
  refine ⟨hchain, ?_⟩
  intro p hp
  by_cases hpT : T p
  · exact Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hp⟩, hpT⟩)
  grind

include hTC hmax hlink₁ hlink₂ in
/-- Both homology comparisons hold for the whole maximal family. The family,
ambient complex, and cover are not required to be finite. -/
theorem maximalFamily_homology :
    GeneratesDegreeIn C (fun p => C p ∧ ¬ T p) (n + 1) ∧
      ReflectsBoundsIn C (fun p => C p ∧ ¬ T p) (n + 1) := by
  constructor
  · intro c hc hd hcyc
    obtain ⟨S, hS, hcS⟩ := exists_finite_maximal_support (T := T) c hc
    obtain ⟨d, hdB, y, hy, hdd, he⟩ :=
      (maximalFamily_finite hTC hmax hlink₁ hlink₂ S hS).1 c hcS hd hcyc
    refine ⟨d, hdB, y, incOn_mono ?_ hy, hdd, he⟩
    grind
  · rintro c hc hd ⟨y, hy, hdy⟩
    obtain ⟨S, hS, hyS⟩ := exists_finite_maximal_support  y hy
    exact (maximalFamily_finite hTC hmax hlink₁ hlink₂ S hS).2 c hc hd ⟨y, hyS, hdy⟩

end
/-! Actual fillings transferred by a lower order homotopy. -/
variable {P Q : Type u} [Preorder P] [Preorder Q]

theorem filling_of_lower_composite (r : P → Q) (s : Q → P)
    (hr : Monotone r) (hs : Monotone s) (hle : ∀ p, s (r p) ≤ p) (n : ℕ)
    (hfill : ∀ c ∈ Inc Q, lengthProjection n c = c → bdry c = 0 →
      ∃ y ∈ Inc Q, bdry y = c)
    (c : Ch P) (hc : c ∈ Inc P) (hd : lengthProjection n c = c)
    (hcyc : bdry c = 0) : ∃ y ∈ Inc P, bdry y = c := by
  obtain ⟨b, hb, hdb⟩ := hfill (cmap r c) (cmap_mem_inc_of_monotone hr hc)
    (by rw [lengthProjection_cmap, hd]) (by rw [← cmap_bdry, hcyc, map_zero])
  have hp := bdry_prism_add_prism_bdry (s ∘ r) id c
  rw [hcyc, map_zero, add_zero, cmap_id] at hp
  refine ⟨cmap s b + prism (s ∘ r) id c,
    AddSubgroup.add_mem _ (cmap_mem_inc_of_monotone hs hb)
      (prism_mem_inc (hs.comp hr) monotone_id hle hc), ?_⟩
  rw [map_add, ← cmap_bdry, hdb, hp, cmap_comp]
  abel

/-! A concrete upper order homotopy reflects fillings along its projection. -/
/-- A filling of the projected cycle pulls back along the section; the prism
corrects it to a filling of the original cycle. -/
theorem boundary_reflection_of_upper_section (r : P → Q) (s : Q → P)
    (hr : Monotone r) (hs : Monotone s) (hle : ∀ p, p ≤ s (r p))
    (c : Ch P) (hc : c ∈ Inc P) (hcyc : bdry c = 0)
    (hbound : ∃ y ∈ Inc Q, bdry y = cmap r c) :
    ∃ y ∈ Inc P, bdry y = c := by
  obtain ⟨y, hy, hdy⟩ := hbound
  have hp := bdry_prism_add_prism_bdry id (s ∘ r) c
  rw [hcyc, map_zero, add_zero, cmap_id] at hp
  refine ⟨_,
    AddSubgroup.sub_mem _ (cmap_mem_inc_of_monotone hs hy)
      (prism_mem_inc monotone_id (hs.comp hr) hle hc), ?_⟩
  rw [map_sub, ← cmap_bdry, hdy, cmap_comp, hp]
  abel

end FiniteChains.Nerve
namespace FiniteChains.Comb
/-! Deleting the whole inverse image of a free face preserves finite chain homology. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The retraction is lifted in each sheet, so the full free-face fiber can be
deleted simultaneously even for an infinite or disconnected covering. -/
theorem cover_freeFace_homology {f : P → Q} (hf : IsPosetCover f)
    {C : Q → Prop} {s t : Q} (ht : C t) (hst : s ≤ t) (hne : t ≠ s)
    (hunique : ∀ x, C x → s ≤ x → x ≠ s → x = t) :
    Nerve.AcyclicRelIn (fun p => C (f p)) (fun p => C (f p) ∧ f p ≠ s) ∧
      ∀ n, Nerve.ReflectsBoundsIn (fun p => C (f p)) (fun p => C (f p) ∧ f p ≠ s) n := by
  obtain ⟨r, hr, hir, hav, hfix⟩ := (by
    classical
    let r : {x : Q // C x} → {x : Q // C x} :=
      fun x => if x.1 = s then ⟨t, ht⟩ else x
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      by_cases hx : x.1 = s
      · by_cases hy : y.1 = s
        · grind
        · have hyt  := hunique y.1 y.2 (hx ▸ hxy) hy
          grind
      · by_cases hy : y.1 = s
        · have hxs : x.1 ≤ s := hy ▸ hxy
          change _ ≤ (r y).1
          grind
        grind
    · intro x
      by_cases hx : x.1 = s <;> aesop
    all_goals grind : ∃ r : {x : Q // C x} → {x : Q // C x}, Monotone r ∧
      (∀ x, x ≤ r x) ∧ (∀ x, (r x).1 ≠ s) ∧ (∀ x, x.1 ≠ s → r x = x))
  let hfc := IsPosetCover.restriction f {x | C x} hf
  let ρ := hfc.upTransform r hir
  have hρ  := hfc.upTransform_monotone r hr hir
  have hbase : ∀ p, C (f (ρ p).1) ∧ f (ρ p).1 ≠ s := by
    intro p
    refine ⟨(ρ p).2, ?_⟩
    have hp := congrArg Subtype.val (hfc.upTransform_spec r hir p).2
    change f _ = _ at hp
    grind
  exact ⟨Nerve.acyclicRelIn_of_upper_retraction (by
    obtain ⟨p, hp⟩ := hf.surj t <;> grind) ρ hρ (hfc.le_upTransform r hir) hbase,
    fun n => Nerve.reflectsBoundsIn_of_retraction (fun _ h => h.1) ρ hρ hbase (by
    intro p hp
    apply hfc.upTransform_fixed r hir p
    exact hfix _ hp.2) n⟩

end FiniteChains.Comb

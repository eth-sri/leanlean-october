module

public import RequestProject.PosetCoverUpTransform
public import RequestProject.CombPi2

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb
/-!
# Collapsing a spanning tree does not change `π₂`

`RequestProject/TreeCover.lean` builds, for a spanning tree `T` of a two-complex `K`, the
cover `treeCover T N` of `K` attached to a normal subgroup `N` of the free group on the
non-tree edges, and `RequestProject/TreeCoverAcyclic.lean` compares its chain complex with
that of the cover of the *collapsed* presentation complex `⟨E ∖ T | r⟩`.

Condition (1) of Theorem A, however, speaks of `π₂` in the homotopy-theoretic model
`FiniteChains.Comb.uCover` of the universal cover, the one built out of homotopy classes of
edge paths (`RequestProject/CombUniversalCover.lean`).  This file identifies the two:

* `FiniteChains.Comb.SpanningTree.uvQ` — the element of `π₁(K) = ⟨E ∖ T | r⟩` spelled by a
  vertex of the homotopy-theoretic universal cover (a homotopy class of edge paths);
* `FiniteChains.Comb.SpanningTree.treeUnivHom` — the resulting cellular map from the
  homotopy-theoretic universal cover of `K` to the algebraic one, `treeCover T ⟪r⟫`; it is
  bijective on vertices, edges and two-cells;
* `FiniteChains.Comb.SpanningTree.mem_pi2_iff_bdry2_univCover` — **a two-chain of the
  homotopy-theoretic universal cover of `K` is a cycle exactly when the corresponding chain of
  the universal cover of the collapsed presentation complex is**.  In other words, collapsing
  a spanning tree does not change `π₂`: the tree edges carry no homology, so deleting their
  coordinates does not enlarge the kernel of `∂₂`.

The last statement is what turns the topological form of condition (1) of Theorem A into the
algebraic one used in Section 2 of the paper.
-/

/-! ### Cancelling a common prefix and suffix from a homotopy -/

/-- A homotopy between two paths conjugated by a fixed prefix and suffix comes from a homotopy
between the paths themselves. -/
theorem htpy_of_congr_append {X : Complex2.{u}} {a b c d : X.V}
    {r s p q : List (X.E × Bool)}
    (hr : IsPath X.src X.tgt r c a) (hs : IsPath X.src X.tgt s b d)
    (hp : IsPath X.src X.tgt p a b) (hq : IsPath X.src X.tgt q a b)
    (h : Htpy X c d (r ++ p ++ s) (r ++ q ++ s)) : Htpy X a b p q := by
  have key : ∀ l : List (X.E × Bool), IsPath X.src X.tgt l a b →
      Htpy X a b (revPath r ++ (r ++ l ++ s) ++ revPath s) l := by
    intro l hl
    have hss  := hs.append (isPath_revPath hs)
    rw [(by
      simp : _ ++ revPath s
        = (revPath r ++ r) ++ (l ++ (s ++ revPath s)))]
    refine (Htpy.append_congr ((isPath_revPath hr).append hr) (hl.append hss) (htpy_revPath_append hr) (Htpy.refl _)).trans ?_
    simpa using (Htpy.append_congr hl hss (Htpy.refl _) (htpy_append_revPath hs))
  exact ((key p hp).symm.trans (h.congr_append (isPath_revPath hr) (isPath_revPath hs))).trans (key q hq)

namespace SpanningTree

variable {K : Complex2.{u}} (T : SpanningTree K)
variable [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F]

/-- The relator subgroup of the collapsed presentation. -/
abbrev relTree : Subgroup (FreeGroup (NonTree T)) := relSub (treeRel T)

/-- The universal cover of `K`, in the algebraic model: the cover attached to the relator
subgroup of the collapsed presentation. -/
abbrev treeUniv : Complex2.{u} :=
  treeCover T (relTree T) (rel_mem_relSub (treeRel T))

/-! ### The element of `π₁(K)` spelled by a vertex of the homotopy-theoretic cover -/

variable {T}

/-- The element of `π₁(K) = ⟨E ∖ T | r⟩` spelled by a homotopy class of edge paths. -/
def uvQ {x₀ : K.V} : UV K x₀ → CovQ T (relTree T) :=
  Quotient.lift (fun p : PathFrom K x₀ => wordQ T (relTree T) p.1)
    (fun _ _ h => wordClass_htpy T h)

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
@[simp] theorem uvQ_mk {x₀ : K.V} (p : PathFrom K x₀) :
    uvQ (T := T) (UV.mk p) = wordQ T (relTree T) p.1 := rfl

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
theorem uvQ_extend {x₀ : K.V} {c : UV K x₀} {eb : K.E × Bool}
    (h : endV c = germSrc K.src K.tgt eb) :
    uvQ (T := T) (Comb.extend eb c) = uvQ (T := T) c * germQ T (relTree T) eb := by
  induction c using UV.ind with
  | h p =>
      rw [extend_mk, uvQ_mk, extendP_pos h, uvQ_mk, wordQ_append, wordQ_cons, wordQ_nil, mul_one]

/-! ### The two-chain map is injective: `uvQ` separates classes with the same endpoint -/

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
theorem uvQ_conjPath {x₀ b : K.V} {l : List (K.E × Bool)} (hl : IsPath K.src K.tgt l x₀ b) :
    pi1ToPres T (loopOf T hl) = wordQ T (relTree T) l := by
  show wordClass T (conjPath T l x₀ b) = _
  rw [conjPath, wordClass_append, wordClass_append]
  have h₁ : wordClass T (T.treePath x₀) = 1 := by
    show QuotientGroup.mk _ = 1
    simp
  have h₂ : wordClass T (revPath (T.treePath b)) = 1 := by
    show QuotientGroup.mk _ = 1
    rw [pathWord_revPath]
    simp
  aesop

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
/-- **Two homotopy classes of paths with the same endpoint spelling the same element of
`π₁(K)` are equal.**  This is the injectivity half of the computation of `π₁`. -/
theorem uvQ_injective {x₀ : K.V} {c d : UV K x₀} (hq : uvQ (T := T) c = uvQ (T := T) d)
    (he : endV c = endV d) : c = d := by
  induction c using UV.ind with
  | h p =>
    induction d using UV.ind with
    | h q =>
      have hpe : endpt K x₀ p.1 = endpt K x₀ q.1 := he
      have hp  := p.2
      have hq' : IsPath K.src K.tgt q.1 x₀ (endpt K x₀ p.1) := by
        grind
      refine Quotient.sound ?_
      exact htpy_of_congr_append (T.treePath_isPath x₀)
        (isPath_revPath (T.treePath_isPath _)) hp hq' (Quotient.exact (by
        refine (pi1EquivPres T).injective ?_
        show pi1ToPres T (loopOf T hp) = pi1ToPres T (loopOf T hq')
        simp_all [uvQ_conjPath]))

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
/-- **Every element of `π₁(K)` is spelled by a path to every vertex.** -/
theorem exists_uvQ (x₀ : K.V) (g : CovQ T (relTree T)) (a : K.V) :
    ∃ c : UV K x₀, uvQ (T := T) c = g ∧ endV c = a := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective  g
  obtain ⟨L, hL, hLw⟩ := exists_loop_spelling T w
  set l : _ := revPath (T.treePath x₀) ++ L ++ T.treePath a with hldef
  have hl : IsPath K.src K.tgt l x₀ a :=
    ((isPath_revPath (T.treePath_isPath x₀)).append hL).append (T.treePath_isPath a)
  have hend  := endpt_eq_of_isPath hl
  refine ⟨UV.mk ⟨l, by grind⟩, ?_, ?_⟩
  · show wordQ T _ l = _
    rw [wordQ_append, wordQ_append]
    have hrev : wordQ T (relTree T) (revPath (T.treePath x₀)) = 1 := by
      show QuotientGroup.mk _ = 1
      rw [pathWord_revPath]
      simp
    aesop
  aesop

/-! ### The cellular map to the algebraic model -/

variable (T)

/-- The map of edges: the edge `(c, e)` of the homotopy-theoretic cover goes to the edge
`(uvQ c, e)` of the algebraic one. -/
def uvEdge {x₀ : K.V} (E : UE K x₀) : (treeUniv T).E := (uvQ (T := T) E.1.1, E.1.2)

/-- The map of two-cells. -/
def uvFace {x₀ : K.V} (F : UF K x₀) : (treeUniv T).F := (uvQ (T := T) F.1.1, F.1.2)

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
/-- **The lifts of an edge path in the two models agree.** -/
theorem map_uLiftPath_tree {x₀ : K.V} : ∀ (L : List (K.E × Bool)) (c : UV K x₀) (w : K.V),
    IsPath K.src K.tgt L (endV c) w →
      (uLiftPath L c).map (fun Eb => (uvEdge T Eb.1, Eb.2))
        = liftK T (relTree T) L (uvQ (T := T) c) := by
  intro L
  induction L with
  | nil => simp
  | cons eb t ih =>
      intro c w hL
      obtain ⟨e, b⟩ := eb
      cases b with
      | true =>
          have hc  := hL.1
          rw [uLiftPath_cons hc, List.map_cons, ih _ w (by
            rw [endV_extend hc]; exact hL.2), uvQ_extend hc]
          congr 1
      | false =>
          have hc  := hL.1
          rw [uLiftPath_cons hc, List.map_cons, liftK_cons,
            ih _ w (by
            rw [endV_extend hc]; exact hL.2), uvQ_extend hc]
          congr 1
          show ((uvQ  (Comb.extend (e, false) c), e), false)
            = _
          grind [uvQ_extend, SpanningTree.liftGerm]

/-- **The homotopy-theoretic universal cover of `K` is the algebraic one.** -/
def treeUnivHom (x₀ : K.V) : Hom (uCover K x₀) (treeUniv T) where
  onV c := (uvQ (T := T) c, endV c)
  onE := uvEdge T
  onF := uvFace T
  src_onE E := by
    show covSrc T _ (_, E.1.2) = (uvQ  E.1.1, endV E.1.1)
    grind [covSrc]
  tgt_onE E := by
    show _
      = (uvQ  (Comb.extend (E.1.2, true) E.1.1), endV (Comb.extend (E.1.2, true) E.1.1))
    rw [uvQ_extend  E.2, endV_extend  E.2]
    rfl
  base_onF F := by
    show (uvQ  F.1.1, K.base F.1.2) = (uvQ  F.1.1, endV F.1.1)
    grind
  att_onF F := by
    have hatt : IsPath K.src K.tgt (K.att F.1.2) (endV F.1.1) (K.base F.1.2) := by
      rw [F.2]; exact K.att_isLoop F.1.2
    show liftK T _ (K.att F.1.2) (uvQ  F.1.1)
      = (uLiftPath _ F.1.1).map (fun Eb => (uvEdge T Eb.1, Eb.2))
    grind [map_uLiftPath_tree]

/-! ### The map is bijective -/

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
theorem uvFace_injective {x₀ : K.V} : Function.Injective (uvFace T (x₀ := x₀)) := by
  rintro ⟨⟨c, f⟩, hc⟩ ⟨⟨d, f'⟩, hd⟩ hEq
  have h1 : uvQ  c = uvQ  d := congrArg Prod.fst hEq
  have h2 : f = f' := congrArg Prod.snd hEq
  grind [uvQ_injective]

/-! ### `π₂` is the same in the two models -/

omit [Fintype (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
/-- **A two-chain of the homotopy-theoretic universal cover of `K` is a cycle exactly when the
corresponding two-chain of the universal cover of the collapsed presentation complex is.**
Collapsing a spanning tree does not change `π₂`. -/
theorem mem_pi2_iff_bdry2_univCover {x₀ : K.V} (u : (uCover K x₀).F →₀ ℤ) :
    u ∈ Pi2 K x₀ ↔
      bdry2 (univCover (treeRel T)) (chain2 (treeUnivHom T x₀) u) = 0 := by
  classical
  have hkey : bdry2 (univCover _) (chain2 (treeUnivHom T x₀) u)
      = piE T _ (chain1 (treeUnivHom T x₀) (bdry2 _ u)) := by
    rw [← bdry2_chain2 _ u]
    exact (piE_bdry2  (N := relTree T) (hN := _)
      _).symm
  constructor
  · simp_all [Pi2]
  · intro hu
    show bdry2 _ u = 0
    set z := chain1 _ _ with hz
    have hzero : z = 0 :=
      treeChain_eq_zero  (N := relTree T) (hN := _)
        (support_isTree_of_piE_eq_zero  (N := relTree T) (by grind)) (by
      rw [hz, ← bdry2_chain2 _ u]
      exact bdry1_bdry2 _)
    have hinj : Function.Injective (chain1 (treeUnivHom T x₀)) :=
      Finsupp.mapDomain_injective (by
        rintro ⟨⟨c, e⟩, hc⟩ ⟨⟨d, e'⟩, hd⟩ hEq
        have h1 : uvQ  c = uvQ  d := congrArg Prod.fst hEq
        have h2 : e = e' := congrArg Prod.snd hEq
        grind [uvQ_injective])
    aesop

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
/-- Every two-chain of the universal cover of the collapsed presentation complex comes from a
two-chain of the homotopy-theoretic universal cover of `K`. -/
theorem chain2_treeUnivHom_surjective {x₀ : K.V} :
    Function.Surjective (chain2 (treeUnivHom T x₀)) := by
  classical
  intro v
  obtain ⟨u, hu⟩ := Finsupp.mapDomain_surjective (M := ℤ) (by
    rintro ⟨g, f⟩
    obtain ⟨c, hc, hend⟩ := exists_uvQ x₀ g _
    exact ⟨⟨(c, f), hend⟩, by aesop⟩ : Function.Surjective (uvFace T (x₀ := x₀))) v <;> aesop

end SpanningTree
end FiniteChains.Comb
namespace FiniteChains.Comb.SpanningTree
section
/-!
# Extending a spanning tree along a subcomplex inclusion

Condition (1) of Theorem A speaks of a chain `K = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of two-complexes, whereas
Section 2 of the paper works with presentation complexes.  `RequestProject/SpanningTree.lean`
and `RequestProject/TreePresentation.lean` collapse a *single* complex to a presentation; to do
the same to a whole chain one has to collapse the stages *compatibly*, that is, to extend a
spanning tree of a subcomplex to a spanning tree of the ambient complex.  This file does that
and reads off the resulting inclusion of presentations.

* `FiniteChains.Comb.SpanningTree.exists_extension` — **a spanning tree of a subcomplex extends
  to a spanning tree of the ambient connected complex**, with the same root and meeting the
  subcomplex exactly in the given tree.  Only injectivity on vertices and edges is used; no
  finiteness.
* `FiniteChains.Comb.SpanningTree.nonTreeIncl` — the induced injection of generators
  `E(X) ∖ T ↪ E(Y) ∖ T'`;
* `FiniteChains.Comb.SpanningTree.pathWord_mapPath` and
  `FiniteChains.Comb.SpanningTree.treeRel_onF` — the words spelled by an edge path and the
  relators of the two-cells are transported by that injection, so the two collapsed
  presentations form an inclusion of presentations
  `⟨E(X) ∖ T | r⟩ ⊂ ⟨E(Y) ∖ T' | r'⟩` in the sense used by `FiniteChains.PresChain`.

The extension is built exactly as in `FiniteChains.Comb.SpanningTree.exists_of_isConnected`, but
with the distance to the *image of `X`* in place of the distance to the root: a vertex outside
the image gets as tree edge the first edge of a shortest path towards the image, and its height
is defined by recursion along that edge, while a vertex `h a` of the image keeps the tree edge
and the height it has in `X`.  A tree edge of `Y` at a vertex outside the image cannot be an
edge of `X`, because both endpoints of such an edge lie in the image; this is what makes the
new tree meet `X` exactly in `T`.
-/

variable {X Y : Complex2.{u}}

/-! ### Distance to the image of a subcomplex -/

section Extension

/-- The lengths of the edge paths from `a` to the image of `X`. -/
def imReach (h : Hom X Y) (a : Y.V) : Set ℕ :=
  {n | ∃ p : List (Y.E × Bool), p.length = n ∧ ∃ x : X.V, IsPath Y.src Y.tgt p a (h.onV x)}

/-- The distance from a vertex of `Y` to the image of `X`. -/
def imDist (h : Hom X Y) (a : Y.V) : ℕ := sInf (imReach h a)

variable (h : Hom X Y) (hconn : IsConnected Y) (x₀ : X.V)

include hconn x₀ in
theorem imDist_mem (a : Y.V) : imDist h a ∈ imReach h a :=
  Nat.sInf_mem (by
    obtain ⟨p, hp⟩ := hconn a _
    exact ⟨p.length, p, rfl, x₀, hp⟩)

theorem imDist_le {a : Y.V} {p : List (Y.E × Bool)} {x : X.V}
    (hp : IsPath Y.src Y.tgt p a (h.onV x)) : imDist h a ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, x, hp⟩

theorem imDist_image (x : X.V) : imDist h (h.onV x) = 0 :=
  Nat.le_zero.1 (imDist_le h (p := [])  rfl)

include hconn x₀ in
theorem exists_pre {a : Y.V} (hz : imDist h a = 0) : ∃ x : X.V, a = h.onV x := by
  obtain ⟨p, hlen, x, hp⟩ := imDist_mem h hconn x₀ a <;> simp_all

/-- A choice of preimage of a vertex at distance zero from the image. -/
def imPre {a : Y.V} (hz : imDist h a = 0) : X.V :=
  Classical.choose (exists_pre h hconn x₀ hz)

theorem imPre_spec {a : Y.V} (hz : imDist h a = 0) :
    a = h.onV (imPre h hconn x₀ hz) :=
  Classical.choose_spec (exists_pre h hconn x₀ hz)

include hconn x₀ in
/-- A vertex not in the image has a neighbour one step closer to the image. -/
theorem imDist_step {a : Y.V} (ha : imDist h a ≠ 0) :
    ∃ g : Y.E × Bool, germSrc Y.src Y.tgt g = a ∧
      imDist h (germTgt Y.src Y.tgt g) + 1 = imDist h a := by
  obtain ⟨p, hlen, x, hp⟩ := imDist_mem h hconn x₀ a
  obtain ⟨g, q, rfl⟩ : ∃ (g : Y.E × Bool) (q : _), p = g :: q := by
    cases p <;> grind
  obtain ⟨hgs, hq⟩ := hp
  refine ⟨g, hgs.symm, ?_⟩
  have h1  := imDist_le h hq
  have h2 : imDist h a ≤ imDist h (germTgt Y.src Y.tgt g) + 1 := by
    obtain ⟨q', hlen', x', hq'⟩ := imDist_mem h hconn x₀ (germTgt Y.src Y.tgt g)
    have hpath : IsPath Y.src Y.tgt (g :: q') a _ := ⟨hgs, hq'⟩
    have := imDist_le h hpath
    grind
  grind

/-- The edge towards the image chosen at a vertex outside the image. -/
def upChoice {a : Y.V} (ha : imDist h a ≠ 0) : Y.E × Bool :=
  Classical.choose (imDist_step h hconn x₀ ha)

theorem upChoice_src {a : Y.V} (ha : imDist h a ≠ 0) :
    germSrc Y.src Y.tgt (upChoice h hconn x₀ ha) = a :=
  (Classical.choose_spec (imDist_step h hconn x₀ ha)).1

/-! ### The extended height and the extended tree edges -/

variable (T : SpanningTree X)

/-- The height function of the extended tree: the old height on the image, and one more than
the height of the next vertex towards the image elsewhere. -/
def extHt (a : Y.V) : ℕ :=
  if hz : imDist h a = 0 then T.ht (imPre h hconn x₀ hz)
  else extHt (germTgt Y.src Y.tgt (upChoice h hconn x₀ hz)) + 1
  termination_by imDist h a
  decreasing_by
    have := (show imDist h (germTgt Y.src Y.tgt (upChoice h hconn x₀ hz)) + 1 = imDist h a from (Classical.choose_spec (imDist_step h hconn x₀ hz)).2)
    omega

theorem extHt_of_zero {a : Y.V} (hz : imDist h a = 0) :
    extHt h hconn x₀ T a = T.ht (imPre h hconn x₀ hz) := by
  simp_all [extHt]

theorem extHt_of_ne {a : Y.V} (hz : imDist h a ≠ 0) :
    extHt h hconn x₀ T a =
      extHt h hconn x₀ T (germTgt Y.src Y.tgt (upChoice h hconn x₀ hz)) + 1 := by
  grind [extHt]

include hconn x₀ in
theorem extHt_image (hV : Function.Injective h.onV) (x : X.V) :
    extHt h hconn x₀ T (h.onV x) = T.ht x := by
  grind [imDist_image, imPre_spec, extHt]

theorem imPre_ne_root {a : Y.V} (ha : a ≠ h.onV T.root) (hz : imDist h a = 0) :
    imPre h hconn x₀ hz ≠ T.root := fun hr =>
  ha ((imPre_spec h hconn x₀ hz).trans (congrArg h.onV hr))

/-- The tree edge of the extended tree. -/
def extUp (a : Y.V) (ha : a ≠ h.onV T.root) : Y.E × Bool :=
  if hz : imDist h a = 0 then
    (h.onE (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).1,
      (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).2)
  else upChoice h hconn x₀ hz

theorem extUp_of_zero {a : Y.V} (ha : a ≠ h.onV T.root) (hz : imDist h a = 0) :
    extUp h hconn x₀ T a ha =
      (h.onE (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).1,
        (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).2) := by
  simp_all [extUp]

theorem extUp_of_ne {a : Y.V} (ha : a ≠ h.onV T.root) (hz : imDist h a ≠ 0) :
    extUp h hconn x₀ T a ha = upChoice h hconn x₀ hz := by
  simp_all [extUp]

/-- The extension of a spanning tree of a subcomplex to the ambient complex. -/
def extend (hV : Function.Injective h.onV) : SpanningTree Y where
  root := h.onV T.root
  ht := extHt h hconn x₀ T
  isTree := fun e => ∃ (a : Y.V) (ha : a ≠ h.onV T.root), (extUp h hconn x₀ T a ha).1 = e
  up := extUp h hconn x₀ T
  ht_root := by rw [extHt_image h hconn x₀ T hV, T.ht_root]
  ht_eq_zero := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extHt_of_zero h hconn x₀ T hz] at ha
      exact (imPre_spec h hconn x₀ hz).trans (congrArg h.onV (T.ht_eq_zero _ ha))
    simp_all [extHt_of_ne]
  up_src := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extUp_of_zero h hconn x₀ T ha hz, germSrc_onE h, T.up_src]
      grind [imPre]
    grind [extUp_of_ne, upChoice_src]
  up_ht := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extUp_of_zero h hconn x₀ T ha hz, germTgt_onE h,
        extHt_image h hconn x₀ T hV, extHt_of_zero h hconn x₀ T hz]
      exact T.up_ht _ _
    grind [extUp_of_ne, extHt]
  isTree_iff := fun _ => Iff.rfl

include hconn x₀ in
/-- **A spanning tree of a subcomplex extends to a spanning tree of the ambient complex.**
The extension has the image of the old root as root, and an edge of the subcomplex is an edge
of the extension exactly when it was an edge of the old tree. -/
theorem exists_extension (hV : Function.Injective h.onV) (hE : Function.Injective h.onE) :
    ∃ T' : SpanningTree Y, T'.root = h.onV T.root ∧
      ∀ e : X.E, (T'.isTree (h.onE e) ↔ T.isTree e) := by
  refine ⟨extend h hconn x₀ T hV, rfl, ?_⟩
  intro e
  constructor
  · rintro ⟨a, ha, hae⟩
    by_cases hz : imDist h a = 0
    · rw [extUp_of_zero h hconn x₀ T ha hz] at hae
      exact (T.isTree_iff e).2 ⟨_, _, hE hae⟩
    · exfalso
      apply hz
      rw [extUp_of_ne h hconn x₀ T ha hz] at hae
      have hsrc := upChoice_src h hconn x₀ hz
      revert hae hsrc
      generalize upChoice h hconn x₀ hz = g
      obtain ⟨e', b⟩ := g
      intro hae hsrc
      subst hae
      rw [← hsrc, germSrc_onE h (e, b)]
      exact imDist_image h _
  · intro he
    obtain ⟨x, hx, hxe⟩ := (T.isTree_iff e).1 he
    refine ⟨h.onV x, (fun hc => hx (hV hc)), ?_⟩
    grind [imDist_image, imPre_spec, extUp]

end Extension

/-! ### The induced inclusion of the collapsed presentations -/

section Presentation

variable {h : Hom X Y} {T : SpanningTree X} {T' : SpanningTree Y}
  (hiff : ∀ e : X.E, T'.isTree (h.onE e) ↔ T.isTree e)

/-- The generators of the collapse of `X` are generators of the collapse of `Y`, as soon as the
spanning tree of `Y` meets `X` exactly in the spanning tree of `X`. -/
def nonTreeIncl (e : NonTree T) : NonTree T' :=
  ⟨h.onE e.1, fun hc => e.2 ((hiff e.1).1 hc)⟩

@[simp] theorem nonTreeIncl_coe (e : NonTree T) : (nonTreeIncl hiff e : Y.E) = h.onE e.1 := rfl

theorem nonTreeIncl_injective (hE : Function.Injective h.onE) :
    Function.Injective (nonTreeIncl hiff) := fun a b hab => Subtype.ext (hE (congrArg Subtype.val hab))

/-- The letter spelled by an oriented edge is transported by the inclusion of generators. -/
theorem germWord_onE (g : X.E × Bool) :
    germWord T' (h.onE g.1, g.2) = FreeGroup.map (nonTreeIncl hiff) (germWord T g) := by
  classical
  obtain ⟨e, b⟩ := g
  by_cases hT : T.isTree e
  · simp_all [germWord]
  · cases b <;> simp_all [germWord, nonTreeIncl]

/-- **The word spelled by an edge path is transported by the inclusion of generators.** -/
theorem pathWord_mapPath (l : List (X.E × Bool)) :
    pathWord T' (mapPath h l) = FreeGroup.map (nonTreeIncl hiff) (pathWord T l) := by
  induction l <;> grind [mapPath, germWord_onE, pathWord]

/-- **The relators of the collapse of `X` are relators of the collapse of `Y`.**  Together with
`FiniteChains.Comb.SpanningTree.nonTreeIncl_injective` this exhibits the collapse of `X` as a
subpresentation of the collapse of `Y`, in the sense used by `FiniteChains.PresChain`. -/
theorem treeRel_onF (f : X.F) :
    treeRel T' (h.onF f) = FreeGroup.map (nonTreeIncl hiff) (treeRel T f) := by
  have hatt : _ = mapPath h _ := h.att_onF f
  grind [treeRel, pathWord_mapPath]

end Presentation

end
/-!
# Condition (1) of Theorem A for chains of arbitrary two-complexes

`RequestProject/TreeCoverTheoremA.lean` proves `(1) ⇒ (2)` of Theorem A for a finite connected
two-complex `K`, but with condition (1) read over the *presentation complex* obtained by
collapsing a spanning tree of `K`.  The paper states condition (1) for chains
`K = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of arbitrary two-complexes.  With the compatible collapse of
`RequestProject/TreeExtension.lean` the two readings can be joined:

* `FiniteChains.Comb.SpanningTree.exists_compatible_trees` — along any chain of subcomplex
  inclusions a spanning tree of the first stage extends to spanning trees of all stages, each
  meeting the previous stage exactly in the previous tree;
* `FiniteChains.Comb.SpanningTree.ComplexChain` — a chain of two-complexes over `K` together
  with such a compatible family of spanning trees, the inclusions being zero on `π₂` *after the
  collapse*;
* `FiniteChains.Comb.SpanningTree.ComplexChain.toPresChainTop` — collapsing the stages turns
  such a chain into a chain of presentation complexes, i.e. into a `FiniteChains.PresChainTop`;
* `FiniteChains.Comb.SpanningTree.hasAcyclicRegularCover_of_complexChains` — **`(1) ⇒ (2)` of
  Theorem A for chains of arbitrary finite two-complexes**: if chains of every length exist
  over `K`, then `K` has a connected acyclic regular cover.

Non-vacuity is checked at the end on the interval, whose collapse is the empty presentation.
-/

/-! ### Compatible spanning trees along a chain -/

/-- **A spanning tree of the first stage of a chain extends to all stages**, each tree meeting
the previous stage exactly in the previous tree. -/
theorem exists_compatible_trees (X : ℕ → Complex2.{u}) (inc : ∀ r, Hom (X r) (X (r + 1)))
    (hconn : ∀ r, IsConnected (X r)) (hV : ∀ r, Function.Injective (inc r).onV)
    (hE : ∀ r, Function.Injective (inc r).onE) (T₀ : SpanningTree (X 0)) :
    ∃ T : ∀ r, SpanningTree (X r), T 0 = T₀ ∧
      ∀ (r : ℕ) (e : (X r).E), (T (r + 1)).isTree ((inc r).onE e) ↔ (T r).isTree e := by
  classical
  have step : ∀ (r : ℕ) (Tr : SpanningTree (X r)), ∃ T' : SpanningTree (X (r + 1)),
      ∀ e : (X r).E, T'.isTree ((inc r).onE e) ↔ Tr.isTree e := by
    intro r Tr
    obtain ⟨T', -, hT'⟩ :=
      exists_extension (inc r) (hconn (r + 1)) Tr.root Tr (hV r) (hE r)
    exact ⟨T', hT'⟩
  choose next hnext using step
  refine ⟨fun r => Nat.rec T₀ (fun r Tr => next r Tr) r, rfl, ?_⟩
  intro r e
  exact hnext r _ e

/-! ### Chains of two-complexes -/

/-- A chain `K ⊂ X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of two-complexes over `K`, equipped with spanning trees
extending the given spanning tree `T₀` of `K`, whose inclusions are zero on `π₂` after the
collapse of those trees.  This is condition (1) of Theorem A for a general two-complex: by
`FiniteChains.Comb.SpanningTree.exists_compatible_trees` the trees are never an obstruction,
the content of the data being the chain itself and the vanishing on `π₂`. -/
structure ComplexChain (K : Complex2.{u}) (T₀ : SpanningTree K) (n : ℕ) where
  /-- The stages of the chain. -/
  X : ℕ → Complex2.{u}
  /-- The spanning tree of the stage `X r`. -/
  T : ∀ r, SpanningTree (X r)
  /-- The inclusion of `X r` in `X (r + 1)`. -/
  inc : ∀ r, Hom (X r) (X (r + 1))
  incE : ∀ r, Function.Injective (inc r).onE
  incF : ∀ r, Function.Injective (inc r).onF
  /-- The tree of `X (r + 1)` meets `X r` exactly in the tree of `X r`. -/
  tree_inc : ∀ (r : ℕ) (e : (X r).E), (T (r + 1)).isTree ((inc r).onE e) ↔ (T r).isTree e
  /-- The inclusion of `K` in the first stage. -/
  base : Hom K (X 0)
  baseE : Function.Injective base.onE
  baseF : Function.Injective base.onF
  /-- The tree of the first stage meets `K` exactly in `T₀`. -/
  tree_base : ∀ e : K.E, (T 0).isTree (base.onE e) ↔ T₀.isTree e
  decGen : ∀ r, DecidableEq (NonTree (T r))
  finGen : ∀ r, Fintype (NonTree (T r))
  finCell : ∀ r, Fintype (X r).F
  /-- **The inclusion `X r ⊂ X (r + 1)` is zero on `π₂`**, read on the collapsed presentation
  complexes. -/
  zero_pi2 : ∀ r, r < n →
      letI := decGen r
      letI := decGen (r + 1)
      Comb.ZeroPi2 (presInclHom (nonTreeIncl (tree_inc r))
        (nonTreeIncl_injective (tree_inc r) (incE r)) (treeRel (T r)) (treeRel (T (r + 1)))
        (inc r).onF (treeRel_onF (tree_inc r)))

namespace ComplexChain

variable {K : Complex2.{u}} {T₀ : SpanningTree K} {n : ℕ} (c : ComplexChain K T₀ n)

end ComplexChain

variable {K : Complex2.{u}} (T₀ : SpanningTree K)
variable [Fintype (NonTree T₀)] [DecidableEq (NonTree T₀)] [Fintype K.F] [DecidableEq K.F]

/-! ### Non-vacuity -/

end FiniteChains.Comb.SpanningTree
section
/-!
# `(1) ⇒ (2)` of Theorem A for chains of arbitrary two-complexes, topologically

`RequestProject/TreeChain.lean` proves `(1) ⇒ (2)` of Theorem A for chains of arbitrary finite
two-complexes, but with the hypothesis "the inclusion is zero on `π₂`" read *after* collapsing
compatible spanning trees.  `RequestProject/TreeUnivCoverIso.lean` shows that collapsing a
spanning tree does not change `π₂`.  Putting the two together removes the collapse from the
hypothesis:

* `FiniteChains.Comb.SpanningTree.zeroPi2_presInclHom_of_zeroPi2` — **if a subcomplex inclusion
  is zero on `π₂`, so is the induced inclusion of the collapsed presentation complexes**;
* `FiniteChains.Comb.SpanningTree.ComplexChainTop` — a chain `K ⊂ X₀ ⊂ ⋯ ⊂ Xₙ` of two-complexes
  with compatible spanning trees, whose inclusions are zero on `π₂` in the sense of the
  interface of Theorem A (`FiniteChains.Comb.ZeroPi2`);
* `FiniteChains.Comb.SpanningTree.hasAcyclicRegularCover_of_topComplexChains` — such chains of
  every length give a connected acyclic regular cover of `K`;
* `FiniteChains.Comb.TopChain` and
  `FiniteChains.Comb.hasAcyclicRegularCover_of_topChains_of_isConnected` — the same statement
  with no mention of spanning trees at all: **a finite connected two-complex which begins
  chains of every finite length of finite connected two-complexes, each inclusion being zero on
  `π₂`, has a connected acyclic regular cover.**
-/

namespace FiniteChains
namespace Comb
namespace SpanningTree

/-! ### Naturality of the identification of the two models -/

section Naturality

variable {X Y : Complex2.{u}} {TX : SpanningTree X} {TY : SpanningTree Y}
variable [Fintype (NonTree TX)] [DecidableEq (NonTree TX)] [Fintype X.F] [DecidableEq X.F]
variable [Fintype (NonTree TY)] [DecidableEq (NonTree TY)] [Fintype Y.F] [DecidableEq Y.F]
variable {h : Hom X Y} (hiff : ∀ e : X.E, TY.isTree (h.onE e) ↔ TX.isTree e)

omit [Fintype (NonTree TX)] [DecidableEq (NonTree TX)] [Fintype X.F] [DecidableEq X.F]
  [Fintype (NonTree TY)] [DecidableEq (NonTree TY)] [Fintype Y.F] [DecidableEq Y.F] in
/-- The element of `π₁` spelled by the image of a path is the image of the element spelled by
the path. -/
theorem uvQ_univLiftV {x₀ : X.V} (c : UV X x₀) :
    uvQ (T := TY) (univLiftV x₀ h c)
      = presInclGroupHom (nonTreeIncl hiff) (treeRel TX) (treeRel TY) h.onF
          (treeRel_onF hiff) (uvQ (T := TX) c) := by
  induction c using UV.ind with
  | h p =>
      show wordQ TY _ (mapPath h p.1) = _
      show QuotientGroup.mk _ = _
      rw [pathWord_mapPath hiff]
      rfl

omit [Fintype (NonTree TX)] [Fintype X.F] [DecidableEq X.F] [Fintype (NonTree TY)]
  [Fintype Y.F] [DecidableEq Y.F] in
/-- The identification of the two models of the universal cover is natural in a subcomplex
inclusion: on two-cells it carries the lift of the inclusion to the inclusion of the universal
covers of the collapsed presentation complexes. -/
theorem uvFace_univLiftF (hE : Function.Injective h.onE) {x₀ : X.V} (F : UF X x₀) :
    uvFace TY (univLiftF x₀ h F)
      = (univCoverInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) (treeRel TX)
          (treeRel TY) h.onF (treeRel_onF hiff)).onF (uvFace TX F) := by
  show (uvQ  (univLiftV x₀ h F.1.1), h.onF F.1.2)
    = Prod.map _ h.onF (_, F.1.2)
  grind [uvQ_univLiftV]

omit [Fintype (NonTree TX)] [Fintype X.F] [DecidableEq X.F] [Fintype (NonTree TY)]
  [Fintype Y.F] [DecidableEq Y.F] in
/-- The square of two-chains commutes. -/
theorem chain2_treeUnivHom_square (hE : Function.Injective h.onE) {x₀ : X.V}
    (u : (uCover X x₀).F →₀ ℤ) :
    chain2 (treeUnivHom TY (h.onV x₀)) (chain2 (univLift X h x₀) u)
      = chain2 (univCoverInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
          (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff)) (chain2 (treeUnivHom TX x₀) u) := by
  classical
  show Finsupp.mapDomain (uvFace TY) (Finsupp.mapDomain (univLiftF x₀ h) u)
    = Finsupp.mapDomain (univCoverInclHom _ _
        _ _ h.onF _).onF (Finsupp.mapDomain (uvFace TX) u)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  refine congrArg (fun k => Finsupp.mapDomain k u) ?_
  grind [uvFace_univLiftF]

omit [Fintype (NonTree TX)] [Fintype X.F] [DecidableEq X.F] [Fintype (NonTree TY)] [Fintype Y.F] [DecidableEq Y.F] in
/-- **If a subcomplex inclusion is zero on `π₂`, so is the induced inclusion of the collapsed
presentation complexes.**  This is the dictionary that turns the topological form of condition
(1) of Theorem A into the algebraic one used in Section 2 of the paper. -/
theorem zeroPi2_presInclHom_of_zeroPi2 (hE : Function.Injective h.onE) (hzero : ZeroPi2 h) :
    ZeroPi2 (presInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) (treeRel TX)
      (treeRel TY) h.onF (treeRel_onF hiff)) := by
  refine (Comb.zeroPi2_presInclHom_iff (ρ := treeRel TX)  _
    _ h.onF _).2 ?_
  intro v hv
  obtain ⟨u, rfl⟩ := chain2_treeUnivHom_surjective TX (x₀ := TX.root) v
  rw [← chain2_treeUnivHom_square hiff hE u, hzero TX.root u ((mem_pi2_iff_bdry2_univCover TX u).2 hv), map_zero]

end Naturality

/-! ### Chains of two-complexes with the topological hypothesis -/

namespace ComplexChainTop

variable {K : Complex2.{u}} {T₀ : SpanningTree K} {n : ℕ}

end ComplexChainTop

variable {K : Complex2.{u}} (T₀ : SpanningTree K)
variable [Fintype (NonTree T₀)] [DecidableEq (NonTree T₀)] [Fintype K.F] [DecidableEq K.F]

end SpanningTree

/-! ### The statement without spanning trees -/

/-- A chain `K ⊂ X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of finite connected two-complexes over `K`, every inclusion
being an inclusion of subcomplexes and every inclusion `X r ⊂ X (r + 1)` being zero on `π₂`.
This is condition (1) of Theorem A for a general two-complex. -/
structure TopChain (K : Complex2.{u}) (n : ℕ) where
  /-- The stages of the chain. -/
  X : ℕ → Complex2.{u}
  /-- The inclusion of `X r` in `X (r + 1)`. -/
  inc : ∀ r, Hom (X r) (X (r + 1))
  incV : ∀ r, Function.Injective (inc r).onV
  incE : ∀ r, Function.Injective (inc r).onE
  incF : ∀ r, Function.Injective (inc r).onF
  /-- Every stage is connected. -/
  conn : ∀ r, IsConnected (X r)
  /-- Every stage is finite. -/
  finE : ∀ r, Finite (X r).E
  finF : ∀ r, Finite (X r).F
  /-- The inclusion of `K` in the first stage. -/
  base : Hom K (X 0)
  baseV : Function.Injective base.onV
  baseE : Function.Injective base.onE
  baseF : Function.Injective base.onF
  /-- **The inclusion `X r ⊂ X (r + 1)` is zero on `π₂`.** -/
  zero_pi2 : ∀ r, r < n → ZeroPi2 (inc r)

namespace TopChain

variable {K : Complex2.{u}} {n : ℕ} (c : TopChain K n) (T₀ : SpanningTree K)

end TopChain

/-! ### Non-vacuity -/

end Comb
end FiniteChains

end
namespace FiniteChains.Comb
/-!
# Condition (1) of Theorem A, as stated by the interface, implies condition (2)

`RequestProject/CombData.lean` instantiates the interface `FiniteChains.TwoComplexData` of
Theorem A by honest combinatorial two-complexes: `combData`.  Condition (1) of Theorem A is
then `FiniteChains.HasZeroChains combData K`, that is, the existence for every `n` of a chain

  `K = c 0 ⊊ c 1 ⊊ ⋯ ⊊ c n`

of two-complexes, each inclusion being an inclusion of subcomplexes inducing zero on `π₂`.

`RequestProject/TreeChainTopological.lean` proves `(1) ⇒ (2)` for chains packaged as
`FiniteChains.Comb.TopChain`.  This file feeds the interface-level condition into that theorem;
the only extra hypotheses are that the stages of the chains are connected and finite, which is
what the collapse to a finite presentation needs.

* `FiniteChains.Comb.Hom.congr` — transport of a cellular map along equalities of complexes,
  used to pad a finite chain to a family indexed by all of `ℕ`;
* `FiniteChains.Comb.hasAcyclicRegularCover_of_hasZeroChains_comb` — **condition (1) of
  Theorem A, in the form carried by the interface `combData`, implies condition (2)** for a
  finite connected two-complex whose chains have finite connected stages.
-/

/-! ### Transport of cellular maps along equalities of complexes -/

/-! ### From the interface-level chains to `TopChain` -/

/-! ### Non-vacuity: the circle -/

/-!
# The universal cover maps to every covering, and acyclic covers force the Cockcroft property

Let `p : D → K` be a combinatorial covering and let `d₀` be a vertex of `D` over the base
vertex `x₀` of `K`.  The universal cover of `K` is built in
`RequestProject/CombUniversalCover.lean` out of homotopy classes of edge paths issued from
`x₀`; sending such a class to the endpoint of the lift of any of its representatives at `d₀`
is well defined by the homotopy lifting property of
`RequestProject/CombCoveringLift.lean`, and extends to a cellular map

`FiniteChains.Comb.coverHom : Hom (uCover K x₀) D`  with  `p ∘ coverHom = univProj`.

* `FiniteChains.Comb.coverV`, `coverE`, `coverF` — the map on vertices, edges and two-cells;
* `FiniteChains.Comb.onV_coverV`, `onE_coverE`, `onF_coverF` — the lift covers the projection
  of the universal cover;
* `FiniteChains.Comb.isCockcroft_of_isAcyclicCover` — **a two-complex with a connected acyclic
  regular cover is Cockcroft**: a spherical class of `K` lifts to a two-cycle of `D`, which
  vanishes because `D` is acyclic.  This is the step "`(2)` implies that `K` is Cockcroft" of
  the paper, and it was previously carried as a hypothesis.
-/

variable {D K : Complex2.{u}} {p : Hom D K} {x₀ : K.V} {d₀ : D.V}

/-! ### Endpoints of lifted paths -/

variable (p d₀) in
/-- `LiftsTo p d₀ q v`: the edge path `q` of the base lifts to an edge path from `d₀` to `v`. -/
def LiftsTo (q : List (K.E × Bool)) (v : D.V) : Prop :=
  ∃ m : List (D.E × Bool), IsPath D.src D.tgt m d₀ v ∧ mapPath p m = q

theorem exists_liftsTo (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (q : PathFrom K x₀) :
    ∃ v, LiftsTo p d₀ q.1 v := by
  obtain ⟨m, c, hm, hmap⟩ :=
    exists_liftPathAt hcov q.1 d₀ (endpt K x₀ q.1) (by grind)
  exact ⟨c, m, hm, hmap⟩

theorem liftsTo_unique (hcov : IsCovering p) {q : List (K.E × Bool)} {v w : D.V}
    (hv : LiftsTo p d₀ q v) (hw : LiftsTo p d₀ q w) : v = w := by
  obtain ⟨m, hm, hmap⟩ := hv
  obtain ⟨m', hm', hmap'⟩ := hw
  have hmm  := liftPath_unique hcov m m' d₀ v w hm hm' (by grind)
  subst hmm
  exact isPath_endpoint_eq hm hm'

/-- The endpoint of a lift only depends on the homotopy class of the path. -/
theorem liftsTo_htpy (hcov : IsCovering p) (hd : p.onV d₀ = x₀) {q q' : List (K.E × Bool)}
    {v : D.V} (hv : LiftsTo p d₀ q v) (h : Htpy K x₀ (endpt K x₀ q) q q') :
    LiftsTo p d₀ q' v := by
  obtain ⟨m, hm, hmap⟩ := hv
  have hpath  := isPath_mapPath p hm
  rw [hmap, hd] at hpath
  rw [(endpt_eq_of_isPath hpath), ← hd] at h
  obtain ⟨m', hm', hmap', -⟩ := lift_htpy hcov hm (by rwa [hmap]) <;> grind [LiftsTo]

/-! ### The lift on vertices -/

/-- The lift of the universal cover on vertices: the class of a path from `x₀` goes to the
endpoint of the lift of that path at `d₀`. -/
def coverV (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (c : UV K x₀) : D.V :=
  Quotient.liftOn c (fun q => Classical.choose (exists_liftsTo hcov hd q)) (by
    intro q q' hqq'
    exact liftsTo_unique hcov
      (liftsTo_htpy hcov hd (Classical.choose_spec _) hqq')
      (Classical.choose_spec _))

theorem coverV_spec (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (q : PathFrom K x₀) :
    LiftsTo p d₀ q.1 (coverV hcov hd (UV.mk q)) :=
  Classical.choose_spec _

theorem coverV_eq (hcov : IsCovering p) (hd : p.onV d₀ = x₀) {q : PathFrom K x₀} {v : D.V}
    (h : LiftsTo p d₀ q.1 v) : coverV hcov hd (UV.mk q) = v :=
  by grind [liftsTo_unique, coverV_spec]

/-- The lift covers the projection of the universal cover. -/
theorem onV_coverV (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (c : UV K x₀) :
    p.onV (coverV hcov hd c) = endV c := by
  induction c using UV.ind with
  | h q =>
      obtain ⟨m, hm, hmap⟩ := coverV_spec hcov hd q
      have hpath  :=
        isPath_mapPath p hm
      rw [hmap, hd] at hpath
      exact (endpt_eq_of_isPath hpath).symm

/-- Extending a class by an oriented edge moves the lift along the lifted edge. -/
theorem coverV_extend (hcov : IsCovering p) (hd : p.onV d₀ = x₀) {c : UV K x₀}
    {eb : K.E × Bool} (h : endV c = germSrc K.src K.tgt eb) {x : D.E × Bool}
    (hx1 : germSrc D.src D.tgt x = coverV hcov hd c) (hx2 : (p.onE x.1, x.2) = eb) :
    coverV hcov hd (extend eb c) = germTgt D.src D.tgt x := by
  induction c using UV.ind with
  | h q =>
      obtain ⟨m, hm, hmap⟩ := coverV_spec hcov hd q
      refine coverV_eq hcov hd ⟨m ++ [x], hm.append ⟨hx1.symm, rfl⟩, ?_⟩
      rw [extendP_pos h]
      aesop

/-! ### The lift on edges -/

theorem coverE_cond (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    germSrc K.src K.tgt (ce.1.2, true) = p.onV (coverV hcov hd ce.1.1) := by
  rw [onV_coverV]
  exact ce.2.symm

/-- The lift, at the image of its initial vertex, of the oriented edge underlying an edge of
the universal cover. -/
def coverGerm (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    D.E × Bool :=
  Classical.choose (exists_unique_liftGerm hcov (coverV hcov hd ce.1.1) (coverE_cond hcov hd ce))

theorem coverGerm_spec (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    germSrc D.src D.tgt (coverGerm hcov hd ce) = coverV hcov hd ce.1.1 ∧
      (p.onE (coverGerm hcov hd ce).1, (coverGerm hcov hd ce).2) = (ce.1.2, true) :=
  (Classical.choose_spec
    (exists_unique_liftGerm hcov _ (coverE_cond hcov hd ce))).1

/-- The lift of the universal cover on edges. -/
def coverE (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) : D.E :=
  (coverGerm hcov hd ce).1

theorem onE_coverE (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    p.onE (coverE hcov hd ce) = ce.1.2 :=
  congrArg Prod.fst (coverGerm_spec hcov hd ce).2

theorem coverGerm_eq (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    coverGerm hcov hd ce = (coverE hcov hd ce, true) := by
  grind [coverE, coverGerm]

theorem src_coverE (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    D.src (coverE hcov hd ce) = coverV hcov hd ce.1.1 := by
  have h := (coverGerm_spec hcov hd ce).1
  rwa [coverGerm_eq hcov hd ce] at h

theorem tgt_coverE (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    D.tgt (coverE hcov hd ce) = coverV hcov hd (extend (ce.1.2, true) ce.1.1) := by
  rw [(coverV_extend hcov hd   ce.2
     (coverGerm_spec hcov hd ce).1 (coverGerm_spec hcov hd ce).2), coverGerm_eq hcov hd ce, germTgt_true]

/-! ### The lift on two-cells -/

theorem coverF_cond (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (cf : UF K x₀) :
    K.base cf.1.2 = p.onV (coverV hcov hd cf.1.1) := by
  grind [onV_coverV]

/-- The lift of the universal cover on two-cells. -/
def coverF (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (cf : UF K x₀) : D.F :=
  Classical.choose (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))

theorem onF_coverF (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (cf : UF K x₀) :
    p.onF (coverF hcov hd cf) = cf.1.2 :=
  (Classical.choose_spec (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))).1.1

theorem base_coverF (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (cf : UF K x₀) :
    D.base (coverF hcov hd cf) = coverV hcov hd cf.1.1 :=
  (Classical.choose_spec (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))).1.2

/-! ### Paths -/

/-- The image of an edge path of the universal cover. -/
def mapUP (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (L : List (UE K x₀ × Bool)) :
    List (D.E × Bool) :=
  L.map (fun x => (coverE hcov hd x.1, x.2))

theorem isPath_mapUP (hcov : IsCovering p) (hd : p.onV d₀ = x₀) :
    ∀ (L : List (UE K x₀ × Bool)) (a b : UV K x₀),
      IsPath (uCover K x₀).src (uCover K x₀).tgt L a b →
        IsPath D.src D.tgt (mapUP hcov hd L) (coverV hcov hd a) (coverV hcov hd b) := by
  intro L
  induction L with
  | nil => aesop
  | cons x L ih =>
      intro a b h
      refine ⟨?_, ?_⟩
      · rw [(by
        obtain ⟨ce, b⟩ := x
        cases b with
        | true => exact src_coverE hcov hd ce
        | false => exact tgt_coverE hcov hd ce : germSrc D.src D.tgt (coverE hcov hd x.1, x.2)
      = coverV hcov hd (germSrc (uCover K x₀).src (uCover K x₀).tgt x)), h.1]
      · have := ih _ b h.2
        rwa [← (by
          obtain ⟨ce, b⟩ := x
          cases b with
          | true => exact tgt_coverE hcov hd ce
          | false => exact src_coverE hcov hd ce : germTgt D.src D.tgt (coverE hcov hd x.1, x.2)
      = coverV hcov hd (germTgt (uCover K x₀).src (uCover K x₀).tgt x))] at this

theorem mapPath_mapUP (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (L : List (UE K x₀ × Bool)) :
    mapPath p (mapUP hcov hd L) = mapPath (univProj K x₀) L := by
  simp only [mapPath, mapUP, List.map_map, Function.comp_def, onE_coverE]
  rfl

/-! ### The cellular lift -/

/-- **The universal cover maps to every covering.**  The lift of `univProj : uCover K x₀ → K`
along the covering `p : D → K` determined by the choice of a vertex `d₀` over `x₀`. -/
def coverHom (hcov : IsCovering p) (hd : p.onV d₀ = x₀) :
    Hom (uCover K x₀) D where
  onV := coverV hcov hd
  onE := coverE hcov hd
  onF := coverF hcov hd
  src_onE := fun ce => src_coverE hcov hd ce
  tgt_onE := fun ce => tgt_coverE hcov hd ce
  base_onF := fun cf => base_coverF hcov hd cf
  att_onF := fun cf => by
    exact (eq_att_of_lift hcov (isPath_mapUP hcov hd _ _ _ (uAtt_isLoop   cf)) (base_coverF hcov hd cf) (by
      rw [mapPath_mapUP, onF_coverF]
      exact ((univProj K x₀).att_onF cf).symm)).symm

/-! ### Acyclic covers force the Cockcroft property -/

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# The inclusion of the base into the pushout is zero on `π₂`

This file proves the first of the three homotopy-theoretic assertions of Proposition 3.11
(step 3 of its proof in the paper): *the arrow `K → E₁ = K ∪_p L` is zero on `π₂`.*  The
argument of the paper is: "the map `K → E₁` lifts, after passing to the acyclic cover `D`, to
a map `D → Ẽ₁`; its map on `π₂` factors through `H₂(D) = 0`, and is zero."  Making that
precise in the combinatorial model needs three things, all proved here from scratch.

* `FiniteChains.Comb.lift_onF_eq` (and its companions for vertices and edges) — **uniqueness
  of lifts**: two cellular maps of a connected complex into a covering which have the same
  composite with the covering and agree at one vertex agree everywhere;
* `FiniteChains.Comb.liftHom` — **the lifting criterion**: a cellular map `f : D → Y` of a
  connected complex which kills `π₁` lifts to the universal cover of `Y`, i.e. there is a
  cellular `f̃ : D → Ỹ` with `univProj ∘ f̃ = f` and `f̃ d₀ = ` the base vertex;
* `FiniteChains.Comb.zeroPi2_of_pi1Trivial_comp` — **the homotopy statement**: if `K` has a
  connected acyclic covering `p : D → K` and `f : K → Y` is such that `f ∘ p` kills `π₁`,
  then `f` is zero on `π₂`.  Indeed the lift `K̃ → D` of the universal covering along `p`
  composed with the lift `D → Ỹ` is, by uniqueness of lifts, the lift of `f` itself, and a
  spherical class of `K` already dies in `D` because `D` is acyclic.

Applying this to the cellular pushout of `RequestProject/CombPushout.lean` gives

* `FiniteChains.Comb.zeroPi2_pushoutInl` — for a connected acyclic covering `p : D → K` and a
  connected complex `L ⊇ D` in which `π₁(D)` dies, the inclusion `K ⊆ K ∪_p L` is zero on
  `π₂`;
* `FiniteChains.Comb.zeroPi2_descentChain_zero` — the same statement for the first arrow
  `E₀ = K → E₁` of the descended chain of `RequestProject/PushoutChain.lean`.
-/

/-! ### Uniqueness of lifts along a covering -/

section Unique

variable {X Z W : Complex2.{u}}

theorem mapPath_comp (g : Hom Z W) (h : Hom X Z) (l : List (X.E × Bool)) :
    mapPath g (mapPath h l) = mapPath (g.comp h) l := by
  simp [mapPath, Hom.comp]

variable {q : Hom Z W} {A B : Hom X Z}

/-- **Uniqueness of lifts, on vertices.**  Two cellular maps of a connected complex into a
covering with the same composite with the covering which agree at one vertex agree on all
vertices. -/
theorem lift_onV_eq (hq : IsCovering q) (hX : IsConnected X)
    (hE : ∀ e, q.onE (A.onE e) = q.onE (B.onE e)) {x : X.V} (hx : A.onV x = B.onV x) :
    ∀ v, A.onV v = B.onV v := by
  intro v
  obtain ⟨m, hm⟩ := hX x v
  have hA  := isPath_mapPath A hm
  have hB : IsPath Z.src Z.tgt (mapPath B m) (A.onV x) (B.onV v) := by
    rw [hx]; exact isPath_mapPath B hm
  rw [← (liftPath_unique hq _ _ _ _ _ hA hB (by
    simp_all [mapPath]))] at hB
  exact isPath_endpoint_eq hA hB

/-- **Uniqueness of lifts, on edges.** -/
theorem lift_onE_eq (hq : IsCovering q) (hE : ∀ e, q.onE (A.onE e) = q.onE (B.onE e))
    (hV : ∀ v, A.onV v = B.onV v) : ∀ e, A.onE e = B.onE e := by
  intro e
  have h1 : germSrc Z.src Z.tgt (A.onE e, true) = _ := A.src_onE e
  exact congrArg Prod.fst (liftGerm_unique hq h1 (by
    rw [germSrc_true, B.src_onE e, hV]) (by grind))

/-- **Uniqueness of lifts, on two-cells.** -/
theorem lift_onF_eq (hq : IsCovering q) (hF : ∀ f, q.onF (A.onF f) = q.onF (B.onF f))
    (hV : ∀ v, A.onV v = B.onV v) : ∀ f, A.onF f = B.onF f := by
  intro f
  obtain ⟨g, -, huniq⟩ := exists_unique_liftCell hq _ (by
    rw [q.base_onF, A.base_onF] : W.base (q.onF (A.onF f)) = q.onV (A.onV (X.base f)))
  rw [huniq _ ⟨rfl, A.base_onF f⟩,
    huniq _ ⟨(hF f).symm, by rw [B.base_onF f, hV]⟩]

end Unique

/-! ### The lifting criterion -/

section Lift

variable {D Y : Complex2.{u}}

theorem mapPath_revPath (f : Hom D Y) (m : List (D.E × Bool)) :
    mapPath f (revPath m) = revPath (mapPath f m) := by
  simp [mapPath, revPath, revGerm]

/-- A map which kills `π₁` sends any two paths with the same endpoints to homotopic paths. -/
theorem htpy_mapPath_of_pi1Trivial {f : Hom D Y} (htriv : Pi1Trivial f)
    {m m' : List (D.E × Bool)} {a b : D.V} (hm : IsPath D.src D.tgt m a b)
    (hm' : IsPath D.src D.tgt m' a b) :
    Htpy Y (f.onV a) (f.onV b) (mapPath f m) (mapPath f m') := by
  have hP  := isPath_mapPath f hm
  have hQ  := isPath_mapPath f hm'
  have hQrev  :=
    isPath_revPath hQ
  have step2  :=
    Htpy.append_congr (isPath_append_iff.mpr ⟨f.onV b, hP, hQrev⟩) hQ (by
    have h := htriv a _ (isPath_append_iff.mpr ⟨b, hm, isPath_revPath hm'⟩)
    rwa [mapPath_append, mapPath_revPath] at h) (Htpy.refl _)
  simpa using (by
    refine (Htpy.append_congr hP (isPath_append_iff.mpr ⟨f.onV a, hQrev, hQ⟩) (Htpy.refl _) (htpy_revPath_append hQ)).symm.trans ?_
    grind : Htpy Y _ _ (mapPath f m ++ []) _)

variable (f : Hom D Y) (hconn : IsConnected D) (d₀ : D.V)

/-- A chosen edge path from the base vertex. -/
def cPath (v : D.V) : List (D.E × Bool) := (hconn d₀ v).choose

theorem cPath_isPath (v : D.V) : IsPath D.src D.tgt (cPath hconn d₀ v) d₀ v :=
  (hconn d₀ v).choose_spec

/-- The image of a path issued from `d₀`, as a path of `Y` issued from `f d₀`. -/
def pathFromMap {v : D.V} {m : List (D.E × Bool)} (hm : IsPath D.src D.tgt m d₀ v) :
    PathFrom Y (f.onV d₀) :=
  ⟨mapPath f m, by
    have h := isPath_mapPath f hm
    rwa [endpt_eq_of_isPath h]⟩

/-- **The lift of a `π₁`-trivial map to the universal cover, on vertices**: send `v` to the
class of the image of any path from `d₀` to `v`. -/
def liftV (v : D.V) : UV Y (f.onV d₀) :=
  UV.mk (pathFromMap f d₀ (cPath_isPath hconn d₀ v))

variable {f d₀}

theorem liftV_eq (htriv : Pi1Trivial f) {v : D.V} {m : List (D.E × Bool)}
    (hm : IsPath D.src D.tgt m d₀ v) :
    liftV f hconn d₀ v = UV.mk (pathFromMap f d₀ hm) := by
  refine UV.sound ?_
  show Htpy Y _ (endpt Y _ (mapPath f _))
    (mapPath f _) (mapPath f m)
  rw [endpt_eq_of_isPath (isPath_mapPath f (cPath_isPath hconn d₀ v))]
  grind [htpy_mapPath_of_pi1Trivial, cPath]

@[simp] theorem endV_liftV (v : D.V) : endV (liftV f hconn d₀ v) = f.onV v :=
  endpt_eq_of_isPath (isPath_mapPath f (cPath_isPath hconn d₀ v))

/-- Extending the lift along an oriented edge. -/
theorem liftV_extend (htriv : Pi1Trivial f) (eb : D.E × Bool) :
    liftV f hconn d₀ (germTgt D.src D.tgt eb)
      = extend (f.onE eb.1, eb.2) (liftV f hconn d₀ (germSrc D.src D.tgt eb)) := by
  set v := germSrc D.src D.tgt eb with hv
  have hm  := cPath_isPath hconn d₀ v
  rw [liftV_eq hconn htriv (isPath_append_iff.mpr ⟨v, hm, isPath_single eb⟩), liftV_eq hconn htriv hm, extend_mk]
  refine congrArg UV.mk (Subtype.ext ?_)
  have hend : endpt Y (f.onV d₀) (mapPath f (cPath hconn d₀ v))
      = germSrc Y.src Y.tgt (f.onE eb.1, eb.2) := by
    rw [endpt_eq_of_isPath (isPath_mapPath f hm), germSrc_onE f eb]
  simp_all [mapPath, extendP, pathFromMap]

variable (f d₀)

/-- The lift of a `π₁`-trivial map to the universal cover, on edges. -/
def liftE (e : D.E) : UE Y (f.onV d₀) :=
  ⟨(liftV f hconn d₀ (D.src e), f.onE e), by rw [endV_liftV, f.src_onE]⟩

/-- The lift of a `π₁`-trivial map to the universal cover, on two-cells. -/
def liftF (g : D.F) : UF Y (f.onV d₀) :=
  ⟨(liftV f hconn d₀ (D.base g), f.onF g), by rw [endV_liftV, f.base_onF]⟩

variable {f d₀}

theorem uTgt_liftE (htriv : Pi1Trivial f) (e : D.E) :
    uTgt (liftE f hconn d₀ e) = liftV f hconn d₀ (D.tgt e) :=
  (liftV_extend hconn htriv (e, true)).symm

/-- The lift sends edge paths to edge paths of the universal cover. -/
theorem isPath_map_liftE (htriv : Pi1Trivial f) :
    ∀ (m : List (D.E × Bool)) (a b : D.V), IsPath D.src D.tgt m a b →
      IsPath (uCover Y (f.onV d₀)).src (uCover Y (f.onV d₀)).tgt
        (m.map fun eb => (liftE f hconn d₀ eb.1, eb.2))
        (liftV f hconn d₀ a) (liftV f hconn d₀ b) := by
  intro m
  induction m with
  | nil => aesop
  | cons eb t ih =>
      rintro a b ⟨ha, hrest⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨e, s⟩ := eb
        cases s with
        | true => aesop
        | false =>
            show _ = uTgt (liftE f hconn d₀ e)
            rw [uTgt_liftE hconn htriv, ha]
            rfl
      · have hgerm : germTgt (uCover Y _).src (uCover Y _).tgt
            (liftE f hconn d₀ eb.1, eb.2) = liftV f hconn d₀ (germTgt D.src D.tgt eb) := by
          obtain ⟨e, s⟩ := eb
          cases s with
          | true => exact uTgt_liftE hconn htriv e
          | false => rfl
        grind

/-- **The lifting criterion.**  A cellular map of a connected complex which kills `π₁` lifts
to the universal cover of its target. -/
def liftHom (htriv : Pi1Trivial f) : Hom D (uCover Y (f.onV d₀)) where
  onV := liftV f hconn d₀
  onE := liftE f hconn d₀
  onF := liftF f hconn d₀
  src_onE := fun _ => rfl
  tgt_onE := fun e => uTgt_liftE hconn htriv e
  base_onF := fun _ => rfl
  att_onF := fun g => by
    have := eq_uLiftPath_of_isPath _ _ _ (isPath_map_liftE hconn htriv _ _ _ (D.att_isLoop g) : IsPath _ (uCover Y _).tgt
        _
        _ (liftV f hconn d₀ _))
    rw [(by
      rw [f.att_onF g]
      simp [mapPath, univProj, liftE] : mapPath (univProj Y _)
        _ = Y.att _)] at this
    exact this.symm

theorem univProj_liftHom_onV (htriv : Pi1Trivial f) (v : D.V) :
    (univProj Y (f.onV d₀)).onV ((liftHom hconn htriv).onV v) = f.onV v := endV_liftV hconn v

theorem liftHom_base (htriv : Pi1Trivial f) :
    (liftHom hconn htriv).onV d₀ = UV.base Y (f.onV d₀) := liftV_eq hconn htriv (m := []) rfl

end Lift

/-! ### Maps that are zero on `π₂` -/

variable {D K Y : Complex2.{u}}

/-- Composing on the left preserves the triviality of the induced map on `π₁`. -/
theorem Pi1Trivial.comp_left {X Z W : Complex2.{u}} {h : Hom X Z} (g : Hom Z W)
    (hh : Pi1Trivial h) : Pi1Trivial (g.comp h) := by
  intro a m hm
  have := mapPath_htpy g (hh a m hm)
  rwa [mapPath_comp] at this

/-- **A map of a complex with a connected acyclic cover which kills `π₁` upstairs is zero on
`π₂`.**  This is step 3 of the proof of Proposition 3.11: the composite `D → K → Y` lifts to
the universal cover of `Y`, so the lift `K̃ → Ỹ` factors through the acyclic complex `D`,
where every two-cycle vanishes. -/
theorem zeroPi2_of_pi1Trivial_comp {p : Hom D K} (hcov : IsCovering p) (hD : IsAcyclic D)
    (hconnD : IsConnected D) (hconnY : IsConnected Y) (f : Hom K Y)
    (htriv : Pi1Trivial (f.comp p)) : ZeroPi2 f := by
  intro x₀ c hc
  obtain ⟨d₀, hd⟩ := hcov.surjV x₀
  subst hd
  set F : Hom (uCover K (p.onV d₀)) D := coverHom hcov rfl
  set psi : Hom D (uCover Y (f.onV (p.onV d₀))) := liftHom hconnD htriv with hpsi
  set A : _ :=
    univLift K f _
  set B : _ := psi.comp F
  have hq : IsCovering (univProj Y (f.onV (p.onV d₀))) := isCovering_univProj hconnY
  have hcycle : bdry2 D (chain2 F c) = 0 := by
    rw [bdry2_chain2 F c]
    have h : bdry2 _ c = 0 := hc
    grind
  have hzero : chain2 F c = 0 := hD.h2 (by grind)
  have hcomp : chain2 A c = chain2 psi (chain2 F c) := by
    show Finsupp.mapDomain A.onF c = Finsupp.mapDomain psi.onF (Finsupp.mapDomain F.onF c)
    rw [← Finsupp.mapDomain_comp]
    exact congrArg (fun m => Finsupp.mapDomain m c) (funext (lift_onF_eq hq (by
    intro g
    show f.onF g.1.2 = f.onF (p.onF (coverF hcov rfl g))
    rw [onF_coverF hcov rfl g]) (lift_onV_eq hq isConnected_univCover (by
    intro e
    show f.onE e.1.2 = f.onE (p.onE (coverE hcov rfl e))
    rw [onE_coverE hcov rfl e]) (by
    have hFbase : F.onV (UV.base K _) = d₀ := coverV_eq hcov rfl ⟨[], rfl, rfl⟩
    show _ = psi.onV _
    rw [hFbase, liftHom_base hconnD htriv]
    rfl : _ = B.onV (UV.base K _)))))
  grind

/-! ### Maps out of an acyclic complex -/

/-! ### The inclusion of the base into the cellular pushout -/

variable {L : Complex2.{u}}

/-- **The inclusion `K ⊆ K ∪_p L` is zero on `π₂`.**  Here `p : D → K` is a connected acyclic
covering, `D ⊆ L` with `π₁(D)` dying in `L`, and `L` is connected. -/
theorem zeroPi2_pushoutInl {p : Hom D K} (i : Hom D L) (hiV : Function.Injective i.onV)
    (hiE : Function.Injective i.onE) (hiF : Function.Injective i.onF) (hcov : IsCovering p)
    (hD : IsAcyclic D) (hconnD : IsConnected D) (hconnK : IsConnected K)
    (hconnL : IsConnected L) (hpi1 : Pi1Trivial i) :
    ZeroPi2 (pushoutInl p i hiV hiE) := by
  intro x₀ c hc
  obtain ⟨d₀, -⟩ := hcov.surjV x₀
  have hcomm  :=
    (pushout_comm p i hiV hiE hiF).symm
  exact zeroPi2_of_pi1Trivial_comp hcov hD hconnD (isConnected_pushoutComplex p i hiV hiE hconnK hconnL d₀) _ (by
    grind [Pi1Trivial.comp_left]) x₀ c hc

/-! ### The first arrow of the descended chain -/

variable {c : ℕ → Complex2.{u}}

end FiniteChains.Comb
namespace FiniteChains.Comb
section
/-! Group-valued cocycles on subposets. Simple connectedness, injectivity and surjectivity on
fundamental groups are all expressed by extending cocycles and their flat sections. -/

variable {P Q : Type u} [Preorder P] [Preorder Q]

namespace OrdCocycle
variable {G H : Type*} [Group G] [Group H]

theorem eq_of_val_eq {c d : OrdCocycle P G} (h : ∀ a b, c.val a b = d.val a b) : c = d := by
  cases c
  cases d
  congr
  exact funext₂ h

/-- Push a cocycle forward along a homomorphism. -/
def postcompose (c : OrdCocycle P G) (φ : G →* H) : OrdCocycle P H where
  val a b := φ (c.val a b)
  comp h h' := by rw [← map_mul, c.comp h h']

theorem postcompose_readPath (c : OrdCocycle P G) (φ : G →* H)
    (p : List ((orderCx P).E × Bool)) : (c.postcompose φ).readPath p = φ (c.readPath p) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [readPath_cons, ih]
    obtain ⟨e, b⟩ := e
    cases b <;> simp [readGerm, postcompose, EdgeLabels.germ, labels]

/-- Every homomorphism from a fundamental group is the monodromy of a cocycle. -/
theorem exists_of_monodromy (x : P) (ψ : Pi1 (orderCx P) x →* G) :
    ∃ c : OrdCocycle P G, ∀ p : Loop (orderCx P) x, c.readPath p.1 = ψ (.mk p) := by
  classical
  obtain ⟨w, hw, h⟩ := EdgeLabels.exists_universal (X := orderCx P) x
  let c : OrdCocycle P (Pi1 (orderCx P) x) := {
    val a b := if h : a ≤ b then w ⟨(a, b), h⟩ else 1
    comp {a b d} h h' := by
      simp only [h, h', h.trans h', dite_true]
      have : w ⟨(a, b), h⟩ * (w ⟨(b, d), h'⟩ * ((w ⟨(a, d), h.trans h'⟩)⁻¹ * 1)) = 1 :=
        hw ⟨(a, b, d), h, h'⟩
      rw [mul_one, ← mul_assoc] at this
      exact mul_inv_eq_one.1 this }
  have hc : c.labels = w := funext fun e => dite_eq_left e.2
  exact ⟨c.postcompose ψ, fun p => (c.postcompose_readPath ψ p.1).trans
    (congrArg ψ ((congrArg (EdgeLabels.read · p.1) hc).trans (h p)))⟩

/-- Pull a cocycle back along a monotone map. -/
def comap (f : P → Q) (hf : Monotone f) (c : OrdCocycle Q G) : OrdCocycle P G where
  val a b := c.val (f a) (f b)
  comp h h' := c.comp (hf h) (hf h')

@[simp] theorem comap_val (f : P → Q) (hf : Monotone f) (c : OrdCocycle Q G) (a b : P) :
    (c.comap f hf).val a b = c.val (f a) (f b) := rfl

theorem comap_readPath (c : OrdCocycle Q G) (f : P → Q) (hf : Monotone f)
    (p : List ((orderCx P).E × Bool)) :
    (c.comap f hf).readPath p = c.readPath (mapPath (orderCxMap f hf) p) := by
  induction p <;> aesop

/-- Gauge equivalent cocycles read conjugate values. -/
theorem readPath_gauge (c d : OrdCocycle P G) (k : P → G) {p : List ((orderCx P).E × Bool)}
    {x y : P} (h : ∀ e ∈ p, k e.1.1.1 * d.val e.1.1.1 e.1.1.2 = c.val e.1.1.1 e.1.1.2 * k e.1.1.2)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p x y) :
    k x * d.readPath p = c.readPath p * k y := EdgeLabels.read_gauge _ _ k h hp

/-- Parallel transport of a flat section along an edge path. -/
theorem readPath_smul {Ω : Type*} [MulAction G Ω] (c : OrdCocycle P G)
    {s : P → Ω} {p : List ((orderCx P).E × Bool)} {x y : P}
    (hs : ∀ e ∈ p, c.val e.1.1.1 e.1.1.2 • s e.1.1.2 = s e.1.1.1)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p x y) : c.readPath p • s y = s x :=
  EdgeLabels.read_smul _ hs hp

end OrdCocycle

/-- Paths on which every cocycle reads the same value are homotopic. -/
theorem htpy_of_cocycles {a b : P} {p q : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b)
    (hq : IsPath (orderCx P).src (orderCx P).tgt q a b)
    (h : ∀ ⦃G : Type u⦄ [Group G] (c : OrdCocycle P G), c.readPath p = c.readPath q) :
    Htpy (orderCx P) a b p q := by
  obtain ⟨c, hc⟩ := OrdCocycle.exists_of_monodromy a (MonoidHom.id _)
  have h1 := hc ⟨_, hp.append (isPath_revPath hq)⟩
  rw [c.readPath_append, c.readPath_revPath, h, mul_inv_cancel] at h1
  exact htpy_of_append_rev_null hp hq (Quotient.exact h1.symm)

/-- A poset is simply connected when cocycles have flat sections along each finite path. -/
theorem simplyConnected_of_flat (h : ∀ ⦃G : Type u⦄ [Group G] (c : OrdCocycle P G)
    (p : List ((orderCx P).E × Bool)), ∃ s : P → G,
      ∀ e ∈ p, c.val e.1.1.1 e.1.1.2 • s e.1.1.2 = s e.1.1.1) : SimplyConnected (orderCx P) :=
  fun _ p hp => htpy_of_cocycles hp rfl fun _ _ c =>
    let ⟨_, hs⟩ := h c p
    mul_eq_right.1 (c.readPath_smul hs hp)

/-- An explicit three-step order contraction gives simple connectedness. -/
theorem simplyConnected_orderCx_of_zigzag {f g : P → P} (hf : Monotone f) (hg : Monotone g)
    (hig : ∀ x, x ≤ g x) (hfg : ∀ x, f x ≤ g x) (d : P) (hfd : ∀ x, f x ≤ d) :
    SimplyConnected (orderCx P) :=
  simplyConnected_of_flat fun _ _ c _ => by
    refine ⟨fun x => c.val x (g x) * (c.val (f x) (g x))⁻¹ * c.val (f x) d, fun ⟨⟨⟨x, y⟩, h⟩, _⟩ _ => ?_⟩
    have h : x ≤ y := h
    have h1 := (c.comp h (hig y)).trans (c.comp (hig x) (hg h)).symm
    have h2 := (c.comp (hfg x) (hg h)).trans (c.comp (hf h) (hfg y)).symm
    change c.val x y * (c.val y (g y) * _ * _) = c.val x (g x) * _ * c.val (f x) d
    rw [← c.comp (hf h) (hfd y), ← mul_assoc, ← mul_assoc, h1, eq_inv_mul_of_mul_eq h2]
    simp [mul_assoc]

theorem isConnected_orderCx_of_zigzag {f g : P → P} (hig : ∀ x, x ≤ g x) (hfg : ∀ x, f x ≤ g x)
    (d : P) (hfd : ∀ x, f x ≤ d) : IsConnected (orderCx P) := by
  have hp a : IsPath (orderCx P).src (orderCx P).tgt
    [ordPos (hig a), ordNeg (hfg a), ordPos (hfd a)] a d := ⟨rfl, rfl, rfl, rfl⟩
  exact fun a b => ⟨_, (hp a).append (isPath_revPath (hp b))⟩

theorem simplyConnected_orderCx (d : P) (r : P → P) (hle : ∀ x, r x ≤ x) (htop : ∀ x, r x ≤ d)
    (hmono : ∀ {x y}, x ≤ y → r x ≤ r y) : SimplyConnected (orderCx P) :=
  simplyConnected_orderCx_of_zigzag (fun _ _ => hmono) monotone_id (fun _ => le_rfl) hle d htop

theorem isConnected_orderCx (d : P) (r : P → P) (hle : ∀ x, r x ≤ x) (htop : ∀ x, r x ≤ d) :
    IsConnected (orderCx P) :=
  isConnected_orderCx_of_zigzag (fun _ => le_rfl) hle d htop

/-- Simple connectedness passes along an increasing retraction. -/
theorem simplyConnected_of_retract {r : P → Q} {s : Q → P} (hr : Monotone r) (hs : Monotone s)
    (h : ∀ x, x ≤ s (r x)) (hQ : SimplyConnected (orderCx Q)) : SimplyConnected (orderCx P) :=
  fun a p hp => htpy_of_cocycles hp rfl fun _ _ c => by
    have := c.readPath_gauge (c.comap _ (hs.comp hr)) (fun x => c.val x (s (r x)))
      (fun e _ => (c.comp (h _) (hs (hr e.1.2))).trans (c.comp e.1.2 (h _)).symm) hp
    rw [show c.comap _ (hs.comp hr) = (c.comap s hs).comap r hr from rfl, OrdCocycle.comap_readPath,
      (c.comap s hs).readPath_htpy (hQ _ _ (isPath_mapPath _ hp))] at this
    exact mul_eq_right.1 (this.symm.trans (mul_one _))

theorem isConnected_of_retract {r : P → Q} {s : Q → P} (hs : Monotone s) (h : ∀ x, x ≤ s (r x))
    (hQ : IsConnected (orderCx Q)) : IsConnected (orderCx P) := fun x y =>
  let ⟨_, hp⟩ := hQ (r x) (r y)
  ⟨_, ((isPath_ordPos (h x)).append (isPath_mapPath (orderCxMap s hs) hp)).append
    (isPath_ordNeg (h y))⟩

/-- A loop inside a subposet carrying a cone is null-homotopic. -/
theorem htpy_nil_of_pathIn_cone {A : P → Prop} (g : {x : P // A x} → P) (hg : Monotone g)
    (hfg : ∀ x, x.1 ≤ g x) (d : P) (hdg : ∀ x, d ≤ g x) {v : P}
    {l : List ((orderCx P).E × Bool)} (hp : IsPath (orderCx P).src (orderCx P).tgt l v v)
    (hl : PathIn A l) : Htpy (orderCx P) v v l [] := by
  classical
  refine htpy_of_cocycles hp rfl fun _ _ c => mul_eq_right.1 (c.readPath_smul
    (s := fun x => if h : A x then c.val x (g ⟨x, h⟩) * (c.val d (g ⟨x, h⟩))⁻¹ else 1)
    (fun e he => ?_) hp)
  obtain ⟨h1, h2⟩ := hl e he
  have h : (⟨_, h1⟩ : {x // A x}) ≤ ⟨_, h2⟩ := e.1.2
  simp only [h1, h2, dite_true, smul_eq_mul]
  rw [← mul_assoc, c.comp h (hfg _), ← c.comp (hfg _) (hg h), ← c.comp (hdg _) (hg h)]
  simp

/-- A loop below one element is null-homotopic. -/
theorem htpy_nil_of_pathIn_le (d : P) {v : P} {l : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt l v v) (hl : PathIn (fun x => x ≤ d) l) :
    Htpy (orderCx P) v v l [] :=
  htpy_nil_of_pathIn_cone (A := (· ≤ d)) (fun _ => d) monotone_const (fun x => x.2) d (fun _ => le_rfl)
    hp hl

/-- The image of a loop under a map lying above a constant is null-homotopic. -/
theorem htpy_nil_mapPath_of_const_le {g : P → Q} (hg : Monotone g) (d : Q) (hd : ∀ x, d ≤ g x)
    {u : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p u u) :
    Htpy (orderCx Q) (g u) (g u) (mapPath (orderCxMap g hg) p) [] :=
  htpy_of_cocycles (isPath_mapPath _ hp) rfl fun _ _ c => (c.comap_readPath g hg p).symm.trans
    (mul_eq_right.1 ((c.comap g hg).readPath_smul (s := fun x => (c.val d (g x))⁻¹)
      (fun e _ => by
        change c.val _ _ * _ = _
        rw [← c.comp (hd e.1.1.1) (hg e.1.2)]
        simp) hp))

/-- The images of a loop under comparable maps are conjugate by the edge at the basepoint. -/
theorem htpy_loop_mapPath_le {f g : P → Q} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x ≤ g x) {u : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p u u) :
    Htpy (orderCx Q) (g u) (g u) (mapPath (orderCxMap g hg) p)
      ([ordNeg (hfg u)] ++ mapPath (orderCxMap f hf) p ++ [ordPos (hfg u)]) := by
  refine htpy_of_cocycles (isPath_mapPath _ hp) (((isPath_ordNeg _).append
    (isPath_mapPath (orderCxMap f hf) hp)).append (isPath_ordPos _)) fun _ _ c => ?_
  have := (c.comap f hf).readPath_gauge (c.comap g hg) (fun x => c.val (f x) (g x))
    (fun e _ => (c.comp (hfg _) (hg e.1.2)).trans (c.comp (hf e.1.2) (hfg _)).symm) hp
  rw [c.comap_readPath, c.comap_readPath] at this
  simpa [mul_assoc, eq_inv_mul_iff_mul_eq] using this

section Extension
variable {U A B J : P → Prop} {G Ω : Type u} [Group G] [MulAction G Ω]

/-- `c` multiplies along the chains of `U`. -/
def CocycleOn (U : P → Prop) (c : P → P → G) : Prop :=
  ∀ ⦃x y z⦄, U x → U y → U z → x ≤ y → y ≤ z → c x y * c y z = c x z

/-- `s` is invariant under the transport of `c` along the edges of `U`. -/
def FlatOn (U : P → Prop) (c : P → P → G) (s : P → Ω) : Prop :=
  ∀ ⦃x y⦄, U x → U y → x ≤ y → c x y • s y = s x

/-- A union of components of `J` is empty or all of `J`. -/
def ConnectedIn (J : P → Prop) : Prop :=
  ∀ S : P → Prop, (∀ x y, J x → J y → x ≤ y → (S x ↔ S y)) → ∀ ⦃x y⦄, J x → J y → S x → S y

/-- Every cocycle on `J` has a flat section. -/
def SimplyConnectedIn (J : P → Prop) : Prop :=
  ∀ ⦃G : Type u⦄ [Group G] (c : P → P → G), CocycleOn J c → ∃ s : P → G, FlatOn J c s

/-- Every cocycle on `B` extends to `U`. -/
def InjIn (U B : P → Prop) : Prop := ∀ ⦃G : Type u⦄ [Group G] (c : P → P → G),
  CocycleOn B c → ∃ d, CocycleOn U d ∧ ∀ x y, B x → B y → x ≤ y → d x y = c x y

/-- Every flat section over `B` extends to `U`. -/
def SurjIn (U B : P → Prop) : Prop :=
  ∀ ⦃G Ω : Type u⦄ [Group G] [MulAction G Ω] (c : OrdCocycle P G) (s : P → Ω),
    FlatOn B c.val s → ∃ t, FlatOn U c.val t ∧ ∀ x, B x → t x = s x

theorem CocycleOn.mono {c : P → P → G} (hc : CocycleOn U c) (h : ∀ x, B x → U x) :
    CocycleOn B c := fun _ _ _ hx hy hz => hc (h _ hx) (h _ hy) (h _ hz)

theorem InjIn.refl (U : P → Prop) : InjIn U U := fun _ _ c hc => ⟨c, hc, fun _ _ _ _ _ => rfl⟩

theorem SurjIn.refl (U : P → Prop) : SurjIn U U := fun _ _ _ _ _ s hs => ⟨s, hs, fun _ _ => rfl⟩

theorem InjIn.trans (hBA : ∀ x, B x → A x) (h : InjIn U A) (k : InjIn A B) : InjIn U B := by
  intro G _ c hc
  obtain ⟨d, hd, h1⟩ := k c hc
  obtain ⟨e, he, h2⟩ := h d hd
  exact ⟨e, he, fun x y hx hy hxy => (h2 x y (hBA x hx) (hBA y hy) hxy).trans (h1 x y hx hy hxy)⟩

theorem SurjIn.trans (hBA : ∀ x, B x → A x) (h : SurjIn U A) (k : SurjIn A B) : SurjIn U B := by
  intro G Ω _ _ c s hs
  obtain ⟨t, ht, h1⟩ := k c s hs
  obtain ⟨v, hv, h2⟩ := h c t ht
  exact ⟨v, hv, fun x hx => (h2 x (hBA x hx)).trans (h1 x hx)⟩

theorem ConnectedIn.union (hA : ConnectedIn A) (hB : ConnectedIn B) {j : P} (ha : A j) (hb : B j) :
    ConnectedIn fun x => A x ∨ B x := by
  intro S hS x y hx hy
  have h1 := hA S fun x y hx hy => hS x y (.inl hx) (.inl hy)
  have h2 := hB S fun x y hx hy => hS x y (.inr hx) (.inr hy)
  grind

/-- Two flat sections over a connected subposet differ by a constant. -/
theorem FlatOn.ratio (hJ : ConnectedIn J) {c : P → P → G} {s t : P → G} (hs : FlatOn J c s)
    (ht : FlatOn J c t) {x y : P} (hx : J x) (hy : J y) : (s y)⁻¹ * t y = (s x)⁻¹ * t x := by
  refine hJ (fun y => (s y)⁻¹ * t y = (s x)⁻¹ * t x) (fun a b ha hb h => ?_) hx hy rfl
  rw [← hs ha hb h, ← ht ha hb h]
  simp [mul_assoc]

/-- The van Kampen step for simple connectedness. -/
theorem SimplyConnectedIn.union (hmix : ∀ x y, x ≤ y → U x → U y → A x ∧ A y ∨ B x ∧ B y)
    (hA : SimplyConnectedIn A) (hB : SimplyConnectedIn B) (hAU : ∀ x, A x → U x)
    (hBU : ∀ x, B x → U x) (hJ : ConnectedIn fun x => A x ∧ B x) : SimplyConnectedIn U := by
  classical
  intro G _ c hc
  obtain ⟨s, hs⟩ := hA c (hc.mono hAU)
  obtain ⟨t, ht⟩ := hB c (hc.mono hBU)
  obtain ⟨k, hk⟩ : ∃ k, ∀ x, A x → B x → s x = t x * k := by
    by_cases h : ∃ j, A j ∧ B j
    · obtain ⟨j, hj⟩ := h
      refine ⟨(t j)⁻¹ * s j, fun x ha hb => ?_⟩
      rw [FlatOn.ratio hJ (fun x y hx hy => ht hx.2 hy.2) (fun x y hx hy => hs hx.1 hy.1)
        ⟨ha, hb⟩ hj]
      simp
    · exact ⟨1, fun x ha hb => (h ⟨x, ha, hb⟩).elim⟩
  refine ⟨fun x => if A x then s x else t x * k, fun x y hx hy hxy => ?_⟩
  rcases hmix x y hxy hx hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa [h1, h2] using hs h1 h2 hxy
  · have key z (hz : B z) : (if A z then s z else t z * k) = t z * k := by
      split_ifs with h
      · exact hk z h hz
      · rfl
    dsimp only
    rw [key _ h1, key _ h2, smul_eq_mul, ← mul_assoc]
    exact congrArg (· * k) (ht h1 h2 hxy)

/-- Extending a cocycle over a piece attached along a simply connected intersection. -/
theorem InjIn.union (hmix : ∀ x y, x ≤ y → U x → U y → A x ∧ A y ∨ B x ∧ B y)
    (hJ : SimplyConnectedIn fun x => A x ∧ B x) : InjIn U A := by
  classical
  intro G _ c hc
  obtain ⟨s, hs⟩ := hJ c (hc.mono fun _ h => h.1)
  refine ⟨fun x y => if A x ∧ A y then c x y else s x * (s y)⁻¹, fun x y z hx hy hz h h' => ?_,
    fun x y hx hy _ => ite_eq_left ⟨hx, hy⟩⟩
  have key {x y} (h : x ≤ y) (hx : B x) (hy : B y) :
      (if A x ∧ A y then c x y else s x * (s y)⁻¹) = s x * (s y)⁻¹ := by
    split_ifs with i
    · exact eq_mul_inv_of_mul_eq (hs ⟨i.1, hx⟩ ⟨i.2, hy⟩ h)
    · rfl
  by_cases i : A x ∧ A y ∧ A z
  · simp [i, hc i.1 i.2.1 i.2.2 h h']
  · have := hmix x y h hx hy
    have := hmix y z h' hy hz
    have := hmix x z (h.trans h') hx hz
    simp only [key h (by tauto) (by tauto), key h' (by tauto) (by tauto),
      key (h.trans h') (by tauto) (by tauto)]
    simp

/-- A monotone retraction pulls cocycles back. -/
theorem InjIn.of_retraction (r : P → P) (hr : ∀ x y, U x → U y → x ≤ y → r x ≤ r y)
    (hB : ∀ x, U x → B (r x)) (hfix : ∀ x, B x → r x = x) : InjIn U B := fun _ _ c hc =>
  ⟨fun x y => c (r x) (r y), fun x y z hx hy hz h h' => hc (hB x hx) (hB y hy) (hB z hz)
    (hr x y hx hy h) (hr y z hy hz h'), fun x y hx hy _ => by simp only [hfix x hx, hfix y hy]⟩

theorem SurjIn.of_retraction (r : P → P) (hr : ∀ x y, U x → U y → x ≤ y → r x ≤ r y)
    (hB : ∀ x, U x → B (r x)) (hfix : ∀ x, B x → r x = x) (hle : ∀ x, x ≤ r x) :
    SurjIn U B := by
  intro G Ω _ _ c s hs
  refine ⟨fun x => c.val x (r x) • s (r x), fun x y hx hy h => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [← hs (hB x hx) (hB y hy) (hr x y hx hy h), smul_smul, smul_smul, c.comp h (hle y),
      c.comp (hle x) (hr x y hx hy h)]
  · simp [hfix x hx]

/-- Extending over a maximal element with connected nonempty link. -/
theorem SurjIn.of_maximal {t : P} (hmax : ∀ x, U x → t ≤ x → x = t)
    (hne : ∃ x, U x ∧ x ≤ t ∧ x ≠ t) (hconn : ConnectedIn fun x => U x ∧ x ≤ t ∧ x ≠ t) :
    SurjIn U fun x => U x ∧ x ≠ t := by
  classical
  intro G Ω _ _ c s hs
  obtain ⟨j, hj⟩ := hne
  have key x (hx : U x) (h : x ≤ t) (hxt : x ≠ t) : (c.val x t)⁻¹ • s x = (c.val j t)⁻¹ • s j := by
    refine hconn (fun x => (c.val x t)⁻¹ • s x = (c.val j t)⁻¹ • s j) (fun a b ha hb h => ?_) hj
      ⟨hx, h, hxt⟩ rfl
    rw [← c.comp h hb.2.1, ← hs ⟨ha.1, ha.2.2⟩ ⟨hb.1, hb.2.2⟩ h]
    simp [mul_smul]
  refine ⟨fun x => if x = t then (c.val j t)⁻¹ • s j else s x, fun x y hx hy h => ?_,
    fun x hx => ite_eq_right hx.2⟩
  by_cases hy' : y = t
  · subst hy'
    by_cases hx' : x = y
    · simp [hx']
    · simp [hx', ← key x hx h hx']
  · have hx' : x ≠ t := fun i => hy' (hmax y hy (i ▸ h))
    simpa [hx', hy'] using hs ⟨hx, hx'⟩ ⟨hy, hy'⟩ h

end Extension

/-! ### Order complexes -/

theorem connectedIn_of_isConnected {J : P → Prop} (h : IsConnected (orderCx {x // J x})) :
    ConnectedIn J := by
  intro S hS x y hx hy
  obtain ⟨p, hp⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
  induction p generalizing x with
  | nil => cases hp; exact id
  | cons e p ih =>
    obtain ⟨⟨⟨a, b⟩, hab : a ≤ b⟩, _ | _⟩ := e <;> obtain ⟨h1, h2⟩ := hp
    · obtain rfl : x = b := congrArg Subtype.val h1
      exact fun h => ih a.2 h2 ((hS _ _ a.2 b.2 hab).2 h)
    · obtain rfl : x = a := congrArg Subtype.val h1
      exact fun h => ih b.2 h2 ((hS _ _ a.2 b.2 hab).1 h)

theorem simplyConnectedIn_of_simplyConnected {J : P → Prop}
    (h0 : IsConnected (orderCx {x // J x})) (h : SimplyConnected (orderCx {x // J x})) :
    SimplyConnectedIn J := by
  classical
  intro G _ c hc
  by_cases hJ : ∃ a, J a
  · obtain ⟨a, ha⟩ := hJ
    obtain ⟨k, -, hk⟩ := OrdCocycle.exists_potential_of_simplyConnected
      ⟨fun x y : {x // J x} => c x y, fun {a b d} h h' => hc a.2 b.2 d.2 h h'⟩ h0 h ⟨a, ha⟩
    refine ⟨fun x => if hx : J x then (k ⟨x, hx⟩)⁻¹ else 1, fun x y hx hy hxy => ?_⟩
    have := hk (p := ⟨x, hx⟩) (q := ⟨y, hy⟩) hxy
    simp [hx, hy, ← this]
  · exact ⟨1, fun x y hx => (hJ ⟨x, hx⟩).elim⟩

section Exhaustion
open Filter
variable {D : ℕ → P → Prop} (hD : ∀ x, ∀ᶠ n in atTop, D n x)
include hD

theorem isConnected_of_connectedIn (h : ∀ n, ConnectedIn (D n)) : IsConnected (orderCx P) := by
  intro x y
  obtain ⟨n, hx, hy⟩ := ((hD x).and (hD y)).exists
  exact h n (fun y => ∃ p, IsPath (orderCx P).src (orderCx P).tgt p x y)
    (fun _ _ _ _ h => ⟨fun ⟨_, i⟩ => ⟨_, i.append (isPath_ordPos h)⟩,
      fun ⟨_, i⟩ => ⟨_, i.append (isPath_ordNeg h)⟩⟩) hx hy ⟨[], rfl⟩

theorem simplyConnected_of_simplyConnectedIn (h : ∀ n, SimplyConnectedIn (D n)) :
    SimplyConnected (orderCx P) := simplyConnected_of_flat fun _ _ c p => by
  obtain ⟨n, hn⟩ := ((eventually_all_finite p.finite_toSet).2 fun e _ =>
    (hD e.1.1.1).and (hD e.1.1.2)).exists
  obtain ⟨s, hs⟩ := h n c.val fun _ _ _ _ _ _ => c.comp
  exact ⟨s, fun e he => hs (hn e he).1 (hn e he).2 e.1.2⟩

/-- A map through which every cocycle factors up to gauge is injective on fundamental groups. -/
theorem pi1Map_injective_of_cocycles {f : Q → P} (hf : Monotone f)
    (h : ∀ ⦃G : Type u⦄ [Group G] (c : OrdCocycle Q G), ∃ (d : ℕ → P → P → G) (k : Q → G),
      (∀ n, CocycleOn (D n) (d n)) ∧ ∀ n x y, x ≤ y → k x * d n (f x) (f y) = c.val x y * k y)
    (y : Q) : Function.Injective (pi1Map (orderCxMap f hf) y) := by
  refine (injective_iff_map_eq_one _).2 ?_
  rintro ⟨p⟩ hp
  obtain ⟨c, hc⟩ := OrdCocycle.exists_of_monodromy y (MonoidHom.id _)
  obtain ⟨d, k, hd, h⟩ := h c
  let e : OrdCocycle P (Filter.Germ (atTop : Filter ℕ) (Pi1 (orderCx Q) y)) :=
    ⟨fun x y => ↑fun n => d n x y, fun {x y z} h h' => Filter.Germ.coe_eq.2 (by
      filter_upwards [hD x, hD y, hD z] with n hx hy hz using hd n hx hy hz h h')⟩
  let φ : Pi1 (orderCx Q) y →* Filter.Germ (atTop : Filter ℕ) (Pi1 (orderCx Q) y) :=
    ⟨⟨fun z => ↑z, rfl⟩, fun _ _ => rfl⟩
  have := (c.postcompose φ).readPath_gauge (e.comap f hf) (φ ∘ k) (fun a _ =>
    congrArg Filter.Germ.ofFun (funext fun n => h n _ _ a.1.2)) p.2
  rw [e.comap_readPath, e.readPath_htpy (Quotient.exact hp), c.postcompose_readPath, hc] at this
  exact Filter.Germ.const_inj.1 (mul_eq_right.1 (this.symm.trans (mul_one _)))

end Exhaustion

/-- A map from a connected poset along which flat sections descend is surjective on
fundamental groups. -/
theorem pi1Map_surjective_of_flat (hQ : IsConnected (orderCx Q))
    {f : Q → P} (hf : Monotone f)
    (h : ∀ ⦃G Ω : Type u⦄ [Group G] [MulAction G Ω] (c : OrdCocycle P G) (s : Q → Ω),
      (∀ x y, x ≤ y → c.val (f x) (f y) • s y = s x) →
        ∃ t : P → Ω, (∀ x y, x ≤ y → c.val x y • t y = t x) ∧ ∀ x, t (f x) = s x) (y : Q) :
    Function.Surjective (pi1Map (orderCxMap f hf) y) := by
  obtain ⟨c, hc⟩ := OrdCocycle.exists_of_monodromy (f y) (MonoidHom.id _)
  choose d hd using hQ y
  let H : Subgroup (Pi1 (orderCx P) (f y)) := (pi1Map (orderCxMap f hf) y).range
  let r q := c.readPath (mapPath (orderCxMap f hf) q)
  have hr p (hp : IsPath (orderCx Q).src (orderCx Q).tgt p y y) : r p ∈ H :=
    ⟨.mk ⟨p, hp⟩, (hc _).symm⟩
  obtain ⟨t, ht, hts⟩ := h c (fun x => QuotientGroup.mk (s := H) (r (d x))⁻¹) fun a b hab => by
    have h := hr _ (((hd a).append (isPath_ordPos hab)).append (isPath_revPath (hd b)))
    simp only [r, mapPath_append, mapPath_revPath, c.readPath_append, c.readPath_revPath] at h
    rw [show c.readPath (mapPath _ [ordPos hab]) = c.val (f a) (f b) from mul_one _] at h
    exact (QuotientGroup.eq (s := H) (a := _ * _)).2 (H.inv_mem_iff.1 (by simpa [mul_assoc] using h))
  change ∀ z : Pi1 (orderCx P) (f y), z ∈ H
  rintro ⟨p⟩
  have h1 := c.readPath_smul (fun e _ => ht _ _ e.1.2) p.2
  rw [hc, hts] at h1
  have hK := hr _ (hd y)
  have h2 := QuotientGroup.eq (s := H).1 h1.symm
  rw [inv_inv, H.mul_mem_cancel_left hK] at h2
  exact (H.mul_mem_cancel_right (H.inv_mem hK)).1 h2

end
/-! Transfer vanishing through a commuting square whose target vertical
map admits a cellular left inverse. Pending final Lean verification. -/

variable {X Y Z X' Y' : Complex2.{u}}

theorem hom_retraction_square (f : Hom X Y) (g : Hom X' Y')
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) : r.comp (g.comp a) = f := by
  rw [← hsq]
  apply Hom.ext'
  · exact funext fun x => hV _
  · exact funext fun x => hE _
  · exact funext fun x => hF _

theorem zeroPi2_of_retraction_square (f : Hom X Y) (g : Hom X' Y')
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) (hz : ZeroPi2 g) : ZeroPi2 f := by
  have H := (by
    intro x c hc
    have he : Finsupp.mapDomain (univLift X (r.comp (g.comp a)) x).onF c =
        Finsupp.mapDomain (univLift Y' r _).onF
          (Finsupp.mapDomain (univLift X (g.comp a) x).onF c) := by
      rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_congr fun F _ => (univLiftF_comp r (g.comp a) x F).symm
    have hz'  := (zeroPi2_comp_right g a hz) x c hc
    simp_all : ZeroPi2 (r.comp (g.comp a)))
  grind [hom_retraction_square]

theorem pi1Trivial_of_retraction_square (f : Hom X Y) (g : Hom X' Y')
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) (hz : Pi1Trivial g) : Pi1Trivial f := by
  have H := Pi1Trivial.comp_left r (by
    intro x p hp
    simpa  [mapPath_comp, Hom.comp] using hz _ _ (isPath_mapPath a hp) : Pi1Trivial (g.comp a))
  grind [hom_retraction_square]

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! A connected simply connected cellular covering is the actual path-class universal cover. -/

variable {D K : Complex2.{u}} {p : Hom D K} {d₀ : D.V}

theorem coverV_surjective (hcov : IsCovering p) (hconn : IsConnected D) :
    Function.Surjective (coverV hcov (d₀ := d₀) rfl) := by
  intro v
  obtain ⟨m, hm⟩ := hconn d₀ v
  exact ⟨UV.mk (pathFromMap p d₀ hm), coverV_eq hcov rfl ⟨m, hm, rfl⟩⟩

theorem coverF_injective (hcov : IsCovering p) (hsc : SimplyConnected D) :
    Function.Injective (coverF hcov (d₀ := d₀) rfl) := by
  intro c d he
  apply Subtype.ext
  apply Prod.ext
  · apply (by
    intro c d
    induction c using UV.ind with
    | h q =>
      induction d using UV.ind with
      | h r =>
        intro he
        obtain ⟨m, hm, hmq⟩ := coverV_spec hcov rfl q
        obtain ⟨n, hn, hnr⟩ := coverV_spec hcov rfl r
        rw [← he] at hn
        have hh := htpy_mapPath_of_pi1Trivial (fun a l hl => mapPath_htpy p (hsc a l hl)) hm hn
        apply UV.sound
        have hend := onV_coverV hcov rfl (UV.mk q)
        simp_all : Function.Injective (coverV hcov (d₀ := d₀) rfl))
    rw [← base_coverF, ← base_coverF, he]
  · rw [← onF_coverF hcov rfl c, ← onF_coverF hcov rfl d, he]

/-- Identify a lifted face by its projected cell and its lifted base vertex. -/
theorem coverF_eq_of_base_and_image (hcov : IsCovering p) (c : UF K (p.onV d₀))
    (g : D.F) (himage : p.onF g = c.1.2)
    (hbase : D.base g = coverV hcov (d₀ := d₀) rfl c.1.1) :
    coverF hcov (d₀ := d₀) rfl c = g := by
  grind [coverF]

end FiniteChains.Comb
section
end

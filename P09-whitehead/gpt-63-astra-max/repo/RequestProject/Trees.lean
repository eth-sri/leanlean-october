module

public import RequestProject.UniversalChains

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Comb.SpanningTree

section
variable {X Y : Complex2.{u}}

/-! ### Extending a spanning tree along a subcomplex inclusion -/
/-! ### Distance to the image of a subcomplex -/

/-- The lengths of the edge paths from `a` to the image of `X`. -/
def imReach (h : Hom X Y) a :=
  {n | ∃ p : List (Y.E × Bool), p.length = n ∧ ∃ x : X.V, IsPath Y.src Y.tgt p a (h.onV x)}

/-- The distance from a vertex of `Y` to the image of `X`. -/
def imDist (h : Hom X Y) a := sInf (imReach h a)

section
variable (h : Hom X Y) (hconn : IsConnected Y) (x₀ : X.V)

section

include hconn x₀

theorem imReach_nonempty a : (imReach h a).Nonempty := by
  obtain ⟨p, hp⟩ := hconn a (h.onV x₀)
  exact ⟨p.length, p, rfl, x₀, hp⟩

theorem imDist_mem a : imDist h a ∈ imReach h a :=
  Nat.sInf_mem (imReach_nonempty h hconn x₀ a)

end

theorem imDist_le {a : Y.V} {p : List (Y.E × Bool)} {x : X.V}
    (hp : IsPath Y.src Y.tgt p a (h.onV x)) : imDist h a ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, x, hp⟩

theorem imDist_image x : imDist h (h.onV x) = 0 :=
  Nat.le_zero.1 (imDist_le h (p := []) rfl)

include hconn x₀ in
theorem exists_pre {a : Y.V} (hz : imDist h a = 0) : ∃ x : X.V, a = h.onV x := by
  obtain ⟨p, hlen, x, hp⟩ := imDist_mem h hconn x₀ a
  simp_all

/-- A choice of preimage of a vertex at distance zero from the image. -/
def imPre {a : Y.V} (hz : imDist h a = 0) :=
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
  have hne : p ≠ [] := by
    intro hp0
    subst hp0
    exact ha (by simpa using hlen.symm)
  obtain ⟨g, q, rfl⟩ : ∃ (g : Y.E × Bool) (q : List (Y.E × Bool)), p = g :: q := by
    cases p with
    | nil => exact absurd rfl hne
    | cons g q => exact ⟨g, q, rfl⟩
  obtain ⟨hgs, hq⟩ := hp
  refine ⟨g, hgs.symm, ?_⟩
  have h1 := imDist_le h hq
  have h2 : imDist h a ≤ imDist h (germTgt Y.src Y.tgt g) + 1 := by
    obtain ⟨q', hlen', x', hq'⟩ := imDist_mem h hconn x₀ (germTgt Y.src Y.tgt g)
    have hpath : IsPath Y.src Y.tgt (g :: q') a (h.onV x') := ⟨hgs, hq'⟩
    have := imDist_le h hpath
    simpa [hlen'] using this
  have h3 : q.length + 1 = imDist h a := by
    simp only [List.length_cons] at hlen
    omega
  omega

/-- The edge towards the image chosen at a vertex outside the image. -/
def upChoice {a : Y.V} (ha : imDist h a ≠ 0) :=
  Classical.choose (imDist_step h hconn x₀ ha)

theorem upChoice_src {a : Y.V} (ha : imDist h a ≠ 0) :
    germSrc Y.src Y.tgt (upChoice h hconn x₀ ha) = a :=
  (Classical.choose_spec (imDist_step h hconn x₀ ha)).1

theorem upChoice_dist {a : Y.V} (ha : imDist h a ≠ 0) :
    imDist h (germTgt Y.src Y.tgt (upChoice h hconn x₀ ha)) + 1 = imDist h a :=
  (Classical.choose_spec (imDist_step h hconn x₀ ha)).2

variable (T : SpanningTree X)

/-! ### The extended height and the extended tree edges -/

/-- The height function of the extended tree: the old height on the image, and one more than
the height of the next vertex towards the image elsewhere. -/
def extHt a :=
  if hz : imDist h a = 0 then T.ht (imPre h hconn x₀ hz)
  else extHt (germTgt Y.src Y.tgt (upChoice h hconn x₀ hz)) + 1
  termination_by imDist h a
  decreasing_by
    have := upChoice_dist h hconn x₀ hz
    omega

theorem extHt_of_zero {a : Y.V} (hz : imDist h a = 0) :
    extHt h hconn x₀ T a = T.ht (imPre h hconn x₀ hz) := by
  simp_all [extHt]

theorem extHt_of_ne {a : Y.V} (hz : imDist h a ≠ 0) :
    extHt h hconn x₀ T a =
      extHt h hconn x₀ T (germTgt Y.src Y.tgt (upChoice h hconn x₀ hz)) + 1 := by
  rw [extHt]
  exact dif_neg hz

include hconn x₀ in
theorem extHt_image (hV : Function.Injective h.onV) x :
    extHt h hconn x₀ T (h.onV x) = T.ht x := by
  have hz := imDist_image h x
  rw [extHt_of_zero h hconn x₀ T hz]
  have := (imPre_spec h hconn x₀ hz).symm
  rw [hV this]

theorem imPre_ne_root {a : Y.V} (ha : a ≠ h.onV T.root) (hz : imDist h a = 0) :
    imPre h hconn x₀ hz ≠ T.root := fun hr =>
  ha ((imPre_spec h hconn x₀ hz).trans (congrArg h.onV hr))

/-- The tree edge of the extended tree. -/
def extUp a ha :=
  if hz : imDist h a = 0 then
    (h.onE (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).1,
      (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).2)
  else upChoice h hconn x₀ hz

theorem extUp_of_zero {a : Y.V} ha hz :
    extUp h hconn x₀ T a ha =
      (h.onE (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).1,
        (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).2) := by
  simp_all [extUp]

theorem extUp_of_ne {a : Y.V} ha (hz : imDist h a ≠ 0) :
    extUp h hconn x₀ T a ha = upChoice h hconn x₀ hz := dif_neg hz

/-- The extension of a spanning tree of a subcomplex to the ambient complex. -/
def extend (hV : Function.Injective h.onV) : SpanningTree Y where
  root := h.onV T.root
  ht := extHt h hconn x₀ T
  isTree := fun e => ∃ (a : Y.V) (ha : a ≠ h.onV T.root), (extUp h hconn x₀ T a ha).1 = e
  up := extUp h hconn x₀ T
  ht_root := by simp_all [extHt_image, T.ht_root]
  ht_eq_zero := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extHt_of_zero h hconn x₀ T hz] at ha
      exact (imPre_spec h hconn x₀ hz).trans (congrArg h.onV (T.ht_eq_zero _ ha))
    · simp_all [extHt_of_ne]
  up_src := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extUp_of_zero, germSrc_onE, T.up_src]
      exact (imPre_spec h hconn x₀ hz).symm
    · rw [extUp_of_ne]
      exact upChoice_src h hconn x₀ hz
  up_ht := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extUp_of_zero, germTgt_onE,
        extHt_image h hconn x₀ T hV, extHt_of_zero h hconn x₀ T hz]
      exact T.up_ht ..
    · simp_all [extUp_of_ne, extHt_of_ne]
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
      exact (T.isTree_iff e).2 ⟨_, imPre_ne_root h hconn x₀ T ha hz, hE hae⟩
    · exfalso
      apply hz
      rw [extUp_of_ne h hconn x₀ T ha hz] at hae
      have hsrc := upChoice_src h hconn x₀ hz
      revert hae hsrc
      generalize upChoice h hconn x₀ hz = g
      obtain ⟨e', b⟩ := g
      intro hae hsrc
      simp only at hae
      subst hae
      rw [← hsrc, germSrc_onE h (e, b)]
      exact imDist_image h _
  · intro he
    obtain ⟨x, hx, hxe⟩ := (T.isTree_iff e).1 he
    have hne := fun hc => hx (hV hc)
    refine ⟨h.onV x, hne, ?_⟩
    have hz := imDist_image h x
    rw [extUp_of_zero h hconn x₀ T hne hz]
    have key : ∀ y hy, y = x → (T.up y hy).1 = e := by
      simp_all
    exact congrArg h.onE (key _ _ (hV (imPre_spec h hconn x₀ hz)).symm)

end

variable {h : Hom X Y} {T : SpanningTree X} {T' : SpanningTree Y}
  (hiff : ∀ e : X.E, T'.isTree (h.onE e) ↔ T.isTree e)

/-! ### The induced inclusion of the collapsed presentations -/

/-- The generators of the collapse of `X` are generators of the collapse of `Y`, as soon as the
spanning tree of `Y` meets `X` exactly in the spanning tree of `X`. -/
def nonTreeIncl (e : NonTree T) : NonTree T' :=
  ⟨h.onE e.1, fun hc => e.2 ((hiff e.1).1 hc)⟩

theorem nonTreeIncl_injective (hE : Function.Injective h.onE) :
    Function.Injective (nonTreeIncl hiff) := fun a b hab => Subtype.ext (hE (congrArg Subtype.val hab))

/-- The letter spelled by an oriented edge is transported by the inclusion of generators. -/
theorem germWord_onE g :
    germWord T' (h.onE g.1, g.2) = FreeGroup.map (nonTreeIncl hiff) (germWord T g) := by
  obtain ⟨e, b⟩ := g
  by_cases hT : T.isTree e
  · simp_all [germWord]
  · have hT' := fun hc => hT ((hiff e).1 hc)
    cases b <;> simp_all [germWord, hT', nonTreeIncl]

/-- **The word spelled by an edge path is transported by the inclusion of generators.** -/
theorem pathWord_mapPath l :
    pathWord T' (mapPath h l) = FreeGroup.map (nonTreeIncl hiff) (pathWord T l) := by
  induction l with
  | nil => simp [mapPath]
  | cons g l ih =>
      have hcons : mapPath h (g :: l) = (h.onE g.1, g.2) :: mapPath h l := rfl
      simp [hcons, pathWord_cons, ih, germWord_onE hiff g, map_mul]

/-- **The relators of the collapse of `X` are relators of the collapse of `Y`.**  Together with
`FiniteChains.Comb.SpanningTree.nonTreeIncl_injective` this exhibits the collapse of `X` as a
subpresentation of the collapse of `Y`, in the sense used by `FiniteChains.PresChain`. -/
theorem treeRel_onF f :
    treeRel T' (h.onF f) = FreeGroup.map (nonTreeIncl hiff) (treeRel T f) := by
  have hatt : Y.att (h.onF f) = mapPath h (X.att f) := h.att_onF f
  rw [treeRel, hatt, pathWord_mapPath, treeRel]

end

/-! ### Condition (1) of Theorem A for chains of arbitrary two-complexes -/
/-! ### Compatible spanning trees along a chain -/

/-- **A spanning tree of the first stage of a chain extends to all stages**, each tree meeting
the previous stage exactly in the previous tree. -/
theorem exists_compatible_trees (X : ℕ → Complex2) (inc : ∀ r, Hom (X r) (X (r + 1)))
    (hconn : ∀ r, IsConnected (X r)) (hV : ∀ r, Function.Injective (inc r).onV)
    (hE : ∀ r, Function.Injective (inc r).onE) T₀ :
    ∃ T : ∀ r, SpanningTree (X r), T 0 = T₀ ∧
      ∀ r e, (T (r + 1)).isTree ((inc r).onE e) ↔ (T r).isTree e := by
  have step : ∀ r (Tr : SpanningTree (X r)), ∃ T' : SpanningTree (X (r + 1)),
      ∀ e : (X r).E, T'.isTree ((inc r).onE e) ↔ Tr.isTree e := by
    intro r Tr
    obtain ⟨T', -, hT'⟩ :=
      exists_extension (inc r) (hconn (r + 1)) Tr.root Tr (hV r) (hE r)
    exact ⟨T', hT'⟩
  choose next hnext using step
  refine ⟨fun r => Nat.rec T₀ (fun r Tr => next r Tr) r, rfl, ?_⟩
  simp_all

end FiniteChains.Comb.SpanningTree

namespace FiniteChains.Comb

variable {X Y : Complex2.{u}}

/-! A fresh loop or a fresh face survives collapse of compatible spanning
trees. Ordinary strictness by a fresh edge alone would not suffice. -/

def FreshLoopOrFace (h : Hom X Y) :=
  (∃ e : Y.E, Y.src e = Y.tgt e ∧ e ∉ Set.range h.onE) ∨
    ∃ f : Y.F, f ∉ Set.range h.onF

namespace SpanningTree

theorem height_step_of_isTree (T : SpanningTree X) {e : X.E} (he : T.isTree e) :
    T.ht (X.src e) + 1 = T.ht (X.tgt e) ∨
      T.ht (X.tgt e) + 1 = T.ht (X.src e) := by
  obtain ⟨a, ha, hea⟩ := (T.isTree_iff e).mp he
  have hs := T.up_src a ha
  have hh := T.up_ht a ha
  grind [germSrc, germTgt]

theorem not_isTree_of_loop (T : SpanningTree X) {e : X.E}
    (he : X.src e = X.tgt e) : ¬T.isTree e := by
  intro ht
  have hs := T.height_step_of_isTree ht
  simp_all

theorem nonTree_or_face_fresh {h : Hom X Y} {T : SpanningTree X}
    {U : SpanningTree Y} (ht : ∀ e, U.isTree (h.onE e) ↔ T.isTree e)
    (hp : FreshLoopOrFace h) :
    (∃ a : NonTree U, a ∉ Set.range (nonTreeIncl ht)) ∨
      ∃ f : Y.F, f ∉ Set.range h.onF := by
  rcases hp with ⟨e, hloop, he⟩ | hf
  · left
    refine ⟨⟨e, U.not_isTree_of_loop hloop⟩, ?_⟩
    rintro ⟨a, ha⟩
    exact he ⟨a.val, congrArg Subtype.val ha⟩
  · exact Or.inr hf

end SpanningTree

end FiniteChains.Comb

namespace FiniteChains.Comb.RelativeTreeExtension

open SpanningTree
variable {D : Complex2} (T : SpanningTree D)

section
variable {Z S : Type}

/-! Undo a spanning-tree collapse relative to the original complex.
New generators are actual loops at the original tree root. An old
non-tree generator is read as its edge prefixed and suffixed by tree
paths. Original vertices, edges and two-cells are retained literally. -/

def source : D.E ⊕ Z → D.V := Sum.elim D.src fun _ => T.root

def target : D.E ⊕ Z → D.V := Sum.elim D.tgt fun _ => T.root

def loopGraph : Complex2 where
  V := D.V
  E := D.E ⊕ Z
  F := PEmpty
  src := source T
  tgt := target T
  base := PEmpty.elim
  att := PEmpty.elim
  att_isLoop f := PEmpty.elim f

def oldPath (l : List (D.E × Bool)) : List ((D.E ⊕ Z) × Bool) :=
  l.map fun e => (Sum.inl e.1, e.2)

theorem oldPath_isPath {l : List (D.E × Bool)} {a b : D.V}
    (hl : IsPath D.src D.tgt l a b) :
    IsPath (source T) (target T) (oldPath (Z := Z) l) a b :=
  FiniteChains.Comb.isPath_map (fun x : D.V => x)
    Sum.inl (fun _ => rfl) (fun _ => rfl) hl

def generatorLoop : NonTree T ⊕ Z → List ((D.E ⊕ Z) × Bool)
  | Sum.inl e => oldPath (conjPath T [(e.val, true)] (D.src e.val) (D.tgt e.val))
  | Sum.inr z => [(Sum.inr z, true)]

theorem generatorLoop_isPath (a : NonTree T ⊕ Z) :
    IsPath (source T) (target T) (generatorLoop T a) T.root T.root := by
  cases a with
  | inl e => exact oldPath_isPath T (conjPath_isLoop T (isPath_single (e.val, true)))
  | inr z => exact ⟨rfl, rfl⟩

def signedLoop (e : (NonTree T ⊕ Z) × Bool) :=
  if e.2 then generatorLoop T e.1 else revPath (X := loopGraph (Z := Z) T) (generatorLoop T e.1)

theorem signedLoop_isPath (e : (NonTree T ⊕ Z) × Bool) :
    IsPath (source T) (target T) (signedLoop T e) T.root T.root := by
  rcases e with ⟨a, b⟩
  cases b
  · exact isPath_revPath (X := loopGraph (Z := Z) T) (generatorLoop_isPath T a)
  · exact generatorLoop_isPath T a

def readWord (l : List ((NonTree T ⊕ Z) × Bool)) :=
  l.flatMap (signedLoop T)

theorem readWord_isPath (l : List ((NonTree T ⊕ Z) × Bool)) :
    IsPath (source T) (target T) (readWord T l) T.root T.root := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (signedLoop_isPath T a).append ih

variable (extra : S → FreeGroup (NonTree T ⊕ Z))

def complex : Complex2 where
  V := D.V
  E := D.E ⊕ Z
  F := D.F ⊕ S
  src := source T
  tgt := target T
  base := Sum.elim D.base fun _ => T.root
  att := Sum.elim (fun f => oldPath (D.att f)) fun s => readWord T (extra s).toWord
  att_isLoop := by
    intro f
    cases f with
    | inl f => exact oldPath_isPath T (D.att_isLoop f)
    | inr s => exact readWord_isPath T (extra s).toWord

def oldInclusion : Hom D (complex T extra) where
  onV := id
  onE := Sum.inl
  onF := Sum.inl
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

def tree : SpanningTree (complex T extra) where
  root := T.root
  ht := T.ht
  isTree := Sum.elim T.isTree fun _ => False
  up a ha := (Sum.inl (T.up a ha).1, (T.up a ha).2)
  ht_root := T.ht_root
  ht_eq_zero := T.ht_eq_zero
  up_src := fun a ha => T.up_src a ha
  up_ht := fun a ha => T.up_ht a ha
  isTree_iff := by
    intro e
    cases e with
    | inl e =>
        change T.isTree e ↔ ∃ a ha, Sum.inl (T.up a ha).1 = Sum.inl e
        simpa using T.isTree_iff e
    | inr z =>
        simp

theorem tree_old e :
    (tree T extra).isTree ((oldInclusion T extra).onE e) ↔ T.isTree e := Iff.rfl

def generatorEquiv : NonTree (tree T extra) ≃ NonTree T ⊕ Z where
  toFun e := match e with
    | ⟨Sum.inl e, he⟩ => Sum.inl ⟨e, he⟩
    | ⟨Sum.inr z, _⟩ => Sum.inr z
  invFun a := match a with
    | Sum.inl e => ⟨Sum.inl e.val, e.property⟩
    | Sum.inr z => ⟨Sum.inr z, not_false⟩
  left_inv e := by rcases e with ⟨e | z, he⟩ <;> rfl
  right_inv a := by cases a <;> rfl

theorem oldPath_collapsed l :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (oldPath l)) =
        FreeGroup.map Sum.inl (pathWord T l) := by
  erw [pathWord_mapPath (tree_old T extra), FreeGroup.map.comp]
  rfl

theorem generatorLoop_collapsed a :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (generatorLoop T a)) = FreeGroup.of a := by
  cases a with
  | inl e =>
      simp [generatorLoop, oldPath_collapsed, conjPath, pathWord_append, pathWord_revPath, pathWord_cons, germWord, e.property]
  | inr z =>
      change FreeGroup.map (generatorEquiv T extra)
        (pathWord (tree T extra) [(Sum.inr z, true)]) = _
      simp [pathWord_cons, pathWord_nil, germWord, tree, generatorEquiv]

theorem readWord_collapsed l :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (readWord T l)) = FreeGroup.mk l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨a, b⟩
      cases b
      · have happ := pathWord_append (tree T extra)
          (revPath (generatorLoop T a)) (readWord T l)
        have hrev := pathWord_revPath (tree T extra) (generatorLoop T a)
        have hpw : pathWord (tree T extra) (readWord T ((a, false) :: l)) =
            (pathWord (tree T extra) (generatorLoop T a))⁻¹ *
              pathWord (tree T extra) (readWord T l) :=
          happ.trans (congrArg (fun w => w * pathWord (tree T extra) (readWord T l)) hrev)
        simp_all [generatorLoop_collapsed, mk_cons_false]
      · erw [pathWord_append, map_mul, generatorLoop_collapsed, ih, mk_cons_true]

/-- Collapsing the retained tree recovers exactly the prescribed relative
presentation; no homotopy classification assumption occurs here. -/
theorem treeRel_equation f :
    FreeGroup.map (generatorEquiv T extra) (treeRel (tree T extra) f) =
      Sum.elim (fun d => FreeGroup.map Sum.inl (treeRel T d)) extra f := by
  cases f with
  | inl f => exact oldPath_collapsed T extra (D.att f)
  | inr s =>
      change FreeGroup.map (generatorEquiv T extra)
        (pathWord (tree T extra) (readWord T (extra s).toWord)) = extra s
      rw [readWord_collapsed, FreeGroup.mk_toWord]

theorem connected : IsConnected (complex T extra) := fun a b => ⟨oldPath (revPath (T.treePath a) ++ T.treePath b),
    oldPath_isPath T ((isPath_revPath (T.treePath_isPath a)).append (T.treePath_isPath b))⟩

end

/-! Cell inclusions between relative tree extensions with the same
extra generators. -/

variable {Z S R : Type} (extra : S → FreeGroup (NonTree T ⊕ Z))
  (extra' : R → FreeGroup (NonTree T ⊕ Z)) (f : S → R) (hf : ∀ s, extra' (f s) = extra s) in
def inclusion : Hom (complex T extra) (complex T extra') where
  onV := id
  onE := id
  onF := Sum.map id f
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF := by rintro (d | s) <;> rfl
  att_onF := by
    simp_all [complex]

end FiniteChains.Comb.RelativeTreeExtension

namespace FiniteChains.Comb.SpanningTree

variable {K : Complex2.{u}} (T : SpanningTree K) (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]

/-! ### The cover of `K` is acyclic when the cover of the collapsed presentation complex is -/
/-! ### The letters of a path outside the tree -/

open Classical in
/-- The word in the non-tree edges spelled by an edge path, as a list of letters. -/
def letters : List (K.E × Bool) → List (NonTree T × Bool)
  | [] => []
  | g :: L => if h : T.isTree g.1 then letters L else (⟨g.1, h⟩, g.2) :: letters L

variable {T}

theorem letters_cons_tree {g : K.E × Bool} (h : T.isTree g.1) L :
    letters T (g :: L) = letters T L := by
  simp_all [letters]

theorem letters_cons_nontree {g : K.E × Bool} h L :
    letters T (g :: L) = (⟨g.1, h⟩, g.2) :: letters T L := by
  simp_all [letters]

/-- The list of non-tree letters spells the word of the path. -/
theorem mk_letters L :
    FreeGroup.mk (letters T L) = pathWord T L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
      by_cases h : T.isTree g.1
      · simp_all [letters_cons_tree, pathWord_cons, germWord_of_isTree]
      · grind [letters_cons_nontree, pathWord_cons, mk_cons_false, germWord, mk_cons_true]

/-! ### The comparison maps on chains -/

theorem germQ_eq_one_of_isTree {g : K.E × Bool} (h : T.isTree g.1) : germQ T N g = 1 := by
  show QuotientGroup.mk (germWord T g) = 1
  simp_all [germWord_of_isTree]

omit [N.Normal] in
theorem germQ_true_eq_qof {e : K.E} h :
    germQ T N (e, true) = qof N ⟨e, h⟩ := by
  show QuotientGroup.mk (germWord T (e, true)) = _
  rw [show germWord T (e, true) = FreeGroup.of ⟨e, h⟩ by simp_all [germWord]]
  rfl

theorem germQ_false_eq_qof_inv {e : K.E} h :
    germQ T N (e, false) = (qof N ⟨e, h⟩)⁻¹ := by
  simp_all [germQ_false_eq_inv, germQ_true_eq_qof]

variable (T)

open Classical in
/-- Deleting the tree edges: the comparison map on one-chains. -/
def piE :=
  Finsupp.linearCombination ℤ fun x : CovQ T N × K.E =>
    if h : T.isTree x.2 then 0 else Finsupp.single (x.1, (⟨x.2, h⟩ : NonTree T)) (1 : ℤ)

/-- Forgetting the vertex of `K`: the comparison map on zero-chains. -/
def piV : ((CovQ T N × K.V) →₀ ℤ) →ₗ[ℤ] ((CovQ T N) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ Prod.fst

/-- Putting a vertex of the presentation cover at the root of its tree. -/
def iotaV : ((CovQ T N) →₀ ℤ) →ₗ[ℤ] ((CovQ T N × K.V) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ fun q => (q, T.root)

variable {T}

section

omit [N.Normal]

theorem piE_single_tree {x : CovQ T N × K.E} (h : T.isTree x.2) n :
    piE T N (Finsupp.single x n) = 0 := by
  simp_all [piE]

theorem piE_single_nontree {x : CovQ T N × K.E} h n :
    piE T N (Finsupp.single x n) = Finsupp.single (x.1, ⟨x.2, h⟩) n := by
  simp_all [piE, Finsupp.smul_single]

@[simp] theorem piV_single x n :
    piV T N (Finsupp.single x n) = Finsupp.single x.1 n := by
  simp [piV, Finsupp.lmapDomain_apply]

@[simp] theorem iotaV_single q n :
    iotaV T N (Finsupp.single q n) = Finsupp.single (q, T.root) n := by
  simp [iotaV, Finsupp.lmapDomain_apply]

end

/-- **Deleting the tree edges from a lifted path** gives the lift of the word it spells. -/
theorem piE_pathChain_liftK L q :
    piE T N (pathChain (liftK T N L q)) = pathChain (liftPath (letters T L) q) := by
  induction L generalizing q with
  | nil => simp [liftPath, letters, liftK]
  | cons g L ih =>
      obtain ⟨e, b⟩ := g
      by_cases h : T.isTree e
      · have hq : q * germQ T N (e, b) = q := by
          rw [germQ_eq_one_of_isTree (N := N) (g := (e, b)) h, mul_one]
        have hsnd : (liftGerm T N q (e, b)).2 = b := by cases b <;> rfl
        have hfst : (liftGerm T N q (e, b)).1.2 = e := by cases b <;> rfl
        have hz :=
          piE_single_tree (N := N) (by rw [hfst]; exact h) 1
        rw [liftK_cons, pathChain_cons, map_add, letters_cons_tree (g := (e, b)) h, hq, ih,
          hsnd]
        cases b
        · simp [hz]
        · simp [hz]
      · rw [liftK_cons, pathChain_cons, map_add, letters_cons_nontree (g := (e, b)) h]
        cases b
        · have hlift : liftGerm T N q (e, false) =
              ((q * germQ T N (e, false), e), false) := rfl
          rw [hlift]
          simp only [Bool.false_eq_true, if_false, map_neg]
          rw [piE_single_nontree (N := N) (x := (q * germQ T N (e, false), e)) h 1,
            ih, germQ_false_eq_qof_inv (N := N) h,
            liftPath_cons_false, pathChain_cons]
          simp
        · have hlift : liftGerm T N q (e, true) = ((q, e), true) := rfl
          rw [hlift]
          simp only [if_true]
          rw [piE_single_nontree (N := N) (x := (q, e)) h 1,
            germQ_true_eq_qof (N := N) h, ih]
          rw [liftPath_cons_true, pathChain_cons]
          simp

variable [Fintype (NonTree T)] [DecidableEq (NonTree T)]

/-! ### The comparison maps are chain maps -/

omit [Fintype (NonTree T)] in
/-- The chain of a lifted word depends only on the free-group element it spells. -/
theorem pathChain_liftPath_congr {L L' : List (NonTree T × Bool)}
    (h : FreeGroup.mk L = FreeGroup.mk L') q :
    pathChain (liftPath L q) = pathChain (liftPath (Nsub := N) L' q) := by
  apply (fsCoords N (NonTree T)).injective
  apply Finsupp.ext <;> simp_all [fsCoords_pathChain_liftPath_apply]

variable (hN : ∀ f, treeRel T f ∈ N)

section

omit [Fintype (NonTree T)]

/-- **The comparison map is a chain map in degree two**: the two covers have the same
two-cells, and deleting the tree edges from the attaching path of a two-cell of the cover of
`K` gives the attaching path of the corresponding two-cell of the cover of the presentation
complex. -/
theorem piE_bdry2 u :
    piE T N (bdry2 (treeCover T N hN) u) = bdry2 (coverComplex N (treeRel T) hN) u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp_all
  | single x n =>
      obtain ⟨q, f⟩ := x
      rw [bdry2_single, bdry2_single, map_smul]
      erw [piE_pathChain_liftK]
      congr 1
      refine pathChain_liftPath_congr (N := N) ?_ q
      rw [mk_letters, FreeGroup.mk_toWord]
      rfl

/-- **The comparison map is a chain map in degree one.** -/
theorem piV_bdry1 c :
    piV T N (bdry1 (treeCover T N hN) c) = bdry1 (coverComplex N (treeRel T) hN) (piE T N c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single x n =>
      obtain ⟨q, e⟩ := x
      rw [bdry1_single]
      by_cases h : T.isTree e
      · rw [piE_single_tree (N := N) (x := (q, e)) h n, map_zero]
        have hg := germQ_eq_one_of_isTree (N := N) (g := (e, true)) h
        erw [map_smul, map_sub, piV_single, piV_single]
        show n • (Finsupp.single (covTgt T N (q, e)).1 1
          - Finsupp.single (covSrc T N (q, e)).1 1) = 0
        show n • (Finsupp.single (q * germQ T N (e, true)) 1
          - Finsupp.single q 1) = 0
        rw [hg, mul_one, sub_self, smul_zero]
      · rw [piE_single_nontree, bdry1_single]
        erw [map_smul, map_sub, piV_single, piV_single]
        show n • (Finsupp.single (covTgt T N (q, e)).1 1
          - Finsupp.single (covSrc T N (q, e)).1 1) = _
        show n • (Finsupp.single (q * germQ T N (e, true)) 1
          - Finsupp.single q 1) = _
        rw [germQ_true_eq_qof (N := N) h]

/-- The augmentations agree. -/
theorem augC_piV c :
    augC (coverComplex N (treeRel T) hN) (piV T N c) = augC (treeCover T N hN) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp_all
  | single x n =>
      obtain ⟨q, a⟩ := x
      rw [piV_single]
      erw [augC_single, augC_single]

end

variable (T)

/-! ### Contracting the tree and lifting the generators -/

/-- The loop of `K` at the root carried by a non-tree edge. -/
def loopPath (ε : NonTree T) :=
  conjPath T [(ε, true)] (K.src ε) (K.tgt ε)

/-- Lifting the loops of the generators: a section of the comparison map on one-chains. -/
def sectionE :=
  Finsupp.linearCombination ℤ fun x : CovQ T N × NonTree T =>
    pathChain (liftK T N (loopPath T x.2) x.1)

variable {T}

section

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)]

theorem isPath_loopPath ε :
    IsPath K.src K.tgt (loopPath T ε) T.root T.root :=
  conjPath_isLoop T (isPath_single _)

theorem pathWord_loopPath ε : pathWord T (loopPath T ε) = FreeGroup.of ε := by
  rw [loopPath, conjPath, pathWord_append, pathWord_append, pathWord_treePath,
    pathWord_revPath, pathWord_treePath]
  simp [pathWord, germWord, dif_neg ε.2]

end

omit [N.Normal] [Fintype (NonTree T)] [DecidableEq (NonTree T)] in
theorem wordQ_loopPath ε : wordQ T N (loopPath T ε) = qof N ε := by
  show QuotientGroup.mk (pathWord T (loopPath T ε)) = _
  rw [pathWord_loopPath]
  rfl

variable (hN : ∀ f, treeRel T f ∈ N)

omit [Fintype (NonTree T)] in
/-- **Lifting the generators**: the section is a chain homotopy inverse in degree one. -/
theorem bdry1_sectionE u :
    bdry1 (treeCover T N hN) (sectionE T N u)
      = iotaV T N (bdry1 (coverComplex N (treeRel T) hN) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single x n =>
      obtain ⟨q, ε⟩ := x
      have hpath := liftK_isPath (isPath_loopPath ε) q
      rw [wordQ_loopPath] at hpath
      rw [sectionE, Finsupp.linearCombination_single, map_smul, bdry1_single]
      have hb :=
        bdry1_pathChain_of_isPath (X := treeCover T N hN) hpath
      rw [hb, map_smul, map_sub, iotaV_single, iotaV_single]

/-! ### One-cycles supported on the tree vanish -/

/-- The coefficient of a boundary at a vertex. -/
theorem bdry1_apply X z w :
    bdry1 X z w = ∑ x ∈ z.support, z x *
      ((Finsupp.single (X.tgt x) 1) w - (Finsupp.single (X.src x) 1) w) := by
  simp [bdry1, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply, Finsupp.sub_apply]

/-- The non-root vertex whose tree edge is the given tree edge. -/
def treeTop {e : K.E} he :=
  ((T.isTree_iff e).1 he).choose

section

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)]

theorem treeTop_ne_root {e : K.E} (he : T.isTree e) : treeTop he ≠ T.root :=
  ((T.isTree_iff e).1 he).choose_spec.choose

theorem up_treeTop {e : K.E} (he : T.isTree e) :
    (T.up (treeTop he) (treeTop_ne_root he)).1 = e :=
  ((T.isTree_iff e).1 he).choose_spec.choose_spec

/-- The endpoints of a tree edge are the vertex it belongs to and its parent. -/
theorem tree_edge_endpoints {e : K.E} {a : K.V} ha (hup : (T.up a ha).1 = e) :
    (K.src e = a ∧ K.tgt e = T.parent a ha) ∨ (K.src e = T.parent a ha ∧ K.tgt e = a) := by
  have hsrc := T.up_src a ha
  have htgt : germTgt K.src K.tgt (T.up a ha) = T.parent a ha := rfl
  cases hb : (T.up a ha).2
  · grind [germSrc_false, germTgt_false]
  · grind [germSrc_true, germTgt_true]

theorem parent_ne_self {a : K.V} ha : T.parent a ha ≠ a := by
  intro h
  have := T.ht_parent ha
  simp_all

theorem covTgt_of_isTree {e : K.E} (he : T.isTree e) q :
    covTgt T N (q, e) = (q, K.tgt e) := by
  show (q * germQ T N (e, true), K.tgt e) = (q, K.tgt e)
  simp_all [germQ_eq_one_of_isTree]

/-- On a sheeted copy of the tree, a chain with boundary supported on the
roots vanishes. Only the target map on tree edges matters. -/
theorem tree_sum_zero {G : Type u} (t : G × K.E → G × K.V)
    (ht : ∀ x, T.isTree x.2 → t x = (x.1, K.tgt x.2))
    {z : (G × K.E) →₀ ℤ} (hs : ∀ x ∈ z.support, T.isTree x.2)
    (hz : ∀ g v, v ≠ T.root → ∑ x ∈ z.support, z x *
      ((Finsupp.single (t x) 1) (g, v) - (Finsupp.single (x.1, K.src x.2) 1) (g, v)) = 0) :
    z = 0 := by
  by_contra h
  obtain ⟨m, hm, hmax⟩ := z.support.exists_max_image
    (fun x => if h : T.isTree x.2 then T.ht (treeTop h) else 0)
    (Finsupp.support_nonempty_iff.2 h)
  have em := hs m hm
  have am := treeTop_ne_root em
  -- Only the highest edge can contribute at its top vertex.
  have hb := hz m.1 _ am
  rw [Finset.sum_eq_single_of_mem m hm] at hb
  · have hp := parent_ne_self am
    rw [ht _ em] at hb
    rcases tree_edge_endpoints am (up_treeTop em) with ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp [p, q, hp.symm, Finsupp.mem_support_iff.mp hm] at hb
  · intro i hi him
    have ei := hs i hi
    have ai := treeTop_ne_root ei
    have hle := hmax i hi
    rw [dite_eq_left ei, dite_eq_left em] at hle
    have hu : (i.1, treeTop ei) ≠ (m.1, treeTop em) := by
      rintro h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      apply him
      exact Prod.ext h₁ (by rw [← up_treeTop ei, ← up_treeTop em]; congr 1; grind)
    have hd : (i.1, T.parent _ ai) ≠ (m.1, treeTop em) := by
      have := T.ht_parent ai
      grind
    rw [ht _ ei]
    rcases tree_edge_endpoints ai (up_treeTop ei) with ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp [p, q, Finsupp.single_eq_of_ne hu.symm, Finsupp.single_eq_of_ne hd.symm]

/-- **A one-cycle of the cover supported on the tree edges vanishes**: the tree edges of each
sheet form a tree, so they carry no cycle. -/
theorem treeChain_eq_zero {z : (CovQ T N × K.E) →₀ ℤ}
    (hsupp : ∀ x ∈ z.support, T.isTree x.2)
    (hz : bdry1 (treeCover T N hN) z = 0) : z = 0 := by
  refine tree_sum_zero (treeCover T N hN).tgt (fun x h => covTgt_of_isTree (N := N) h x.1) hsupp ?_
  intro g v _
  exact (bdry1_apply (treeCover T N hN) z (g, v)).symm.trans (DFunLike.congr_fun hz _)

end

omit [Fintype (NonTree T)] [N.Normal]

/-! ### Acyclicity -/

/-- The coefficient of the comparison map at a non-tree edge. -/
theorem piE_apply z q ε :
    piE T N z (q, ε) = z (q, ε) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp_all
  | single x n =>
      by_cases h : T.isTree x.2
      · grind [piE_single_tree]
      · grind [piE_single_nontree]

theorem support_isTree_of_piE_eq_zero {z : (CovQ T N × K.E) →₀ ℤ} (h : piE T N z = 0) :
    ∀ x ∈ z.support, T.isTree x.2 := by
  intro x hx
  by_contra hnt
  have hval := piE_apply (N := N) z x.1 ⟨x.2, hnt⟩
  simp_all

end FiniteChains.Comb.SpanningTree

namespace FiniteChains.Comb

/-! ### Collapsing a spanning tree does not change `π₂` -/
/-! ### Cancelling a common prefix and suffix from a homotopy -/

/-- A homotopy between two paths conjugated by a fixed prefix and suffix comes from a homotopy
between the paths themselves. -/
theorem htpy_of_congr_append {X : Complex2} {a b c d : X.V}
    {r s p q : List (X.E × Bool)}
    (hr : IsPath X.src X.tgt r c a) (hs : IsPath X.src X.tgt s b d)
    (hp : IsPath X.src X.tgt p a b) (hq : IsPath X.src X.tgt q a b)
    (h : Htpy X c d (r ++ p ++ s) (r ++ q ++ s)) : Htpy X a b p q := by
  have key : ∀ l : List (X.E × Bool), IsPath X.src X.tgt l a b →
      Htpy X a b (revPath r ++ (r ++ l ++ s) ++ revPath s) l := by
    intro l hl
    have hrl := (isPath_revPath hr).append hr
    have hss := hs.append (isPath_revPath hs)
    have hlss := hl.append hss
    have e1 : revPath r ++ (r ++ l ++ s) ++ revPath s
        = (revPath r ++ r) ++ (l ++ (s ++ revPath s)) := by
      simp [List.append_assoc]
    have h1 :=
      Htpy.append_congr hrl hlss (htpy_revPath_append hr) (Htpy.refl _)
    have h2 :=
      Htpy.append_congr hl hss (Htpy.refl _) (htpy_append_revPath hs)
    rw [e1]
    refine h1.trans ?_
    simpa using h2
  have h' := h.congr_append (isPath_revPath hr) (isPath_revPath hs)
  exact ((key p hp).symm.trans h').trans (key q hq)

end FiniteChains.Comb

namespace FiniteChains.Comb.SpanningTree

variable {K : Complex2.{u}} (T : SpanningTree K)

section
variable [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F]

/-- The relator subgroup of the collapsed presentation. -/
abbrev relTree := relSub (treeRel T)

/-- The universal cover of `K`, in the algebraic model: the cover attached to the relator
subgroup of the collapsed presentation. -/
abbrev treeUniv :=
  treeCover T (relTree T) (rel_mem_relSub (treeRel T))

variable {T}

/-! ### The element of `π₁(K)` spelled by a vertex of the homotopy-theoretic cover -/

/-- The element of `π₁(K) = ⟨E ∖ T | r⟩` spelled by a homotopy class of edge paths. -/
def uvQ {x₀ : K.V} :=
  Quotient.lift (fun p : PathFrom K x₀ => wordQ T (relTree T) p.1)
    fun _ _ h => wordClass_htpy T h

section

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F]

@[simp] theorem uvQ_mk {x₀ : K.V} (p : PathFrom K x₀) :
    uvQ (UV.mk p) = wordQ T (relTree T) p.1 := rfl

theorem uvQ_extend {x₀ : K.V} {c : UV K x₀} {eb : K.E × Bool}
    (h : endV c = germSrc K.src K.tgt eb) :
    uvQ (Comb.extend eb c) = uvQ c * germQ T (relTree T) eb := by
  induction c using UV.ind <;> simp_all [extend_mk, uvQ_mk, extendP_pos, wordQ_append, wordQ_cons, wordQ_nil]

/-! ### The two-chain map is injective: `uvQ` separates classes with the same endpoint -/

theorem uvQ_conjPath {x₀ b : K.V} {l : List (K.E × Bool)} (hl : IsPath K.src K.tgt l x₀ b) :
    pi1ToPres T (loopOf T hl) = wordQ T (relTree T) l := by
  show wordClass T (conjPath T l x₀ b) = _
  rw [conjPath, wordClass_append, wordClass_append]
  have h₁ : wordClass T (T.treePath x₀) = 1 := by
    show QuotientGroup.mk (pathWord T (T.treePath x₀)) = 1
    rw [pathWord_treePath]; rfl
  have h₂ : wordClass T (revPath (T.treePath b)) = 1 := by
    show QuotientGroup.mk (pathWord T (revPath (T.treePath b))) = 1
    simp [pathWord_revPath, pathWord_treePath]
  rw [h₁, h₂, one_mul, mul_one]
  rfl

/-- **Two homotopy classes of paths with the same endpoint spelling the same element of
`π₁(K)` are equal.**  This is the injectivity half of the computation of `π₁`. -/
theorem uvQ_injective {x₀ : K.V} {c d : UV K x₀} (hq : uvQ c = uvQ (T := T) d)
    (he : endV c = endV d) : c = d := by
  induction c using UV.ind with
  | h p =>
    induction d using UV.ind with
    | h q =>
      have hpe : endpt K x₀ p.1 = endpt K x₀ q.1 := he
      have hp := p.2
      have hq' : IsPath K.src K.tgt q.1 x₀ (endpt K x₀ p.1) := by
        grind
      have hloop : loopOf T hp = loopOf T hq' := by
        refine (pi1EquivPres T).injective ?_
        show pi1ToPres T (loopOf T hp) = pi1ToPres T (loopOf T hq')
        simp_all [uvQ_conjPath]
      have hhtpy := Quotient.exact hloop
      refine Quotient.sound ?_
      exact htpy_of_congr_append (T.treePath_isPath x₀) (isPath_revPath (T.treePath_isPath (endpt K x₀ p.1))) hp hq' hhtpy

/-- **Every element of `π₁(K)` is spelled by a path to every vertex.** -/
theorem exists_uvQ x₀ g a :
    ∃ c : UV K x₀, uvQ (T := T) c = g ∧ endV c = a := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨L, hL, hLw⟩ := exists_loop_spelling T w
  set l : List (K.E × Bool) := revPath (T.treePath x₀) ++ L ++ T.treePath a with hldef
  have hl :=
    ((isPath_revPath (T.treePath_isPath x₀)).append hL).append (T.treePath_isPath a)
  have hend := endpt_eq_of_isPath hl
  refine ⟨UV.mk ⟨l, by simp_all⟩, ?_, ?_⟩
  · show wordQ T (relTree T) l = _
    rw [hldef, wordQ_append, wordQ_append, wordQ_treePath]
    have hrev : wordQ T (relTree T) (revPath (T.treePath x₀)) = 1 := by
      show QuotientGroup.mk (pathWord T (revPath (T.treePath x₀))) = 1
      simp [pathWord_revPath, pathWord_treePath]
    rw [hrev, one_mul, mul_one]
    show QuotientGroup.mk (pathWord T L) = _
    rw [hLw]
  · assumption
end

variable (T)

/-! ### The cellular map to the algebraic model -/

/-- The map of edges: the edge `(c, e)` of the homotopy-theoretic cover goes to the edge
`(uvQ c, e)` of the algebraic one. -/
def uvEdge {x₀ : K.V} (E : UE K x₀) := (uvQ (T := T) E.1.1, E.1.2)

/-- The map of two-cells. -/
def uvFace {x₀ : K.V} (F : UF K x₀) := (uvQ (T := T) F.1.1, F.1.2)

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
/-- **The lifts of an edge path in the two models agree.** -/
theorem map_uLiftPath_tree {x₀ : K.V} : ∀ L (c : UV K x₀) w,
    IsPath K.src K.tgt L (endV c) w →
      (uLiftPath L c).map (fun Eb => (uvEdge T Eb.1, Eb.2))
        = liftK T (relTree T) L (uvQ c) := by
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons eb t ih =>
      intro c w hL
      obtain ⟨e, b⟩ := eb
      cases b with
      | true =>
          have hc := hL.1
          have hnext : IsPath K.src K.tgt t (endV (Comb.extend (e, true) c)) w := by
            rw [endV_extend hc]; exact hL.2
          rw [uLiftPath_cons hc, List.map_cons, liftK_cons,
            ih (Comb.extend (e, true) c) w hnext, uvQ_extend hc]
          congr 1
      | false =>
          have hc := hL.1
          have hnext : IsPath K.src K.tgt t (endV (Comb.extend (e, false) c)) w := by
            rw [endV_extend hc]; exact hL.2
          rw [uLiftPath_cons hc, List.map_cons, liftK_cons,
            ih (Comb.extend (e, false) c) w hnext, uvQ_extend hc]
          congr 1
          show ((uvQ (Comb.extend (e, false) c), e), false)
            = SpanningTree.liftGerm T (relTree T) (uvQ c) (e, false)
          rw [uvQ_extend hc]
          simp [SpanningTree.liftGerm]

/-- **The homotopy-theoretic universal cover of `K` is the algebraic one.** -/
def treeUnivHom x₀ : Hom (uCover K x₀) (treeUniv T) where
  onV c := (uvQ c, endV c)
  onE := uvEdge T
  onF := uvFace T
  src_onE E := by
    show covSrc T (relTree T) (uvQ E.1.1, E.1.2) = (uvQ E.1.1, endV E.1.1)
    show (uvQ E.1.1, K.src E.1.2) = (uvQ E.1.1, endV E.1.1)
    rw [E.2]
  tgt_onE E := by
    erw [uvQ_extend (eb := (E.1.2, true)) E.2, endV_extend (eb := (E.1.2, true)) E.2]
    rfl
  base_onF F := by
    show (uvQ F.1.1, K.base F.1.2) = (uvQ F.1.1, endV F.1.1)
    rw [F.2]
  att_onF F := by
    have hbase := F.2
    have hatt : IsPath K.src K.tgt (K.att F.1.2) (endV F.1.1) (K.base F.1.2) := by
      rw [hbase]; exact K.att_isLoop F.1.2
    show liftK T (relTree T) (K.att F.1.2) (uvQ F.1.1)
      = (uLiftPath (K.att F.1.2) F.1.1).map fun Eb => (uvEdge T Eb.1, Eb.2)
    rw [map_uLiftPath_tree T (K.att F.1.2) F.1.1 (K.base F.1.2) hatt]

section

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F]

/-! ### The map is bijective -/

theorem uvEdge_injective {x₀ : K.V} : Function.Injective (uvEdge T (x₀ := x₀)) := by
  rintro ⟨⟨c, e⟩, hc⟩ ⟨⟨d, e'⟩, hd⟩ hEq
  have h1 := congrArg Prod.fst hEq
  have h2 : e = e' := congrArg Prod.snd hEq
  subst h2
  have hend : endV c = endV d := by simp_all
  exact Subtype.ext (Prod.ext (uvQ_injective h1 hend) rfl)

theorem uvFace_injective {x₀ : K.V} : Function.Injective (uvFace T (x₀ := x₀)) := by
  rintro ⟨⟨c, f⟩, hc⟩ ⟨⟨d, f'⟩, hd⟩ hEq
  have h1 := congrArg Prod.fst hEq
  have h2 : f = f' := congrArg Prod.snd hEq
  subst h2
  have hend : endV c = endV d := by simp_all
  exact Subtype.ext (Prod.ext (uvQ_injective h1 hend) rfl)

theorem uvFace_surjective {x₀ : K.V} :
    Function.Surjective (uvFace T (x₀ := x₀)) := by
  rintro ⟨g, f⟩
  obtain ⟨c, hc, hend⟩ := exists_uvQ x₀ g (K.base f)
  exact ⟨⟨(c, f), hend⟩, by simp_all [uvFace]⟩

end

/-! ### `π₂` is the same in the two models -/

omit [Fintype (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
/-- **A two-chain of the homotopy-theoretic universal cover of `K` is a cycle exactly when the
corresponding two-chain of the universal cover of the collapsed presentation complex is.**
Collapsing a spanning tree does not change `π₂`. -/
theorem mem_pi2_iff_bdry2_univCover {x₀ : K.V} u :
    u ∈ Pi2 K x₀ ↔
      bdry2 (univCover (treeRel T)) (chain2 (treeUnivHom T x₀) u) = 0 := by
  have hkey : bdry2 (univCover (treeRel T)) (chain2 (treeUnivHom T x₀) u)
      = piE T (relTree T) (chain1 (treeUnivHom T x₀) (bdry2 (uCover K x₀) u)) := by
    simpa [bdry2_chain2] using (piE_bdry2 (N := relTree T) (hN := rel_mem_relSub (treeRel T)) (chain2 (treeUnivHom T x₀) u)).symm
  constructor
  · intro hu
    have h0 := hu
    rw [hkey, h0, map_zero, map_zero]
  · intro hu
    show bdry2 (uCover K x₀) u = 0
    set z := chain1 (treeUnivHom T x₀) (bdry2 (uCover K x₀) u) with hz
    have hze : piE T (relTree T) z = 0 := by rw [hz, ← hkey]; exact hu
    have hbz : bdry1 (treeUniv T) z = 0 := by
      rw [hz, ← bdry2_chain2]
      exact bdry1_bdry2 _
    have hzero :=
      treeChain_eq_zero (N := relTree T) (hN := rel_mem_relSub (treeRel T))
        (support_isTree_of_piE_eq_zero (N := relTree T) hze) hbz
    have hinj : Function.Injective (chain1 (treeUnivHom T x₀)) :=
      Finsupp.mapDomain_injective (uvEdge_injective T)
    exact hinj (by rw [← hz, hzero, map_zero])

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] [Fintype K.F] [DecidableEq K.F] in
/-- Every two-chain of the universal cover of the collapsed presentation complex comes from a
two-chain of the homotopy-theoretic universal cover of `K`. -/
theorem chain2_treeUnivHom_surjective {x₀ : K.V} :
    Function.Surjective (chain2 (treeUnivHom T x₀)) := by
  intro v
  obtain ⟨u, hu⟩ := Finsupp.mapDomain_surjective (uvFace_surjective T) v
  exact ⟨u, hu⟩

end

variable (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]

/-! Prescribed nonzero boundaries survive the actual spanning-tree collapse. -/

variable (hN : ∀ f, treeRel T f ∈ N) in
/-- Two lifted edge chains with equal vertex boundaries are equal as soon as
their non-tree coordinates agree. The difference is a cycle supported on trees. -/
theorem piE_injective_of_same_boundary c d
    (hb : bdry1 (treeCover T N hN) c = bdry1 (treeCover T N hN) d)
    (he : piE T N c = piE T N d) : c = d := by
  apply sub_eq_zero.mp
  apply treeChain_eq_zero (hN := hN)
  · apply support_isTree_of_piE_eq_zero
    simp_all
  · simp_all

variable [DecidableEq (NonTree T)] (hN : ∀ f, treeRel T f ∈ N)

/-! The converse homology comparison for spanning-tree collapse. -/

theorem piE_sectionE z :
    piE T N (sectionE T N z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp_all
  | single a n =>
      rcases a with ⟨q, e⟩
      rw [sectionE, Finsupp.linearCombination_single, map_smul, piE_pathChain_liftK]
      have hl :=
        (mk_letters (loopPath T e)).trans (pathWord_loopPath e)
      simp [pathChain_liftPath_congr (T := T) (N := N) hl, liftPath, pathChain_cons]

omit [N.Normal] [DecidableEq (NonTree T)] in
theorem piV_iotaV z : piV T N (iotaV T N z) = z := by
  induction z using Finsupp.induction_linear <;> simp_all

theorem coverComplex_isAcyclic_of_treeCover
    (h : IsAcyclic (treeCover T N hN)) : IsAcyclic (coverComplex N (treeRel T) hN) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply h.h2
    apply piE_injective_of_same_boundary T N hN
    · rw [bdry1_bdry2, bdry1_bdry2]
    · rw [piE_bdry2, piE_bdry2, hab]
  · intro z hz
    have hlift : bdry1 (treeCover T N hN) (sectionE T N z) = 0 := by
      rw [bdry1_sectionE, hz, map_zero]
    obtain ⟨a, ha⟩ := h.h1 (sectionE T N z) hlift
    exact ⟨a, by rw [← piE_bdry2, ha, piE_sectionE]⟩
  · intro z hz
    have hlift : augC (treeCover T N hN) (iotaV T N z) = 0 := by
      rw [← augC_piV, piV_iotaV, hz]
    obtain ⟨a, ha⟩ := h.h0 (iotaV T N z) hlift
    exact ⟨piE T N a, by rw [← piV_bdry1, ha, piV_iotaV]⟩

end FiniteChains.Comb.SpanningTree

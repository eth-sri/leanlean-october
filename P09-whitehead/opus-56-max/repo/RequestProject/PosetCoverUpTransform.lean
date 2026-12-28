module

public import RequestProject.CombCoveringLift
public import RequestProject.NerveSupport
public import RequestProject.TopologicalSingular.SimplexCoordinates

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb
/-!
# Simple connectivity of the attaching subcomplex, by paths and triangular relations

`RequestProject/MirrorContraction.lean` contracts the *augmented chain complex* of the order
complex of the poset `𝒫_D = {σ ∈ L : σ ∩ D ≠ ∅}`.  Chain contractibility does not by itself
give simple connectivity, and the chamber argument needs the fundamental group.  This file
supplies the missing statement directly, in the language of edge paths and triangular
relations, exactly as in the remark "The corresponding contraction of edge paths" of
`block-substitution-chamber-proof.tex`.

* `FiniteChains.Comb.orderCx P` — the two-skeleton of the order complex of a preorder `P`:
  vertices are the elements, oriented edges are the comparable pairs `a ≤ b`, two-cells are
  the chains `a ≤ b ≤ c`, attached along `[a,b][b,c][a,c]⁻¹`.
* `FiniteChains.Comb.htpy_orderCx_tri` — the triangular relation `[a,b][b,c] ≃ [a,c]`.
* `FiniteChains.Comb.ordPth` — the path `p_σ = [σ,ρσ]⁻¹[ρσ,d]` of the text.
* `FiniteChains.Comb.htpy_ordPos_ordPth` — the key identity `[σ,τ] p_τ ≃ p_σ` for `σ ≤ τ`,
  proved from the three triangular relations for
  `ρσ ≤ σ ≤ τ`, `ρσ ≤ ρτ ≤ τ` and `ρσ ≤ ρτ ≤ d`.
* `FiniteChains.Comb.htpy_path_ordPth` — every edge path `p` from `σ` to `τ` satisfies
  `p · p_τ ≃ p_σ`, hence every path `σ → τ` is homotopic to `p_σ p_τ⁻¹`, and
* `FiniteChains.Comb.simplyConnected_orderCx` — the order complex of a preorder carrying an
  order map `ρ ≤ id` with `ρ ≤ c_d` is simply connected.

The last section applies this to `𝒫_D` with `ρ σ = σ ∩ D` and `d = D`, and to the descent set
`D(w)` of a right-angled Coxeter group, giving the simple connectivity half of the lemma on the
attaching subcomplex.

Note on flagness: the poset `𝒫_D` and the vertex `D` only make sense because `D` *is* a simplex
of `L`.  In the right-angled Coxeter model of this project `L` is the clique complex
`FiniteChains.RACG.IsSimplex` of the commutation graph, so the normal-form computation
`FiniteChains.RACG.rdesc_rel` (the descent set is a clique) is exactly what makes `D(w)` a
simplex; for a general `L` this is the flagness hypothesis and it may not be dropped.
-/

/-! ### The order complex of a preorder -/

section OrderComplex

variable (P : Type u) [Preorder P]

/-- Oriented edges of the order complex: comparable ordered pairs. -/
def OrdEdge : Type u := {p : P × P // p.1 ≤ p.2}

/-- Two-cells of the order complex: chains `a ≤ b ≤ c`. -/
def OrdTri : Type u := {t : P × P × P // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}

/-- The two-skeleton of the order complex of a preorder: vertices are elements, edges are
comparable pairs, and every chain `a ≤ b ≤ c` carries a triangle attached along
`[a,b][b,c][a,c]⁻¹`. -/
def orderCx : Complex2.{u} where
  V := P
  E := OrdEdge P
  F := OrdTri P
  src e := e.1.1
  tgt e := e.1.2
  base t := t.1.1
  att t :=
    [((⟨(t.1.1, t.1.2.1), t.2.1⟩ : OrdEdge P), true),
     ((⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : OrdEdge P), true),
     ((⟨(t.1.1, t.1.2.2), le_trans t.2.1 t.2.2⟩ : OrdEdge P), false)]
  att_isLoop := fun _ => ⟨rfl, rfl, rfl, rfl⟩

variable {P}

/-- The edge `a → b` attached to `a ≤ b`. -/
def ordPos {a b : P} (h : a ≤ b) : (orderCx P).E × Bool := ((⟨(a, b), h⟩ : OrdEdge P), true)

/-- The edge `a ≤ b` traversed backwards, from `b` to `a`. -/
def ordNeg {a b : P} (h : a ≤ b) : (orderCx P).E × Bool := ((⟨(a, b), h⟩ : OrdEdge P), false)

@[simp] theorem revGerm_ordPos {a b : P} (h : a ≤ b) : revGerm (ordPos h) = ordNeg h := rfl

@[simp] theorem revGerm_ordNeg {a b : P} (h : a ≤ b) : revGerm (ordNeg h) = ordPos h := rfl

theorem isPath_ordPos {a b : P} (h : a ≤ b) :
    IsPath (orderCx P).src (orderCx P).tgt [ordPos h] a b := by aesop

theorem isPath_ordNeg {a b : P} (h : a ≤ b) :
    IsPath (orderCx P).src (orderCx P).tgt [ordNeg h] b a := by aesop

/-- Backtrack cancellation for an edge traversed forwards and then backwards. -/
theorem htpy_ordPos_ordNeg {a b : P} (h : a ≤ b) :
    Htpy (orderCx P) a a [ordPos h, ordNeg h] [] := by
  have := htpy_append_revPath  (isPath_single  (ordPos h))
  aesop

/-- Backtrack cancellation for an edge traversed backwards and then forwards. -/
theorem htpy_ordNeg_ordPos {a b : P} (h : a ≤ b) :
    Htpy (orderCx P) b b [ordNeg h, ordPos h] [] := by
  have := htpy_append_revPath  (isPath_single  (ordNeg h))
  aesop

/-- **The triangular relation**: `[a,b][b,c] ≃ [a,c]` for a chain `a ≤ b ≤ c`. -/
theorem htpy_orderCx_tri {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    Htpy (orderCx P) a c [ordPos hab, ordPos hbc] [ordPos (hab.trans hbc)] := by
  have hac : a ≤ c := hab.trans hbc
  have hp : IsPath (orderCx P).src (orderCx P).tgt [ordPos hab, ordPos hbc] a c :=
    ⟨rfl, rfl, rfl⟩
  have hq : IsPath (orderCx P).src (orderCx P).tgt ([] : List ((orderCx P).E × Bool)) c c := rfl
  have h1 : Htpy (orderCx P) a c ([ordPos hab, ordPos hbc] ++ [])
      ([ordPos hab, ordPos hbc] ++ [ordNeg hac, ordPos hac]) :=
    Htpy.append_congr hp hq (Htpy.refl _) (htpy_ordNeg_ordPos hac).symm
  have hfull : IsPath (orderCx P).src (orderCx P).tgt
      [ordPos hab, ordPos hbc, ordNeg hac, ordPos hac] a c := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 : Htpy (orderCx P) a c [ordPos hab, ordPos hbc, ordNeg hac, ordPos hac]
      [ordPos hac] := by
    refine Htpy.of_step ⟨hfull, isPath_ordPos hac, Or.inr ?_⟩
    exact ⟨[], [ordPos hac], (⟨(a, b, c), hab, hbc⟩ : OrdTri P), rfl, rfl⟩
  simpa using h1.trans h2

end OrderComplex

/-!
# Gluing two subposets along a connected intersection

This file proves the `π₁` half of the gluing lemma of the chamber argument, in the form in which
the chamber induction uses it: everything is stated *inside the ambient order complex*, so that
the conclusion of one step is literally the hypothesis of the next.

* `FiniteChains.Comb.orderCxMap` — a monotone map of preorders induces a cellular map of the
  two-skeletons of the order complexes.
* `FiniteChains.Comb.PathIn A l` — every edge of the edge path `l` has both endpoints in the
  subposet `A`.
* `FiniteChains.Comb.htpy_nil_of_pathIn` — a loop of the ambient order complex all of whose edges
  lie in a *simply connected* subposet is null-homotopic in the ambient complex (the loop is
  lifted to the subposet and its null-homotopy is pushed forward).
* `FiniteChains.Comb.htpy_nil_of_pathIn_union` — **the gluing lemma**: if `U = A ∪ B`, no
  comparability inside `U` is mixed (every comparable pair lies in `A` or lies in `B`), loops
  in `A` and loops in `B` are null-homotopic in the ambient complex, `A` and `B` are connected
  and their intersection `J` is nonempty and connected, then every loop in `U` is
  null-homotopic in the ambient complex.
* `FiniteChains.Comb.isConnectedIn_union` — under the same hypotheses `U` is connected.

The proof of the gluing lemma is the usual van Kampen argument written out combinatorially: a
loop is cut at its returns to `J` into segments lying on one side, each segment is closed up by
the chosen `J`-paths to the base vertex, and each resulting loop is killed on its own side.
-/

/-! ### Functoriality of the order complex -/

section Map

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- A monotone map induces a cellular map of order complexes. -/
def orderCxMap (f : P → Q) (hf : Monotone f) : Hom (orderCx P) (orderCx Q) where
  onV := f
  onE e := (⟨(f e.1.1, f e.1.2), hf e.2⟩ : OrdEdge Q)
  onF t := (⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf t.2.1, hf t.2.2⟩ : OrdTri Q)
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

@[simp] theorem orderCxMap_onV (f : P → Q) (hf : Monotone f) (p : P) :
    (orderCxMap f hf).onV p = f p := rfl

end Map

/-! ### Paths inside a subposet -/

section PathIn

variable {P : Type u} [Preorder P]

/-- Every edge of the path `l` has both endpoints in `A`. -/
def PathIn (A : P → Prop) (l : List ((orderCx P).E × Bool)) : Prop :=
  ∀ e ∈ l, A e.1.1.1 ∧ A e.1.1.2

end PathIn

/-! ### Lifting a path to a subposet -/

section Lift

variable {P : Type u} [Preorder P] {A : P → Prop}

/-- The inclusion of a subposet. -/
theorem monotone_subtypeVal : Monotone (fun p : {p : P // A p} => (p : P)) :=
  fun _ _ h => h

/-- The cellular map induced by the inclusion of a subposet. -/
def subposetHom (A : P → Prop) : Hom (orderCx {p : P // A p}) (orderCx P) :=
  orderCxMap (fun p : {p : P // A p} => (p : P)) monotone_subtypeVal

end Lift

/-!
# Reading homomorphisms out of the fundamental group of an order complex

This file supplies the two elementary tools used to compare the order complex of a poset with a
group presentation without computing its fundamental group.

* `FiniteChains.Comb.OrdCocycle P G` — a *cocycle* on the preorder `P` with values in the group
  `G`: an element `c.val h ∈ G` for every comparability `h : a ≤ b`, multiplicative along chains
  (`c.val hab * c.val hbc = c.val (hab.trans hbc)`).  Equivalently a functor from `P`, viewed as
  a category, to `G` viewed as a one-object category.
* `FiniteChains.Comb.OrdCocycle.monodromy` — the induced **reading homomorphism**
  `π₁(orderCx P, x) →* G`: an edge of the order complex is read off by the cocycle, the relation
  of a two-cell `a ≤ b ≤ c` is exactly the cocycle identity, and a backtrack cancels.  No
  spanning tree and no computation of `π₁` is involved.
* `FiniteChains.Comb.htpy_nil_of_pathIn_le_top` — the **cone lemma**: a loop of the ambient
  order complex all of whose edges lie in a subposet possessing a largest element is
  null-homotopic in the ambient complex.

Both are used to build the comparison of a presentation with the order complex of the poset
model of its presentation complex.
-/

variable {P : Type u} [Preorder P] {G : Type v} [Group G]

/-! ### Cocycles on a preorder -/

/-- A cocycle on a preorder with values in a group: a value for every ordered pair, required to
be multiplicative along chains.  On comparable pairs this is the same thing as a functor from
`P`, viewed as a category, to `G`; the values on incomparable pairs are irrelevant. -/
structure OrdCocycle (P : Type u) [Preorder P] (G : Type v) [Group G] where
  /-- The value on a pair of elements. -/
  val : P → P → G
  /-- Multiplicativity along a chain. -/
  comp : ∀ {a b c : P}, a ≤ b → b ≤ c → val a b * val b c = val a c

namespace OrdCocycle

variable (c : OrdCocycle P G)

@[simp] theorem val_refl (a : P) : c.val a a = 1 := by
  simpa using (c.comp (le_refl a) (le_refl a))

/-- The labels carried by the edges of the order complex. -/
def labels (e : (orderCx P).E) : G := c.val e.1.1 e.1.2

/-- The value of the cocycle on an oriented edge of the order complex. -/
def readGerm (g : (orderCx P).E × Bool) : G := EdgeLabels.germ c.labels g

@[simp] theorem readGerm_ordPos {a b : P} (h : a ≤ b) : c.readGerm (ordPos h) = c.val a b := rfl

@[simp] theorem readGerm_ordNeg {a b : P} (h : a ≤ b) :
    c.readGerm (ordNeg h) = (c.val a b)⁻¹ := rfl

/-- The value of the cocycle on an edge path: the product of the values of its edges. -/
def readPath (l : List ((orderCx P).E × Bool)) : G := EdgeLabels.read c.labels l

@[simp] theorem readPath_nil : c.readPath [] = 1 := rfl

@[simp] theorem readPath_cons (g : (orderCx P).E × Bool) (l : List ((orderCx P).E × Bool)) :
    c.readPath (g :: l) = c.readGerm g * c.readPath l := rfl

@[simp] theorem readPath_append (l l' : List ((orderCx P).E × Bool)) :
    c.readPath (l ++ l') = c.readPath l * c.readPath l' := EdgeLabels.read_append _ l l'

@[simp] theorem readPath_revPath (p : List ((orderCx P).E × Bool)) :
    c.readPath (revPath p) = (c.readPath p)⁻¹ := EdgeLabels.read_revPath _ p

theorem readPath_att (t : (orderCx P).F) : c.readPath ((orderCx P).att t) = 1 := by
  obtain ⟨⟨a, b, d⟩, hab, hbd⟩ := t
  change c.val a b * (c.val b d * ((c.val a d)⁻¹ * 1)) = 1
  rw [← c.comp hab hbd]
  group

/-- Homotopic paths have the same value. -/
theorem readPath_htpy {a b : P} {l l' : List ((orderCx P).E × Bool)}
    (h : Htpy (orderCx P) a b l l') : c.readPath l = c.readPath l' :=
  EdgeLabels.read_htpy _ c.readPath_att h

/-- **The reading homomorphism** attached to a cocycle: the monodromy of the associated flat
bundle, read on edge loops. -/
def monodromy (x : P) : Pi1 (orderCx P) x →* G := EdgeLabels.monodromy c.labels c.readPath_att x

@[simp] theorem monodromy_mk (x : P) (p : Loop (orderCx P) x) :
    c.monodromy x (Pi1.mk p) = c.readPath p.1 := rfl

end OrdCocycle

end FiniteChains.Comb
namespace FiniteChains.Comb
section
/-!
# A combinatorial criterion for a monotone map to induce a covering of order complexes

`RequestProject/CellComplex.lean` defines combinatorial coverings `Comb.IsCovering`.  This file
proves the criterion that is used for the projection of the complex of modified chambers onto
its quotient: a monotone map of preorders which is onto and which identifies, for every element,
the set of elements above it with the set of elements above its image, and likewise below,
induces a covering of the two-skeletons of the order complexes.

* `FiniteChains.Comb.IsPosetCover f` — the three conditions (surjectivity and *unique lifting*
  of the upper and lower intervals);
* `FiniteChains.Comb.isCovering_orderCxMap` — such an `f` induces a combinatorial covering
  `orderCx P → orderCx Q`.

Both the germ condition and the two-cell condition of `Comb.IsCovering` are verified from the
interval bijections; no finiteness, connectivity or freeness of a group action is used.
-/

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- **A covering of preorders.**  `f` is monotone, onto, and the elements above (resp. below) an
element `a` are carried bijectively onto the elements above (resp. below) `f a`. -/
structure IsPosetCover (f : P → Q) : Prop where
  /-- `f` is monotone. -/
  mono : Monotone f
  /-- `f` is onto. -/
  surj : Function.Surjective f
  /-- Unique lifting of the upper interval. -/
  up : ∀ (a : P) (q : Q), f a ≤ q → ∃! b : P, a ≤ b ∧ f b = q
  /-- Unique lifting of the lower interval. -/
  down : ∀ (a : P) (q : Q), q ≤ f a → ∃! b : P, b ≤ a ∧ f b = q

namespace IsPosetCover

variable {f : P → Q} (hf : IsPosetCover f)

include hf

/-- Two elements above `a` with the same image agree. -/
theorem up_inj {a b b' : P} (hb : a ≤ b) (hb' : a ≤ b') (h : f b = f b') : b = b' := by
  obtain ⟨c, -, huniq⟩ := hf.up a _ (hf.mono hb) <;> grind

/-- Two elements below `a` with the same image agree. -/
theorem down_inj {a b b' : P} (hb : b ≤ a) (hb' : b' ≤ a) (h : f b = f b') : b = b' := by
  obtain ⟨c, -, huniq⟩ := hf.down a _ (hf.mono hb) <;> grind

end IsPosetCover

/-- **The criterion.**  A covering of preorders induces a combinatorial covering of the
two-skeletons of the order complexes. -/
theorem isCovering_orderCxMap {f : P → Q} (hf : IsPosetCover f) :
    IsCovering (orderCxMap f hf.mono) := by
  refine ⟨hf.surj, ?_, ?_⟩
  · -- germs
    intro a
    constructor
    · rintro ⟨⟨e, b⟩, he⟩ ⟨⟨e', b'⟩, he'⟩ hEq
      have hb : b = b' := congrArg (fun g  => g.1.2) hEq
      subst hb
      have hE  :=
        congrArg (fun g  => (g.1.1.1.1, g.1.1.1.2)) hEq
      refine Subtype.ext (Prod.ext ?_ rfl)
      cases b with
      | false =>
          -- both edges end at `a`
          have hae : e.1.2 = a := he
          have hae' : e'.1.2 = a := he'
          exact Subtype.ext (Prod.ext (hf.down_inj (a := a) (by grind) (by grind) (congrArg Prod.fst hE)) (hae.trans hae'.symm))
      | true =>
          have hae : e.1.1 = a := he
          have hae' : e'.1.1 = a := he'
          exact Subtype.ext (Prod.ext (hae.trans hae'.symm) (hf.up_inj (a := a) (by grind) (by grind) (congrArg Prod.snd hE)))
    · rintro ⟨⟨d, b⟩, hd⟩
      cases b with
      | true =>
          have hfa : f a = d.1.1 := hd.symm
          obtain ⟨c, ⟨hac, hfc⟩, -⟩ := hf.up a d.1.2 (by grind)
          refine ⟨⟨(⟨(a, c), hac⟩, true), rfl⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
          exact Subtype.ext (Prod.ext hfa hfc)
      | false =>
          have hfa : f a = d.1.2 := hd.symm
          obtain ⟨c, ⟨hca, hfc⟩, -⟩ := hf.down a d.1.1 (by grind)
          refine ⟨⟨(⟨(c, a), hca⟩, false), rfl⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
          exact Subtype.ext (Prod.ext hfc hfa)
  · -- two-cells
    constructor
    · rintro t t' hEq
      have hbase : t.1.1 = t'.1.1 :=
        congrArg (fun g  => g.1.2) hEq
      have hT  :=
        congrArg (fun g  => g.1.1.1) hEq
      exact Subtype.ext (Prod.ext hbase (Prod.ext (hf.up_inj t.2.1 (by grind) (congrArg (fun z  => z.2.1) hT)) (hf.up_inj (t.2.1.trans t.2.2) (by grind) (congrArg (fun z  => z.2.2) hT))))
    · rintro ⟨⟨s, a⟩, hs⟩
      have hfa : f a = s.1.1 := hs.symm
      obtain ⟨b, ⟨hab, hfb⟩, -⟩ := hf.up a s.1.2.1 (by grind)
      obtain ⟨c, ⟨hbc, hfc⟩, -⟩ := hf.up b s.1.2.2 (by grind)
      refine ⟨⟨(a, b, c), hab, hbc⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
      exact Subtype.ext (Prod.ext hfa (Prod.ext hfb hfc))

end
section
/-! Lifting an actual downward monotone homotopy through a poset covering. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}

namespace IsPosetCover
variable (hf : IsPosetCover f)
include hf

/-- A comparability interval lifts inside the specified interval upstairs. -/
theorem exists_interval_lift {a b : P} (hab : a ≤ b) (q : Q)
    (haq : f a ≤ q) (hqb : q ≤ f b) :
    ∃ c : P, a ≤ c ∧ c ≤ b ∧ f c = q := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a q haq
  obtain ⟨d, ⟨hcd, hfd⟩, _⟩ := hf.up c (f b) (hfc ▸ hqb)
  have hd : d = b := hf.up_inj (hac.trans hcd) hab hfd
  exact ⟨c, hac, hd ▸ hcd, hfc⟩

def downTransform (g : Q → Q) (hg : ∀ q, g q ≤ q) (a : P) : P :=
  Classical.choose (hf.down a (g (f a)) (hg (f a)))

theorem downTransform_spec (g : Q → Q) (hg : ∀ q, g q ≤ q) (a : P) :
    hf.downTransform g hg a ≤ a ∧ f (hf.downTransform g hg a) = g (f a) :=
  (Classical.choose_spec (hf.down a _ (hg _))).1

/-- The canonical downward lift is monotone; uniqueness of interval lifts supplies
the comparison between its values, without any choice-coherence hypothesis. -/
theorem downTransform_monotone (g : Q → Q) (hmono : Monotone g) (hg : ∀ q, g q ≤ q) :
    Monotone (hf.downTransform g hg) := by
  intro a b hab
  have ha := hf.downTransform_spec g hg a
  obtain ⟨c, hxc, hcb, hfc⟩ := hf.exists_interval_lift (ha.1.trans hab) (g (f b))     (ha.2 ▸ hmono (hf.mono hab)) (hg (f b)) <;> grind [downTransform]

/-- The lifted transformation lies below the identity, exactly as its original does. -/
theorem downTransform_le (g : Q → Q) (hg : ∀ q, g q ≤ q) (a : P) :
    hf.downTransform g hg a ≤ a := (hf.downTransform_spec g hg a).1

end IsPosetCover
end
section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
namespace IsPosetCover
variable (hf : IsPosetCover f)
include hf

/-- Canonical lift of an upward order homotopy through an actual poset cover. -/
def upTransform (g : Q → Q) (hg : ∀ q, q ≤ g q) (a : P) : P :=
  Classical.choose (hf.up a (g (f a)) (hg (f a)))

theorem upTransform_spec (g : Q → Q) (hg : ∀ q, q ≤ g q) (a : P) :
    a ≤ hf.upTransform g hg a ∧ f (hf.upTransform g hg a) = g (f a) :=
  (Classical.choose_spec (hf.up a _ (hg _))).1

theorem upTransform_monotone (g : Q → Q) (hm : Monotone g) (hg : ∀ q, q ≤ g q) :
    Monotone (hf.upTransform g hg) := by
  intro a b hab
  obtain ⟨c, hac, hcb, hfc⟩ := hf.exists_interval_lift     (hab.trans (hf.upTransform_spec g hg b).1) (g (f a)) (hg (f a))     (by rw [(hf.upTransform_spec g hg b).2]; exact hm (hf.mono hab)) <;> grind [upTransform]

theorem le_upTransform (g : Q → Q) (hg : ∀ q, q ≤ g q) (a : P) :
    a ≤ hf.upTransform g hg a := (hf.upTransform_spec g hg a).1

theorem upTransform_fixed (g : Q → Q) (hg : ∀ q, q ≤ g q) (a : P)
    (ha : g (f a) = f a) : hf.upTransform g hg a = a :=
  hf.up_inj (hf.le_upTransform g hg a) (le_refl a)
    ((hf.upTransform_spec g hg a).2.trans ha)

theorem strictMono : StrictMono f := by
  intro a b h
  apply lt_of_le_of_ne (hf.mono h.le)
  intro he
  have hb  := hf.up_inj h.le (le_refl a) he.symm
  grind

end IsPosetCover
end
/-! A poset covering restricts to the actual preimage of any induced subposet. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P → Q) (S : Set Q)

def posetCoverRestriction : {p : P // f p ∈ S} → S := fun p => ⟨f p.1, p.2⟩

theorem IsPosetCover.restriction (hf : IsPosetCover f) :
    IsPosetCover (posetCoverRestriction f S) := by
  refine ⟨fun _ _ h => hf.mono h, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨p, hp⟩ := hf.surj q.1 <;> aesop
  · intro a q h
    obtain ⟨b, ⟨hab, hfb⟩, huniq⟩ := hf.up a.1 q.1 h
    refine ⟨⟨b, (by grind)⟩, ⟨hab, Subtype.ext hfb⟩, ?_⟩
    intro c hc
    exact Subtype.ext (huniq c.1 ⟨hc.1, congrArg Subtype.val hc.2⟩)
  · intro a q h
    obtain ⟨b, ⟨hba, hfb⟩, huniq⟩ := hf.down a.1 q.1 h
    refine ⟨⟨b, (by grind)⟩, ⟨hba, Subtype.ext hfb⟩, ?_⟩
    intro c hc
    exact Subtype.ext (huniq c.1 ⟨hc.1, congrArg Subtype.val hc.2⟩)

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# Reading a word of generators as an edge loop

The one-way comparison of `RequestProject/SubstOneWay.lean` needs, for every block of the
substitution, a homomorphism out of the free group on the generators of that block into the
fundamental group of a complex.  Such a homomorphism is always given by **concrete loops on the
generators**, and the relations it has to satisfy are then **checked on the concatenated edge
loops**.  This file provides exactly that dictionary for `FiniteChains.Comb.Pi1`:

* `FiniteChains.Comb.wordPath` — the edge loop obtained by concatenating the chosen loops of
  the letters of a word (a letter with the negative sign contributing the reversed loop);
* `FiniteChains.Comb.loopHom` — the homomorphism `FreeGroup G →* π₁(X, a)` determined by a
  family of loops;
* `FiniteChains.Comb.loopHom_mk` — its value on a word is the class of the concatenated loop;
* `FiniteChains.Comb.loopHom_eq_one_of_htpy` — a relation of the block holds in `π₁` as soon as
  the concatenated loop of its word is null-homotopic, which is the form in which a filling is
  actually produced.
-/

variable {X : Complex2.{u}} {a : X.V} {G : Type v}

/-- The edge path contributed by one signed letter: the chosen loop of the letter, reversed if
the letter carries the negative sign. -/
def germLoopPath (g : G → Loop X a) (gb : G × Bool) : List (X.E × Bool) :=
  if gb.2 then (g gb.1).1 else revPath (g gb.1).1

@[simp] theorem germLoopPath_pos (g : G → Loop X a) (x : G) :
    germLoopPath g (x, true) = (g x).1 := rfl

@[simp] theorem germLoopPath_neg (g : G → Loop X a) (x : G) :
    germLoopPath g (x, false) = revPath (g x).1 := rfl

/-- **The edge loop spelled by a word**: the concatenation of the chosen loops of its letters. -/
def wordPath (g : G → Loop X a) (l : List (G × Bool)) : List (X.E × Bool) :=
  (l.map (germLoopPath g)).flatten

@[simp] theorem wordPath_nil (g : G → Loop X a) : wordPath g ([] : List (G × Bool)) = [] := rfl

@[simp] theorem wordPath_cons (g : G → Loop X a) (gb : G × Bool) (l : List (G × Bool)) :
    wordPath g (gb :: l) = germLoopPath g gb ++ wordPath g l := rfl

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# Change of base point in the edge-path fundamental group

The loops of the block of the substitution are read at a vertex of the block, whereas the
comparison homomorphism of the substitution is based at the base point of the copy of the base
complex.  The two are joined by a fixed edge path, and the dictionary between the two base
points is the conjugation by that path.  This file provides it:

* `FiniteChains.Comb.conjLoop` — the loop `c · p · c⁻¹` at `a` obtained from a loop `p` at `b`
  and a path `c` from `a` to `b`;
* `FiniteChains.Comb.pi1Conj` — the induced group homomorphism `π₁(X, b) →* π₁(X, a)`
  (an isomorphism, but only the homomorphism is needed here);
* `FiniteChains.Comb.pi1Conj_mk` — its value on the class of a loop is the class of the
  conjugated loop, by definition.
-/

variable {X : Complex2.{u}} {a b : X.V} {c : List (X.E × Bool)}

/-- The loop `c · p · c⁻¹` at `a`, for a loop `p` at `b` and a path `c` from `a` to `b`. -/
def conjLoop (hc : IsPath X.src X.tgt c a b) (p : Loop X b) : Loop X a :=
  ⟨c ++ p.1 ++ revPath c,
    isPath_append_iff.mpr ⟨b, isPath_append_iff.mpr ⟨b, hc, p.2⟩, isPath_revPath hc⟩⟩

/-- **Change of base point**: conjugation by a path `c` from `a` to `b` is a homomorphism
`π₁(X, b) →* π₁(X, a)`. -/
def pi1Conj (hc : IsPath X.src X.tgt c a b) : Pi1 X b →* Pi1 X a where
  toFun := Quotient.map (conjLoop hc) (fun _ _ h => (h.congr_append hc (isPath_revPath hc)))
  map_one' := by
    refine Quotient.sound ?_
    show Htpy X a a (_ ++ revPath c) []
    simpa using htpy_append_revPath hc
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    refine Quotient.sound ?_
    have hmain := (htpy_revPath_append hc).congr_append (isPath_append_iff.mpr ⟨b, hc, p.2⟩) (isPath_append_iff.mpr ⟨b, q.2, isPath_revPath hc⟩)
    rw [(by
      simp : _ ++ _
        = (c ++ p.1 ++ revPath c) ++ (c ++ q.1 ++ revPath c)), (by
      simp : _ ++ (q.1 ++ revPath c)
        = c ++ (p.1 ++ q.1) ++ revPath c)] at hmain
    exact hmain.symm

@[simp] theorem pi1Conj_mk (hc : IsPath X.src X.tgt c a b) (p : Loop X b) :
    pi1Conj hc (Pi1.mk p) = Pi1.mk (conjLoop hc p) := rfl

/-- Conjugation only depends on the homotopy class of the conjugating path. -/
theorem pi1Conj_congr {c' : List (X.E × Bool)} (hc : IsPath X.src X.tgt c a b)
    (hc' : IsPath X.src X.tgt c' a b) (h : Htpy X a b c c') (x : Pi1 X b) :
    pi1Conj hc x = pi1Conj hc' x := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy X a a (c ++ p.1 ++ revPath c) (c' ++ p.1 ++ revPath c')
      simpa using (Htpy.append_congr hc (isPath_append_iff.mpr ⟨b, p.2, isPath_revPath hc⟩) h (Htpy.refl _)).trans (Htpy.append_congr (h.isPath hc) (isPath_append_iff.mpr ⟨b, p.2, isPath_revPath hc⟩)
          (Htpy.refl _) (Htpy.append_congr p.2 (isPath_revPath hc) (Htpy.refl _) (htpy_revPath hc h)))

/-- Conjugating twice is conjugating by the concatenated path. -/
theorem pi1Conj_pi1Conj {d : List (X.E × Bool)} {e : X.V} (hc : IsPath X.src X.tgt c a b)
    (hd : IsPath X.src X.tgt d b e) (x : Pi1 X e) :
    pi1Conj hc (pi1Conj hd x) = pi1Conj (hc.append hd) x := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy X a a _ _
      have hlist : (conjLoop hc (conjLoop hd p)).1 = (conjLoop (hc.append hd) p).1 := by
        simp [conjLoop, revPath_append]
      grind [Htpy]

/-- Conjugation is natural: the image of a conjugated class is the class conjugated by the
image of the path. -/
theorem pi1Map_pi1Conj {Y : Complex2.{u}} (h : Hom X Y) (hc : IsPath X.src X.tgt c a b)
    (x : Pi1 X b) :
    pi1Map h a (pi1Conj hc x) = pi1Conj (isPath_mapPath h hc) (pi1Map h b x) := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy Y _ _ _
        _
      have hrev : mapPath h (revPath c) = revPath (mapPath h c) := by
        simp [mapPath, revPath, revGerm]
      grind [mapPath, conjLoop, Htpy]

end FiniteChains.Comb
namespace FiniteChains.Comb
open Nerve
/-!
# The combinatorial mapping cylinder of a map of posets, with its outer end

This file defines the **modified chamber** directly as the mapping cylinder of a monotone map
`a : Σ →o X`, with the copy of `Σ` singled out as the *outer end* — the end on which the mirrors
sit — and proves, at chain level, what the gluing argument needs from it: the cylinder
deformation-retracts onto its copy of `X`, so a cylinder piece contributes only the images of
the cycles of that copy.

* `FiniteChains.Comb.CylP a` — the poset `X ⊕ Σ` with `s ≤ x` iff `a s ≤ x`; its order complex
  is the mapping cylinder of the map of order complexes induced by `a`;
* `FiniteChains.Comb.cylIn`, `FiniteChains.Comb.cylOuter` — the two inclusions (base and outer
  end), both monotone and injective;
* `FiniteChains.Comb.cylRetr` — the retraction `Sum.elim id a`, monotone, with
  `cylRetr ∘ cylIn = id` and `cylRetr ∘ cylOuter = a`;
* `FiniteChains.Comb.le_cylIn_cylRetr` — `p ≤ ι (r p)` for every `p`: the identity is below the
  retraction, which is exactly what makes the prism operator of
  `RequestProject/NervePrism.lean` a chain homotopy between them;
* `FiniteChains.Comb.cylPrism_identity` — `∂ P + P ∂ = (ι r)_* − id`;
* `FiniteChains.Comb.cycle_sub_retract_eq_bdry` and
  `FiniteChains.Comb.exists_cycle_on_base_of_cycle` — **every cycle of the cylinder differs by a
  boundary from a cycle supported on the base copy of `X`**, and that cycle is the image of the
  original one under the retraction.

Only the outer end is *not* collapsed: `cylOuter` is injective and the subcomplex it spans is
where the gluing to the rest of the object happens.  Nothing here constructs a covering or
computes `π₁`.
-/

variable {X Sg : Type u} [Preorder X] [Preorder Sg]

/-- The poset underlying the mapping cylinder of a monotone map `a : Σ →o X`. -/
def CylP (_a : Sg →o X) : Type u := X ⊕ Sg

namespace CylP

variable (a : Sg →o X)

/-- The order of the mapping cylinder: the two ends keep their own orders, and an element of the
outer end lies below the elements of `X` above its image. -/
protected def le : CylP a → CylP a → Prop
  | Sum.inl x, Sum.inl y => x ≤ y
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr s, Sum.inl y => a s ≤ y
  | Sum.inr s, Sum.inr t => s ≤ t

instance : Preorder (CylP a) where
  le := CylP.le a
  le_refl p := by
    cases p <;> simp [CylP.le]
  le_trans p q r hpq hqr := by
    cases p with
    | inl x =>
        cases q with
        | inl y =>
            cases r <;> grind [CylP.le]
        | inr t => exact hpq.elim
    | inr s =>
        cases q with
        | inl y =>
            cases r <;> grind [CylP.le]
        | inr t =>
            cases r with
            | inl z => exact le_trans (a.monotone hpq) hqr
            | inr u => exact le_trans hpq hqr

end CylP

variable (a : Sg →o X)

/-- The inclusion of the base. -/
def cylIn (x : X) : CylP a := Sum.inl x

/-- The inclusion of the **outer end**. -/
def cylOuter (s : Sg) : CylP a := Sum.inr s

/-- The retraction of the cylinder onto its base. -/
def cylRetr : CylP a → X := Sum.elim id a

@[simp] theorem cylRetr_cylIn (x : X) : cylRetr a (cylIn a x) = x := rfl

@[simp] theorem cylRetr_cylOuter (s : Sg) : cylRetr a (cylOuter a s) = a s := rfl

theorem cylIn_injective : Function.Injective (cylIn a) := fun _ _ h => Sum.inl_injective h

theorem cylIn_monotone : Monotone (cylIn a) := fun _ _ h => h

theorem cylRetr_monotone : Monotone (cylRetr a) := by
  intro p q hpq
  cases p with
  | inl x =>
      cases q with
      | inl y => exact hpq
      | inr t => exact hpq.elim
  | inr s =>
      cases q with
      | inl y => exact hpq
      | inr t => exact a.monotone hpq

/-- The composite `ι ∘ r`, the "collapse the cylinder onto its base" map. -/
def cylCollapse : CylP a → CylP a := fun p => cylIn a (cylRetr a p)

theorem cylCollapse_monotone : Monotone (cylCollapse a) :=
  (cylIn_monotone a).comp (cylRetr_monotone a)

/-- The identity lies below the collapse: this is what makes the prism operator a chain
homotopy between them. -/
theorem le_cylIn_cylRetr (p : CylP a) : p ≤ cylCollapse a p := by
  cases p with
  | inl x => rfl
  | inr s => exact le_refl _

/-! ### The chain homotopy -/

end FiniteChains.Comb
namespace FiniteChains.Comb.OrdCocycle
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
  (c : OrdCocycle P G)

/-- On a combinatorially simply connected order complex, a cocycle reads one
on every closed edge path. -/
theorem readPath_eq_one_of_simplyConnected (h : SimplyConnected (orderCx P))
    {a : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) : c.readPath p = 1 :=
  c.readPath_htpy (h a p hp)

/-- Cocycle reading is independent of the edge path with prescribed endpoints. -/
theorem readPath_eq_of_simplyConnected (h : SimplyConnected (orderCx P))
    {a b : P} {p q : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b)
    (hq : IsPath (orderCx P).src (orderCx P).tgt q a b) :
    c.readPath p = c.readPath q := by
  have hr := c.readPath_eq_one_of_simplyConnected h
    (isPath_append_iff.mpr ⟨b, hp, isPath_revPath hq⟩)
  rw [readPath_append, readPath_revPath] at hr
  exact mul_inv_eq_one.mp hr

/-- Every group-valued order cocycle on a connected simply connected order
complex has a normalized potential, with no commutativity assumption on the group. -/
theorem exists_potential_of_simplyConnected (hconn : IsConnected (orderCx P))
    (hsc : SimplyConnected (orderCx P)) (a : P) :
    ∃ k : P → G, k a = 1 ∧ ∀ {p q : P}, p ≤ q → k p * c.val p q = k q := by
  classical
  choose paths hpaths using hconn a
  let k : P → G := fun p => c.readPath (paths p)
  refine ⟨k, c.readPath_eq_one_of_simplyConnected hsc (hpaths a), ?_⟩
  intro p q hpq
  have h := c.readPath_eq_of_simplyConnected hsc
    (isPath_append_iff.mpr ⟨p, hpaths p, isPath_single (ordPos hpq)⟩) (hpaths q)
  simpa only [c.readPath_append, c.readPath_cons, c.readPath_nil, c.readGerm_ordPos, mul_one] using h

end FiniteChains.Comb.OrdCocycle
namespace FiniteChains.Comb.IsPosetCover
section
/-! Lift a comparable map from a previously chosen lift, preserving its sheet. -/
variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [Preorder R]
  {f : P → Q} (hf : IsPosetCover f)

def lowerMapLift (a : R → P) (b : R → Q)
    (hab : ∀ x, b x ≤ f (a x)) (x : R) : P :=
  Classical.choose (hf.down (a x) (b x) (hab x))

omit [Preorder R] in
theorem lowerMapLift_spec (a : R → P) (b : R → Q)
    (hab : ∀ x, b x ≤ f (a x)) (x : R) :
    hf.lowerMapLift a b hab x ≤ a x ∧ f (hf.lowerMapLift a b hab x) = b x :=
  (Classical.choose_spec (hf.down _ _ (hab x))).1

theorem lowerMapLift_monotone (a : R → P) (b : R → Q)
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ x, b x ≤ f (a x)) :
    Monotone (hf.lowerMapLift a b hab) := by
  intro x y hxy
  have hx := hf.lowerMapLift_spec a b hab x
  obtain ⟨c, hxc, hcy, hfc⟩ := hf.exists_interval_lift (hx.1.trans (ha hxy)) (b y)     (hx.2 ▸ hb hxy) (hab y) <;> grind [lowerMapLift]

def upperMapLift (a : R → P) (b : R → Q)
    (hab : ∀ x, f (a x) ≤ b x) (x : R) : P :=
  Classical.choose (hf.up (a x) (b x) (hab x))

omit [Preorder R] in
theorem upperMapLift_spec (a : R → P) (b : R → Q)
    (hab : ∀ x, f (a x) ≤ b x) (x : R) :
    a x ≤ hf.upperMapLift a b hab x ∧ f (hf.upperMapLift a b hab x) = b x :=
  (Classical.choose_spec (hf.up _ _ (hab x))).1

theorem upperMapLift_monotone (a : R → P) (b : R → Q)
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ x, f (a x) ≤ b x) :
    Monotone (hf.upperMapLift a b hab) := by
  intro x y hxy
  have hy := hf.upperMapLift_spec a b hab y
  obtain ⟨c, hxc, hcy, hfc⟩ := hf.exists_interval_lift ((ha hxy).trans hy.1) (b x)     (hab x) (hy.2 ▸ hb hxy) <;> grind [upperMapLift]

/-- A constant endpoint lifts to a map constant on every comparability component. -/
theorem upperMapLift_constant_comparable (a : R → P) (ha : Monotone a)
    (b : Q) (hab : ∀ x, f (a x) ≤ b) {x y : R} (hxy : x ≤ y) :
    hf.upperMapLift a (fun _ => b) hab x = hf.upperMapLift a (fun _ => b) hab y := by
  have hx := hf.upperMapLift_spec a _ hab x
  have hy := hf.upperMapLift_spec a _ hab y
  exact hf.up_inj hx.1 ((ha hxy).trans hy.1) (hx.2.trans hy.2.symm)

include hf in
/-- Relabelling the base by an order isomorphism preserves actual interval lifting. -/
theorem postcomp_orderIso {S : Type u} [PartialOrder S] (e : Q ≃o S) :
    IsPosetCover (fun x => e (f x)) := by
  refine ⟨e.monotone.comp hf.mono, e.surjective.comp hf.surj, ?_, ?_⟩
  · intro a q h
    obtain ⟨b, hb, huniq⟩ := hf.up a _ (by
      simpa using e.symm.monotone h)
    refine ⟨b, ⟨hb.1, by simp_all⟩, ?_⟩
    intro c hc
    exact huniq c ⟨hc.1, by simpa using congrArg e.symm hc.2⟩
  · intro a q h
    obtain ⟨b, hb, huniq⟩ := hf.down a _ (by
      simpa using e.symm.monotone h)
    refine ⟨b, ⟨hb.1, by simp_all⟩, ?_⟩
    intro c hc
    exact huniq c ⟨hc.1, by simpa using congrArg e.symm hc.2⟩

end
/-! Actual interval-covering maps remain covering maps after an order isomorphism. -/
variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]
  {f : P → Q}

end FiniteChains.Comb.IsPosetCover
namespace FiniteChains.Comb.IsPosetCover
/-! The two legs of a contraction lift into the same sheet of a poset cover. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
variable (hf : IsPosetCover f) (g : Q → Q) (hg : ∀ q, g q ≤ q)
  (b : Q) (hb : ∀ q, g q ≤ b)

/-- Lift the upper leg from the canonical lower lift, rather than independently
choosing a lift of the endpoint. -/
def roofTransform (a : P) : P :=
  Classical.choose (hf.up (hf.downTransform g hg a) b
    ((hf.downTransform_spec g hg a).2 ▸ hb (f a)))

theorem roofTransform_spec (a : P) :
    hf.downTransform g hg a ≤ hf.roofTransform g hg b hb a ∧
      f (hf.roofTransform g hg b hb a) = b :=
  (Classical.choose_spec (hf.up _ b
    ((hf.downTransform_spec g hg a).2 ▸ hb _))).1

/-- Comparable vertices have exactly the same lifted endpoint. -/
theorem roofTransform_comparable_equal (hmono : Monotone g)
    {a a' : P} (haa' : a ≤ a') :
    hf.roofTransform g hg b hb a = hf.roofTransform g hg b hb a' := by
  have ha := hf.roofTransform_spec g hg b hb a
  have ha' := hf.roofTransform_spec g hg b hb a'
  exact hf.up_inj ha.1
    ((hf.downTransform_monotone g hmono hg haa').trans ha'.1)
    (ha.2.trans ha'.2.symm)

theorem roofTransform_monotone (hmono : Monotone g) :
    Monotone (hf.roofTransform g hg b hb) := fun a a' haa' => le_of_eq (hf.roofTransform_comparable_equal g hg b hb hmono haa')

end FiniteChains.Comb.IsPosetCover
namespace FiniteChains
variable {α : Type*} [DecidableEq α]

/-- The group element read by one oriented letter. -/
def foxWordLetter (p : α × Bool) : FreeGroup α :=
  if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹

/-- The signed contribution of an oriented generator edge to its Fox coordinate. -/
def foxWordIncidence (i : α) (p : α × Bool) : FreeGroupRing α :=
  if i = p.1 then (if p.2 then 1 else -grp (FreeGroup.of p.1)⁻¹) else 0

omit [DecidableEq α] in
theorem fox_mk_single_letter (p : α × Bool) :
    FreeGroup.mk [p] = foxWordLetter p := by
  obtain ⟨a, b⟩ := p
  cases b <;> rfl

theorem fox_letter_incidence (i : α) (p : α × Bool) :
    fox i (foxWordLetter p) = foxWordIncidence i p := by
  obtain ⟨a, b⟩ := p
  cases b <;> by_cases h : i = a <;>
    simp [foxWordLetter, foxWordIncidence, fox_inv, h]

/-- The actual signed edge sum of a word path, starting at the translate `g`.
Negative letters contribute at the terminal generator coordinate. -/
def foxWordPathBoundary (i : α) (g : FreeGroup α) :
    List (α × Bool) → FreeGroupRing α
  | [] => 0
  | p :: l => grp g * foxWordIncidence i p +
      foxWordPathBoundary i (g * foxWordLetter p) l

/-- The signed edge sum equals the translated Fox derivative of the actual word. -/
theorem foxWordPathBoundary_eq (i : α) (g : FreeGroup α) (l : List (α × Bool)) :
    foxWordPathBoundary i g l = grp g * fox i (FreeGroup.mk l) := by
  induction l generalizing g with
  | nil => simp [foxWordPathBoundary, ← FreeGroup.one_eq_mk]
  | cons p l ih =>
    rw [foxWordPathBoundary, ih, (by
      rw [← fox_mk_single_letter]
      rfl : FreeGroup.mk (p :: l) = foxWordLetter p * FreeGroup.mk l), fox_mul, fox_letter_incidence, grp_mul,
      mul_add, mul_assoc]

/-- At the identity vertex, the word edge sum is exactly the Fox boundary entry. -/
theorem foxWordPathBoundary_one (i : α) (l : List (α × Bool)) :
    foxWordPathBoundary i 1 l = fox i (FreeGroup.mk l) := by
  simp [foxWordPathBoundary_eq]

end FiniteChains
namespace FiniteChains
open Finset
/-!
# The truncated complex `M_q` and Lemma 3.2 (iii)

Section 3.3 of the paper cuts the corner `v = (1, …, 1)` out of the cube complex `C(L)`:

  `M = C(L) ∩ {∑_h (1 - x_h) ≥ 1/2}`,

so that the cut surface is a copy of the link `L` of `v`, and asserts (Lemma 3.2 (iii))
that the inclusion sends the fundamental class of the cut surface to zero in `H₂(M; ℤ)`.
The paper's proof is a chain-level computation: the signed sum of the three-cubes has, after
truncation, boundary exactly the cut surface.

This file carries out that computation.  The cells of `M` are

* the cubes of `C(L)` (those meeting the corner are truncated, which does not change their
  cell structure), except the removed corner vertex itself;
* one *cut cell* `Δ_σ` of dimension `|σ| - 1` for each nonempty face `σ` of `L`; the cut
  cells form a copy of `L`, namely the cut surface.

Chains are recorded as pairs: a coefficient function on cubes and a coefficient function on
cut cells.  The boundary operator `bdryT` is the cubical boundary on the first component,
while the coefficient of a cut cell `Δ_τ` in the boundary picks up the cube with free set
`τ` and all other coordinates `+1` (the unique cube truncated along `Δ_τ`), with the sign
`(-1)^{|τ|}`, together with the simplicial boundary inside the cut copy of `L`.

`bdryT_bdryT` verifies that this is a differential, so the model really is a chain complex,
and `cutSurface_isBoundary` is Lemma 3.2 (iii): for an oriented triangulated surface `L`
the fundamental cycle of the cut surface is the boundary of the signed sum of the
three-cubes, hence zero in `H₂(M)`.
-/

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- The cube with free set `σ` all of whose remaining coordinates are `+1`; it is the unique
cube of `C(L)` with free set `σ` that is truncated along the cut cell `Δ_σ`. -/
def posCube (σ : Finset V) : Cube V := fun v => if v ∈ σ then CubeCoord.free else CubeCoord.pos

omit [LinearOrder V] in
@[simp] theorem freeSet_posCube (σ : Finset V) : freeSet (posCube σ) = σ := by
  ext v
  by_cases hv : v ∈ σ <;> simp [posCube, hv]

/-!
# Connectivity of the adjacency graph of the three-cubes of `C(L)`

The collapse argument of Lemma 3.2 (ii) needs the statement quoted in the paper as
"the adjacency graph of three-cells across two-faces is connected: triangle adjacency joins
the cubes at each sign vertex, and adjacent sign vertices share three-cubes".

This file proves it for the cube complex `C(L)` of `RequestProject/MomentAngle.lean`.  A
*move* passes from the cube with free set `τ ∪ {c}` to the cube with free set `τ ∪ {c'}`,
the two agreeing at all other coordinates; the two cubes then share the square with free
set `τ` (`Move.shares_square`), so a chain of moves is a path in the adjacency graph.

The hypotheses are exactly the two combinatorial properties of a triangulated surface used
in the paper: the dual graph of `L` (triangles joined along shared edges) is connected, and
every vertex lies in a triangle.  The proof is the one sketched there: signs are changed
only at the vertex that a move frees, and a move may always set that sign to `+1`, so every
cube can be driven to the all-`+1` cube over a fixed triangle.
-/

/-- A triangle of `L`: a face with three vertices. -/
def IsTri (L : ASC V) (σ : Finset V) : Prop := σ ∈ L.faces ∧ σ.card = 3

/-- Adjacency of triangles in the dual graph of `L`: they share an edge. -/
def TriAdj (L : ASC V) (σ σ' : Finset V) : Prop :=
  IsTri L σ ∧ IsTri L σ' ∧ (σ ∩ σ').card = 2

/-- The vertices at which a cube has the sign `-1`. -/
def negSet (f : Cube V) : Finset V := univ.filter fun v => f v = CubeCoord.neg

omit [DecidableEq V] [LinearOrder V] in
@[simp] theorem mem_negSet {f : Cube V} {v : V} : v ∈ negSet f ↔ f v = CubeCoord.neg := by
  simp [negSet]

omit [LinearOrder V] in
theorem eq_posCube_of_negSet_empty {f : Cube V} (h : negSet f = ∅) :
    f = posCube (freeSet f) := by
  funext v
  by_cases hv : f v = CubeCoord.free
  · simp_all [posCube]
  · have hvn : f v ≠ CubeCoord.neg := by
      simp_all [negSet]
    have hvp : f v = CubeCoord.pos := by
      cases hfv : f v with
      | free => grind
      | pos => rfl
      | neg => grind
    simp_all [posCube]

/-- An elementary move of the adjacency graph: free the coordinate `c'` and fix the
coordinate `c`, leaving the other coordinates untouched.  Both cubes are required to lie in
`C(L)`. -/
def Move (L : ASC V) (f g : Cube V) : Prop :=
  ∃ c c' : V, c ≠ c' ∧ f c = CubeCoord.free ∧ f c' ≠ CubeCoord.free ∧
    g c ≠ CubeCoord.free ∧ g c' = CubeCoord.free ∧
    (∀ v, v ≠ c → v ≠ c' → f v = g v) ∧ freeSet f ∈ L.faces ∧ freeSet g ∈ L.faces

omit [LinearOrder V] in
omit [DecidableEq V] in
theorem Move.symm {L : ASC V} {f g : Cube V} (h : Move L f g) : Move L g f := by
  grind [Move]

omit [LinearOrder V] in
/-- Two cubes joined by a move share a codimension one face: the cube obtained by fixing
the coordinate `c` as in `g` and the coordinate `c'` as in `f`. -/
theorem Move.shares_square {L : ASC V} {f g : Cube V} (h : Move L f g) :
    ∃ s : Cube V, (∃ j, s j ≠ CubeCoord.free ∧ f = Function.update s j CubeCoord.free) ∧
      (∃ j, s j ≠ CubeCoord.free ∧ g = Function.update s j CubeCoord.free) := by
  obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', hagree, -, -⟩ := h
  refine ⟨fun v => if v = c then g c else if v = c' then f c' else f v, ⟨c, ?_, ?_⟩,
    ⟨c', ?_, ?_⟩⟩
  all_goals grind

/-- The result of a single move which frees `c'` and gives the sign `+1` to `c`. -/
def moveTo (f : Cube V) (c c' : V) : Cube V := fun v =>
  if v = c then CubeCoord.pos else if v = c' then CubeCoord.free else f v

omit [LinearOrder V] in
theorem freeSet_moveTo {f : Cube V} {c c' : V} (hcc : c ≠ c') (hfc : f c = CubeCoord.free) :
    freeSet (moveTo f c c') = insert c' ((freeSet f).erase c) := by
  all_goals grind [moveTo, freeSet]

omit [LinearOrder V] in
theorem negSet_moveTo_subset (f : Cube V) (c c' : V) : negSet (moveTo f c c') ⊆ negSet f := by
  grind [moveTo, negSet]

omit [LinearOrder V] in
/-- An elementary move along an edge of the dual graph of `L`. -/
theorem move_moveTo {L : ASC V} {f : Cube V} {c c' : V} (hcc : c ≠ c')
    (hfc : f c = CubeCoord.free) (hfc' : f c' ≠ CubeCoord.free) (hfL : freeSet f ∈ L.faces)
    (hgL : freeSet (moveTo f c c') ∈ L.faces) : Move L f (moveTo f c c') := by
  grind [moveTo, Move]

omit [LinearOrder V] in
/-- **Moving along a path in the dual graph of `L`.**  A cube over the triangle `σ` can be
driven to a cube over any triangle joined to `σ` in the dual graph, and the moves never
create new `-1` signs. -/
theorem exists_move_path {L : ASC V} {σ σ' : Finset V}
    (hpath : Relation.ReflTransGen (TriAdj L) σ σ') :
    ∀ f : Cube V, freeSet f = σ → ∃ g : Cube V, freeSet g = σ' ∧ negSet g ⊆ negSet f ∧
      Relation.ReflTransGen (Move L) f g := by
  induction hpath with
  | refl => grind
  | @tail τ τ' hchain hstep ih =>
      intro f hf
      obtain ⟨g, hgfree, hgneg, hgpath⟩ := ih f hf
      obtain ⟨c, c', hcc, hcτ, hcτ', hc'τ', hc'τ, hτ'⟩ := (by
        obtain ⟨⟨-, hcard⟩, ⟨-, hcard'⟩, hint⟩ := hstep
        obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (by
          grind : (τ \ τ').card = 1)
        obtain ⟨c', hc'⟩ := Finset.card_eq_one.1 (by
          grind : (τ' \ τ).card = 1)
        have hcmem : c ∈ τ \ τ' := by grind
        have hc'mem : c' ∈ τ' \ τ := by grind
        simp   at hcmem hc'mem
        refine ⟨c, c', ?_, hcmem.1, hcmem.2, hc'mem.1, hc'mem.2, ?_⟩
        · grind
        · apply Finset.eq_of_subset_of_card_le
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hzc' : z = c'
            · exact Or.inl hzc'
            · refine Or.inr ⟨?_, ?_⟩
              · grind
              · by_contra hzσ
                have  := Finset.mem_sdiff.2 ⟨hz, hzσ⟩
                grind
          grind : ∃ c c', c ≠ c' ∧ c ∈ τ ∧ c ∉ τ' ∧ c' ∈ τ' ∧ c' ∉ τ ∧ τ' = insert c' (τ.erase c))
      have hgc : g c = CubeCoord.free := by
        aesop
      have hfreeNew : freeSet (moveTo g c c') = τ' := by
        grind [freeSet_moveTo]
      refine ⟨moveTo g c c', hfreeNew, (negSet_moveTo_subset g c c').trans hgneg, hgpath.tail (move_moveTo hcc hgc (by
        aesop) ?_ ?_)⟩
      · rw [hgfree]; exact hstep.1.1
      · rw [hfreeNew]; exact hstep.2.1.1

omit [LinearOrder V] in
/-- Every cube of `C(L)` over a triangle can be driven to the all-`+1` cube over a fixed
triangle. -/
theorem reflTransGen_move_posCube {L : ASC V} (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' →
      Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ) {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∀ (n : ℕ) (f : Cube V), IsTri L (freeSet f) → (negSet f).card ≤ n →
      Relation.ReflTransGen (Move L) f (posCube σ₀)
  | 0, f, hf, hn => by
      obtain ⟨g, hgfree, hgneg, hgpath⟩ :=
        exists_move_path (hdual _ _ hf hσ₀) f rfl
      have hgempty  := Finset.subset_empty.1 ((Finset.card_eq_zero.1 (Nat.le_zero.1 hn)) ▸ hgneg)
      grind [eq_posCube_of_negSet_empty]
  | n + 1, f, hf, hn => by
      rcases (negSet f).eq_empty_or_nonempty with hempty | ⟨v, hv⟩
      · exact reflTransGen_move_posCube hdual hcover hσ₀ 0 f hf (by grind)
      · obtain ⟨τ, hτ, hvτ⟩ := hcover v
        obtain ⟨g, hgfree, hgneg, hgpath⟩ := exists_move_path (hdual _ _ hf hτ) f rfl
        have hstrict  :=
          Finset.card_lt_card ⟨hgneg, fun hcon => (by
          aesop : v ∉ negSet g) (hcon hv)⟩
        have : (negSet g).card ≤ n := by omega
        exact hgpath.trans (reflTransGen_move_posCube hdual hcover hσ₀ n g (by grind) this)

omit [LinearOrder V] in
/-- **The adjacency graph of the three-cubes of `C(L)` is connected.**  The hypotheses are
the two combinatorial properties of a triangulated closed surface that the paper uses: the
dual graph of `L` is connected, and every vertex of `L` lies in a triangle. -/
theorem reflTransGen_move {L : ASC V} (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' →
      Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ) {f g : Cube V}
    (hf : IsTri L (freeSet f)) (hg : IsTri L (freeSet g)) :
    Relation.ReflTransGen (Move L) f g := (reflTransGen_move_posCube hdual hcover hf _ f hf le_rfl).trans (Relation.ReflTransGen.mono (fun _ _ step => step.symm) _ _
      (Relation.ReflTransGen.swap _ _ (reflTransGen_move_posCube hdual hcover hf _ g hg le_rfl)))

end FiniteChains
namespace FiniteChains.Nerve
/-!
# Relative chain gluing: pieces that are acyclic only relative to a fixed subcomplex

`RequestProject/NerveSupport.lean` glues *acyclic* pieces along acyclic intersections.  The
object `Z` of modified chambers has pieces of two kinds: the ordinary chambers, which are
acyclic, and the modified chambers, which deformation-retract onto their copy of the base poset
and therefore only contribute the cycles of that copy.  This file provides the corresponding
relative statement and its gluing lemma.

* `FiniteChains.Nerve.AcyclicRelIn U B` — every increasing cycle supported on `U` is the sum of
  an increasing **cycle supported on `B`** and a boundary of an increasing chain supported on
  `U`;
* `FiniteChains.Nerve.acyclicRelIn_of_acyclicIn` — an acyclic piece is relatively acyclic over
  any `B`;
* `FiniteChains.Nerve.acyclicRelIn_of_retraction` — **a piece that retracts, below the
  identity, onto a part of `B` is relatively acyclic over `B`**: this is the prism homotopy of
  `RequestProject/NervePrism.lean` applied to the retraction;
* `FiniteChains.Nerve.acyclicRelIn_union_of_unmixed` — the gluing step: an unmixed union of two
  relatively acyclic pieces with acyclic intersection is relatively acyclic.

The proofs run through the coefficients exactly as in the absolute case; no long exact sequence
is used.
-/

variable {P : Type u} [Preorder P] {Q : Type u} [Preorder Q]

/-! ### Pushforward along a monotone map -/

omit [Preorder P] [Preorder Q] in
theorem cmap_comp (f : P → Q) {R : Type u} (g : Q → R) (x : Ch P) :
    cmap g (cmap f x) = cmap (g ∘ f) x := by
  refine ext_apply (F := (cmap g).comp _)  ?_ x
  simp

/-- The image of an increasing chain under a monotone map all of whose values satisfy `B` is
supported on `B`. -/
theorem cmap_mem_incOn_of_maps {f : P → Q} (hf : Monotone f) {B : Q → Prop}
    (hB : ∀ p : P, B (f p)) {x : Ch P} (hx : x ∈ Inc P) : cmap f x ∈ IncOn B := by
  refine AddSubgroup.closure_induction  ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    refine of_mem_incOn (List.isChain_map_of_isChain f (fun _ _ h => hf h) hl) ?_
    grind
  · simp
  · aesop
  simp

/-- Pushforward along a monotone map of (possibly different) posets preserves increasing
chains. -/
theorem cmap_mem_inc_of_monotone {f : P → Q} (hf : Monotone f) {x : Ch P} (hx : x ∈ Inc P) :
    cmap f x ∈ Inc Q :=
  incOn_le_inc _
    (cmap_mem_incOn_of_maps (B := fun _  => True) hf (fun _ => trivial) hx)

/-- Acyclicity is transported along an order isomorphism of posets. -/
theorem exists_bdry_eq_of_cycle_of_orderIso (e : P ≃o Q)
    (h : ∀ x ∈ Inc Q, bdry x = 0 → ∃ y ∈ Inc Q, bdry y = x) :
    ∀ x ∈ Inc P, bdry x = 0 → ∃ y ∈ Inc P, bdry y = x := by
  intro x hx hcyc
  obtain ⟨y, hy, hdy⟩ := h _ (cmap_mem_inc_of_monotone  e.monotone hx) (by rw [← cmap_bdry, hcyc, map_zero])
  refine ⟨cmap e.symm y,
    cmap_mem_inc_of_monotone  e.symm.monotone hy, ?_⟩
  rw [← cmap_bdry, hdy, cmap_comp]
  have hcomp : (e.symm ∘ e) = id := by
    funext p
    simp
  simp_all

/-! ### Relative acyclicity -/

/-- **Acyclicity of `U` relative to `B`**: every increasing cycle supported on `U` differs, by
the boundary of an increasing chain supported on `U`, from an increasing cycle supported on
`B`. -/
def AcyclicRelIn (U B : P → Prop) : Prop :=
  ∀ z ∈ IncOn U, bdry z = 0 →
    ∃ c ∈ IncOn B, ∃ y ∈ IncOn U, bdry c = 0 ∧ z = c + bdry y

/-- An acyclic piece is relatively acyclic over any subcomplex. -/
theorem acyclicRelIn_of_acyclicIn {U B : P → Prop} (hU : AcyclicIn U) : AcyclicRelIn U B := by
  intro z hz hcyc
  obtain ⟨y, hy, hdy⟩ := hU z hz hcyc
  exact ⟨0, AddSubgroup.zero_mem _, y, hy, by simp, by grind⟩

/-- **A piece that retracts onto part of `Base`, below the identity, is acyclic relative to
`Base`.**  This is the prism homotopy between the identity and the retraction: every cycle of
the piece is its own image under the retraction plus a boundary, and that image is a cycle
supported on `Base`.  It is exactly the situation of a modified chamber, which retracts onto its
copy of the base poset. -/
theorem acyclicRelIn_of_retraction {U Base : P → Prop} (hne : ∃ p : P, U p)
    (ρ : {p : P // U p} → {p : P // U p}) (hmono : Monotone ρ) (hρle : ∀ q, ρ q ≤ q)
    (hbase : ∀ q, Base (ρ q).1) :
    AcyclicRelIn U Base := by
  intro z hz hcyc
  obtain ⟨z', hz', rfl⟩ := exists_preimage_of_mem_incOn U hz
  have hcyc' : bdry z' = 0 := by
    refine cmap_val_injective U hne ?_
    rw [cmap_bdry, hcyc, map_zero]
  have hid  :=
    bdry_prism_add_prism_bdry ρ id z'
  refine ⟨cmap Subtype.val (cmap ρ z'), ?_, _,
    cmap_val_mem_incOn U (prism_mem_inc hmono monotone_id hρle hz'), ?_, ?_⟩
  · rw [cmap_comp]
    exact cmap_mem_incOn_of_maps
      (f := Subtype.val ∘ ρ) (fun _ _ h => hmono h)
      (fun q => hbase q) hz'
  · rw [← cmap_bdry, ← cmap_bdry, hcyc', map_zero, map_zero]
  · rw [← cmap_bdry, ← map_add, ← (by
      simp_all : z' = cmap ρ z' + _)]

end FiniteChains.Nerve

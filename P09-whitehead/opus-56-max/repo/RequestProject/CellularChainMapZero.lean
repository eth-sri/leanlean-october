module

public import RequestProject.ExponentCorrection
public import RequestProject.CombPi2
public import RequestProject.CombHurewicz1Pres

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb
/-! Actual path components of an order complex, as labels of its vertices. -/
variable (P : Type u) [Preorder P]

def orderComponentSetoid : Setoid P where
  r := Reach (orderCx P)
  iseqv := ⟨reach_self (orderCx P), fun ⟨p, hp⟩ => ⟨revPath p, isPath_revPath hp⟩,
    fun hab ⟨_, hp⟩ => hab.trans_path hp⟩

def OrderComponent := Quotient (orderComponentSetoid P)

def orderComponentLabel (p : P) : OrderComponent P := Quotient.mk _ p

variable {P}

theorem orderComponentLabel_eq_iff (a b : P) :
    orderComponentLabel P a = orderComponentLabel P b ↔ Reach (orderCx P) a b :=
  Quotient.eq_iff_equiv

theorem orderComponentLabel_eq_of_le {a b : P} (h : a ≤ b) :
    orderComponentLabel P a = orderComponentLabel P b :=
  Quotient.sound ⟨[ordPos h], isPath_ordPos h⟩

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Vertex-chain naturality of actual cellular maps. -/
variable {X Y : Complex2.{u}}

def chain0 (f : Hom X Y) : (X.V →₀ ℤ) →ₗ[ℤ] (Y.V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ f.onV

/-- Actual cellular maps commute with the edge-to-vertex boundary. -/
theorem bdry1_chain1 (f : Hom X Y) (z : X.E →₀ ℤ) :
    bdry1 Y (chain1 f z) = chain0 f (bdry1 X z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => grind
  | single e n =>
      change bdry1 Y (Finsupp.mapDomain f.onE _) = _
      rw [Finsupp.mapDomain_single, bdry1_single, bdry1_single, map_smul, map_sub]
      simp [chain0, f.src_onE, f.tgt_onE]

/-! An injective fundamental-group inclusion embeds its genuine universal-cover vertices. -/
theorem univLiftV_deckV (f : Hom X Y) (a : X.V) (g : Pi1 X a) (v : UV X a) :
    univLiftV a f (deckV g v) = deckV (pi1Map f a g) (univLiftV a f v) := by
  induction g using Quotient.ind with
  | _ p =>
    induction v using UV.ind with
    | h q =>
      change UV.mk _ =
        UV.mk (deckP ⟨mapPath f p.1, isPath_mapPath f p.2⟩ _)
      congr 1
      apply Subtype.ext
      exact mapPath_append f p.1 q.1

theorem deckV_free (a : X.V) (g : Pi1 X a) (v : UV X a)
    (h : deckV g v = v) : g = 1 := by
  obtain ⟨d, _, hu⟩ := (isRegular_univProj  ).simply_transitive v v rfl
  exact (hu g h).trans (hu 1 (deckV_one v)).symm

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Integral chain witnesses for edge-path homotopies in arbitrary cellular two-complexes. -/

variable {X : Complex2.{u}}

theorem pathChain_revPath (p : List (X.E × Bool)) :
    pathChain (revPath p) = -pathChain p := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [revPath_cons, pathChain_append, ih]
    obtain ⟨e, b⟩ := e
    cases b <;> simp [revGerm, pathChain_cons]

/-- An elementary path cancellation has an explicit cellular two-chain witness. -/
theorem Cancels.exists_boundary {p q : List (X.E × Bool)} (h : Cancels X p q) :
    ∃ c : X.F →₀ ℤ, bdry2 X c = pathChain p - pathChain q := by
  rcases h with ⟨l, r, e, rfl, rfl⟩ | ⟨l, r, f, rfl, rfl⟩
  · refine ⟨0, ?_⟩
    obtain ⟨e, b⟩ := e
    cases b <;> simp [revGerm, pathChain]
  · refine ⟨Finsupp.single f 1, ?_⟩
    simp [pathChain]

/-- Homotopic paths differ by the boundary of a finitely supported integral two-chain. -/
theorem Htpy.exists_boundary {a b : X.V} {p q : List (X.E × Bool)}
    (h : Htpy X a b p q) :
    ∃ c : X.F →₀ ℤ, bdry2 X c = pathChain p - pathChain q := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail q r h hstep ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := (by
      rcases hstep with hs | hs
      · exact hs.2.2.exists_boundary
      · obtain ⟨d, hd⟩ := hs.2.2.exists_boundary
        exact ⟨-d, by simp_all⟩ : ∃ d : X.F →₀ ℤ, bdry2 X d = _)
    refine ⟨c + d, ?_⟩
    simp_all

end FiniteChains.Comb
namespace FiniteChains.Comb
section
/-! A genuine covering induces bijective universal-cover vertices and two-cells. -/
variable {X Y : Complex2.{u}} {p : Hom X Y} (hp : IsCovering p) (a : X.V)
include hp

theorem univLiftV_injective_of_covering : Function.Injective (univLiftV a p) := by
  intro v w h
  induction v using UV.ind with
  | h m =>
    induction w using UV.ind with
    | h n =>
      obtain ⟨l, hl, hmap, hml⟩ := lift_htpy hp m.2 (by
        have ht := Quotient.exact h
        change Htpy Y _ (endpt Y _ (mapPath p m.1))
          _ _ at ht
        rwa [endpt_mapPath] at ht)
      have hn  := liftPath_unique hp l n.1 a _ _ hl n.2 hmap
      apply UV.sound
      grind

theorem univLiftV_surjective_of_covering : Function.Surjective (univLiftV a p) := by
  intro v
  induction v using UV.ind with
  | h n =>
    obtain ⟨l, b, hl, hmap⟩ := exists_liftPathAt hp n.1 a _ n.2
    refine ⟨UV.mk ⟨l, (by
      rwa [endpt_eq_of_isPath hl])⟩, ?_⟩
    simp_all [mapPathFrom]

theorem univLift_cycle_iff_of_covering (c : UF X a →₀ ℤ) :
    bdry2 (uCover Y (p.onV a)) (chain2 (univLift X p a) c) = 0 ↔
      bdry2 (uCover X a) c = 0 := by
  rw [bdry2_chain2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective (by
      intro v w h
      have hv  := univLiftV_injective_of_covering hp a
        (congrArg (fun e  => e.1.1) h)
      have hs : germSrc X.src X.tgt (w.1.2, true) = endV v.1.1 :=
        w.2.symm.trans (congrArg endV hv.symm)
      exact Subtype.ext (Prod.ext hv (congrArg Prod.fst (liftGerm_unique hp  (x := (v.1.2, true))
         v.2.symm hs (Prod.ext (congrArg (fun e  => e.1.2) h) rfl)))) : Function.Injective (univLiftE a p))
    aesop
  grind

theorem exists_unique_cycle_lift_of_covering (c : UF Y (p.onV a) →₀ ℤ)
    (hc : bdry2 (uCover Y (p.onV a)) c = 0) :
    ∃! d : UF X a →₀ ℤ,
      chain2 (univLift X p a) d = c ∧ bdry2 (uCover X a) d = 0 := by
  obtain ⟨d, hd⟩ := Finsupp.mapDomain_surjective (by
    intro t
    obtain ⟨v, hv⟩ := univLiftV_surjective_of_covering hp a t.1.1
    obtain ⟨f, ⟨hf, hb⟩, _⟩ := exists_unique_liftCell hp t.1.2 (t.2.symm.trans (by
      rw [← endV_univLiftV, hv] : _ = endV t.1.1).symm)
    refine ⟨⟨(v, f), hb.symm⟩, ?_⟩
    simp_all [univLiftF] : Function.Surjective (univLiftF a p)) c
  have hd' : chain2 (univLift X p a) d = c := hd
  refine ⟨d, ⟨hd', (univLift_cycle_iff_of_covering hp a d).mp (by grind)⟩, ?_⟩
  intro e he
  exact Finsupp.mapDomain_injective (by
    intro v w h
    have hv  := univLiftV_injective_of_covering hp a
      (congrArg (fun f  => f.1.1) h)
    exact Subtype.ext (Prod.ext hv (hp.cell.1 (Subtype.ext (Prod.ext (congrArg (fun f  => f.1.2) h) (v.2.symm.trans ((congrArg endV hv).trans w.2)))))))
    (he.1.trans hd'.symm)

end
/-! Lifted finite chain witnesses for actual path homotopies and their cellular images. -/
variable {X Y : Complex2.{u}} (a : X.V) (f : Hom X Y)

/-- Projection of an actual lifted two-chain agrees with the ordinary cellular image. -/
theorem hurewicz_univLift_chain2 (d : (uCover X a).F →₀ ℤ) :
    hurewicz Y (f.onV a) (chain2 (univLift X f a) d) =
      chain2 f (hurewicz X a d) := by
  change Finsupp.mapDomain _
    (Finsupp.mapDomain _ d) =
      Finsupp.mapDomain f.onF (Finsupp.mapDomain _ d)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- A homotopy lifts to a finite chain correction, whose cellular image has the exact boundary. -/
theorem exists_mapped_lifted_homotopy_chain {v : UV X a} {p q : List (X.E × Bool)} {b : X.V}
    (hp : IsPath X.src X.tgt p (endV v) b) (h : Htpy X (endV v) b p q) :
    ∃ d : (uCover X a).F →₀ ℤ,
      bdry2 (uCover Y (f.onV a)) (chain2 (univLift X f a) d) =
        pathChain (uLiftPath (mapPath f p) (univLiftV a f v)) -
          pathChain (uLiftPath (mapPath f q) (univLiftV a f v)) := by
  obtain ⟨d, hd⟩ := (htpy_uLiftPath hp h).exists_boundary
  refine ⟨d, ?_⟩
  rw [bdry2_chain2, hd, map_sub]
  have key r (hr : IsPath X.src X.tgt r (endV v) b) :
      chain1 (univLift X f a) (pathChain (uLiftPath r v)) =
        pathChain (uLiftPath (mapPath f r) (univLiftV a f v)) := by
    change Finsupp.mapDomain _ _ = _
    rw [← pathChain_map]
    exact congrArg pathChain (uLiftPath_univLiftV a f r v b hr).symm
  rw [key p hp, key q (h.isPath hp)]

end FiniteChains.Comb
namespace FiniteChains.Comb
open MonoidAlgebra
/-!
# The Cockcroft property: the topological definition and the Fox one agree

Two definitions of "Cockcroft" occur in this development.

* `FiniteChains.Comb.IsCockcroft X` — the topological one, used by the interface
  `FiniteChains.combData` of Theorem A: the Hurewicz map `π₂(X) → H₂(X)` vanishes, where
  `π₂(X)` is the module of two-cycles of the universal cover built from homotopy classes of
  edge paths and the Hurewicz map pushes such a cycle down to `X`.
* `FiniteChains.IsCockcroft ρ` — the one used throughout Section 3: every Fox cycle of the
  presentation has zero augmentation.

Using the identification of the two models of the universal cover
(`RequestProject/PresUnivCoverIso.lean`) this file proves that for the complex of a finite
presentation the two agree: `FiniteChains.Comb.isCockcroft_presComplex_iff`.
-/

variable {α J : Type u} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α)

omit [Fintype α] [DecidableEq α] in
/-- **The augmentation of the coordinates is the pushforward to the base.**  Summing the
coefficients of a cellular two-chain of the cover over a fibre is the same as augmenting its
coordinate vector. -/
theorem augQ_coords (v : ((FreeGroup α ⧸ relSub ρ) × J) →₀ ℤ) (j : J) :
    augQ (relSub ρ) (coords (relSub ρ) J v j) = Finsupp.mapDomain Prod.snd v j := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
      rw [Finsupp.mapDomain_add]
      simp_all
  | single qj n =>
      obtain ⟨q, j₀⟩ := qj
      rw [coords_single]
      by_cases h : j = j₀ <;> simp_all

end FiniteChains.Comb
namespace FiniteChains.SquareComplex
/-!
# A criterion for the separation property

`RequestProject/SquareComplexWallsSphere.lean` shows that the separation property — distinct
vertices lie on opposite sides of some wall — does not follow from connectedness and simple
connectivity alone.  This file isolates what has to be added: the standard geometric statement
*a shortest walk crosses each wall at most once*, which in the literature is proved from
nonpositive curvature by van Kampen (disk) diagrams.

* `FiniteChains.SquareComplex.crossCount` — the *number* (in `ℕ`, not modulo two) of edges of a
  walk crossing a given wall, and `FiniteChains.SquareComplex.crossCount_cast` relating it to the
  modulo-two crossing number of `RequestProject/SquareComplexWalls.lean`;
* `FiniteChains.SquareComplex.crossings_eq_side` — along any walk, the modulo-two crossing number
  of a two-sided wall is the difference of the two sides of its endpoints;
* `FiniteChains.SquareComplex.IsGeodesic` and `FiniteChains.SquareComplex.exists_geodesic` —
  shortest walks exist in a connected complex;
* `FiniteChains.SquareComplex.separation_of_geodesic_crossings` — **if every shortest walk crosses
  every wall at most once, then distinct vertices are separated by a wall**, i.e. the hypothesis
  `hsep` of `FiniteChains.SquareComplex.wallSpaceOf` holds, and
  `FiniteChains.SquareComplex.wallSpaceOf_of_geodesic_crossings` feeds it into the median dual
  complex;
* `FiniteChains.SquareComplex.exists_sepWalls_card`,
  `FiniteChains.SquareComplex.sepWalls_card_le_length` and
  `FiniteChains.SquareComplex.geodesic_crossings_of_metric` — the walls always give a lower bound
  for the distance, and the criterion is *equivalent* to the metric statement "the number of walls
  separating two vertices is their distance";
* `FiniteChains.SquareComplex.dsym_coord_eq_geodesic` — under the criterion the embedding into the
  median dual complex is isometric.

The criterion is sharp in the following sense: for the sphere of the previous file it fails in the
smallest possible way — the shortest walk `a, x, b` crosses the unique wall twice
(`FiniteChains.sphere_geodesic_crosses_twice`).
-/

variable {Vx : Type u} {S : SquareComplex Vx}

/-! ### Counting crossings in `ℕ` -/

/-! ### Crossing numbers and the two sides of a wall -/

/-! ### Shortest walks -/

/-! ### The criterion -/

/-! ### Sharpness: on the sphere a geodesic crosses the wall twice -/

/-! ### Non-vacuity: the criterion holds for the four-cycle

For the four-cycle with its square glued in the criterion can be checked by hand, and it yields the
separation property — hence the median embedding — unconditionally. -/

end FiniteChains.SquareComplex
namespace FiniteChains.SquareComplex
/-!
# Gromov's criterion in dimension one

The geometric input still quoted from the literature in the cube-complex branch is

> a simply connected cube complex with flag links has median one-skeleton.

This file proves it in dimension one, that is for a square complex with **no two-cells**: there
the link condition is vacuous, and the statement becomes "a connected simply connected graph is
a tree, and trees are median".  Both halves are proved:

* `FiniteChains.SquareComplex.toSimpleGraph` — the one-skeleton of a square complex as a simple
  graph, and `FiniteChains.SquareComplex.crossings_support` — the crossing number of a wall
  label along a walk counts, modulo two, how often the walk uses the labelled edge;
* `FiniteChains.SquareComplex.isAcyclic_of_simplyConnected` — a simply connected square complex
  without two-cells has an acyclic one-skeleton.  The proof needs no new geometry: the
  characteristic function of a single edge is a wall label (the square condition is vacuous),
  so by `FiniteChains.SquareComplex.crossings_eq_zero_of_closed` every closed walk uses that
  edge an even number of times, while a cycle uses each of its edges exactly once;
* `FiniteChains.SquareComplex.isTree_of_simplyConnected` and
  `FiniteChains.SquareComplex.medianSimpleGraph_of_simplyConnected` — hence the one-skeleton is
  a tree and, by `FiniteChains.Tree.toMedianSimpleGraph`, a median graph.  This is the
  one-dimensional case of the criterion, proved unconditionally.
-/

variable {Vx : Type u} [DecidableEq Vx] {S : SquareComplex Vx}

end FiniteChains.SquareComplex
namespace FiniteChains.SquareComplex
/-!
# The combinatorial fundamental group of a square complex

This file introduces the edge-path group of a square complex: closed walks based at a vertex,
taken up to the homotopy through walks of
`RequestProject/SquareComplexWalkHomotopy.lean`.

* `FiniteChains.SquareComplex.Pi1` — the group of homotopy classes of closed walks;
* `FiniteChains.SquareComplex.pi1_trivial_iff_simplyConnectedW` — the complex is simply
  connected exactly when this group is trivial;
* `FiniteChains.SquareComplex.IsCovering.liftEnd` — the end point of the lift of a walk of the
  base, and `FiniteChains.SquareComplex.IsCovering.monodromy` — the resulting **monodromy map**
  from `Pi1` of the base to the fibre, which is a bijection as soon as the covering complex is
  connected and simply connected.

Walks are taken in the form of `SimpleGraph.Walk` of the one-skeleton `toSimpleGraph`, so that
concatenation, reversal and their algebraic identities are available; homotopy is compared with
them through `SimpleGraph.Walk.support`.
-/

variable {Vx : Type u} {S : SquareComplex Vx}

/-! ### Walks as lists and as `SimpleGraph.Walk`s -/

/-! ### Appending a fixed walk to a homotopy -/

/-! ### Homotopy of `SimpleGraph.Walk`s -/

namespace WalkHtpy

variable {x y : Vx}

end WalkHtpy

/-! ### Reversing a homotopy -/

/-! ### A walk followed by its reverse contracts -/

/-! ### The boundary of a square contracts -/

/-! ### The fundamental group -/

namespace Pi1

variable {x : Vx}

end Pi1

end FiniteChains.SquareComplex
namespace FiniteChains.SquareComplex
/-!
# Monodromy of a covering of square complexes

For a covering `p : T → B` of square complexes, lifting a walk of the base which starts at
`p x₀` gives a walk of `T` starting at `x₀`; its end point depends only on the homotopy class of
the walk.  This defines the **monodromy map**

`FiniteChains.SquareComplex.IsCovering.monodromy : B.Pi1 (p x₀) → Vt`,

which takes values in the fibre over `p x₀`.  The main theorem,
`FiniteChains.SquareComplex.IsCovering.monodromy_bijective`, says that for a connected and simply
connected covering complex the monodromy map is a bijection from the fundamental group of the
base onto the fibre — the combinatorial form of the classical identification
`π₁(B) ≅ p⁻¹(b₀)` for the universal covering.
-/

variable {Vt : Type u} {Vb : Type v} {T : SquareComplex Vt} {B : SquareComplex Vb} {p : Vt → Vb}

namespace IsCovering

/-! ### The monodromy map -/

/-! ### The map induced on fundamental groups -/

end IsCovering

end FiniteChains.SquareComplex
namespace FiniteChains.SquareComplex
/-!
# Existence of the universal cover of a square complex

`RequestProject/SquareComplexUniversalCover.lean` proves that a connected, simply connected
covering of a square complex is unique up to isomorphism over the base.  This file constructs
one, so that the universal cover exists for every square complex:

* `FiniteChains.SquareComplex.UnivVx` — the vertices are pairs (a vertex `y`, a homotopy class
  of walks from the base point to `y`);
* `FiniteChains.SquareComplex.univCover` — the square complex structure: an edge joins two
  classes when one is obtained from the other by appending an edge, and a square is a square of
  the base whose four corners are joined in this way;
* `FiniteChains.SquareComplex.isCovering_univProj` — the projection to the base is a covering;
* `FiniteChains.SquareComplex.univCover_walkConnected`,
  `FiniteChains.SquareComplex.univCover_simplyConnectedW` — it is connected and simply connected;
* `FiniteChains.SquareComplex.exists_universal_cover` — hence every square complex has a
  connected, simply connected covering, which by
  `FiniteChains.SquareComplex.exists_iso_of_universal` is unique over the base.
-/

variable {Vx : Type u}

variable {S : SquareComplex Vx} {b₀ : Vx}

/-! ### The universal cover is connected and simply connected -/

end FiniteChains.SquareComplex
namespace FiniteChains.RACG
/-!
# The Cayley graph covers the one-skeleton of `C(L)`

The complex `C(L)` of the paper (the real moment-angle complex of `L`) has as vertex set the
sign vectors on the vertices of `L`, two of them being joined when they differ in exactly one
coordinate, and a square for every edge of `L`.  Its fundamental group is the kernel of the
abelianisation `W_L → (ℤ/2)^{L⁰}`.

This file constructs that abelianisation combinatorially and shows that it is a **covering map
of graphs** from the Cayley graph of `W_L` onto the one-skeleton of `C(L)`:

* `FiniteChains.RACG.phi` — the parity homomorphism `W_L → (ℤ/2)^{L⁰}`, defined on reduced
  traces (`FiniteChains.RACG.phi_mul`, `FiniteChains.RACG.phi_gen`);
* `FiniteChains.RACG.cubeGraph` — the one-skeleton of `C(L)`: sign vectors, with an edge for
  each change of one coordinate;
* `FiniteChains.RACG.phi_map_adj` — `phi` is a graph homomorphism;
* `FiniteChains.RACG.phi_unique_lift` — **the covering property**: every edge of `C(L)` at
  `phi x` lifts uniquely to an edge of the Cayley graph at `x`;
* `FiniteChains.RACG.phi_square` — squares of the Cayley graph go to squares of `C(L)`;
* `FiniteChains.RACG.phi_exists_preimage` — every vertex of `C(L)` (a finitely supported sign
  vector) is hit.

Together with `FiniteChains.RACG.cayleyGraph_connected`,
`FiniteChains.RACG.cayleyMedianSimpleGraph` and the simple connectivity of the square complex of
a median graph, this identifies the Cayley graph with the one-skeleton of the universal cover
of `C(L)`.
-/

variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-! ### The parity of a word -/

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- The indicator vector of a generator. -/
def eVec (s : V) : V → ZMod 2 := fun v => if v = s then 1 else 0

/-- The parity vector of a word: the number of occurrences of each letter, modulo two. -/
def parList (l : List V) : V → ZMod 2 := fun v => (l.count v : ZMod 2)

@[simp] theorem parList_nil : parList ([] : List V) = fun _ => 0 := by
  rfl

@[simp] theorem parList_cons (s : V) (l : List V) :
    parList (s :: l) = eVec s + parList l := by
  funext v
  by_cases h : v = s
  · subst h
    simp [parList, eVec, add_comm]
  · simp [parList, eVec, h, Ne.symm h]

theorem parList_append (l m : List V) : parList (l ++ m) = parList l + parList m := by
  funext v
  simp [parList]

omit [DecidableEq V] in
/-- A commutation of adjacent letters permutes the word. -/
theorem Swap.perm {Cm : V → V → Prop} {l m : List V} (h : Swap Cm l m) : l.Perm m := by
  induction h with
  | head _ q => exact List.Perm.swap _ _ q
  | cons x _ ih => exact ih.cons x

theorem parList_ceq {l m : List V} (h : CEq A.rel l m) : parList l = parList m := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      refine ih.trans ?_
      funext v
      exact congrArg (Nat.cast) (Swap.perm hstep |>.count_eq v)

/-- The parity vector of a reduced trace. -/
def parTr : Tr A → V → ZMod 2 :=
  Quotient.lift (fun l : {l : List V // IsRed A.rel l} => parList l.1)
    (fun _ _ h => parList_ceq A h)

@[simp] theorem parTr_mkTr (l : List V) (h : IsRed A.rel l) :
    parTr A (mkTr A l h) = parList l := rfl

/-- An elementary move changes the parity vector by the corresponding generator. -/
theorem parTr_act (s : V) (t : Tr A) : parTr A (act A s t) = eVec s + parTr A t := by
  classical
  induction t using Quotient.inductionOn with
  | _ l =>
      by_cases hc : canStart A.rel s l.1
      · have hpop  := actRep_of_canStart A hc
        rw [(by
          simp_all [parTr, act] : parTr A (act A s (Quotient.mk (redSetoid A) l)) = parList (popStart s l.1))]
        show _ = eVec s + parList l.1
        rw [(by
          rw [parList_ceq A (ceq_popStart A.rel_symm hc), parList_cons] : parList l.1 = eVec s + parList (popStart s l.1))]
        funext v
        simp  
        grind
      · have hact  := actRep_of_not_canStart A hc
        have h2 : parTr A (act A s (Quotient.mk (redSetoid A) l)) = parList (s :: l.1) := by
          simp_all [parTr, act]
        aesop

/-! ### The parity homomorphism of the group -/

/-- The parity homomorphism `W_L → (ℤ/2)^{L⁰}`: the abelianisation of the right-angled Coxeter
group, read on reduced traces. -/
def phi (x : CayGroup A) : V → ZMod 2 :=
  parTr A ((x : Equiv.Perm (Tr A)) (oneTr A))

theorem cword_append (l m : List V) : cword A (l ++ m) = cword A l * cword A m :=
  Subtype.ext (wordPerm_append A l m)

theorem phi_cword (l : List V) : phi A (cword A l) = parList l := by
  induction l with
  | nil =>
      rfl
  | cons s t ih =>
      have hval : (cword A (s :: t) : Equiv.Perm _) (oneTr A)
          = act A s ((cword A t : Equiv.Perm _) (oneTr A)) := by
        rfl
      grind [parTr_act, parList_cons, phi]

theorem phi_mul (x y : CayGroup A) : phi A (x * y) = phi A x + phi A y := by
  obtain ⟨l, _, rfl⟩ := exists_cword A x
  obtain ⟨m, _, rfl⟩ := exists_cword A y
  rw [← cword_append, phi_cword, phi_cword, phi_cword, parList_append]

/-! ### The one-skeleton of `C(L)` and the covering property -/

/-! ### The deck transformations -/

@[simp] theorem phi_one : phi A (1 : CayGroup A) = 0 := by
  rfl

theorem phi_inv (x : CayGroup A) : phi A x⁻¹ = phi A x := by
  funext v
  have hv : phi A x v + _ = 0 := congrFun (by
    rw [← phi_mul, mul_inv_cancel, phi_one] : phi A x + _ = 0) v
  grind

/-!
# The parity map on a special subgroup of a simplex

For a simplex `T` of `L` the special subgroup `W_T` is the elementary abelian group `(ℤ/2)^T`:
its elements are the products of duplicate-free words over `T`
(`FiniteChains.RACG.exists_nodup_cword`).  This file records what the quotient construction of
`RequestProject/ChamberQuotient.lean` needs about the parity homomorphism
`phi : W → (ℤ/2)^{L⁰}` on such a subgroup:

* `FiniteChains.RACG.phi_eq_zero_of_mem_specialSub` — an element of `W_T` has trivial parity
  outside `T`;
* `FiniteChains.RACG.phi_injOn_specialSub` — **`phi` is injective on `W_T`**;
* `FiniteChains.RACG.exists_mem_specialSub_phi_eq` — **`phi` maps `W_T` onto the sign vectors
  supported in `T`**.

Together these say that `phi` identifies `W_T` with `(ℤ/2)^T`, which is exactly what makes the
faces of a cube of `C(L)` lift uniquely to faces of a chamber of the Davis complex.
-/

/-- An element of the special subgroup `W_T` has trivial parity outside `T`. -/
theorem phi_eq_zero_of_mem_specialSub {T : Set V} {u : CayGroup A} (hu : u ∈ specialSub A T)
    {v : V} (hv : v ∉ T) : phi A u v = 0 := by
  obtain ⟨l, hl, rfl⟩ := exists_cword_of_mem_specialSub A hu
  rw [phi_cword]
  have  := List.count_eq_zero_of_not_mem (fun hmem => hv (hl v hmem))
  simp_all [parList]

/-- An element of `W_T` with trivial parity is trivial. -/
theorem eq_one_of_mem_specialSub_of_phi_eq_zero {T : Set V} (hT : Commuting A T)
    {u : CayGroup A} (hu : u ∈ specialSub A T) (hphi : phi A u = 0) : u = 1 := by
  obtain ⟨l, hl, hnd, rfl⟩ := exists_nodup_cword A hT hu
  have hnil : l = [] := by
    cases l with
    | nil => rfl
    | cons a t =>
        exfalso
        have h0  := congrFun hphi a
        rw [phi_cword] at h0
        simp_all [parList]
  simp_all

/-- **`phi` is injective on the special subgroup of a simplex.** -/
theorem phi_injOn_specialSub {T : Set V} (hT : Commuting A T) {u u' : CayGroup A}
    (hu : u ∈ specialSub A T) (hu' : u' ∈ specialSub A T) (h : phi A u = phi A u') : u = u' := by
  have := eq_one_of_mem_specialSub_of_phi_eq_zero A hT (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hu') (by
    rw [phi_mul, phi_inv, h]
    funext v
    exact zmod2_add_self _)
  simpa using (by simp_all : u * (u⁻¹ * u') = u * 1).symm

/-- **`phi` maps `W_T` onto the sign vectors supported in `T`.** -/
theorem exists_mem_specialSub_phi_eq (T : Finset V) (t : V → ZMod 2)
    (ht : ∀ v : V, v ∉ T → t v = 0) :
    ∃ u : CayGroup A, u ∈ specialSub A (T : Set V) ∧ phi A u = t := by
  classical
  set l : List V := (T.filter (fun v  => t v = 1)).toList with hldef
  refine ⟨cword A l, cword_mem_specialSub A (by
    simp_all), ?_⟩
  rw [phi_cword]
  funext v
  rw [parList, (by
    by_cases h : v ∈ T ∧ t v = 1
    · rw [if_pos h]
      refine List.count_eq_one_of_mem (Finset.nodup_toList _) ?_
      simp_all
    · rw [if_neg h]
      refine List.count_eq_zero_of_not_mem ?_
      simp_all : l.count v = if v ∈ T ∧ t v = 1 then 1 else 0)]
  by_cases h : v ∈ T ∧ t v = 1
  · simp_all
  · have h0 : t v = 0 := by
      by_cases hv : v ∈ T
      · by_contra hne
        refine h ⟨hv, ?_⟩
        revert hne
        generalize t v = a
        revert a
        decide
      grind
    simp_all

open SquareComplex
/-!
# The fundamental group of `C(L)` is the kernel of the parity map

The paper computes the fundamental group of the real moment-angle complex `C(L)`: it is the
kernel of the abelianisation `W_L → (ℤ/2)^{L⁰}` of the right-angled Coxeter group.  This file
proves that statement in the combinatorial category, for the edge-path group
`FiniteChains.SquareComplex.Pi1` of the square complex `C(L)`:

* `FiniteChains.RACG.kerPhi` — the kernel of the parity map, as a subgroup of `W_L`;
* `FiniteChains.RACG.liftEnd_deck` — the lift of a walk of `C(L)` is equivariant for the deck
  transformations, that is for left multiplication by elements of the kernel;
* `FiniteChains.RACG.pi1Equiv` — **the monodromy is a group isomorphism**
  `π₁(C(L)) ≃* ker(W_L → (ℤ/2)^{L⁰})`, and `FiniteChains.RACG.pi1_cubeCx_equiv` is the same
  statement with the base point written as the zero sign vector.

The proof uses the combinatorial covering theory of
`RequestProject/SquareComplexCovering.lean` (the parity map is a covering of square complexes,
`FiniteChains.RACG.isCovering_phi`), the simple connectivity of the Cayley complex and the
monodromy bijection of `RequestProject/SquareComplexMonodromy.lean`.
-/

variable (hdim : ∀ t : Finset V, (∀ s ∈ t, ∀ r ∈ t, s ≠ r → A.rel s r) → t.card ≤ 3)

end FiniteChains.RACG
namespace FiniteChains
open MonoidAlgebra
/-!
# Rule 2 of Section 3.4 does not change `π₂`

Rule 2 of the operation `T` replaces an extra relator `r*` by

  `r⁰ = r* ∏_j r_j^{c_j}`,

a product of `r*` with core relators (`RequestProject/ExponentCorrection.lean` produces the
exponents `c`).  The paper justifies the generation property for this rule by

> Rule 2 is a finite sequence of slides of each extra relator disk over retained core disks.
> The inverse slides undo it.  It is a homotopy equivalence relative to `D`.

This file proves the corresponding statement in the combinatorial model.  The slide does not
change the normal closure of the relators (`FiniteChains.relSub_slideRel`), so both
presentations have the same fundamental group, and their second homotopy groups are the
modules of two-cycles of the same complex of `RequestProject/CoverChainComplex.lean`, taken
over `N = ⟪relators⟫`.  In that vocabulary the slide multiplies the Fox matrix by an
invertible unitriangular matrix:

* `FiniteChains.foxVec_mem_range_bdry2` — the Fox vector of an element of the normal closure
  of a family of words is a `ℤ[Q]`-combination of the Fox vectors of that family;
* `FiniteChains.exists_slideCoeff` — hence the coefficient vector `λ` of the slide exists,
  with `λ` vanishing at the slid index;
* `FiniteChains.bdry2_slideRel` — the boundary of the slid presentation expressed through the
  old one;
* `FiniteChains.slideCycle_image` and `FiniteChains.slideCycle_image_isCycle` — **rule 2 has
  the generation property**: the two-cycles of the slid presentation are exactly the images
  of the two-cycles of the old one under the `ℤ[Q]`-linear isomorphism `y ↦ y - y_{j₀} λ`;
* `FiniteChains.slide_cockcroft` — consequently rule 2 preserves the Cockcroft property.
-/

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

section Slide

variable {J : Type*} [Fintype J] [DecidableEq J] (ρ : J → FreeGroup α) (j₀ : J)
  (u : FreeGroup α)

/-- The words available for the correction: the relators other than the one being slid. -/
abbrev coreRel : {j : J // j ≠ j₀} → FreeGroup α := fun j => ρ j

variable {ρ j₀ u}

end Slide

/-! ### In the vocabulary of the presentation complex

For `N = ⟪r_1, …, r_m⟫` the complex used above is the cellular chain complex of the
universal cover, so its two-cycles are the Fox cycles of `RequestProject/Cockcroft.lean` and
its augmentation is the Hurewicz map.  In these terms rule 2 preserves the Cockcroft
property. -/

section Presentation

variable {J : Type*} [Fintype J] [DecidableEq J] (ρ : J → FreeGroup α) (j₀ : J)
  (u : FreeGroup α)

end Presentation

end FiniteChains

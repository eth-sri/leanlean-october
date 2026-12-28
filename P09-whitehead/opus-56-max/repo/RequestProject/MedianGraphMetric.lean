module

public import RequestProject.CombCoveringLift
public import RequestProject.NerveSupport

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains
/-!
# Median graphs and the descending-cube axioms

`RequestProject/CubeCartanHadamard.lean` proves `H₂ = 0` for the cellular chains of an at most
three-dimensional cube complex satisfying the descending-cube axioms
(`FiniteChains.DescCubeStr`).  `RequestProject/CubeRollerModel.lean` derives those axioms from
the Roller (halfspace) description of a CAT(0) cube complex.  This file derives them from the
other standard combinatorial description: the one-skeleton of a CAT(0) cube complex is a
*median graph*, that is, a graph in which any three vertices have a unique median — a vertex
lying simultaneously on a geodesic between each pair.

The structure `FiniteChains.MedianGraph` records exactly this, the graph being given through
its distance function:

* a metric `dist` with values in `ℕ` (edges are the pairs at distance one);
* a base vertex;
* a median operation `med`, with the statement that `med a b c` lies on a geodesic between
  each pair and that it is the only vertex that does;
* the dimension bound: a vertex has at most three descending neighbours.

Everything else is proved:

* `FiniteChains.MedianGraph.dist_eq_two_of_common_neighbour` — a median graph has no
  triangles: two distinct vertices with a common neighbour are at distance two;
* `FiniteChains.MedianGraph.not_three_common_neighbours` — a median graph has no `K₂,₃`;
* `FiniteChains.MedianGraph.med_square` — two descending edges at a vertex span a square;
* `FiniteChains.MedianGraph.med_ne_med` — distinct pairs of descending edges span distinct
  squares;
* `FiniteChains.MedianGraph.med_bottom` — three descending edges at a vertex span a
  three-cube (the *cube condition*), which is the combinatorial content of the CAT(0)
  (Cartan–Hadamard) input of the paper;
* `FiniteChains.MedianGraph.toDescCubeStr` — hence all the descending-cube axioms hold, and
* `FiniteChains.MedianGraph.exists_d₃_eq`, `FiniteChains.MedianGraph.ker_d₂_eq_range_d₃` —
  hence every two-cycle of the cellular chain complex bounds.
-/

/-- A **median graph**, recorded through its distance function: a metric with values in `ℕ`
together with a median operation assigning to three vertices the unique vertex lying on a
geodesic between each pair.  `base` is the vertex from which heights are measured, and
`dim_le` says that the complex is at most three dimensional. -/
structure MedianGraph (Vx : Type u) where
  /-- The graph distance. -/
  dist : Vx → Vx → ℕ
  /-- The base vertex. -/
  base : Vx
  dist_self : ∀ x, dist x x = 0
  eq_of_dist_eq_zero : ∀ {x y : Vx}, dist x y = 0 → x = y
  dist_comm : ∀ x y : Vx, dist x y = dist y x
  dist_triangle : ∀ x y z : Vx, dist x z ≤ dist x y + dist y z
  /-- The median of three vertices. -/
  med : Vx → Vx → Vx → Vx
  med_ab : ∀ a b c : Vx, dist a (med a b c) + dist (med a b c) b = dist a b
  med_bc : ∀ a b c : Vx, dist b (med a b c) + dist (med a b c) c = dist b c
  med_ac : ∀ a b c : Vx, dist a (med a b c) + dist (med a b c) c = dist a c
  med_unique : ∀ a b c z : Vx, dist a z + dist z b = dist a b → dist b z + dist z c = dist b c →
    dist a z + dist z c = dist a c → z = med a b c
  /-- The complex is at most three dimensional: a vertex has at most three neighbours closer
  to the base vertex. -/
  dim_le : ∀ (w : Vx) (s : Finset Vx),
    (∀ a ∈ s, dist a w = 1 ∧ dist base a + 1 = dist base w) → s.card ≤ 3

namespace MedianGraph

variable {Vx : Type u} (G : MedianGraph Vx)

variable {G}

variable (G)

end MedianGraph

/-!
# The four-cycle with its square: non-vacuity of the wall theorems

`RequestProject/SquareComplexWalls.lean` proves that in a simply connected square complex every
square-closed family of edges is two-sided.  Here the hypotheses are checked on an explicit
complex which really has a two-cell: the four-cycle `ZMod 4` with its square glued in
(`FiniteChains.cycleFour`).  We prove

* `FiniteChains.cycleFour_simplyConnected` — every closed walk contracts by elementary moves, so
  the complex is simply connected (this is where the two-cell is used);
* `FiniteChains.cycleFour_connected` — it is connected;
* `FiniteChains.cycleFour_bipartition`, `FiniteChains.cycleFour_wall` — the conclusions of
  `SquareComplex.exists_bipartition` and `SquareComplex.exists_side` therefore apply to it;
* `FiniteChains.cycleFourNoSquare_not_simplyConnected` — the same graph *without* the two-cell is
  not simply connected, so the two-cell is genuinely needed and the notion of simple connectivity
  used in the wall theorems is not vacuous.
-/

/-!
# CAT(0) cube complexes in their combinatorial (Roller) form, and `H₂ = 0`

`RequestProject/CubeCartanHadamard.lean` proves the vanishing of the second homology of an at
most three-dimensional cube complex from the *descending-cube* axioms collected in
`FiniteChains.DescCubeStr` (heights, descending neighbours, and the squares and cubes that
descending edges span).  Those axioms were stated there as an explicit combinatorial shadow
of the CAT(0) input of the paper.

This file replaces them by the standard combinatorial description of a CAT(0) cube complex,
namely its *Roller (halfspace) model*: the vertices of a CAT(0) cube complex are the
consistent orientations of its system of hyperplanes, two vertices are joined by an edge when
they differ in exactly one hyperplane, and the vertex set is closed under the *median*
(majority) operation.  Fixing a base vertex and recording each vertex by the finite set of
hyperplanes on which it differs from the base vertex, this becomes:

* a set `W` of finite subsets of a type `ι` of hyperplanes,
* containing the base vertex `∅`,
* closed under the majority operation `medFinset A B C = (A ∩ B) ∪ (B ∩ C) ∪ (A ∩ C)`.

This is the structure `FiniteChains.RollerModel`.  Together with the dimension bound (a
vertex has at most three descending neighbours, i.e. the complex is at most three
dimensional) it *implies* all the descending-cube axioms:
`FiniteChains.RollerModel.toDescCubeStr`.  Consequently

* `FiniteChains.RollerModel.exists_d₃_eq` and
* `FiniteChains.RollerModel.ker_d₂_eq_range_d₃`

hold: in the cellular chain complex of such a complex every two-cycle bounds.

Combinatorially the point is elementary, and it is exactly the geometric content used by the
paper: with the base vertex at `∅`, a descending neighbour of a vertex `A` is `A.erase p`,
the square spanned by two descending neighbours `A.erase p`, `A.erase q` has fourth vertex
their intersection `A \ {p, q}` (which is again a vertex, by median-closedness), and three
descending neighbours span the three-cube with bottom vertex `A \ {p, q, r}`.
-/

variable {ι : Type u} [DecidableEq ι]

/-- The majority vote (median) of three finite sets: an element belongs to it when it belongs
to at least two of them. -/
def medFinset (A B C : Finset ι) : Finset ι := (A ∩ B) ∪ (B ∩ C) ∪ (A ∩ C)

/-- The **Roller model** of a CAT(0) cube complex based at one of its vertices: the vertices
are recorded as the finite sets of hyperplanes separating them from the base vertex, so that
the base vertex is `∅`, edges connect sets differing in one element, and the vertex set is
closed under the median (majority) operation.  The last field is the hypothesis that the
complex is at most three dimensional: a vertex has at most three descending neighbours. -/
structure RollerModel (ι : Type u) [DecidableEq ι] where
  /-- The vertex set, each vertex recorded by the set of hyperplanes separating it from the
  base vertex. -/
  W : Set (Finset ι)
  /-- The base vertex belongs to the complex. -/
  base_mem : (∅ : Finset ι) ∈ W
  /-- The vertex set is closed under the median operation. -/
  med_mem : ∀ {A B C : Finset ι}, A ∈ W → B ∈ W → C ∈ W → medFinset A B C ∈ W
  /-- The complex is at most three dimensional: a vertex has at most three descending
  neighbours. -/
  dim_le : ∀ A ∈ W, ∀ s : Finset (Finset ι),
    (∀ B ∈ s, B ∈ W ∧ B ⊆ A ∧ B.card + 1 = A.card) → s.card ≤ 3

namespace RollerModel

variable (M : RollerModel ι)

variable {M}

end RollerModel

namespace RollerModel

variable (M : RollerModel ι)

end RollerModel

/-!
# One-coordinate paths in the Roller model

`RequestProject/CubeRollerModel.lean` derives the descending-cube axioms — and hence the
vanishing of the second homology of the cellular chains — from a vertex set `W` of finite sets
of hyperplanes which contains the base vertex `∅` and is closed under the median (majority)
operation.

Closedness under the median is *not* by itself enough for `W` to be the vertex set of a graph
in which every step changes one coordinate.  The set

  `W = {∅, {p, q}}`   (`p ≠ q`)

is closed under the majority operation and contains the base vertex, but its two vertices
differ in two coordinates and no vertex of `W` lies between them, so there is no path from one
to the other changing one coordinate at a time (`FiniteChains.pairModel_not_stepConnected`).

This file therefore isolates the missing hypothesis and proves what it gives:

* `FiniteChains.OneStep` — a single move inside `W` changing exactly one coordinate;
* `FiniteChains.StepPath` — a path of such moves, with its length;
* `FiniteChains.ConnectedRollerModel` — a Roller model with the extra hypothesis that every
  vertex other than the base vertex has a *descending* neighbour inside `W` (some coordinate
  can be removed without leaving `W`);
* `FiniteChains.ConnectedRollerModel.stepPath_base` — every vertex `A` is joined to the base
  vertex by a path of exactly `A.card` one-coordinate moves, so the model is the vertex set of
  a connected graph whose edges are the one-coordinate moves and in which `A` is at distance
  at most `A.card` from the base vertex;
* `FiniteChains.ConnectedRollerModel.stepConnected` — hence any two vertices are joined by such
  a path.

The conclusion `ker d₂ = im d₃` proved in `RequestProject/CubeRollerModel.lean` is unaffected
(it holds for every median-closed `W`); what this file adds is that under the extra hypothesis
the combinatorial data really is the data of a connected graph with one-coordinate edges.
-/

namespace ConnectedRollerModel

end ConnectedRollerModel

section Counterexample

variable {p q : ι}

end Counterexample

/-!
# Wall spaces and their dual cube complex

`RequestProject/SquareComplexWalls.lean` produces, out of a simply connected square complex,
a system of walls and the associated halfspace (Roller) coordinates of its vertices.  What is
still missing there is the *median-closedness* of the resulting set of coordinates, i.e. the
fact that the coordinates describe a CAT(0) cube complex.

This file proves that median-closedness for the **dual** object, which is Sageev's
construction: starting from a *wall space* — a set `X` together with a family of two-sided
partitions of `X` (walls), such that distinct points are separated by a wall and any two
points are separated by only finitely many walls — one forms the set of *consistent
orientations* of the walls (choices of one side of each wall, any two of which meet inside
`X`) that differ from a base point in finitely many walls.  The main results are:

* `FiniteChains.WallSpace.Consistent.maj` — consistency is preserved by the majority
  (median) operation;
* `FiniteChains.WallSpace.dualW_medFinset_mem` — in the halfspace coordinates based at a
  point `x₀`, the dual vertex set is closed under `FiniteChains.medFinset`;
* `FiniteChains.WallSpace.dualModel` — hence, once the dimension is at most three, the dual
  is a `FiniteChains.RollerModel`, so
  `FiniteChains.WallSpace.dual_ker_d₂_eq_range_d₃`: `ker d₂ = im d₃` for its cellular chain
  complex;
* `FiniteChains.WallSpace.coord_injective` — the points of `X` embed in the dual.

Nothing here is assumed finite or locally finite: `X` and the index type of walls are
arbitrary.
-/

/-- A **wall space**: a family of walls on `X`, each wall `i` splitting `X` into the two
sides `side i x = true` and `side i x = false`; distinct points are separated by some wall,
and any two points are separated by only finitely many walls. -/
structure WallSpace (X : Type u) (ι : Type v) where
  /-- The side of the wall `i` on which the point `x` lies. -/
  side : ι → X → Bool
  /-- Distinct points are separated by a wall. -/
  sep : ∀ {x y : X}, x ≠ y → ∃ i, side i x ≠ side i y
  /-- Only finitely many walls separate two given points. -/
  fin : ∀ x y : X, {i | side i x ≠ side i y}.Finite

namespace WallSpace

variable {X : Type u} {ι : Type v} (S : WallSpace X ι)

variable {S}

variable (S)

variable {S}

/-! ## Halfspace coordinates

Recording a dual vertex by the set of walls on which it differs from the base point turns the
dual into the shape required by `FiniteChains.RollerModel`.
-/

section Coordinates

variable [DecidableEq ι]

end Coordinates

end WallSpace

open SimpleGraph
/-!
# The median hypothesis as a statement about an actual graph

`RequestProject/CubeMedianGraph.lean` derives the descending-cube axioms — and therefore the
vanishing of the second homology of the cellular chain complex — from the structure
`FiniteChains.MedianGraph`, which records a metric with values in `ℕ` together with a unique
median for every triple.

That structure is deliberately weak: nothing in it says that the metric is the *edge metric*
of a graph, i.e. that the distance between two vertices is the length of a shortest path in
which every step moves along an edge.  This file closes that gap in two directions.

## 1. Genuine median graphs

`FiniteChains.MedianSimpleGraph` records the standard graph-theoretic notion:

* a `SimpleGraph` on the vertex set,
* the hypothesis that it is **connected**, so that `SimpleGraph.dist` really is the length of
  a shortest edge path,
* a base vertex,
* a median operation which is, for that graph distance, the unique vertex lying between each
  pair of the three given vertices,
* the dimension bound stated with the *adjacency relation* of the graph.

`FiniteChains.MedianSimpleGraph.toMedianGraph` shows that such a graph is a `MedianGraph` in
the earlier sense, with `dist` the graph distance.  The audit lemmas

* `FiniteChains.MedianSimpleGraph.dist_eq_one_iff_adj` — the pairs at distance one are exactly
  the edges of the graph, so the one-cells of the derived complex are the graph edges,
* `FiniteChains.MedianSimpleGraph.mem_dnM_iff` — the descending neighbours used by the
  descending-cube axioms are the neighbours of `w` one step closer to the base vertex,
* `FiniteChains.MedianSimpleGraph.exists_walk_length_eq_dist`,
  `FiniteChains.MedianSimpleGraph.exists_geodesic_through_median` — the distance and the
  betweenness relation used in the median axioms are realised by edge paths, each step of
  which changes exactly one coordinate (moves along one edge),

record that the derived combinatorial data is the data of the graph itself.  The conclusion
`FiniteChains.MedianSimpleGraph.ker_d₂_eq_range_d₃` is therefore the vanishing of the second
homology of the cube complex whose one-skeleton is the given median graph.

## 2. Why the extra hypotheses are needed

`FiniteChains.notGraphMetric` exhibits a `MedianGraph` structure whose distance function is
*not* the edge metric of any graph: on a two-element vertex set, the distance `2` between the
two vertices admits a unique median for every triple, yet no vertex is at distance one from
another, so the associated graph has no edges and is disconnected.  This is the reason the
structure `MedianSimpleGraph` carries the graph and its connectivity explicitly, rather than
only an integer-valued metric.
-/

/-- A **median graph** in the graph-theoretic sense: a connected simple graph, with the
distance being the number of edges of a shortest path, in which any three vertices have a
unique median.  `dim_le` is the dimension bound (a vertex has at most three neighbours closer
to the base vertex); it is stated with the adjacency relation of the graph. -/
structure MedianSimpleGraph (Vx : Type u) where
  /-- The graph. -/
  G : SimpleGraph Vx
  /-- The graph is connected, so that `G.dist` is the length of a shortest edge path. -/
  conn : G.Connected
  /-- The base vertex. -/
  base : Vx
  /-- The median of three vertices. -/
  med : Vx → Vx → Vx → Vx
  med_ab : ∀ a b c : Vx, G.dist a (med a b c) + G.dist (med a b c) b = G.dist a b
  med_bc : ∀ a b c : Vx, G.dist b (med a b c) + G.dist (med a b c) c = G.dist b c
  med_ac : ∀ a b c : Vx, G.dist a (med a b c) + G.dist (med a b c) c = G.dist a c
  med_unique : ∀ a b c z : Vx, G.dist a z + G.dist z b = G.dist a b →
    G.dist b z + G.dist z c = G.dist b c → G.dist a z + G.dist z c = G.dist a c → z = med a b c
  /-- The complex is at most three dimensional: a vertex has at most three neighbours closer
  to the base vertex. -/
  dim_le : ∀ (w : Vx) (s : Finset Vx),
    (∀ a ∈ s, G.Adj a w ∧ G.dist base a + 1 = G.dist base w) → s.card ≤ 3

namespace MedianSimpleGraph

variable {Vx : Type u} (M : MedianSimpleGraph Vx)

end MedianSimpleGraph

end FiniteChains
section
/-!
# The Roller model is a median graph

`RequestProject/CubeRollerModel.lean` and `RequestProject/CubeMedianGraph.lean` derive the
descending-cube axioms from the two standard combinatorial descriptions of a CAT(0) cube
complex.  This file relates the two descriptions: the vertex set of a Roller model, with the
distance «number of hyperplanes separating two vertices» and the majority operation, *is* a
median graph (`FiniteChains.RollerModel.toMedianGraph`).  In particular the median-graph
axioms are satisfied by a large family of complexes, and the median-graph theorem subsumes
the Roller one.

The combinatorial content is elementary but worth recording:

* `FiniteChains.RollerBridge.dsym_med` — the majority set lies on a geodesic between each pair
  of the three arguments;
* `FiniteChains.RollerBridge.between_of_dsym` — conversely, a vertex on a geodesic from `A` to
  `B` satisfies `A ∩ B ⊆ Z ⊆ A ∪ B`;
* `FiniteChains.RollerBridge.eq_med_of_between` — a vertex between each pair of `A`, `B`, `C`
  is the majority set, so the median is unique.
-/

namespace FiniteChains

namespace RollerBridge

variable {ι : Type u} [DecidableEq ι]

/-- The number of hyperplanes separating two vertices. -/
def dsym (A B : Finset ι) : ℕ := (A \ B).card + (B \ A).card

@[simp] theorem dsym_self (A : Finset ι) : dsym A A = 0 := by simp [dsym]

end RollerBridge

namespace RollerModel

open RollerBridge

variable {ι : Type u} [DecidableEq ι] (M : RollerModel ι)

end RollerModel

end FiniteChains

end
namespace FiniteChains
open RollerBridge
/-!
# The Roller model as an actual graph

`RequestProject/CubeRollerMedian.lean` shows that the vertex set of a median-closed Roller
model, with the distance `dsym A B = |A \ B| + |B \ A|` counting the separating hyperplanes, is
a `FiniteChains.MedianGraph`: a metric with unique medians.  As `RequestProject/RollerConnected.lean`
records, median-closedness alone does not make that metric the edge metric of a graph — the
median-closed set `{∅, {p, q}}` has no one-coordinate path between its two vertices.

This file adds the hypothesis that makes the model a genuine graph and proves the resulting
statement.  A `FiniteChains.GatedRollerModel` is a Roller model in which, for any two distinct
vertices `A ≠ B`, some vertex `C` of the model is obtained from `A` by changing one coordinate
and is one step closer to `B` (a *gate* step towards `B`).  Then:

* `FiniteChains.GatedRollerModel.graph` — the graph whose edges are the pairs of vertices
  differing in exactly one hyperplane;
* `FiniteChains.GatedRollerModel.dist_eq_dsym` — the graph distance of that graph is exactly
  the number of separating hyperplanes, so `dsym` is the edge metric;
* `FiniteChains.GatedRollerModel.connected` — the graph is connected;
* `FiniteChains.GatedRollerModel.toMedianSimpleGraph` — the model is a median graph in the
  graph-theoretic sense of `RequestProject/MedianGraphMetric.lean`;
* `FiniteChains.GatedRollerModel.ker_d₂_eq_range_d₃` — hence `ker d₂ = im d₃` for the cellular
  chains, with all the cells being genuine cubes of that graph.
-/

variable {ι : Type u} [DecidableEq ι]

/-- A **gated Roller model**: a median-closed Roller model in which one can always move one
step towards another vertex by changing a single coordinate.  This is what makes the counting
distance `dsym` the edge metric of a connected graph. -/
structure GatedRollerModel (ι : Type u) [DecidableEq ι] extends RollerModel ι where
  /-- From any vertex one can step towards any other vertex, changing one coordinate. -/
  step : ∀ {A B : Finset ι}, A ∈ toRollerModel.W → B ∈ toRollerModel.W → A ≠ B →
    ∃ C ∈ toRollerModel.W, dsym A C = 1 ∧ dsym C B + 1 = dsym A B

namespace GatedRollerModel

variable (M : GatedRollerModel ι)

end GatedRollerModel

end FiniteChains
namespace FiniteChains.WallSpace
open RollerBridge
/-!
# The dual of a wall space is a connected median graph

`RequestProject/WallSpaceDual.lean` proves that the dual of a wall space — the consistent
orientations of the walls that differ from a base point in finitely many walls — is closed
under the median (majority) operation, i.e. that it is a `FiniteChains.RollerModel`.

Median-closedness alone does not say that the halfspace coordinates are the vertices of a
*graph*: as `RequestProject/RollerConnected.lean` records, a median-closed family need not be
connected by one-coordinate moves.  This file supplies the missing step for duals of wall
spaces.  The only extra hypothesis is that the walls are pairwise distinct as partitions of
the space (`FiniteChains.WallSpace.Reduced`); this is no loss of generality, since repeated
walls may simply be discarded.

The main result is `FiniteChains.WallSpace.exists_flip`: given two consistent orientations,
one of the walls on which they disagree may be flipped in the first one without destroying
consistency — take a wall whose chosen halfspace is minimal among the disputed ones.  In
halfspace coordinates this is `FiniteChains.WallSpace.dualW_step`, which gives

* `FiniteChains.WallSpace.gatedDualModel` — the dual is a `FiniteChains.GatedRollerModel`,
  hence its graph is connected, the number of separating walls is its edge metric, and it is
  a median graph in the graph-theoretic sense;
* `FiniteChains.WallSpace.dualGraph_connected`,
  `FiniteChains.WallSpace.dualGraph_dist_eq`,
  `FiniteChains.WallSpace.gatedDual_ker_d₂_eq_range_d₃`.
-/

variable {X : Type u} {ι : Type v} [DecidableEq ι] {S : WallSpace X ι}

section Coordinates

/-! ## The dual as a gated Roller model -/

end Coordinates

end FiniteChains.WallSpace

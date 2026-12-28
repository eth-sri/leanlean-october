/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import PottsDiscontinuity.Frozen.Defs.SquareLattice
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval

/-! The square lattice and its finite closed boxes.

The vertex carrier of each induced graph is the entire box, including isolated
vertices. These boxes are lattice infrastructure, not a definition of the marked
Jordan-domain approximations in Theorem 1.1.
-/

@[expose] public section

namespace PottsDiscontinuity.FK

/-- Vertices of the unscaled square lattice. -/
abbrev LatticeVertex := ℤ × ℤ

/-- Horizontal or vertical unit-step adjacency on the square lattice. -/
abbrev squareLattice : SimpleGraph LatticeVertex :=
  PottsDiscontinuity.squareLattice

instance : DecidableRel squareLattice.Adj := by
  intro u v
  unfold squareLattice PottsDiscontinuity.squareLattice
  infer_instance

lemma squareLattice_adj_iff (u v : LatticeVertex) :
    squareLattice.Adj u v ↔
      ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) := by
  change |u.1 - v.1| + |u.2 - v.2| = 1 ↔ _
  grind

/-- The closed integer box with center `c` and coordinate radius `r`. -/
def latticeBox (c : LatticeVertex) (r : ℕ) : Finset LatticeVertex :=
  (Finset.Icc (c.1 - r) (c.1 + r)) ×ˢ
    (Finset.Icc (c.2 - r) (c.2 + r))

lemma mem_latticeBox (c v : LatticeVertex) (r : ℕ) :
    v ∈ latticeBox c r ↔
      (c.1 - r ≤ v.1 ∧ v.1 ≤ c.1 + r) ∧
      (c.2 - r ≤ v.2 ∧ v.2 ≤ c.2 + r) := by
  grind [latticeBox]

lemma latticeBox_mono (c : LatticeVertex) {r s : ℕ} (hrs : r ≤ s) :
    latticeBox c r ⊆ latticeBox c s := by
  grind [mem_latticeBox]

/-- All vertices of a finite box, regardless of whether they meet an open edge. -/
abbrev BoxVertex (c : LatticeVertex) (r : ℕ) := {v : LatticeVertex // v ∈ latticeBox c r}

/-- The induced square-lattice graph on the full box carrier. -/
def boxGraph (c : LatticeVertex) (r : ℕ) : SimpleGraph (BoxVertex c r) :=
  squareLattice.induce _

instance (c : LatticeVertex) (r : ℕ) : DecidableRel (boxGraph c r).Adj := by
  unfold boxGraph
  infer_instance

end PottsDiscontinuity.FK

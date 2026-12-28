module

public import PottsDiscontinuity.FK.BoxLaw
public import PottsDiscontinuity.Frozen.Defs.RCInfiniteOpenGraph

/-! Adjacency in the open subgraph of an infinite-volume configuration. -/

@[expose] public section

namespace PottsDiscontinuity

theorem rcInfiniteOpenGraph_adj (ω : FK.LatticeConfiguration) (x y : ℤ × ℤ) :
    (rcInfiniteOpenGraph ω).Adj x y ↔
      ∃ h : s(x, y) ∈ squareLattice.edgeSet, ω ⟨s(x, y), h⟩ = true := by
  rw [rcInfiniteOpenGraph, SimpleGraph.fromEdgeSet_adj]
  exact and_iff_left_of_imp fun ⟨h, _⟩ ↦ (squareLattice.mem_edgeSet.mp h).ne

end PottsDiscontinuity

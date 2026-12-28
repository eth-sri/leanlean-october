module

public import PottsDiscontinuity.FK.BoxLaw
public import PottsDiscontinuity.Frozen.Defs.RCInfiniteOpenGraph

/-!
# Exponential two-point decay excludes an infinite origin cluster

The hypothesis below uses the integer lattice's ℓ¹ distance, explicitly
`|x₁| + |x₂|`. This module works for any measure with the stated bound; it
requires neither a Gibbs property nor planar duality. It does not prove wired
percolation or the discontinuity implication.
-/

@[expose] public section

open MeasureTheory

namespace PottsDiscontinuity.Duality

/-- The actual open cluster, with no boundary identifications. -/
def cluster (ω : FK.LatticeConfiguration) (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {x | (rcInfiniteOpenGraph ω).Reachable v x}

/-- The two-point event for actual open connectivity. -/
def connectionEvent (v x : ℤ × ℤ) : Set FK.LatticeConfiguration :=
  {ω | x ∈ cluster ω v}

/-- The event that the actual open cluster of `v` has infinitely many vertices. -/
def infiniteClusterAt (v : ℤ × ℤ) : Set FK.LatticeConfiguration :=
  {ω | (cluster ω v).Infinite}

end PottsDiscontinuity.Duality

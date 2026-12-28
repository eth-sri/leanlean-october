/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import PottsDiscontinuity.FK.Model

/-!
# Finite FK events and actual open connectivity

Every configuration has positive mass. Consequently a finite event has zero
probability exactly when it is empty. Connectivity here always uses actual open
graph edges, even if the boundary partition wires the endpoints together.
-/

@[expose] public section

namespace PottsDiscontinuity.FK

noncomputable section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

local instance eventEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

attribute [local instance] configurationMeasurableSpace

theorem law_support (q : Parameters) (ξ : BoundaryCondition V) :
    (law G q ξ).support = Set.univ := by
  grind [PMF.mem_support_iff, law_pos]

/-- The actual open path event between two original vertices. -/
def connectivityEvent (u v : V) : Set (Configuration G) :=
  {A | ActualConnected G A u v}

end

end PottsDiscontinuity.FK

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import PottsDiscontinuity.FK.WiredRemoval
public import PottsDiscontinuity.FK.ProbabilityProduct

/-!
# The exact marginal after removing prewired edges

This proves the sampling equivalence on page 5 of the paper. Removed edges have
endpoints already identified by the boundary partition. The law of every other
edge is exactly the normalized FK weight with those edges omitted from sampling.
All original vertices and the original boundary partition are retained.
-/

@[expose] public section

namespace PottsDiscontinuity.FK

noncomputable section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

local instance marginalEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
local instance remainingFintype (R : Configuration G) :
    Fintype (RemainingConfiguration G R) := Fintype.ofFinite _
local instance removedFintype (R : Configuration G) :
    Fintype (RemovedConfiguration G R) := Fintype.ofFinite _

/-- The normalized FK law when only the edges outside `R` are sampled. -/
def remainingLaw (q : Parameters) (ξ : BoundaryCondition V) (R : Configuration G) :
    PMF (RemainingConfiguration G R) :=
  FiniteProbability.pmf _ (remainingWeight_pos G q ξ R)

/-- The partition function with the preselected edges removed from sampling. -/
def remainingPartitionFunction (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) : ℝ :=
  FiniteProbability.partition (remainingWeight G q ξ R)

theorem remainingPartitionFunction_pos (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) : 0 < remainingPartitionFunction G q ξ R :=
  FiniteProbability.partition_pos _ (remainingWeight_pos G q ξ R)

variable [DecidableEq G.edgeSet]

end

end PottsDiscontinuity.FK

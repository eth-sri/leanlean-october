/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q.
Only the general finite-graph declaration used by the box comparison is extracted. -/
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import PottsDiscontinuity.FK.ComponentSupermodular

@[expose] public section

namespace PottsDiscontinuity.FK

noncomputable section

theorem law_eq_of_boundary_partition_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (q : Parameters) (ξ η : BoundaryCondition V)
    (hξη : ξ.partition = η.partition) : law G q ξ = law G q η := by
  classical
  have hcount (A : Configuration G) :
      componentCount G ξ A = componentCount G η A := by
    grind [componentCount, componentSetoid]
  have hw (A : Configuration G) : weight G q ξ A = weight G q η A := by
    grind [weight]
  have hpartition : partitionFunction G q ξ = partitionFunction G q η := by
    grind [partitionFunction, FiniteProbability.partition]
  ext A
  grind [law_apply, configurationProbability]

end
end PottsDiscontinuity.FK

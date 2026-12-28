/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import PottsDiscontinuity.FK.BoundaryComparison
public import PottsDiscontinuity.FK.EdgeRestriction

/-!
# FKG and boundary comparison for the actual remaining-edge law

The exact configuration order isomorphism transports the complete finite FK
inequalities from the same-vertex deleted graph. The edge set R is arbitrary;
no prewiring, conditional independence, or comparison premise is added.
-/

@[expose] public section

namespace PottsDiscontinuity.FK

open scoped BigOperators
noncomputable section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

local instance remainingComparisonEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance remainingComparisonDeletedEdgeFintype (R : Configuration G) :
    Fintype (edgeRestriction G R).edgeSet := Fintype.ofFinite _
local instance remainingComparisonConfigurationFintype (R : Configuration G) :
    Fintype (RemainingConfiguration G R) := Fintype.ofFinite _

/-- Exact matching point masses under the proved configuration bijection. -/
theorem remainingLaw_apply_edgeRestriction (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (A : Configuration (edgeRestriction G R)) :
    remainingLaw G q ξ R (edgeRestrictionConfigurationEquiv G R A) =
      law (edgeRestriction G R) q ξ A := by
  grind [law_edgeRestriction_map, FiniteProbability.map_equiv_apply]

/-- Reindexing any real observable gives its actual expectation on the deleted graph. -/
theorem remainingLaw_sum_toReal (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (f : RemainingConfiguration G R → ℝ) :
    (∑ A, (remainingLaw G q ξ R A).toReal * f A) =
      ∑ C, configurationProbability (edgeRestriction G R) q ξ C *
        f (edgeRestrictionConfigurationEquiv G R C) := by
  rw [← (edgeRestrictionConfigurationEquiv G R).sum_comp
    _]
  grind [remainingLaw_apply_edgeRestriction, law_apply, ENNReal.toReal_ofReal, configurationProbability_pos]

/-- Coarser boundary identifications increase every nonnegative increasing
observable of all actually sampled remaining edges. -/
theorem remainingLaw_boundary_comparison (q : Parameters) (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (R : Configuration G)
    (f : RemainingConfiguration G R → ℝ) (hf0 : ∀ A, 0 ≤ f A) (hf : Monotone f) :
    (∑ A, (remainingLaw G q ξ R A).toReal * f A) ≤
      ∑ A, (remainingLaw G q η R A).toReal * f A := by
  rw [remainingLaw_sum_toReal, remainingLaw_sum_toReal]
  simpa  [mul_comm] using configurationProbability_boundary_comparison
     q ξ η hξη
    (fun C => f (edgeRestrictionConfigurationEquiv G R C))
    (by grind) (hf.comp (edgeRestrictionConfigurationOrderIso G R).monotone)

end
end PottsDiscontinuity.FK

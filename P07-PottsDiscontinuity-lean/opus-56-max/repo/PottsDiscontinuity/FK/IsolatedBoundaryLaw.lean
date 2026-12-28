/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q.
The weight identity uses the direct Bernoulli factors and component count formula. -/
module

public import PottsDiscontinuity.FK.IsolatedBoundaryComponents

@[expose] public section

namespace PottsDiscontinuity.FK

noncomputable section

open PottsDiscontinuity.FK

variable {V W : Type*} [Finite V] [Finite W]

local instance isolatedBoundaryLawInnerEdgeFintype (G : SimpleGraph V) :
    Fintype G.edgeSet := Fintype.ofFinite _
local instance isolatedBoundaryLawExtendedEdgeFintype (G : SimpleGraph V)
    (f : V ↪ W) : Fintype (G.map f).edgeSet := Fintype.ofFinite _

theorem weight_isolatedExtension_boundary_pullback (G : SimpleGraph V) (f : V ↪ W)
    (q : Parameters) (ξ : BoundaryCondition W) (A : Configuration G) :
    weight (G.map f) q ξ (isolatedExtensionConfigurationEquiv G f A) =
      weight G q (isolatedExtensionPullbackBoundary f ξ) A *
        q.val ^ Nat.card (isolatedExtensionExteriorBoundaryClasses f ξ) := by
  grind [weight, card_isolatedExtensionConfigurationEquiv, isolatedExtension_edge_card, componentCount_isolatedExtension_boundary_pullback]

theorem partitionFunction_isolatedExtension_boundary_pullback
    (G : SimpleGraph V) (f : V ↪ W) (q : Parameters) (ξ : BoundaryCondition W) :
    partitionFunction (G.map f) q ξ =
      partitionFunction G q (isolatedExtensionPullbackBoundary f ξ) *
        q.val ^ Nat.card (isolatedExtensionExteriorBoundaryClasses f ξ) := by
  classical
  unfold partitionFunction FiniteProbability.partition
  rw [← (isolatedExtensionConfigurationEquiv G f).sum_comp]
  grind [weight_isolatedExtension_boundary_pullback, Finset.sum_mul]

theorem configurationProbability_isolatedExtension_boundary_pullback
    (G : SimpleGraph V) (f : V ↪ W) (q : Parameters) (ξ : BoundaryCondition W)
    (A : Configuration G) :
    configurationProbability (G.map f) q ξ (isolatedExtensionConfigurationEquiv G f A) =
      configurationProbability G q (isolatedExtensionPullbackBoundary f ξ) A := by
  grind [configurationProbability, weight_isolatedExtension_boundary_pullback, partitionFunction_isolatedExtension_boundary_pullback, pow_ne_zero, clusterWeight_pos]

theorem law_isolatedExtension_map_boundary_pullback
    (G : SimpleGraph V) (f : V ↪ W) (q : Parameters) (ξ : BoundaryCondition W) :
    (law G q (isolatedExtensionPullbackBoundary f ξ)).map
        (isolatedExtensionConfigurationEquiv G f) =
      law (G.map f) q ξ := by
  classical
  ext A
  obtain ⟨A, rfl⟩ := (isolatedExtensionConfigurationEquiv G f).surjective A
  grind [FiniteProbability.map_equiv_apply, law_apply, configurationProbability_isolatedExtension_boundary_pullback]

end
end PottsDiscontinuity.FK

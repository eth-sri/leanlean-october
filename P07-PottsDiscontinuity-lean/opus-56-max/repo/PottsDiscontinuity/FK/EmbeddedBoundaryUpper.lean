/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import Mathlib.Tactic
public import PottsDiscontinuity.FK.ConditionalEmbeddedBoundaryUpper
public import PottsDiscontinuity.FK.EmbeddedMarginalLaw

@[expose] public section

namespace PottsDiscontinuity.FK

open scoped BigOperators
noncomputable section

variable {V W : Type*} [Finite V] [Finite W]
  (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
  (hGH : G.map f ≤ H)

local instance embeddedUpperInnerEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance embeddedUpperOuterEdgeFintype : Fintype H.edgeSet := Fintype.ofFinite _
local instance embeddedUpperInnerEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _
local instance embeddedUpperOuterEdgeDecidableEq : DecidableEq H.edgeSet := Classical.decEq _

private theorem fkLaw_measure_toReal_eq_expectation
    (q : Parameters) (ξ : BoundaryCondition V)
    (S : Set (Configuration G)) :
    (measure G q ξ S).toReal =
      FiniteProbability.expectation (law G q ξ)
        (S.indicator (fun _ => 1)) := by
  grind [measure_toReal_eq_indicator_sum, FiniteProbability.expectation, law_apply, ENNReal.toReal_ofReal, configurationProbability_pos]

/-- An increasing event read from the exact embedded restriction has outer
probability at most its inner FK probability whenever every frozen outside
state induces a boundary partition dominated by the specified inner boundary. -/
theorem embeddedConfigurationRestriction_preimage_measure_le_of_frozen_partition
    (q : Parameters) (ξ : BoundaryCondition W) (η : BoundaryCondition V)
    (S : Set (Configuration G)) (hS : IsUpperSet S)
    (hpart : ∀ K : RemovedConfiguration H
        (subgraphRemovedEdges (G.map f) H),
      (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)).partition ≤
        η.partition) :
    (measure H q ξ
      {A | embeddedConfigurationRestriction G H f hGH A ∈ S}).toReal ≤
      (measure G q η S).toReal := by
  classical
  let R : Configuration H := subgraphRemovedEdges (G.map f) H
  let restr : Configuration H → Configuration G :=
    embeddedConfigurationRestriction G H f hGH
  let marg : PMF _ := frozenMarginalLaw q ξ R
  let cond : RemovedConfiguration H R → PMF _ := fun K =>
    law G q (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val))
  let mix : PMF _ := (law H q ξ).map restr
  let T : Set _ := {A | restr A ∈ S}
  let ind : Configuration G → ℝ := S.indicator fun _ => 1
  have hmix : mix = marg.bind cond := by
    grind [law_embeddedConfigurationRestriction_eq_bind_frozenMarginal]
  have houter :
      (measure H q ξ T).toReal = FiniteProbability.expectation mix ind := by
    grind [FiniteProbability.expectation, fkLaw_measure_toReal_eq_expectation, Set.indicator, FiniteProbability.expectation_map]
  have havg := FiniteProbability.expectation_bind_le marg cond ind
    (FiniteProbability.expectation (law G q η) ind) (by
      intro K
      have hbound := filteredConditionalEmbeddedEvent_measure_le_boundary
        G H f hGH q ξ K η (hpart K) S hS
      have hfilter := law_filter_frozen_map_embeddedRestriction
        G H f hGH q ξ K
      have hmeasure :
          (measure G q
            (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)) S).toReal ≤
            (measure G q η S).toReal := by
        simp_all [measure]
      grind [fkLaw_measure_toReal_eq_expectation])
  grind [fkLaw_measure_toReal_eq_expectation]

end
end PottsDiscontinuity.FK

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import PottsDiscontinuity.FK.ConditionalLaw
public import PottsDiscontinuity.FK.IsolatedBoundaryLaw
public import PottsDiscontinuity.FK.SubgraphComparison

@[expose] public section

namespace PottsDiscontinuity.FK

noncomputable section

variable {V W : Type*} [Finite V] [Finite W]
  (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
  (hGH : G.map f ≤ H)

local instance conditionalEmbeddedLawSmallEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance conditionalEmbeddedLawMappedEdgeFintype : Fintype (G.map f).edgeSet := Fintype.ofFinite _
local instance conditionalEmbeddedLawLargeEdgeFintype : Fintype H.edgeSet := Fintype.ofFinite _
local instance conditionalEmbeddedLawLargeEdgeDecidableEq : DecidableEq H.edgeSet := Classical.decEq _
local instance conditionalEmbeddedLawRemainingFintype
    (R : Configuration H) : Fintype (RemainingConfiguration H R) := Fintype.ofFinite _
local instance conditionalEmbeddedLawRemovedFintype
    (R : Configuration H) : Fintype (RemovedConfiguration H R) := Fintype.ofFinite _

/-- Conditioning on an exact state of all non-inner edges and restricting to
an embedded inner graph gives its FK law with every exterior induced
connection retained in the pulled-back boundary partition. -/
theorem law_filter_frozen_map_embeddedRestriction
    (q : Parameters) (ξ : BoundaryCondition W)
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H)) :
    ((law H q ξ).filter
      (frozenStateEvent (subgraphRemovedEdges (G.map f) H) K)
      (frozenStateEvent_support q ξ (subgraphRemovedEdges (G.map f) H) K)).map
        (embeddedConfigurationRestriction G H f hGH) =
      law G q
        (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)) := by
  let R : Configuration H := subgraphRemovedEdges (G.map f) H
  let B : BoundaryCondition W := frozenBoundary ξ K.val
  let E : Configuration _ ≃ RemainingConfiguration H R :=
    subgraphRemainingConfigurationEquiv hGH
  let split : Configuration H → RemainingConfiguration H R :=
    fun C => (configurationSplitEquiv H R C).1
  let Q : PMF _ :=
    (law H q ξ).filter _ (frozenStateEvent_support q ξ R K)
  have hconditional : Q.map split =
      (law _ q B).map E := by
    simpa  using (law_filter_frozen_map_remaining q ξ R K).trans (law_subgraphRemaining_map hGH q B).symm
  have hinner : (Q.map fun C =>
      (isolatedExtensionConfigurationEquiv G f).symm (E.symm (split C))) =
      law G q (isolatedExtensionPullbackBoundary f B) := by
    calc
      PMF.map _ Q =
        PMF.map ((isolatedExtensionConfigurationEquiv G f).symm ∘
          (fun C => E.symm _)) Q := by
        congr 1
      _ = PMF.map _
          _ := by rw [PMF.map_comp]
      _ = PMF.map _
          _ := congrArg _ (by
        calc
          PMF.map _ Q = PMF.map (E.symm ∘ split) Q := by
            congr 1
          _ = PMF.map E.symm _ := by rw [PMF.map_comp]
          _ = PMF.map E.symm (PMF.map E (law _ q B)) :=
            by grind
          _ = law _ q B := by
            simp_all [PMF.map_comp, PMF.map_id])
      _ = law G q _ := by
        have h := congrArg
          (fun μ  =>
            PMF.map (isolatedExtensionConfigurationEquiv G f).symm μ)
          (law_isolatedExtension_map_boundary_pullback G f q B)
        simp_all [PMF.map_comp, PMF.map_id]
  have hfun : (fun C =>
      (isolatedExtensionConfigurationEquiv G f).symm (E.symm (split C))) =
      embeddedConfigurationRestriction G H f hGH := by
    funext C
    rw [subgraphRemainingConfigurationEquiv_symm_split]
    rfl
  grind

end
end PottsDiscontinuity.FK

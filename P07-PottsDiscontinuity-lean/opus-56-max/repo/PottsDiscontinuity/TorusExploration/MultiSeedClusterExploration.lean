/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Adaptation: import/namespace relocation; existing FK.Parameters replaces ClusterWeight, permitting all q >= 1 and 0 < p < 1. -/
module

public import PottsDiscontinuity.FK.ConditionalEmbeddedLaw
public import PottsDiscontinuity.TorusExploration.AdaptiveDomainMarkov
public import PottsDiscontinuity.TorusExploration.ClusterExploration

@[expose] public section

namespace PottsDiscontinuity.FK

noncomputable section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

local instance multiSeedClusterEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance multiSeedClusterEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

/-- A vertex belongs to the union of the actual open clusters rooted at `S`. -/
def actualMultiClusterConnected (G : SimpleGraph V) (S : Finset V)
    (A : Configuration G) (u : V) : Prop :=
  ∃ s, s ∈ S ∧ ActualConnected G A s u

/-- All edges incident to any actual open cluster rooted at a seed in `S`. -/
def actualMultiClusterReveal (G : SimpleGraph V) (S : Finset V)
    (A : Configuration G) : Configuration G := by
  classical
  exact Finset.univ.filter fun e  =>
    ∃ u : V, u ∈ e.1 ∧ actualMultiClusterConnected G S A u

theorem actualMultiClusterReveal_mem_iff (S : Finset V) (A : Configuration G)
    (e : G.edgeSet) :
    e ∈ actualMultiClusterReveal G S A ↔
      ∃ u : V, u ∈ e.1 ∧ ∃ s, s ∈ S ∧ ActualConnected G A s u := by
  classical
  change (e ∈ Finset.univ.filter fun e  =>
    ∃ u : V, u ∈ e.1 ∧ actualMultiClusterConnected G S A u) ↔ _
  simp 
  exact Iff.rfl

theorem actualClusterReveal_subset_multi (S : Finset V) (A : Configuration G)
    {s : V} (hs : s ∈ S) :
    actualClusterReveal G s A ⊆ actualMultiClusterReveal G S A := by
  grind [actualMultiClusterReveal_mem_iff, actualClusterReveal_mem_iff]

private theorem single_reveal_agreement_of_multi
    (S : Finset V) (A B : Configuration G)
    (hagree : B ∩ actualMultiClusterReveal G S A = A ∩ actualMultiClusterReveal G S A)
    {s : V} (hs : s ∈ S) :
    B ∩ actualClusterReveal G s A = A ∩ actualClusterReveal G s A := by
  classical
  apply Finset.ext
  intro e
  simp only [Finset.mem_inter]
  have heq := Finset.ext_iff.mp hagree e
  simp  at heq
  constructor
  · rintro ⟨heB, heSingle⟩
    have heMulti := actualClusterReveal_subset_multi S A hs heSingle
    grind
  rintro ⟨heA, heSingle⟩
  have heMulti := actualClusterReveal_subset_multi S A hs heSingle
  grind

theorem actualMultiClusterConnected_iff_of_reveal_agreement
    (S : Finset V) (A B : Configuration G)
    (hagree : B ∩ actualMultiClusterReveal G S A = A ∩ actualMultiClusterReveal G S A)
    (u : V) :
    actualMultiClusterConnected G S B u ↔ actualMultiClusterConnected G S A u := by
  constructor
  · rintro ⟨s, hs, hconn⟩
    exact ⟨s, hs, by grind [actualConnected_iff_of_reveal_agreement, single_reveal_agreement_of_multi]⟩
  rintro ⟨s, hs, hconn⟩
  exact ⟨s, hs, by grind [actualConnected_iff_of_reveal_agreement, single_reveal_agreement_of_multi]⟩

theorem actualMultiClusterReveal_consistent
    (S : Finset V) (A B : Configuration G)
    (hagree : B ∩ actualMultiClusterReveal G S A = A ∩ actualMultiClusterReveal G S A) :
    actualMultiClusterReveal G S B = actualMultiClusterReveal G S A := by
  grind [actualMultiClusterReveal_mem_iff, actualConnected_iff_of_reveal_agreement, single_reveal_agreement_of_multi]

def actualMultiClusterComplementSet (G : SimpleGraph V) (S : Finset V)
    (A : Configuration G) : Set V :=
  {u | ¬ actualMultiClusterConnected G S A u}

def actualMultiClusterComplementEmbedding (G : SimpleGraph V) (S : Finset V)
    (A : Configuration G) : actualMultiClusterComplementSet G S A ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem edgeRestriction_actualMultiClusterReveal_eq_induced_complement
    (S : Finset V) (A : Configuration G) :
    edgeRestriction G (actualMultiClusterReveal G S A) =
      (G.induce (actualMultiClusterComplementSet G S A)).map
        (actualMultiClusterComplementEmbedding G S A) := by
  ext x y
  constructor
  · intro hxy
    have hxy' : G.Adj x y ∧ s(x,y) ∉ openEdges G (actualMultiClusterReveal G S A) := by
      simp_all [edgeRestriction]
    rcases hxy' with ⟨hAdj, hNot⟩
    have hnotConn :
        ¬ actualMultiClusterConnected G S A x ∧
        ¬ actualMultiClusterConnected G S A y := by
      constructor
      · intro hx
        apply hNot
        rcases hx with ⟨s, hs, hconn⟩
        have hOpen := (coe_mem_openEdges_iff G (actualMultiClusterReveal G S A)
          ⟨s(x,y), G.mem_edgeSet.mpr hAdj⟩).mpr (by
            grind [actualMultiClusterReveal_mem_iff])
        assumption
      intro hy
      apply hNot
      rcases hy with ⟨s, hs, hconn⟩
      have hOpen := (coe_mem_openEdges_iff G (actualMultiClusterReveal G S A)
        ⟨s(x,y), G.mem_edgeSet.mpr hAdj⟩).mpr (by
          grind [actualMultiClusterReveal_mem_iff])
      assumption
    apply (SimpleGraph.map_adj _
      _ x y).2
    refine ⟨⟨x, hnotConn.1⟩, ⟨y, hnotConn.2⟩, ?_, rfl, rfl⟩
    assumption
  intro hxy
  rcases (SimpleGraph.map_adj _
    _ x y).1 hxy with
    ⟨u, w, hAdjInduced, hux, hwy⟩
  have hAdj  := SimpleGraph.induce_adj.mp hAdjInduced
  have hux'  := hux
  have hwy'  := hwy
  subst x
  subst y
  rw [edgeRestriction, SimpleGraph.deleteEdges_adj]
  refine ⟨hAdj, ?_⟩
  intro hmem
  rcases (actualMultiClusterReveal_mem_iff S A _).mp (by
      apply (coe_mem_openEdges_iff G _
        ⟨s(u,w), G.mem_edgeSet.mpr hAdj⟩).mp
      assumption) with
    ⟨z, hz, s, hs, hconn⟩
  rcases Sym2.mem_iff'.mp hz with hzu | hzw
  · exact u.2 ⟨s, hs, hzu ▸ hconn⟩
  exact w.2 ⟨s, hs, hzw ▸ hconn⟩

theorem actualMultiClusterComplementGraph_le
    (S : Finset V) (A : Configuration G) :
    (G.induce (actualMultiClusterComplementSet G S A)).map
      (actualMultiClusterComplementEmbedding G S A) ≤ G := by
  rw [← edgeRestriction_actualMultiClusterReveal_eq_induced_complement]
  grind [edgeRestriction_le]

theorem actualMultiClusterReveal_eq_subgraphRemovedEdges
    (S : Finset V) (A : Configuration G) :
    actualMultiClusterReveal G S A =
      subgraphRemovedEdges
        ((G.induce (actualMultiClusterComplementSet G S A)).map
          (actualMultiClusterComplementEmbedding G S A)) G := by
  apply Finset.ext
  intro e
  rw [mem_subgraphRemovedEdges]
  have hgraph := congrArg SimpleGraph.edgeSet
    (edgeRestriction_actualMultiClusterReveal_eq_induced_complement  S A)
  grind [edgeRestriction_edgeSet, coe_mem_openEdges_iff]

/-- Conditioning on the union of actual clusters rooted at a finite seed set
leaves the exact FK law on the induced complement graph. -/
theorem law_filter_actualMultiClusterRecord_map_complement
    (q : Parameters) (ξ : BoundaryCondition V) (S : Finset V)
    (A₀ : Configuration G) :
    ((law G q ξ).filter
      (revealRecordEvent G (actualMultiClusterReveal G S) A₀)
      (by
        rw [revealRecordEvent_eq_frozenStateEvent G (actualMultiClusterReveal G S)
          (actualMultiClusterReveal_consistent S) A₀]
        exact frozenStateEvent_support q ξ (actualMultiClusterReveal G S A₀)
          (revealRecordConfiguration G (actualMultiClusterReveal G S) A₀))).map
        (embeddedConfigurationRestriction
          (G.induce (actualMultiClusterComplementSet G S A₀)) G
          (actualMultiClusterComplementEmbedding G S A₀)
          (actualMultiClusterComplementGraph_le (G := G) S A₀)) =
      law (G.induce (actualMultiClusterComplementSet G S A₀)) q
        (isolatedExtensionPullbackBoundary (actualMultiClusterComplementEmbedding G S A₀)
          (frozenBoundary ξ
            (revealRecordConfiguration G (actualMultiClusterReveal G S) A₀).val)) := by
  let C := actualMultiClusterComplementSet G S A₀
  let f := actualMultiClusterComplementEmbedding G S A₀
  let H := (G.induce C).map f
  let R := actualMultiClusterReveal G S A₀
  let K := revealRecordConfiguration G (actualMultiClusterReveal G S) A₀
  have hR : R = subgraphRemovedEdges H G := by
    simpa [H, C] using
      (by grind [actualMultiClusterReveal_eq_subgraphRemovedEdges])
  let K' : RemovedConfiguration G (subgraphRemovedEdges H G) := by
    refine ⟨K.val, ?_⟩
    grind
  have hevent : revealRecordEvent G (actualMultiClusterReveal G S) A₀ =
      frozenStateEvent _ K' := by
    grind [revealRecordEvent_eq_frozenStateEvent, actualMultiClusterReveal_consistent, frozenStateEvent]
  simpa [H, f, K, R, C, K', isolatedExtensionPullbackBoundary, hR] using
    (congrArg
      _ (by
      grind)).trans (law_filter_frozen_map_embeddedRestriction
      _ G f (by
      change (G.induce _).map
        _ ≤ G
      grind [actualMultiClusterComplementGraph_le]) q ξ K')

end
end PottsDiscontinuity.FK

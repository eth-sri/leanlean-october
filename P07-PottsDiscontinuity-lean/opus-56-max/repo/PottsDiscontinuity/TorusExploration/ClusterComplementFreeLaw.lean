module

public import PottsDiscontinuity.TorusExploration.MultiSeedClusterExploration
public import PottsDiscontinuity.FK.BoundaryPartitionLaw

/-! Revealing complete clusters under a free outer law induces no identifications
between the remaining vertices. This is an actual conditional-law identity. -/

@[expose] public section

namespace PottsDiscontinuity.FK
noncomputable section
variable {V : Type*} [Finite V] {G : SimpleGraph V}
local instance complementFreeEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _
local instance complementFreeEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _

lemma no_revealed_open_edge_at_cluster_complement (S : Finset V) (A : Configuration G)
    (u : actualMultiClusterComplementSet G S A) (w : V) :
    ¬ (openGraph G (A ∩ actualMultiClusterReveal G S A)).Adj u.val w := by
  intro hadj
  obtain ⟨e,he,hep⟩ := (openGraph_adj G _ u.val w).mp hadj
  obtain ⟨z,hze,s,hs,hsz⟩ := (actualMultiClusterReveal_mem_iff S A e).mp (Finset.mem_inter.mp he).2
  rw [hep] at hze
  rcases Sym2.mem_iff'.mp hze with hzu | hzw
  · exact u.property ⟨s,hs,hzu ▸ hsz⟩
  apply u.property
  refine ⟨s,hs,?_⟩
  subst z
  exact hsz.trans (openGraph_mono (by simp) hadj).symm.reachable

/-- The frozen record of complete clusters is free on their genuine complement. -/
theorem actualMultiClusterComplement_frozen_partition_free
    (S : Finset V) (A : Configuration G) :
    (isolatedExtensionPullbackBoundary (actualMultiClusterComplementEmbedding G S A)
      (frozenBoundary (BoundaryCondition.free ∅)
        (revealRecordConfiguration G (actualMultiClusterReveal G S) A).val)).partition =
      (BoundaryCondition.free (∅)).partition := by
  apply Setoid.ext
  intro u v
  change (componentSetoid G _
    _).r u.val v.val ↔ u=v
  rw [componentSetoid_free]
  constructor
  · rintro ⟨p⟩
    by_cases hp : p.Nil
    · grind
    exact (no_revealed_open_edge_at_cluster_complement S A u _ (p.adj_snd hp)).elim
  simp_all

/-- Adaptive domain Markov with the induced boundary discharged: after revealing
the clusters of all seeds, the unobserved induced graph has exactly its free law. -/
theorem law_filter_actualMultiClusterRecord_map_complement_free
    (q : Parameters) (S : Finset V) (A : Configuration G) :
    ((law G q (BoundaryCondition.free ∅)).filter
      (revealRecordEvent G (actualMultiClusterReveal G S) A)
      (by
        rw [revealRecordEvent_eq_frozenStateEvent G (actualMultiClusterReveal G S)
          (actualMultiClusterReveal_consistent S) A]
        exact frozenStateEvent_support q (BoundaryCondition.free ∅) (actualMultiClusterReveal G S A)
          (revealRecordConfiguration G (actualMultiClusterReveal G S) A))).map
        (embeddedConfigurationRestriction
          (G.induce (actualMultiClusterComplementSet G S A)) G
          (actualMultiClusterComplementEmbedding G S A)
          (actualMultiClusterComplementGraph_le S A)) =
      law (G.induce (actualMultiClusterComplementSet G S A)) q
        (BoundaryCondition.free ∅) := by
  grind [law_filter_actualMultiClusterRecord_map_complement, law_eq_of_boundary_partition_eq, actualMultiClusterComplement_frozen_partition_free]

end
end PottsDiscontinuity.FK

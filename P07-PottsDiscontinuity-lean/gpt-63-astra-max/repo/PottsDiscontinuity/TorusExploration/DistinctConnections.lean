module

public import PottsDiscontinuity.FK.EmbeddedBoundaryUpper

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Adaptation: import/namespace relocation; existing FK.Parameters replaces ClusterWeight, permitting all q >= 1 and 0 < p < 1. -/

namespace PottsDiscontinuity.FK

open FiniteProbability
open scoped Classical

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

local instance clusterExplorationEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance clusterExplorationEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

/-- All actual graph edges incident to the open cluster of `v`, including
closed edges on its boundary. -/
def actualClusterReveal (v : V) (A : Configuration G) : Configuration G := 
  Finset.univ.filter fun e : G.edgeSet =>
    ∃ u : V, u ∈ e.1 ∧ ActualConnected G A v u

theorem actualClusterReveal_mem_iff (v : V) (A : Configuration G)
    (e : G.edgeSet) :
    e ∈ actualClusterReveal G v A ↔
      ∃ u : V, u ∈ e.1 ∧ ActualConnected G A v u := by
  simp [actualClusterReveal]

omit [Finite V] in
private theorem openGraph_adj_to_config_mem (A : Configuration G) {u w : V}
    (h : (openGraph G A).Adj u w) :
    ⟨s(u,w), G.mem_edgeSet.mpr ((openGraph_le G A) h)⟩ ∈ A := by
  rcases (openGraph_adj G A u w).mp h with ⟨e, heA, heq⟩
  grind

omit [Finite V] in
private theorem config_mem_to_openGraph_adj (A : Configuration G) {u w : V}
    (huw : G.Adj u w)
    (he : ⟨s(u,w), G.mem_edgeSet.mpr huw⟩ ∈ A) :
    (openGraph G A).Adj u w := by
  rw [openGraph_adj]
  exact ⟨⟨s(u,w), G.mem_edgeSet.mpr huw⟩, he, rfl⟩

private theorem revealed_edge_state_iff
    (v : V) (A B : Configuration G)
    (hagree : B ∩ actualClusterReveal G v A = A ∩ actualClusterReveal G v A)
    {e : G.edgeSet} (he : e ∈ actualClusterReveal G v A) :
    e ∈ B ↔ e ∈ A := by
  have h := Finset.ext_iff.mp hagree e
  grind

private theorem actualConnected_mono_reveal
    (v : V) (A B : Configuration G)
    (hagree : B ∩ actualClusterReveal G v A = A ∩ actualClusterReveal G v A) :
    ∀ {u : V}, ActualConnected G A v u → ActualConnected G B v u := by
  intro u hu
  change (openGraph G A).Reachable v u at hu
  change (openGraph G B).Reachable v u
  rw [SimpleGraph.reachable_iff_reflTransGen] at hu ⊢
  induction hu with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hprefix hedge ih =>
      have hyA : ActualConnected G A v y := by
        change (openGraph G A).Reachable v y
        rw [SimpleGraph.reachable_iff_reflTransGen]
        exact hprefix
      have hG := (openGraph_le G A) hedge
      have heB := (revealed_edge_state_iff G v A B hagree (by
        grind [actualClusterReveal_mem_iff])).mpr (openGraph_adj_to_config_mem G A hedge)
      exact Relation.ReflTransGen.tail ih (by
        apply config_mem_to_openGraph_adj <;> assumption)

private theorem actualConnected_antitone_reveal
    (v : V) (A B : Configuration G)
    (hagree : B ∩ actualClusterReveal G v A = A ∩ actualClusterReveal G v A) :
    ∀ {u : V}, ActualConnected G B v u → ActualConnected G A v u := by
  intro u hu
  change (openGraph G B).Reachable v u at hu
  change (openGraph G A).Reachable v u
  rw [SimpleGraph.reachable_iff_reflTransGen] at hu ⊢
  induction hu with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hprefix hedge ih =>
      have hyA : ActualConnected G A v y := by
        change (openGraph G A).Reachable v y
        rw [SimpleGraph.reachable_iff_reflTransGen]
        exact ih
      have hG := (openGraph_le G B) hedge
      have heA := (revealed_edge_state_iff G v A B hagree (by
        grind [actualClusterReveal_mem_iff])).mp (openGraph_adj_to_config_mem G B hedge)
      exact Relation.ReflTransGen.tail ih (by
        apply config_mem_to_openGraph_adj <;> assumption)

/-- Agreement on every edge incident to the seed's actual open cluster makes the
actual open cluster itself identical. -/
theorem actualConnected_iff_of_reveal_agreement
    (v : V) (A B : Configuration G)
    (hagree : B ∩ actualClusterReveal G v A = A ∩ actualClusterReveal G v A)
    (u : V) :
    ActualConnected G B v u ↔ ActualConnected G A v u := by
  constructor
  · apply actualConnected_antitone_reveal <;> assumption
  · apply actualConnected_mono_reveal <;> assumption

end

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

local instance adaptiveDomainMarkovEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

/-- The record produced by a revealed edge set stores both which edges were
revealed and their open/closed states. -/
def revealRecordEvent (reveal : Configuration G → Configuration G)
    (C₀ : Configuration G) : Set (Configuration G) :=
  {C | reveal C = reveal C₀ ∧ C ∩ reveal C₀ = C₀ ∩ reveal C₀}

def revealRecordConfiguration (reveal : Configuration G → Configuration G)
    (C₀ : Configuration G) : RemovedConfiguration G (reveal C₀) :=
  ⟨C₀ ∩ reveal C₀, Finset.inter_subset_right⟩

omit [Finite V] in
/-- A stopping-set consistency condition makes the record event exactly the
actual event fixing the revealed set and its open/closed state. -/
theorem revealRecordEvent_eq_frozenStateEvent
    (reveal : Configuration G → Configuration G)
    (hstable : ∀ C C', C' ∩ reveal C = C ∩ reveal C → reveal C' = reveal C)
    (C₀ : Configuration G) :
    revealRecordEvent G reveal C₀ =
      frozenStateEvent (reveal C₀) (revealRecordConfiguration G reveal C₀) := by
  ext C
  constructor
  · intro h
    exact h.2
  · tauto

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

local instance multiSeedClusterEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance multiSeedClusterEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

/-- A vertex belongs to the union of the actual open clusters rooted at `S`. -/
def actualMultiClusterConnected (G : SimpleGraph V) (S : Finset V)
    (A : Configuration G) (u : V) : Prop :=
  ∃ s, s ∈ S ∧ ActualConnected G A s u

/-- All edges incident to any actual open cluster rooted at a seed in `S`. -/
def actualMultiClusterReveal (G : SimpleGraph V) (S : Finset V)
    (A : Configuration G) : Configuration G := Finset.univ.filter fun e : G.edgeSet =>
    ∃ u : V, u ∈ e.1 ∧ actualMultiClusterConnected G S A u

theorem actualMultiClusterReveal_mem_iff (S : Finset V) (A : Configuration G)
    (e : G.edgeSet) :
    e ∈ actualMultiClusterReveal G S A ↔
      ∃ u : V, u ∈ e.1 ∧ ∃ s, s ∈ S ∧ ActualConnected G A s u := by
  change (e ∈ Finset.univ.filter fun e : G.edgeSet =>
    ∃ u : V, u ∈ e.1 ∧ actualMultiClusterConnected G S A u) ↔ _
  simp [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

theorem actualClusterReveal_subset_multi (S : Finset V) (A : Configuration G)
    {s : V} (hs : s ∈ S) :
    actualClusterReveal G s A ⊆ actualMultiClusterReveal G S A := by
  intro e he
  rw [actualMultiClusterReveal_mem_iff]
  rcases (actualClusterReveal_mem_iff G s A e).mp he with ⟨u, hu, hconn⟩
  grind

private theorem single_reveal_agreement_of_multi
    (S : Finset V) (A B : Configuration G)
    (hagree : B ∩ actualMultiClusterReveal G S A = A ∩ actualMultiClusterReveal G S A)
    {s : V} (hs : s ∈ S) :
    B ∩ actualClusterReveal G s A = A ∩ actualClusterReveal G s A := by
  apply Finset.ext
  intro e
  simp only [Finset.mem_inter]
  have heq := Finset.ext_iff.mp hagree e
  simp [Finset.mem_inter] at heq
  constructor
  · rintro ⟨heB, heSingle⟩
    have heMulti := actualClusterReveal_subset_multi S A hs heSingle
    grind
  · rintro ⟨heA, heSingle⟩
    have heMulti := actualClusterReveal_subset_multi S A hs heSingle
    grind

theorem actualMultiClusterConnected_iff_of_reveal_agreement
    (S : Finset V) (A B : Configuration G)
    (hagree : B ∩ actualMultiClusterReveal G S A = A ∩ actualMultiClusterReveal G S A)
    (u : V) :
    actualMultiClusterConnected G S B u ↔ actualMultiClusterConnected G S A u := by
  constructor
  · rintro ⟨s, hs, hconn⟩
    exact ⟨s, hs, (actualConnected_iff_of_reveal_agreement G s A B
      (single_reveal_agreement_of_multi S A B hagree hs) u).mp hconn⟩
  · rintro ⟨s, hs, hconn⟩
    exact ⟨s, hs, (actualConnected_iff_of_reveal_agreement G s A B
      (single_reveal_agreement_of_multi S A B hagree hs) u).mpr hconn⟩

theorem actualMultiClusterReveal_consistent
    (S : Finset V) (A B : Configuration G)
    (hagree : B ∩ actualMultiClusterReveal G S A = A ∩ actualMultiClusterReveal G S A) :
    actualMultiClusterReveal G S B = actualMultiClusterReveal G S A := by
  ext e
  rw [actualMultiClusterReveal_mem_iff, actualMultiClusterReveal_mem_iff]
  constructor
  · rintro ⟨u, hu, s, hs, hconn⟩
    exact ⟨u, hu, s, hs, (actualConnected_iff_of_reveal_agreement G s A B
      (single_reveal_agreement_of_multi S A B hagree hs) u).mp hconn⟩
  · rintro ⟨u, hu, s, hs, hconn⟩
    exact ⟨u, hu, s, hs, (actualConnected_iff_of_reveal_agreement G s A B
      (single_reveal_agreement_of_multi S A B hagree hs) u).mpr hconn⟩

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
    rcases (by
      simpa [edgeRestriction] using hxy) with ⟨hAdj, hNot⟩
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
      · intro hy
        apply hNot
        rcases hy with ⟨s, hs, hconn⟩
        have hOpen := (coe_mem_openEdges_iff G (actualMultiClusterReveal G S A)
          ⟨s(x,y), G.mem_edgeSet.mpr hAdj⟩).mpr (by
            grind [actualMultiClusterReveal_mem_iff])
        assumption
    apply (SimpleGraph.map_adj (actualMultiClusterComplementEmbedding G S A)
      (G.induce (actualMultiClusterComplementSet G S A)) x y).2
    refine ⟨⟨x, hnotConn.1⟩, ⟨y, hnotConn.2⟩, ?_, rfl, rfl⟩
    assumption
  · intro hxy
    rcases (SimpleGraph.map_adj (actualMultiClusterComplementEmbedding G S A)
      (G.induce (actualMultiClusterComplementSet G S A)) x y).1 hxy with
      ⟨u, w, hAdjInduced, hux, hwy⟩
    have hAdj := SimpleGraph.induce_adj.mp hAdjInduced
    subst x
    subst y
    rw [edgeRestriction, SimpleGraph.deleteEdges_adj]
    refine ⟨hAdj, ?_⟩
    intro hmem
    rcases (actualMultiClusterReveal_mem_iff S A _).mp (by
      apply (coe_mem_openEdges_iff G (actualMultiClusterReveal G S A)
        ⟨s(u,w), G.mem_edgeSet.mpr hAdj⟩).mp
      assumption) with
      ⟨z, hz, s, hs, hconn⟩
    rcases Sym2.mem_iff'.mp hz with hzu | hzw
    · exact u.2 ⟨s, hs, hzu ▸ hconn⟩
    · exact w.2 ⟨s, hs, hzw ▸ hconn⟩

theorem actualMultiClusterComplementGraph_le
    (S : Finset V) (A : Configuration G) :
    (G.induce (actualMultiClusterComplementSet G S A)).map
      (actualMultiClusterComplementEmbedding G S A) ≤ G := by
  rw [← edgeRestriction_actualMultiClusterReveal_eq_induced_complement]
  exact edgeRestriction_le ..

theorem actualMultiClusterReveal_eq_subgraphRemovedEdges
    (S : Finset V) (A : Configuration G) :
    actualMultiClusterReveal G S A =
      subgraphRemovedEdges
        ((G.induce (actualMultiClusterComplementSet G S A)).map
          (actualMultiClusterComplementEmbedding G S A)) G := by
  apply Finset.ext
  intro e
  rw [mem_subgraphRemovedEdges]
  simp [edgeRestriction_edgeSet, ← congrArg SimpleGraph.edgeSet
    (edgeRestriction_actualMultiClusterReveal_eq_induced_complement S A), Set.mem_sdiff, e.property, coe_mem_openEdges_iff]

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
          _)).map
        (embeddedConfigurationRestriction
          (G.induce (actualMultiClusterComplementSet G S A₀)) G
          (actualMultiClusterComplementEmbedding G S A₀)
          (actualMultiClusterComplementGraph_le S A₀)) =
      law (G.induce (actualMultiClusterComplementSet G S A₀)) q
        (isolatedExtensionPullbackBoundary (actualMultiClusterComplementEmbedding G S A₀)
          (frozenBoundary ξ
            (revealRecordConfiguration G (actualMultiClusterReveal G S) A₀).val)) := by
  let C := actualMultiClusterComplementSet G S A₀
  let f := actualMultiClusterComplementEmbedding G S A₀
  let H := (G.induce C).map f
  let R := actualMultiClusterReveal G S A₀
  let K := revealRecordConfiguration G (actualMultiClusterReveal G S) A₀
  have hR : R = subgraphRemovedEdges H G := actualMultiClusterReveal_eq_subgraphRemovedEdges ..
  let K' : RemovedConfiguration G (subgraphRemovedEdges H G) := by
    aesop
  have hconditional := law_filter_frozen_map_embeddedRestriction
    (G.induce C) G f (actualMultiClusterComplementGraph_le ..) q ξ K'
  have hevent : revealRecordEvent G (actualMultiClusterReveal G S) A₀ =
      frozenStateEvent (subgraphRemovedEdges H G) K' := by
    simp [revealRecordEvent_eq_frozenStateEvent G (actualMultiClusterReveal G S) (actualMultiClusterReveal_consistent S) A₀, frozenStateEvent, K', K, R, hR]
  aesop

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-! Revealing complete clusters under a free outer law induces no identifications
between the remaining vertices. This is an actual conditional-law identity. -/

local instance complementFreeEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

lemma no_revealed_open_edge_at_cluster_complement (S : Finset V) (A : Configuration G)
    (u : actualMultiClusterComplementSet G S A) (w : V) :
    ¬ (openGraph G (A ∩ actualMultiClusterReveal G S A)).Adj u.val w := by
  intro hadj
  have hadjA := openGraph_mono Finset.inter_subset_left hadj
  obtain ⟨e,he,hep⟩ := (openGraph_adj G (A ∩ actualMultiClusterReveal G S A) u.val w).mp hadj
  obtain ⟨z,hze,s,hs,hsz⟩ := (actualMultiClusterReveal_mem_iff S A e).mp (Finset.mem_inter.mp he).2
  rw [hep] at hze
  rcases Sym2.mem_iff'.mp hze with hzu | hzw
  · exact u.property ⟨s,hs,hzu ▸ hsz⟩
  · apply u.property
    refine ⟨s,hs,?_⟩
    subst z
    exact hsz.trans hadjA.symm.reachable

/-- The frozen record of complete clusters is free on their genuine complement. -/
theorem actualMultiClusterComplement_frozen_partition_free
    (S : Finset V) (A : Configuration G) :
    (isolatedExtensionPullbackBoundary (actualMultiClusterComplementEmbedding G S A)
      (frozenBoundary (BoundaryCondition.free ∅)
        (revealRecordConfiguration G (actualMultiClusterReveal G S) A).val)).partition =
      (BoundaryCondition.free (∅)).partition := by
  apply Setoid.ext
  intro u v
  change (componentSetoid G (BoundaryCondition.free ∅)
    (A ∩ actualMultiClusterReveal G S A)).r u.val v.val ↔ _
  rw [componentSetoid_free]
  constructor
  · rintro ⟨p⟩
    by_cases hp : p.Nil
    · exact Subtype.ext hp.eq
    · exact (no_revealed_open_edge_at_cluster_complement S A u _ (p.adj_snd hp)).elim
  · simp_all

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
          _)).map
        (embeddedConfigurationRestriction
          (G.induce (actualMultiClusterComplementSet G S A)) G
          (actualMultiClusterComplementEmbedding G S A)
          (actualMultiClusterComplementGraph_le S A)) =
      law (G.induce (actualMultiClusterComplementSet G S A)) q
        (BoundaryCondition.free ∅) := by
  rw [law_filter_actualMultiClusterRecord_map_complement]
  exact law_eq_of_boundary_partition_eq q _ _
    (actualMultiClusterComplement_frozen_partition_free S A)

end

end PottsDiscontinuity.FK

namespace PottsDiscontinuity.TorusExploration

open FK
open scoped Classical

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-! The exact finite record of complete cluster explorations and the events
of distinct prescribed connections determined by it. -/

local instance clusterRecordEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

/-- The revealed edge set together with all its recorded open edges. -/
def clusterRecord (S : Finset V) (A : Configuration G) : Configuration G × Configuration G :=
  (actualMultiClusterReveal G S A,A ∩ actualMultiClusterReveal G S A)

lemma clusterRecord_eq_iff (S : Finset V) (A B : Configuration G) :
    clusterRecord G S B=clusterRecord G S A ↔
      B ∈ revealRecordEvent G (actualMultiClusterReveal G S) A := by
  simp_all [clusterRecord, revealRecordEvent, Set.mem_ofPred_eq]

lemma seed_connection_iff_of_record (S : Finset V) (A B : Configuration G)
    (h : clusterRecord G S B=clusterRecord G S A) {s : V} (hs : s ∈ S) (v : V) :
    ActualConnected G B s v ↔ ActualConnected G A s v := by
  have hsub := actualClusterReveal_subset_multi S A hs
  have hag : B ∩ actualClusterReveal G s A = A ∩ actualClusterReveal G s A := by
    ext e
    have he := Finset.ext_iff.1 ((clusterRecord_eq_iff G S A B).1 h).2 e
    grind
  apply actualConnected_iff_of_reveal_agreement <;> assumption

/-- The first j seeds connect to their targets in pairwise distinct actual
open clusters. The endpoints themselves are fixed original graph vertices. -/
def distinctConnections (x y : ℕ → V) (j : ℕ) : Set (Configuration G) :=
  {A | (∀ i, i < j → ActualConnected G A (x i) (y i)) ∧
    ∀ i, i < j → ∀ k, k < j → i ≠ k → ¬ ActualConnected G A (x i) (x k)}

/-- Seeds exposed before the next exploration step. -/
def prefixSeeds (x : ℕ → V) (j : ℕ) : Finset V := (Finset.range j).image x

lemma distinctConnections_record_measurable (x y : ℕ → V) (j : ℕ)
    (A B : Configuration G)
    (h : clusterRecord G (prefixSeeds x j) B=clusterRecord G (prefixSeeds x j) A) :
    B ∈ distinctConnections G x y j ↔ A ∈ distinctConnections G x y j := by
  have hc (i : ℕ) (hi : i < j) (v : V) :=
    seed_connection_iff_of_record G _ A B h (Finset.mem_image.2 ⟨i,Finset.mem_range.2 hi,rfl⟩) v
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun i hi => (hc i hi _).1 (h₁ i hi),
      fun i hi k hk hik hh => h₂ i hi k hk hik ((hc i hi _).2 hh)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun i hi => (hc i hi _).2 (h₁ i hi),
      fun i hi k hk hik hh => h₂ i hi k hk hik ((hc i hi _).1 hh)⟩

end

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-! The successor event in a distinct-cluster exploration. -/

/-- The next prescribed connection is outside every previously explored seed cluster. -/
def nextDistinctConnection (x y : ℕ → V) (j : ℕ) : Set (Configuration G) :=
  {A | ActualConnected G A (x j) (y j) ∧
    ∀ i, i < j → ¬ ActualConnected G A (x i) (x j)}

omit [Finite V] in
lemma distinctConnections_succ (x y : ℕ → V) (j : ℕ) :
    distinctConnections G x y (j+1) =
      distinctConnections G x y j ∩ nextDistinctConnection G x y j := by
  ext A
  constructor
  · rintro ⟨hc,hd⟩
    exact ⟨⟨fun i hi => hc i (by omega),fun i hi k hk => hd i (by omega) k (by omega)⟩,
      hc j (by omega),fun i hi => hd i (by omega) j (by omega) (by omega)⟩
  · rintro ⟨⟨hc,hd⟩,hn,hdis⟩
    constructor
    · grind
    · intro i hi k hk hik
      by_cases hij : i=j
      · subst i
        intro h
        exact hdis k (by omega) h.symm
      · grind

omit [Finite V] in
lemma nextDistinctConnection_outside (x y : ℕ → V) (j : ℕ) (A : Configuration G)
    (h : A ∈ nextDistinctConnection G x y j) :
    x j ∈ actualMultiClusterComplementSet G (prefixSeeds x j) A ∧
      y j ∈ actualMultiClusterComplementSet G (prefixSeeds x j) A := by
  constructor
  · rintro ⟨s,hs,hc⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hs
    exact h.2 i (Finset.mem_range.1 hi) hc
  · rintro ⟨s,hs,hc⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hs
    exact h.2 i (Finset.mem_range.1 hi) (hc.trans h.1.symm)

end

end PottsDiscontinuity.TorusExploration

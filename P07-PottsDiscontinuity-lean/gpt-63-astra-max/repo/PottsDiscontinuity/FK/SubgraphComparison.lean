module

public import PottsDiscontinuity.FK.IsolatedBoundaryLaw
public import PottsDiscontinuity.FK.RemainingComparison

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/

namespace PottsDiscontinuity.FK.FiniteProbability

open scoped Classical

variable {α β : Type*} [Fintype α] [Fintype β]

/-!
# Real expectations of finite probability mass functions

These are the literal finite weighted sums. The bind identity is used for
actual conditional FK mixtures, without any independence premise.
-/

/-- Real expectation on a finite sample space. -/
def expectation (p : PMF α) (f : α → ℝ) : ℝ := ∑ a, (p a).toReal * f a

theorem sum_mass_toReal (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have hs : ∑ a, p a = 1 := by simpa using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),
    hs, ENNReal.toReal_one]

theorem expectation_const (p : PMF α) (c : ℝ) : expectation p (fun _ => c) = c := by
  rw [expectation, ← Finset.sum_mul, sum_mass_toReal, one_mul]

theorem expectation_nonneg (p : PMF α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ expectation p f :=
  Finset.sum_nonneg (fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf a))

theorem expectation_mono (p : PMF α) (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
    expectation p f ≤ expectation p g :=
  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg)

/-- Conditional expectations are averaged against the actual outer PMF. -/
theorem expectation_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    expectation (p.bind q) f = expectation p (fun a => expectation (q a) f) := by
  unfold expectation
  simp_rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top _)),
    ENNReal.toReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  grind

@[simp] theorem expectation_pure (a : α) (f : α → ℝ) :
    expectation (PMF.pure a) f = f a := by
  simp [expectation, PMF.pure_apply, apply_ite, ite_mul]

/-- Pushforward expectations retain the original random variable exactly. -/
theorem expectation_map (p : PMF α) (g : α → β) (f : β → ℝ) :
    expectation (p.map g) f = expectation p (fun a => f (g a)) := by
  simp [PMF.map, expectation_bind, expectation_pure]

/-- Any proved lower bound for every genuine conditional law bounds the mixture. -/
theorem le_expectation_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ)
    (c : ℝ) (h : ∀ a, c ≤ expectation (q a) f) : c ≤ expectation (p.bind q) f := by
  rw [expectation_bind, ← expectation_const p c]
  apply expectation_mono <;> assumption

/-- A proved upper bound for every genuine conditional law bounds the mixture. -/
theorem expectation_bind_le (p : PMF α) (q : α → PMF β) (f : β → ℝ)
    (c : ℝ) (h : ∀ a, expectation (q a) f ≤ c) : expectation (p.bind q) f ≤ c := by
  rw [expectation_bind, ← expectation_const p c]
  apply expectation_mono <;> assumption

end PottsDiscontinuity.FK.FiniteProbability

namespace PottsDiscontinuity.FK

open FiniteProbability
open scoped Classical

section

variable {V : Type*} {G : SimpleGraph V}

/-!
# Wiring induced by a frozen subset of original edges

The induced partition is exactly original wiring joined with connectivity in
the actually open frozen edges. It is a partition on all original vertices;
its support is allowed to be the whole vertex carrier. This does not add any
actual open paths to the remaining-edge configuration. The component relation
and full FK weights agree with the original model after the frozen edges are
restored. Conditional normalization is proved separately.
-/

/-- Identifications induced by the original boundary and the frozen open edges. -/
def frozenBoundary (ξ : BoundaryCondition V) (H : Configuration G) : BoundaryCondition V where
  boundary := Set.univ
  partition := componentSetoid G ξ H
  supported := fun _ => Or.inr ⟨Set.mem_univ _, Set.mem_univ _⟩

section
variable [DecidableEq G.edgeSet]

/-- Exactly the same components result from retaining the frozen edges or
incorporating their actual connections into the partition. -/
theorem componentSetoid_union_frozen (ξ : BoundaryCondition V) (A H : Configuration G) :
    componentSetoid G ξ (A ∪ H) = componentSetoid G (frozenBoundary ξ H) A := by
  apply le_antisymm
  · apply componentSetoid_le
    · apply reachableSetoid_le_of_adj
      intro x y hxy
      rw [openGraph_adj] at hxy
      rcases hxy with ⟨e, he, hexy⟩
      rcases Finset.mem_union.mp he with he | he
      · apply actualConnected_component
        apply actualConnected_of_adj
        rw [openGraph_adj]
        solve_by_elim
      · apply boundary_component
        apply actualConnected_component
        apply actualConnected_of_adj
        rw [openGraph_adj]
        solve_by_elim
    · intro x y hxy
      aesop (add safe apply boundary_component)
  · apply componentSetoid_le
    · intro x y hxy
      exact actualConnected_component G ξ (A ∪ H)
        (actualConnected_mono Finset.subset_union_left hxy)
    · exact componentSetoid_mono ξ Finset.subset_union_right

theorem componentCount_union_frozen [Finite V] (ξ : BoundaryCondition V)
    (A H : Configuration G) :
    componentCount G ξ (A ∪ H) = componentCount G (frozenBoundary ξ H) A := by
  rw [componentCount, componentCount, componentSetoid_union_frozen]

/-- No prewiring assumption on R is needed: freezing its state induces the
correct actual partition. Every original vertex remains in the component count. -/
theorem weight_union_frozen_factorization [Finite V] (q : Parameters)
    (ξ : BoundaryCondition V) (R : Configuration G)
    (A : RemainingConfiguration G R) (H : RemovedConfiguration G R) :
    weight G q ξ (A.val ∪ H.val) =
      remainingWeight G q (frozenBoundary ξ H.val) R A * removedWeight G q R H := by
  rw [weight, remainingWeight, removedWeight,
    Finset.card_union_of_disjoint (remaining_disjoint_removed G R A H),
    componentCount_union_frozen,
    closed_edge_count_split, pow_add, pow_add]
  ring

end

open scoped BigOperators

variable [Finite V]

local instance domainMarkovEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _
local instance domainMarkovRemainingFintype (R : Configuration G) : Fintype (RemainingConfiguration G R) := Fintype.ofFinite _

/-- The exact normalized probability of a remaining configuration in the fiber
where every edge of R has the specified state H. The denominator sums every
configuration in that fiber, not only single-edge marginals. -/
theorem configurationProbability_frozen_fiber_ratio (q : Parameters)
    (ξ : BoundaryCondition V) (R : Configuration G)
    (H : RemovedConfiguration G R) (A : RemainingConfiguration G R) :
    configurationProbability G q ξ (A.val ∪ H.val) /
      (∑ B : RemainingConfiguration G R, configurationProbability G q ξ (B.val ∪ H.val)) =
    remainingWeight G q (frozenBoundary ξ H.val) R A /
      remainingPartitionFunction G q (frozenBoundary ξ H.val) R := by
  simp_rw [configurationProbability, weight_union_frozen_factorization]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  change (_ * removedWeight G q R H / partitionFunction G q ξ) /
    (remainingPartitionFunction G q (frozenBoundary ξ H.val) R *
      removedWeight G q R H / partitionFunction G q ξ) = _
  field_simp [(partitionFunction_pos G q ξ).ne',
    (remainingPartitionFunction_pos G q (frozenBoundary ξ H.val) R).ne',
    (removedWeight_pos G q R H).ne']

/-- A PMF obtained by normalizing the original probabilities on the exact frozen
configuration fiber. No Markov property is placed in this definition. -/
def frozenFiberLaw (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (H : RemovedConfiguration G R) :
    PMF (RemainingConfiguration G R) :=
  FiniteProbability.pmf (fun A => configurationProbability G q ξ (A.val ∪ H.val))
    (fun A => configurationProbability_pos G q ξ (A.val ∪ H.val))

/-- The entire normalized fiber law is the remaining-edge FK law with the
partition induced by the actual frozen open paths and original boundary wiring. -/
theorem frozenFiberLaw_eq_remainingLaw (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (H : RemovedConfiguration G R) :
    frozenFiberLaw q ξ R H = remainingLaw G q (frozenBoundary ξ H.val) R := by
  ext A
  change ENNReal.ofReal (_ / ∑ B : RemainingConfiguration G R, configurationProbability G q ξ (B.val ∪ H.val)) = _; rw [configurationProbability_frozen_fiber_ratio]; rfl

/-- The actual event fixing every sampled edge of R, both its open and closed states. -/
def frozenStateEvent (R : Configuration G) (H : RemovedConfiguration G R) :
    Set (Configuration G) := {C | C ∩ R = H.val}

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-!
# Exact decomposition over frozen edge states

The marginal of the original frozen edges and the induced conditional FK law
reconstruct the whole remaining-edge marginal. No independence of frozen and
remaining edges is asserted: the induced boundary partition depends on the
actually sampled frozen configuration.
-/

local instance disintegrationEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance disintegrationEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _
local instance disintegrationRemainingFintype (R : Configuration G) : Fintype (RemainingConfiguration G R) := Fintype.ofFinite _
local instance disintegrationRemovedFintype (R : Configuration G) : Fintype (RemovedConfiguration G R) := Fintype.ofFinite _

/-- The actual marginal of all original edges in the frozen set. -/
def frozenMarginalLaw (q : Parameters) (ξ : BoundaryCondition V) (R : Configuration G) :
    PMF (RemovedConfiguration G R) :=
  (law G q ξ).map (fun C => (configurationSplitEquiv G R C).2)

theorem frozenMarginalLaw_apply (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (H : RemovedConfiguration G R) :
    frozenMarginalLaw q ξ R H =
      ∑ A : RemainingConfiguration G R, law G q ξ (A.val ∪ H.val) := by
  have hsplit (B : RemainingConfiguration G R) (K : RemovedConfiguration G R) :
      configurationSplitEquiv G R (B.val ∪ K.val) = (B,K) :=
    (configurationSplitEquiv G R).apply_symm_apply (B,K)
  rw [frozenMarginalLaw, PMF.map_apply, tsum_fintype,
    ← (configurationSplitEquiv G R).symm.sum_comp, Fintype.sum_prod_type]
  simp [hsplit]

/-- The probability of the full configuration is its frozen-state marginal
times the exact induced conditional probability of all remaining edges. -/
theorem law_restore_eq_conditional_mul_marginal (q : Parameters)
    (ξ : BoundaryCondition V) (R : Configuration G)
    (H : RemovedConfiguration G R) (A : RemainingConfiguration G R) :
    law G q ξ (A.val ∪ H.val) =
      remainingLaw G q (frozenBoundary ξ H.val) R A * frozenMarginalLaw q ξ R H := by
  rw [frozenMarginalLaw_apply]
  simp [law_apply, remainingLaw, FiniteProbability.pmf_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun B _ => (configurationProbability_pos G q ξ (B.val ∪ H.val)).le)]
  change ENNReal.ofReal _ = ENNReal.ofReal (remainingWeight G q (frozenBoundary ξ H.val) R A /
    remainingPartitionFunction G q (frozenBoundary ξ H.val) R) * _
  rw [← ENNReal.ofReal_mul (div_pos (remainingWeight_pos G q (frozenBoundary ξ H.val) R A)
    (remainingPartitionFunction_pos G q (frozenBoundary ξ H.val) R)).le]
  exact congrArg ENNReal.ofReal
    ((div_eq_iff (Finset.sum_pos (fun B _ => configurationProbability_pos G q ξ (B.val ∪ H.val))
        Finset.univ_nonempty).ne').mp (configurationProbability_frozen_fiber_ratio q ξ R H A))

/-- The entire remaining-edge marginal is a mixture of the actual induced FK
laws, weighted by the true joint marginal of all frozen edges. -/
theorem law_map_remaining_eq_bind_frozen (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) :
    (law G q ξ).map (fun C => (configurationSplitEquiv G R C).1) =
      (frozenMarginalLaw q ξ R).bind (fun H =>
        remainingLaw G q (frozenBoundary ξ H.val) R) := by
  ext A
  have hsplit (B : RemainingConfiguration G R) (K : RemovedConfiguration G R) :
      configurationSplitEquiv G R (B.val ∪ K.val) = (B,K) :=
    (configurationSplitEquiv G R).apply_symm_apply (B,K)
  rw [PMF.map_apply, tsum_fintype, ← (configurationSplitEquiv G R).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [configurationSplitEquiv_symm_apply, hsplit, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [PMF.bind_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro H hH
  rw [law_restore_eq_conditional_mul_marginal, mul_comm]

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-!
# Comparison of the original FK marginal with a graph with edges deleted

Conditioning on the deleted edges induces a coarser partition than the original
one. The proved conditional law and wiring comparison give the stochastic
comparison after averaging over the actual frozen marginal. All original
vertices are retained here. Passing between different box vertex carriers is
a separate obligation, not an assumption in these theorems.
-/

local instance volumeComparisonEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance volumeComparisonEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _
local instance volumeComparisonRemainingFintype (R : Configuration G) :
    Fintype (RemainingConfiguration G R) := Fintype.ofFinite _
local instance volumeComparisonFrozenFintype (R : Configuration G) :
    Fintype (RemovedConfiguration G R) := Fintype.ofFinite _

omit [Finite V] in
/-- The frozen open paths only add identifications to the original partition. -/
theorem boundary_le_frozenBoundary (ξ : BoundaryCondition V) (H : Configuration G) :
    ξ.partition ≤ (frozenBoundary ξ H).partition := le_sup_right

/-- Deleting edges while keeping the original partition decreases every
nonnegative increasing observable of the edges that remain. -/
theorem remainingLaw_le_original_marginal (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (f : RemainingConfiguration G R → ℝ)
    (hf0 : ∀ A, 0 ≤ f A) (hf : Monotone f) :
    expectation (remainingLaw G q ξ R) f ≤
      expectation ((law G q ξ).map (fun C => (configurationSplitEquiv G R C).1)) f := by
  rw [law_map_remaining_eq_bind_frozen]
  apply le_expectation_bind
  intro H
  exact remainingLaw_boundary_comparison G q ξ (frozenBoundary ξ H.val)
    (boundary_le_frozenBoundary ξ H.val) R f hf0 hf

/-- The comparison expressed directly as an observable of the full original
configuration, without replacing the genuine marginal by a new model. -/
theorem remainingLaw_le_original_expectation (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (f : RemainingConfiguration G R → ℝ)
    (hf0 : ∀ A, 0 ≤ f A) (hf : Monotone f) :
    expectation (remainingLaw G q ξ R) f ≤
      expectation (law G q ξ) (fun C => f (configurationSplitEquiv G R C).1) := by
  simpa [expectation_map] using remainingLaw_le_original_marginal q ξ R f hf0 hf

end

section

/-!
# Free FK comparison under actual finite graph inclusions

Configurations are transported along injective maps of original unordered edges.
Restriction retains exactly the sampled states of the smaller graph. The proof
uses the complete conditional FK mixture, and counts added isolated vertices
before cancelling their common weight factor.
-/

section SameVertices

variable {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H)

/-- Inclusion of the original unordered edges of a same-vertex subgraph. -/
def subgraphEdgeEmbedding : G.edgeSet ↪ H.edgeSet where
  toFun e := ⟨e.val, SimpleGraph.edgeSet_mono hGH e.property⟩
  inj' := by
    intro a b h
    exact Subtype.ext (congrArg (fun e : H.edgeSet => e.val) h)

/-- Embed a configuration by leaving every additional edge closed. -/
def subgraphConfigurationEmbedding : Configuration G ↪ Configuration H where
  toFun A := A.map (subgraphEdgeEmbedding hGH)
  inj' := Finset.map_injective _

/-- Restrict a full configuration to exactly the original subgraph edges. -/
def subgraphConfigurationRestriction (A : Configuration H) : Configuration G :=
  A.preimage (subgraphEdgeEmbedding hGH) (subgraphEdgeEmbedding hGH).injective.injOn

@[simp] theorem mem_subgraphConfigurationRestriction (A : Configuration H) (e : G.edgeSet) :
    e ∈ subgraphConfigurationRestriction hGH A ↔ subgraphEdgeEmbedding hGH e ∈ A :=
  Finset.mem_preimage

@[simp] theorem subgraphConfigurationRestriction_embedding (A : Configuration G) :
    subgraphConfigurationRestriction hGH (subgraphConfigurationEmbedding hGH A) = A :=
  Finset.preimage_map _ _

theorem subgraphConfigurationRestriction_monotone : Monotone (subgraphConfigurationRestriction hGH) :=
  Finset.monotone_preimage (subgraphEdgeEmbedding hGH).injective

/-- The open graph keeps the same vertices and exactly the same selected edges. -/
theorem openGraph_subgraphConfigurationEmbedding (A : Configuration G) :
    openGraph H (subgraphConfigurationEmbedding hGH A) = openGraph G A := by
  change SimpleGraph.fromEdgeSet (Subtype.val '' (↑(A.map (subgraphEdgeEmbedding hGH)) : Set H.edgeSet)) = _; simp [Finset.coe_map, Set.image_image]; rfl

variable [Finite V]

attribute [local instance] edgeFintype remainingFintype
local instance subgraphComparisonLargeEdgeDecidableEq : DecidableEq H.edgeSet := Classical.decEq _

/-- All large-graph edges absent from the actual subgraph. -/
def subgraphRemovedEdges (G H : SimpleGraph V) : Configuration H := 
  Finset.univ.filter (fun e => e.val ∉ G.edgeSet)

@[simp] theorem mem_subgraphRemovedEdges (e : H.edgeSet) :
    e ∈ subgraphRemovedEdges G H ↔ e.val ∉ G.edgeSet := by
  simp [subgraphRemovedEdges]

include hGH in
/-- Deleting that full complement recovers the actual subgraph on the same vertices. -/
theorem edgeRestriction_subgraphRemovedEdges :
    edgeRestriction H (subgraphRemovedEdges G H) = G := by
  apply SimpleGraph.edgeSet_injective
  rw [edgeRestriction_edgeSet]
  ext e
  constructor
  · rintro ⟨heH, heR⟩
    by_contra heG
    exact heR ⟨⟨e, heH⟩, (mem_subgraphRemovedEdges _).mpr heG, rfl⟩
  · intro heG
    refine ⟨SimpleGraph.edgeSet_mono hGH heG, ?_⟩
    rintro ⟨e, heR, rfl⟩
    simp_all

/-- Configurations of a subgraph are all and only the remaining-edge configurations. -/
def subgraphRemainingConfigurationEquiv :
    Configuration G ≃ RemainingConfiguration H (subgraphRemovedEdges G H) where
  toFun A := ⟨subgraphConfigurationEmbedding hGH A, by
    apply Finset.disjoint_left.mpr
    intro e he heR
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    exact (mem_subgraphRemovedEdges _).mp heR a.property⟩
  invFun A := subgraphConfigurationRestriction hGH A.val
  left_inv := subgraphConfigurationRestriction_embedding hGH
  right_inv A := by
    apply Subtype.ext
    apply Finset.ext
    intro e
    constructor
    · intro he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
      exact (mem_subgraphConfigurationRestriction hGH A.val a).mp ha
    · intro he
      exact Finset.mem_map.mpr ⟨⟨e.val, by
        by_contra hn
        exact Finset.disjoint_left.mp A.property he ((mem_subgraphRemovedEdges e).mpr hn)⟩, Finset.mem_preimage.mpr he, rfl⟩

@[simp] theorem subgraphRemainingConfigurationEquiv_val (A : Configuration G) :
    (subgraphRemainingConfigurationEquiv hGH A).val = subgraphConfigurationEmbedding hGH A := rfl

/-- The actual open-edge inclusion order is preserved in both directions. -/
def subgraphRemainingConfigurationOrderIso :
    Configuration G ≃o RemainingConfiguration H (subgraphRemovedEdges G H) where
  toEquiv := subgraphRemainingConfigurationEquiv hGH
  map_rel_iff' := Finset.map_subset_map

/-- Restricting before or after discarding the complement keeps the same edge states. -/
theorem subgraphRemainingConfigurationEquiv_symm_split (A : Configuration H) :
    (subgraphRemainingConfigurationEquiv hGH).symm
        (configurationSplitEquiv H (subgraphRemovedEdges G H) A).1 =
      subgraphConfigurationRestriction hGH A := by
  apply Finset.ext
  intro e
  change e ∈ subgraphConfigurationRestriction hGH (A \ subgraphRemovedEdges G H) ↔ _
  simp; exact fun _ => e.property

include hGH in
/-- Counts of sampled edges agree exactly, including the closed-edge exponent. -/
theorem subgraph_edge_card : Nat.card H.edgeSet - (subgraphRemovedEdges G H).card =
    Nat.card G.edgeSet := by
  rw [← edgeRestriction_card, edgeRestriction_subgraphRemovedEdges hGH]

/-- The reduced weight is the ordinary FK weight on the genuine subgraph. -/
theorem remainingWeight_subgraph (q : Parameters) (ξ : BoundaryCondition V)
    (A : Configuration G) :
    remainingWeight H q ξ (subgraphRemovedEdges G H) (subgraphRemainingConfigurationEquiv hGH A) =
      weight G q ξ A := by
  have hc : componentCount H ξ (subgraphConfigurationEmbedding hGH A) = componentCount G ξ A := by
    simp [componentCount, componentSetoid, openGraph_subgraphConfigurationEmbedding]
  rw [remainingWeight, subgraphRemainingConfigurationEquiv_val, weight, subgraph_edge_card hGH, hc]
  change _ ^ (A.map _).card * _ ^ (_ - (A.map _).card) * _ = _
  rw [Finset.card_map]

/-- Exact whole-law transport from the actual subgraph to the remaining-edge model. -/
theorem law_subgraphRemaining_map (q : Parameters) (ξ : BoundaryCondition V) :
    (law G q ξ).map (subgraphRemainingConfigurationEquiv hGH) =
      remainingLaw H q ξ (subgraphRemovedEdges G H) := by
  unfold law remainingLaw
  apply pmf_map_equiv_of_weight_eq
  intro A
  exact (remainingWeight_subgraph hGH q ξ A).symm

/-- Adding graph edges increases every nonnegative increasing observable of the
original edges, with the same actual vertex carrier and boundary partition. -/
theorem subgraph_expectation_le (q : Parameters) (ξ : BoundaryCondition V)
    (F : Configuration G → ℝ) (hF0 : ∀ A, 0 ≤ F A) (hF : Monotone F) :
    expectation (law G q ξ) F ≤
      expectation (law H q ξ) (fun A => F (subgraphConfigurationRestriction hGH A)) := by
  have h := remainingLaw_le_original_expectation q ξ (subgraphRemovedEdges G H)
    (fun A => F ((subgraphRemainingConfigurationEquiv hGH).symm A))
    (fun A => hF0 _) (hF.comp (subgraphRemainingConfigurationOrderIso hGH).symm.monotone)
  rw [← law_subgraphRemaining_map hGH, expectation_map] at h
  simpa [subgraphRemainingConfigurationEquiv_symm_split] using h

end SameVertices

section EmbeddedVertices

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
  (f : V ↪ W) (hGH : G.map f ≤ H)

/-- The original unordered edge, with its endpoints mapped into the larger graph. -/
def embeddedEdgeEmbedding : G.edgeSet ↪ H.edgeSet :=
  (isolatedExtensionEdgeEquiv G f).toEmbedding.trans (subgraphEdgeEmbedding hGH)

@[simp] theorem embeddedEdgeEmbedding_coe (e : G.edgeSet) :
    (embeddedEdgeEmbedding G H f hGH e).val = f.sym2Map e.val := rfl

/-- Leave every edge outside the embedded original graph closed. -/
def embeddedConfigurationEmbedding : Configuration G ↪ Configuration H :=
  (isolatedExtensionConfigurationEquiv G f).toEmbedding.trans (subgraphConfigurationEmbedding hGH)

/-- Read exactly the states of the original embedded edges of the larger configuration. -/
def embeddedConfigurationRestriction (A : Configuration H) : Configuration G :=
  (isolatedExtensionConfigurationEquiv G f).symm (subgraphConfigurationRestriction hGH A)

/-- The configuration embedding is the literal finite image along original edges. -/
theorem embeddedConfigurationEmbedding_eq_map (A : Configuration G) :
    embeddedConfigurationEmbedding G H f hGH A = A.map (embeddedEdgeEmbedding G H f hGH) := Finset.map_map ..

/-- Restriction reads exactly the large-graph state of each embedded original edge. -/
@[simp] theorem mem_embeddedConfigurationRestriction (A : Configuration H) (e : G.edgeSet) :
    e ∈ embeddedConfigurationRestriction G H f hGH A ↔ embeddedEdgeEmbedding G H f hGH e ∈ A := by
  simp [embeddedConfigurationRestriction, isolatedExtensionConfigurationEquiv,
    Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
    Equiv.symm_symm, mem_subgraphConfigurationRestriction]
  rfl

/-- Reading original edges and extending by closed edges is contained in the
actual full configuration, including when the two vertex carriers differ. -/
theorem embeddedConfigurationEmbedding_restriction_subset (A : Configuration H) :
    embeddedConfigurationEmbedding G H f hGH (embeddedConfigurationRestriction G H f hGH A) ⊆ A := by
  rw [embeddedConfigurationEmbedding_eq_map]
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
  simp_all

theorem embeddedConfigurationRestriction_monotone : Monotone (embeddedConfigurationRestriction G H f hGH) :=
  (isolatedExtensionConfigurationOrderIso G f).symm.monotone.comp
    (subgraphConfigurationRestriction_monotone hGH)

variable [Finite V] [Finite W]

local instance subgraphComparisonEmbeddedLargeEdgeFintype : Fintype H.edgeSet := Fintype.ofFinite _

/-- The genuine larger free FK law dominates the smaller free law on every
nonnegative increasing observable of the actual embedded original edges.
Only graph inclusion is assumed; added vertices, isolated vertices and all
configuration normalizations are handled by the proved transport theorems. -/
theorem embedded_free_expectation_le (q : Parameters) (B : Set V) (C : Set W)
    (F : Configuration G → ℝ) (hF0 : ∀ A, 0 ≤ F A) (hF : Monotone F) :
    expectation (law G q (BoundaryCondition.free B)) F ≤
      expectation (law H q (BoundaryCondition.free C))
        (fun A => F (embeddedConfigurationRestriction G H f hGH A)) := by
  have h := subgraph_expectation_le hGH q (BoundaryCondition.free C)
    (fun A => F ((isolatedExtensionConfigurationEquiv G f).symm A))
    (fun A => hF0 _) (hF.comp (isolatedExtensionConfigurationOrderIso G f).symm.monotone)
  rw [← law_isolatedExtension_map, expectation_map] at h
  simpa only [Equiv.symm_apply_apply, embeddedConfigurationRestriction] using h

/-- The same statement for the actual marginal PMF on the smaller edge carrier. -/
theorem embedded_free_marginal_comparison (q : Parameters) (B : Set V) (C : Set W)
    (F : Configuration G → ℝ) (hF0 : ∀ A, 0 ≤ F A) (hF : Monotone F) :
    expectation (law G q (BoundaryCondition.free B)) F ≤
      expectation ((law H q (BoundaryCondition.free C)).map
        (embeddedConfigurationRestriction G H f hGH)) F := by
  rw [expectation_map]
  apply embedded_free_expectation_le <;> assumption

end EmbeddedVertices

end

end PottsDiscontinuity.FK

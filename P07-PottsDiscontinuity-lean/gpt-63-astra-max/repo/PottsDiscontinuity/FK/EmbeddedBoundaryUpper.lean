module

public import PottsDiscontinuity.FK.SubgraphComparison

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/

namespace PottsDiscontinuity.FK

open scoped Classical

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-!
# The spatial Markov identity as actual PMF conditioning

The existing finite FK law is filtered on the event fixing every edge in R.
Its remaining-edge marginal is proved equal to the FK law with the induced
frozen-edge partition, using a full configuration-fiber calculation.
-/

local instance conditionalLawEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance conditionalLawEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _
local instance conditionalLawRemainingFintype (R : Configuration G) : Fintype (RemainingConfiguration G R) := Fintype.ofFinite _
local instance conditionalLawRemovedFintype (R : Configuration G) : Fintype (RemovedConfiguration G R) := Fintype.ofFinite _

omit [Finite V] in
private theorem restored_mem_frozen_iff (R : Configuration G)
    (H B : RemovedConfiguration G R) (A : RemainingConfiguration G R) :
    A.val ∪ B.val ∈ frozenStateEvent R H ↔ B = H := by
  change (A.val ∪ B.val) ∩ R = H.val ↔ _
  rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp A.property,
    Finset.empty_union, Finset.inter_eq_left.mpr B.property]
  exact Subtype.val_injective.eq_iff

/-- Every frozen configuration event has positive FK probability, since the
corresponding original configuration with no remaining open edges has positive mass. -/
theorem frozenStateEvent_support (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (H : RemovedConfiguration G R) :
    ∃ C ∈ frozenStateEvent R H, C ∈ (law G q ξ).support := by
  refine ⟨H.val, ?_, ?_⟩
  · exact Finset.inter_eq_left.mpr H.property
  · exact (law_pos G q ξ H.val).ne'

private theorem frozen_event_mass_sum (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (H : RemovedConfiguration G R) :
    ∑' C, (frozenStateEvent R H).indicator (law G q ξ) C =
      ∑ A : RemainingConfiguration G R, law G q ξ (A.val ∪ H.val) := by
  rw [tsum_fintype, ← (configurationSplitEquiv G R).symm.sum_comp]
  simp [Fintype.sum_prod_type, configurationSplitEquiv_symm_apply, Set.indicator_apply, restored_mem_frozen_iff]

/-- Conditioning the full original law and retaining all remaining edges gives
the exact joint distribution, not just single-edge conditional marginals. -/
theorem law_filter_frozen_map_remaining (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (H : RemovedConfiguration G R) :
    ((law G q ξ).filter (frozenStateEvent R H) (frozenStateEvent_support q ξ R H)).map
        (fun C => (configurationSplitEquiv G R C).1) =
      remainingLaw G q (frozenBoundary ξ H.val) R := by
  rw [← frozenFiberLaw_eq_remainingLaw]
  ext A
  rw [PMF.map_apply, tsum_fintype, ← (configurationSplitEquiv G R).symm.sum_comp,
    Fintype.sum_prod_type]
  have hsplit (B : RemainingConfiguration G R) (K : RemovedConfiguration G R) :
      configurationSplitEquiv G R (B.val ∪ K.val) = (B,K) :=
    (configurationSplitEquiv G R).apply_symm_apply (B,K)
  simp_rw [PMF.filter_apply]
  rw [frozen_event_mass_sum]
  simp only [configurationSplitEquiv_symm_apply, hsplit,
    Set.indicator_apply, restored_mem_frozen_iff, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [frozenFiberLaw, FiniteProbability.pmf_apply]
  simp [law_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun B _ => (configurationProbability_pos G q ξ (B.val ∪ H.val)).le),
    FiniteProbability.partition, ENNReal.ofReal_div_of_pos
    (Finset.sum_pos (fun B _ => configurationProbability_pos G q ξ (B.val ∪ H.val))
        Finset.univ_nonempty)]
  rfl

end

section

variable {V W : Type*} [Finite V] [Finite W]
  (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
  (hGH : G.map f ≤ H)

local instance conditionalEmbeddedLawLargeEdgeDecidableEq : DecidableEq H.edgeSet := Classical.decEq _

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
  let R := subgraphRemovedEdges (G.map f) H
  let B := frozenBoundary ξ K.val
  let E := subgraphRemainingConfigurationEquiv hGH
  let split :=
    fun C => (configurationSplitEquiv H R C).1
  let Q :=
    (law H q ξ).filter (frozenStateEvent R K) (frozenStateEvent_support q ξ R K)
  have hfrozen := law_filter_frozen_map_remaining q ξ R K
  have hsub := law_subgraphRemaining_map hGH q B
  have hremove : Q.map (fun C => E.symm (split C)) = law (G.map f) q B := by
    calc
      _ = PMF.map (E.symm ∘ split) Q := rfl
      _ = PMF.map E.symm (PMF.map split Q) := by rw [PMF.map_comp]
      _ = PMF.map E.symm (PMF.map E (law (G.map f) q B)) :=
        congrArg (PMF.map E.symm) (hfrozen.trans hsub.symm)
      _ = _ := by
        rw [PMF.map_comp]
        simpa using PMF.map_id (law (G.map f) q B)
  have hback : PMF.map (isolatedExtensionConfigurationEquiv G f).symm
      (law (G.map f) q B) = law G q (isolatedExtensionPullbackBoundary f B) := by
    have h := congrArg
      (fun μ : PMF (Configuration (G.map f)) =>
        PMF.map (isolatedExtensionConfigurationEquiv G f).symm μ)
      (law_isolatedExtension_map_boundary_pullback G f q B)
    simpa [PMF.map_comp, PMF.map_id] using h.symm
  have hinner : Q.map (fun C =>
      (isolatedExtensionConfigurationEquiv G f).symm (E.symm (split C))) =
      law G q (isolatedExtensionPullbackBoundary f B) := by
    calc
      _ =
        PMF.map ((isolatedExtensionConfigurationEquiv G f).symm ∘
          (fun C => E.symm (split C))) Q := rfl
      _ = PMF.map (isolatedExtensionConfigurationEquiv G f).symm
          (PMF.map (fun C => E.symm (split C)) Q) := by rw [PMF.map_comp]
      _ = PMF.map (isolatedExtensionConfigurationEquiv G f).symm
          (law (G.map f) q B) := congrArg _ hremove
      _ = _ := hback
  have hfun : (fun C =>
      (isolatedExtensionConfigurationEquiv G f).symm (E.symm (split C))) =
      embeddedConfigurationRestriction G H f hGH := by
    funext C
    rw [subgraphRemainingConfigurationEquiv_symm_split]; rfl
  simpa [hfun] using hinner

end

section

variable {V W : Type*} [Finite V] [Finite W]
  (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
  (hGH : G.map f ≤ H)

local instance outerConfigurationMeasurableSpace :
    MeasurableSpace (Configuration H) := ⊤

/-- For an exact outside-edge state, the actual filtered outer FK law restricted
to the embedded inner graph is bounded above by any boundary law that dominates
the induced frozen boundary. -/
theorem filteredConditionalEmbeddedEvent_measure_le_boundary
    (q : Parameters) (ξ : BoundaryCondition W)
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H))
    (η : BoundaryCondition V)
    (hpart :
      (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)).partition ≤
        η.partition)
    (S : Set (Configuration G)) (hS : IsUpperSet S) :
    (PMF.toMeasure (((law H q ξ).filter
      (frozenStateEvent (subgraphRemovedEdges (G.map f) H) K)
      (frozenStateEvent_support q ξ (subgraphRemovedEdges (G.map f) H) K)).map
        (embeddedConfigurationRestriction G H f hGH)) S).toReal ≤
      (measure G q η S).toReal := by
  have hconditional := law_filter_frozen_map_embeddedRestriction
    G H f hGH q ξ K
  have hmeasure :
      (PMF.toMeasure (((law H q ξ).filter
        (frozenStateEvent (subgraphRemovedEdges (G.map f) H) K)
        (frozenStateEvent_support q ξ (subgraphRemovedEdges (G.map f) H) K)).map
          (embeddedConfigurationRestriction G H f hGH)) S).toReal =
        (measure G q
          (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)) S).toReal := by
    simp_all [measure]
  rw [hmeasure]
  apply measure_boundary_comparison <;> assumption

end

section

variable {V W : Type*} [Finite V] [Finite W]
  (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
  (hGH : G.map f ≤ H)

local instance embeddedMarginalOuterEdgeDecidableEq : DecidableEq H.edgeSet := Classical.decEq _

omit [Finite V] in
private theorem embeddedConfigurationRestriction_union_subgraphRemoved
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H))
    (A : Configuration H) :
    embeddedConfigurationRestriction G H f hGH (A ∪ K.val) =
      embeddedConfigurationRestriction G H f hGH A := by
  have hnot (e : G.edgeSet) : embeddedEdgeEmbedding G H f hGH e ∉ K.val := by
    intro heK
    exact ((mem_subgraphRemovedEdges (embeddedEdgeEmbedding G H f hGH e)).mp (K.property heK))
      ((isolatedExtensionEdgeEquiv G f e).property)
  apply Finset.ext
  simp [*]

private theorem remainingLaw_map_embeddedRestriction
    (q : Parameters) (B : BoundaryCondition W)
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H)) :
    (remainingLaw H q (frozenBoundary B K.val)
      (subgraphRemovedEdges (G.map f) H)).map
        (fun C => embeddedConfigurationRestriction G H f hGH
          (C.val ∪ K.val)) =
      law G q (isolatedExtensionPullbackBoundary f (frozenBoundary B K.val)) := by
  let R := subgraphRemovedEdges (G.map f) H
  let E : Configuration (G.map f) ≃ RemainingConfiguration H R :=
    subgraphRemainingConfigurationEquiv hGH
  let I := isolatedExtensionConfigurationEquiv G f
  have hsub : (law (G.map f) q (frozenBoundary B K.val)).map E =
      remainingLaw H q (frozenBoundary B K.val) R := law_subgraphRemaining_map ..
  have hrem :
      (remainingLaw H q (frozenBoundary B K.val) R).map E.symm =
        law (G.map f) q (frozenBoundary B K.val) := by
    calc
      _ = ((law (G.map f) q (frozenBoundary B K.val)).map E).map E.symm := by simp_all
      _ = _ := by
        simp [PMF.map_comp, PMF.map_id]
  have hiso : (law G q (isolatedExtensionPullbackBoundary f
      (frozenBoundary B K.val))).map I =
        law (G.map f) q (frozenBoundary B K.val) := law_isolatedExtension_map_boundary_pullback ..
  have hback : (law (G.map f) q (frozenBoundary B K.val)).map I.symm =
      law G q (isolatedExtensionPullbackBoundary f (frozenBoundary B K.val)) := by
    calc
      _ = ((law G q (isolatedExtensionPullbackBoundary f
          (frozenBoundary B K.val))).map I).map I.symm := by simp_all
      _ = _ := by
        simp [PMF.map_comp, PMF.map_id]
  have hfun : (fun C : RemainingConfiguration H R => I.symm (E.symm C)) =
      (fun C => embeddedConfigurationRestriction G H f hGH (C.val ∪ K.val)) := by
    funext C
    rw [embeddedConfigurationRestriction_union_subgraphRemoved]; rfl
  calc
    (remainingLaw H q (frozenBoundary B K.val) R).map
        (fun C => embeddedConfigurationRestriction G H f hGH (C.val ∪ K.val)) =
      (remainingLaw H q (frozenBoundary B K.val) R).map
        (fun C => I.symm (E.symm C)) := by simp_all
    _ = ((remainingLaw H q (frozenBoundary B K.val) R).map E.symm).map I.symm := by
      calc
        _ = (remainingLaw H q (frozenBoundary B K.val) R).map
            (I.symm ∘ E.symm) := rfl
        _ = _ := by rw [PMF.map_comp]
    _ = _ := by
      simp_all

/-- The true outer FK law, restricted to the embedded graph, is the mixture of
the exact inner FK laws induced by each actual removed-edge state. -/
theorem law_embeddedConfigurationRestriction_eq_bind_frozenMarginal
    (q : Parameters) (ξ : BoundaryCondition W) :
    (law H q ξ).map (embeddedConfigurationRestriction G H f hGH) =
      (frozenMarginalLaw q ξ (subgraphRemovedEdges (G.map f) H)).bind
        (fun K => law G q (isolatedExtensionPullbackBoundary f
          (frozenBoundary ξ K.val))) := by
  let R := subgraphRemovedEdges (G.map f) H
  let split :=
    fun C => (configurationSplitEquiv H R C).1
  let S :=
    fun C => (isolatedExtensionConfigurationEquiv G f).symm
      ((subgraphRemainingConfigurationEquiv hGH).symm C)
  calc
    _ =
        (law H q ξ).map (S ∘ split) := (congrArg (law H q ξ).map (by
          funext C
          dsimp [S, split, R]
          rw [subgraphRemainingConfigurationEquiv_symm_split]
          rfl)).symm
    _ = ((law H q ξ).map split).map S := by
      rw [PMF.map_comp]
    _ = (frozenMarginalLaw q ξ R).bind
        (fun K => (remainingLaw H q (frozenBoundary ξ K.val) R).map S) := by
      rw [law_map_remaining_eq_bind_frozen, PMF.map_bind]
    _ = _ := by
      apply congrArg
      funext K
      have hS : S = (fun C : RemainingConfiguration H R =>
          embeddedConfigurationRestriction G H f hGH (C.val ∪ K.val)) := by
        funext C
        exact (embeddedConfigurationRestriction_union_subgraphRemoved G H f hGH K C.val).symm
      rw [hS]
      exact remainingLaw_map_embeddedRestriction ..

end

section

variable {V W : Type*} [Finite V] [Finite W]
  (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
  (hGH : G.map f ≤ H)

local instance embeddedUpperOuterEdgeFintype : Fintype H.edgeSet := Fintype.ofFinite _

local instance embeddedUpperOuterEdgeDecidableEq : DecidableEq H.edgeSet := Classical.decEq _

private theorem fkLaw_measure_toReal_eq_expectation
    (q : Parameters) (ξ : BoundaryCondition V)
    (S : Set (Configuration G)) :
    (measure G q ξ S).toReal =
      FiniteProbability.expectation (law G q ξ)
        (S.indicator (fun _ => 1)) := by
  rw [measure_toReal_eq_indicator_sum]
  unfold FiniteProbability.expectation
  apply Finset.sum_congr rfl
  intro A hA
  by_cases h : A ∈ S
  · simp [Set.indicator, h, law_apply,
      ENNReal.toReal_ofReal (configurationProbability_pos G q ξ A).le]
  · simp [h]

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
  let R := subgraphRemovedEdges (G.map f) H
  let restr := embeddedConfigurationRestriction G H f hGH
  let marg := frozenMarginalLaw q ξ R
  let cond : RemovedConfiguration H R → PMF (Configuration G) := fun K =>
    law G q (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val))
  let mix := (law H q ξ).map restr
  let T := {A | restr A ∈ S}
  let ind := S.indicator (fun _ => (1 : ℝ))
  have hmix : mix = marg.bind cond := law_embeddedConfigurationRestriction_eq_bind_frozenMarginal ..
  have houter :
      (measure H q ξ T).toReal = FiniteProbability.expectation mix ind := by
    calc
      _ =
          FiniteProbability.expectation (law H q ξ)
            (T.indicator (fun _ => 1)) :=
              fkLaw_measure_toReal_eq_expectation H q ξ T
      _ = FiniteProbability.expectation (law H q ξ)
          (fun A => ind (restr A)) := rfl
      _ = _ := (FiniteProbability.expectation_map (law H q ξ) restr ind).symm
  have hconditional : ∀ K : RemovedConfiguration H R,
      FiniteProbability.expectation (cond K) ind ≤
        FiniteProbability.expectation (law G q η) ind := by
    intro K
    have hbound := filteredConditionalEmbeddedEvent_measure_le_boundary
      G H f hGH q ξ K η (hpart K) S hS
    have hfilter := law_filter_frozen_map_embeddedRestriction
      G H f hGH q ξ K
    have hmeasure :
        (measure G q
          (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)) S).toReal ≤
          (measure G q η S).toReal := by
      simpa [measure, ← hfilter] using hbound
    simpa [fkLaw_measure_toReal_eq_expectation] using hmeasure
  have havg := FiniteProbability.expectation_bind_le marg cond ind
    (FiniteProbability.expectation (law G q η) ind) hconditional
  have hinner := (fkLaw_measure_toReal_eq_expectation G q η S).symm
  grind

end

private theorem removedEdge_endpoint_not_image_compl_general
    {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (_hGH : G.map f ≤ H) (B : Set V)
    (hclosed : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : W⦄, H.Adj (f x) y →
      ∃ z : V, f z = y ∧ G.Adj x z)
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H)) :
    ∀ ⦃e : H.edgeSet⦄, e ∈ K.val → ∀ ⦃w : W⦄, w ∈ e.1 →
      w ∉ f '' Bᶜ := by
  intro e he w hw himage
  rcases himage with ⟨x, hxB, hfx⟩
  have hnot : e.1 ∉ (G.map f).edgeSet :=
    (mem_subgraphRemovedEdges e).mp (K.property he)
  obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective e.1
  have habAdj : H.Adj a b := by
    apply H.mem_edgeSet.mp
    grind
  have hwAB : w = a ∨ w = b := by
    rw [hab.symm] at hw
    exact Sym2.mem_iff'.mp hw
  rcases hwAB with hwa | hwb
  · obtain ⟨z, hzb, hxz⟩ := hclosed hxB (by simpa [hfx.trans hwa] using habAdj)
    aesop
  · obtain ⟨z, hza, hxz⟩ := hclosed hxB (by simpa [hfx.trans hwb] using habAdj.symm)
    have hmapAdj : (G.map f).Adj (f x) (f z) :=
      (SimpleGraph.map_adj _ _ _ _).mpr ⟨x, z, hxz, rfl, rfl⟩
    have he' : e.1 = Sym2.mk (f x) (f z) := by
      calc
        e.1 = Sym2.mk a b := hab.symm
        _ = _ := by
          simpa using Or.inr ⟨hza.symm, (hfx.trans hwb).symm⟩
    apply hnot
    rw [he']
    assumption

/-- Frozen configurations in an exterior region pull back to a partition
finer than the partition wiring `B`, for any outer boundary whose boundary
points avoid the embedded complement of `B`. Neighbor closure ensures frozen
removed edges cannot identify a point in that complement. -/
theorem isolatedExtensionPullback_frozenBoundary_partition_le_wired_of_closedInterior
    {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hGH : G.map f ≤ H) (B : Set V)
    (hclosed : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : W⦄, H.Adj (f x) y →
      ∃ z : V, f z = y ∧ G.Adj x z)
    (ξ : BoundaryCondition W)
    (hξavoid : ∀ ⦃x : V⦄, x ∉ B → f x ∉ ξ.boundary)
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H)) :
    (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)).partition ≤
      (BoundaryCondition.wired B).partition := by
  let D := (f '' Bᶜ)ᶜ
  have hcomp :=
    componentSetoid_le_wired_union_of_edge_endpoints ξ D K.val (by
      intro e he w hw
      apply removedEdge_endpoint_not_image_compl_general <;> assumption)
  intro x y hxy
  rcases (BoundaryCondition.wired_rel (ξ.boundary ∪ D) (f x) (f y)).mp (hcomp
    ((Setoid.comap_rel f (frozenBoundary ξ K.val).partition x y).mp hxy)) with
    heq | ⟨hx, hy⟩
  · exact (BoundaryCondition.wired_rel B x y).mpr (Or.inl (f.injective heq))
  · exact (BoundaryCondition.wired_rel B x y).mpr (Or.inr ⟨by
        by_contra hxB
        rcases hx with hξ | hD
        · tauto
        · exact hD ⟨x, hxB, rfl⟩, by
      by_contra hyB
      rcases hy with hξ | hD
      · tauto
      · exact hD ⟨y, hyB, rfl⟩⟩)

/-- The exact embedded restriction event in an increasing set has outer FK
probability bounded by the wired-interior FK probability when all frozen
exterior pullback partitions are dominated by wiring the interior. The graph
closure and boundary-avoidance premises are explicit; this statement does not
discharge them for any particular corridor. -/
theorem embeddedConfigurationRestriction_preimage_measure_le_wired_of_closedInterior
    {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hGH : G.map f ≤ H) (q : Parameters) (ξ : BoundaryCondition W)
    (B : Set V)
    (hclosed : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : W⦄, H.Adj (f x) y →
      ∃ z : V, f z = y ∧ G.Adj x z)
    (hξavoid : ∀ ⦃x : V⦄, x ∉ B → f x ∉ ξ.boundary)
    (S : Set (Configuration G)) (hS : IsUpperSet S) :
    (measure H q ξ
      {A | embeddedConfigurationRestriction G H f hGH A ∈ S}).toReal ≤
      (measure G q (BoundaryCondition.wired B) S).toReal := embeddedConfigurationRestriction_preimage_measure_le_of_frozen_partition
    G H f hGH q ξ (BoundaryCondition.wired B) S hS (by
      intro K
      exact isolatedExtensionPullback_frozenBoundary_partition_le_wired_of_closedInterior
        f hGH B hclosed ξ hξavoid K)

end PottsDiscontinuity.FK

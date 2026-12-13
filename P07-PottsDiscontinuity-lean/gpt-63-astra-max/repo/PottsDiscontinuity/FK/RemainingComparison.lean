module

public import PottsDiscontinuity.FK.SingleEdgeLaw

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Generalized open bounds: p/(p+(1-p)q) and p; closed bounds: 1-p and 1-p/(p+(1-p)q). -/

namespace PottsDiscontinuity.FK

open scoped Classical

section

variable {V : Type*} (G : SimpleGraph V)

/-!
# Removing finitely many prewired edges

For a finite set `R` of original graph edges, configurations split uniquely
into the open edges outside `R` and those inside `R`. If each edge of `R` has
boundary-identified endpoints, the latter choices do not affect the component
count. Consequently the full FK weight factors into the FK weight on the
remaining sampled edges and an ordinary Bernoulli weight on `R`.
-/

/-- Configurations on the original edges that remain sampled after removing `R`. -/
abbrev RemainingConfiguration (R : Configuration G) :=
  {A : Configuration G // Disjoint A R}

/-- Configurations of the edges in `R`. -/
abbrev RemovedConfiguration (R : Configuration G) :=
  {B : Configuration G // B ⊆ R}

instance remainingConfiguration_nonempty (R : Configuration G) :
    Nonempty (RemainingConfiguration G R) := ⟨⟨∅, Finset.disjoint_empty_left R⟩⟩

instance removedConfiguration_nonempty (R : Configuration G) :
    Nonempty (RemovedConfiguration G R) := ⟨⟨∅, Finset.empty_subset R⟩⟩

instance remainingConfiguration_finite [Finite V] (R : Configuration G) :
    Finite (RemainingConfiguration G R) := by
  infer_instance

instance removedConfiguration_finite [Finite V] (R : Configuration G) :
    Finite (RemovedConfiguration G R) := by
  infer_instance

variable [DecidableEq G.edgeSet]

/-- Splitting a full configuration into its open edges outside and inside `R`. -/
def configurationSplitEquiv (R : Configuration G) :
    Configuration G ≃ RemainingConfiguration G R × RemovedConfiguration G R where
  toFun C := (⟨C \ R, Finset.sdiff_disjoint⟩, ⟨C ∩ R, Finset.inter_subset_right⟩)
  invFun P := P.1.val ∪ P.2.val
  left_inv C := Finset.sdiff_union_inter C R
  right_inv P := by
    rcases P with ⟨A, B⟩
    apply Prod.ext
    · apply Subtype.ext
      change (A.val ∪ B.val) \ R = A.val
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr B.property,
        Finset.union_empty]
      exact sdiff_eq_left.mpr A.property
    · apply Subtype.ext
      change (A.val ∪ B.val) ∩ R = B.val
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp A.property, Finset.empty_union]
      exact Finset.inter_eq_left.mpr B.property

@[simp] theorem configurationSplitEquiv_symm_apply (R : Configuration G)
    (A : RemainingConfiguration G R) (B : RemovedConfiguration G R) :
    (configurationSplitEquiv G R).symm (A, B) = A.val ∪ B.val := rfl

omit [DecidableEq G.edgeSet] in
theorem remaining_disjoint_removed (R : Configuration G)
    (A : RemainingConfiguration G R) (B : RemovedConfiguration G R) :
    Disjoint A.val B.val := A.property.mono_right B.property

theorem remaining_card_add_removedSet_card_le [Finite V] (R : Configuration G)
    (A : RemainingConfiguration G R) : A.val.card + R.card ≤ Nat.card G.edgeSet := by
  let := Fintype.ofFinite G.edgeSet
  rw [← Finset.card_union_of_disjoint A.property, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

omit [DecidableEq G.edgeSet] in
theorem removed_card_le (R : Configuration G) (B : RemovedConfiguration G R) :
    B.val.card ≤ R.card := Finset.card_le_card B.property

/-- Adding any collection of boundary-identified edges preserves all component
classes, even before imposing disjointness from the initial configuration. -/
theorem componentSetoid_union_removed (ξ : BoundaryCondition V) (R : Configuration G)
    (hR : ∀ (u v : V) (huv : G.Adj u v),
      ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ R → ξ.partition.r u v)
    (A : Configuration G) (B : RemovedConfiguration G R) :
    componentSetoid G ξ (A ∪ B.val) = componentSetoid G ξ A := by
  have haux : ∀ (S : Configuration G), S ⊆ R →
      componentSetoid G ξ (A ∪ S) = componentSetoid G ξ A := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp
    | @insert e S _ ih =>
      intro hS
      have heR := hS (Finset.mem_insert_self e S)
      have hSR : S ⊆ R := fun _ h => hS (Finset.mem_insert_of_mem h)
      have hendpoints : ∃ (u v : V) (huv : G.Adj u v),
          e = ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := by
        rcases e with ⟨e, heG⟩
        induction e using Sym2.inductionOn with
        | _ u v => exact ⟨u, v, G.mem_edgeSet.mp heG, rfl⟩
      rcases hendpoints with ⟨u, v, huv, rfl⟩
      simp_all [Finset.union_insert, componentSetoid_insert_eq_of_boundary]
  exact haux B.val B.property

theorem componentCount_union_removed [Finite V] (ξ : BoundaryCondition V)
    (R : Configuration G)
    (hR : ∀ (u v : V) (huv : G.Adj u v),
      ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ R → ξ.partition.r u v)
    (A : Configuration G) (B : RemovedConfiguration G R) :
    componentCount G ξ (A ∪ B.val) = componentCount G ξ A := by
  simp [componentCount, componentSetoid_union_removed G ξ R hR A B]

/-- The FK weight with only edges outside `R` sampled. The component count is
still taken on all original vertices with the same boundary partition. -/
def remainingWeight [Finite V] (q : Parameters)
    (ξ : BoundaryCondition V) (R : Configuration G) (A : RemainingConfiguration G R) : ℝ :=
  edgeParameter q ^ A.val.card *
    (1 - edgeParameter q) ^ (Nat.card G.edgeSet - R.card - A.val.card) *
    q.val ^ componentCount G ξ A.val

/-- The ordinary Bernoulli weight of the open subset of the removed edge set. -/
def removedWeight (q : Parameters) (R : Configuration G)
    (B : RemovedConfiguration G R) : ℝ :=
  edgeParameter q ^ B.val.card * (1 - edgeParameter q) ^ (R.card - B.val.card)

omit [DecidableEq G.edgeSet] in
theorem remainingWeight_pos [Finite V] (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (A : RemainingConfiguration G R) :
    0 < remainingWeight G q ξ R A :=
  mul_pos
    (mul_pos (pow_pos (edgeParameter_pos q) _) (pow_pos (one_sub_edgeParameter_pos q) _))
    (pow_pos (clusterWeight_pos q) _)

omit [DecidableEq G.edgeSet] in
theorem removedWeight_pos (q : Parameters) (R : Configuration G)
    (B : RemovedConfiguration G R) : 0 < removedWeight G q R B :=
  mul_pos (pow_pos (edgeParameter_pos q) _) (pow_pos (one_sub_edgeParameter_pos q) _)

/-- The closed-edge exponents split without any truncated-subtraction artifact. -/
theorem closed_edge_count_split [Finite V] (R : Configuration G)
    (A : RemainingConfiguration G R) (B : RemovedConfiguration G R) :
    Nat.card G.edgeSet - (A.val.card + B.val.card) =
      (Nat.card G.edgeSet - R.card - A.val.card) + (R.card - B.val.card) := by
  have hA := remaining_card_add_removedSet_card_le G R A
  have hB := removed_card_le G R B
  omega

/-- The original FK weight factors into the remaining FK weight and the
independent Bernoulli weight on the prewired edges. -/
theorem weight_union_factorization [Finite V] (q : Parameters)
    (ξ : BoundaryCondition V) (R : Configuration G)
    (hR : ∀ (u v : V) (huv : G.Adj u v),
      ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ R → ξ.partition.r u v)
    (A : RemainingConfiguration G R) (B : RemovedConfiguration G R) :
    weight G q ξ (A.val ∪ B.val) = remainingWeight G q ξ R A * removedWeight G q R B := by
  rw [weight, remainingWeight, removedWeight,
    Finset.card_union_of_disjoint (remaining_disjoint_removed G R A B),
    componentCount_union_removed G ξ R hR A.val B,
    closed_edge_count_split, pow_add, pow_add]
  ring

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

local instance finiteEnergyEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
local instance finiteEnergyEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _
local instance finiteEnergyRemainingFintype (R : Configuration G) :
    Fintype (RemainingConfiguration G R) := Fintype.ofFinite _

def edgeRemovedBoolEquiv (e : G.edgeSet) :
    RemovedConfiguration G ({e}) ≃ Bool where
  toFun B := decide (e ∈ B.val)
  invFun b := if b then ⟨{e}, by simp⟩ else ⟨∅, by simp⟩
  left_inv B := by
    apply Subtype.ext
    by_cases he : e ∈ B.val
    · simp [Finset.eq_singleton_iff_unique_mem.mpr
          ⟨he, fun x hx => by simpa using B.property hx⟩]
    · have hB : B.val = ∅ := by
        rcases Finset.subset_singleton_iff.mp B.property with hEmpty | hSingle
        · exact hEmpty
        · exact (he (by simp [hSingle])).elim
      simp [hB]
  right_inv b := by cases b <;> simp

def configurationEdgeStateEquiv (e : G.edgeSet) :
    Configuration G ≃ RemainingConfiguration G ({e}) × Bool :=
  (configurationSplitEquiv G ({e})).trans
    (Equiv.prodCongr (Equiv.refl _) (edgeRemovedBoolEquiv e))

omit [Finite V] in
@[simp] private theorem configurationEdgeStateEquiv_symm_apply_false (e : G.edgeSet)
    (A : RemainingConfiguration G ({e})) :
    (configurationEdgeStateEquiv e).symm (A, false) = A.val := by
  simp [configurationEdgeStateEquiv, configurationSplitEquiv_symm_apply,
    edgeRemovedBoolEquiv]

omit [Finite V] in
@[simp] private theorem configurationEdgeStateEquiv_symm_apply_true (e : G.edgeSet)
    (A : RemainingConfiguration G ({e})) :
    (configurationEdgeStateEquiv e).symm (A, true) = insert e A.val := by
  simp [configurationEdgeStateEquiv, configurationSplitEquiv_symm_apply,
    edgeRemovedBoolEquiv]

private theorem configurationProbability_edgeState_sum (q : Parameters)
    (ξ : BoundaryCondition V) (e : G.edgeSet) (f : Configuration G → ℝ) :
    ∑ C : Configuration G, configurationProbability G q ξ C * f C =
      ∑ A : RemainingConfiguration G ({e}),
        (configurationProbability G q ξ A.val * f A.val +
          configurationProbability G q ξ (insert e A.val) * f (insert e A.val)) := by
  rw [← (configurationEdgeStateEquiv e).symm.sum_comp, Fintype.sum_prod_type]
  simp [configurationEdgeStateEquiv_symm_apply_false,
    configurationEdgeStateEquiv_symm_apply_true, Fintype.sum_bool]
  grind

/-- For an event invariant under toggling one original edge, its open-edge mass
lies between the FK single-edge conditional weights times its total mass. -/
theorem configurationProbability_edge_finite_energy
    (q : Parameters) (ξ : BoundaryCondition V) (s : Set (Configuration G))
    {u v : V} (huv : G.Adj u v)
    (hstable : ∀ A, A ∈ s ↔ A.erase ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ s) :
    (edgeParameter q / (edgeParameter q + (1 - edgeParameter q) * q.val)) * (measure G q ξ s).toReal ≤
        (measure G q ξ (s ∩ {A | ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ A})).toReal ∧
      (measure G q ξ (s ∩ {A | ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ A})).toReal ≤
        edgeParameter q * (measure G q ξ s).toReal := by
  let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  let P := configurationProbability G q ξ
  let eventIndicator (t : Set (Configuration G)) :=
    t.indicator (fun _ => (1 : ℝ))
  have habsent (A : RemainingConfiguration G {e}) : e ∉ A.val := by
    intro heA
    exact (Finset.disjoint_left.mp A.property heA) (by simp)
  have hstableInsert (A : RemainingConfiguration G {e}) :
      insert e A.val ∈ s ↔ A.val ∈ s := by
    simp [e, habsent, hstable]
  have hmass : (measure G q ξ s).toReal =
      ∑ A : RemainingConfiguration G {e},
        if A.val ∈ s then P A.val + P (insert e A.val) else 0 := by
    rw [measure_toReal_eq_indicator_sum,
      configurationProbability_edgeState_sum]
    apply Finset.sum_congr rfl
    intro A hA
    by_cases hsA : A.val ∈ s <;> simp [P, eventIndicator, hstableInsert, hsA]
  have hopen :
      (measure G q ξ (s ∩ {A | e ∈ A})).toReal =
        ∑ A : RemainingConfiguration G {e},
          if A.val ∈ s then P (insert e A.val) else 0 := by
    rw [measure_toReal_eq_indicator_sum,
      configurationProbability_edgeState_sum q ξ e (eventIndicator (s ∩ {A | e ∈ A}))]
    simp [P, eventIndicator, Set.indicator, habsent, hstableInsert]
  have htermLower (A : RemainingConfiguration G {e}) :
      (edgeParameter q / (edgeParameter q + (1 - edgeParameter q) * q.val)) *
          (if A.val ∈ s then P A.val + P (insert e A.val) else 0) ≤
        if A.val ∈ s then P (insert e A.val) else 0 := by
    by_cases hA : A.val ∈ s
    · simp [ite_eq_left hA]
      have h := (le_div_iff₀ (add_pos (configurationProbability_pos G q ξ A.val)
          (configurationProbability_pos G q ξ (insert e A.val)))).mp (configurationProbability_pair_ratio_bounds q ξ A.val huv
        (habsent A)).1
      assumption
    · simp [hA]
  have htermUpper (A : RemainingConfiguration G {e}) :
      (if A.val ∈ s then P (insert e A.val) else 0) ≤
        edgeParameter q *
          (if A.val ∈ s then P A.val + P (insert e A.val) else 0) := by
    by_cases hA : A.val ∈ s
    · simp [ite_eq_left hA]
      have h := (div_le_iff₀ (add_pos (configurationProbability_pos G q ξ A.val)
          (configurationProbability_pos G q ξ (insert e A.val)))).mp (configurationProbability_pair_ratio_bounds q ξ A.val huv
        (habsent A)).2
      assumption
    · simp [hA]
  constructor
  · rw [hmass, hopen]
    calc
      _ =
        ∑ A : RemainingConfiguration G {e},
          (edgeParameter q / (edgeParameter q + (1 - edgeParameter q) * q.val)) *
            (if A.val ∈ s then P A.val + P (insert e A.val) else 0) := by
              rw [Finset.mul_sum]
      _ ≤ _ :=
        Finset.sum_le_sum (fun A _ => htermLower A)
  · rw [hmass, hopen]
    calc
      _ ≤
        ∑ A : RemainingConfiguration G {e},
          edgeParameter q *
            (if A.val ∈ s then P A.val + P (insert e A.val) else 0) :=
        Finset.sum_le_sum (fun A _ => htermUpper A)
      _ = _ := by
              rw [Finset.mul_sum]

/-- For an event invariant under toggling one original edge, its closed-edge mass
lies between the FK single-edge conditional weights times its total mass. -/
theorem configurationProbability_edge_finite_energy_closed
    (q : Parameters) (ξ : BoundaryCondition V) (s : Set (Configuration G))
    {u v : V} (huv : G.Adj u v)
    (hstable : ∀ A, A ∈ s ↔ A.erase ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ s) :
    (1 - edgeParameter q) * (measure G q ξ s).toReal ≤
        (measure G q ξ (s ∩ {A | ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∉ A})).toReal ∧
      (measure G q ξ (s ∩ {A | ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∉ A})).toReal ≤
        (1 - (edgeParameter q / (edgeParameter q + (1 - edgeParameter q) * q.val))) * (measure G q ξ s).toReal := by
  let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  let opened : Set (Configuration G) := {A | e ∈ A}
  have hopen := configurationProbability_edge_finite_energy q ξ s huv hstable
  have hpartition :
      (measure G q ξ (s ∩ opened)).toReal +
        (measure G q ξ (s ∩ {A | e ∉ A})).toReal =
          (measure G q ξ s).toReal := by
    have h := MeasureTheory.measureReal_inter_add_sdiff (μ := measure G q ξ)
      (t := opened) (by simp)
    assumption
  grind

end

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-!
# The exact marginal after removing prewired edges

This proves the sampling equivalence on page 5 of the paper. Removed edges have
endpoints already identified by the boundary partition. The law of every other
edge is exactly the normalized FK weight with those edges omitted from sampling.
All original vertices and the original boundary partition are retained.
-/

local instance remainingFintype (R : Configuration G) :
    Fintype (RemainingConfiguration G R) := Fintype.ofFinite _
local instance removedFintype (R : Configuration G) :
    Fintype (RemovedConfiguration G R) := Fintype.ofFinite _

/-- The normalized FK law when only the edges outside `R` are sampled. -/
def remainingLaw (q : Parameters) (ξ : BoundaryCondition V) (R : Configuration G) :
    PMF (RemainingConfiguration G R) :=
  FiniteProbability.pmf (remainingWeight G q ξ R) (remainingWeight_pos G q ξ R)

/-- The Bernoulli weight on the removed edge carrier, normalized as a PMF. -/
def removedLaw (q : Parameters) (R : Configuration G) :
    PMF (RemovedConfiguration G R) :=
  FiniteProbability.pmf (removedWeight G q R) (removedWeight_pos G q R)

/-- The partition function with the preselected edges removed from sampling. -/
def remainingPartitionFunction (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) : ℝ :=
  FiniteProbability.partition (remainingWeight G q ξ R)

theorem remainingPartitionFunction_pos (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) : 0 < remainingPartitionFunction G q ξ R :=
  FiniteProbability.partition_pos _ (remainingWeight_pos G q ξ R)

variable [DecidableEq G.edgeSet]

/-- The complete joint law splits into the remaining FK law and the independent
Bernoulli law on edges whose endpoints are already boundary-identified. -/
theorem law_map_split (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G)
    (hR : ∀ (u v : V) (huv : G.Adj u v),
      ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ R → ξ.partition.r u v) :
    (law G q ξ).map (configurationSplitEquiv G R) =
      FiniteProbability.productPMF (remainingLaw G q ξ R) (removedLaw G q R) := by
  rw [law, remainingLaw, removedLaw, ← FiniteProbability.pmf_product]
  let : Fintype G.edgeSet := Fintype.ofFinite _
  apply FiniteProbability.pmf_map_equiv_of_weight_eq
  intro C
  let P := configurationSplitEquiv G R C
  exact (congrArg (weight G q ξ) ((configurationSplitEquiv G R).symm_apply_apply C)).symm.trans
    (weight_union_factorization G q ξ R hR P.1 P.2)

/-- Forgetting all prewired edges gives exactly the FK law on the remaining edges. -/
theorem law_map_remove (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G)
    (hR : ∀ (u v : V) (huv : G.Adj u v),
      ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ R → ξ.partition.r u v) :
    (law G q ξ).map (fun C => (configurationSplitEquiv G R C).1) =
      remainingLaw G q ξ R := by
  change (law G q ξ).map (Prod.fst ∘ configurationSplitEquiv G R) = _
  rw [← PMF.map_comp, law_map_split G q ξ R hR, FiniteProbability.productPMF_map_fst]

end

section

variable {V : Type*} (G : SimpleGraph V)

/-!
# The same-vertex graph obtained by deleting the nonsampled edges

Deleting edges retains the entire original vertex type. Its configurations are
in exact correspondence with the previously defined remaining configurations;
actual open graphs, wired components, weights, and the full PMF agree.
-/

/-- Remove the specified original unordered edges, retaining every original vertex. -/
def edgeRestriction (R : Configuration G) : SimpleGraph V :=
  G.deleteEdges (openEdges G R)

theorem edgeRestriction_edgeSet (R : Configuration G) :
    (edgeRestriction G R).edgeSet = G.edgeSet \ openEdges G R :=
  G.edgeSet_deleteEdges _

theorem edgeRestriction_le (R : Configuration G) : edgeRestriction G R ≤ G :=
  G.deleteEdges_le _

/-- Membership is unchanged when an original edge is viewed as an unordered pair. -/
theorem coe_mem_openEdges_iff (R : Configuration G) (e : G.edgeSet) :
    e.val ∈ openEdges G R ↔ e ∈ R :=
  Subtype.val_injective.mem_set_image

/-- The edges of the deleted graph are exactly the original edges outside R. -/
def edgeRestrictionEdgeEquiv (R : Configuration G) :
    (edgeRestriction G R).edgeSet ≃ {e : G.edgeSet // e ∉ R} where
  toFun e := by
    have h : e.val ∈ G.edgeSet ∧ e.val ∉ openEdges G R := by
      simpa [edgeRestriction_edgeSet, Set.mem_sdiff] using e.property
    exact ⟨⟨e.val, h.1⟩, fun he => h.2 ((coe_mem_openEdges_iff G R _).mpr he)⟩
  invFun e := ⟨e.val.val, by
    rw [edgeRestriction_edgeSet]
    exact ⟨e.val.property, fun he => e.property ((coe_mem_openEdges_iff G R _).mp he)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inclusion of a remaining graph edge into the original edge carrier. -/
def edgeRestrictionEdgeEmbedding (R : Configuration G) :
    (edgeRestriction G R).edgeSet ↪ G.edgeSet :=
  (edgeRestrictionEdgeEquiv G R).toEmbedding.trans (Function.Embedding.subtype _)

@[simp] theorem edgeRestrictionEdgeEmbedding_coe (R : Configuration G)
    (e : (edgeRestriction G R).edgeSet) :
    (edgeRestrictionEdgeEmbedding G R e).val = e.val := rfl

/-- The full configuration equivalence forgets only edge-membership proofs. -/
def edgeRestrictionConfigurationEquiv (R : Configuration G) :
    Configuration (edgeRestriction G R) ≃ RemainingConfiguration G R :=
  (edgeRestrictionEdgeEquiv G R).finsetCongr |>.trans
    ((Equiv.finsetSubtypeComm (fun e : G.edgeSet => e ∉ R)).trans
      (Equiv.subtypeEquivRight (fun A => by
        constructor
        · intro h
          exact Finset.disjoint_left.mpr h
        · intro h e he
          exact Finset.disjoint_left.mp h he)))

@[simp] theorem edgeRestrictionConfigurationEquiv_val (R : Configuration G)
    (A : Configuration (edgeRestriction G R)) :
    (edgeRestrictionConfigurationEquiv G R A).val = A.map (edgeRestrictionEdgeEmbedding G R) := 
  Finset.map_map _ _ _

/-- The actual sampled-edge order is preserved in both directions. -/
theorem edgeRestrictionConfigurationEquiv_le_iff (R : Configuration G)
    (A B : Configuration (edgeRestriction G R)) :
    (edgeRestrictionConfigurationEquiv G R A).val ⊆
      (edgeRestrictionConfigurationEquiv G R B).val ↔ A ⊆ B := by
  simp

/-- The configuration bijection is an order isomorphism for open-edge inclusion. -/
def edgeRestrictionConfigurationOrderIso (R : Configuration G) :
    Configuration (edgeRestriction G R) ≃o RemainingConfiguration G R where
  toEquiv := edgeRestrictionConfigurationEquiv G R
  map_rel_iff' := edgeRestrictionConfigurationEquiv_le_iff G R _ _

/-- No open edge is added, contracted, or relabeled geometrically. -/
theorem openEdges_edgeRestriction (R : Configuration G)
    (A : Configuration (edgeRestriction G R)) :
    openEdges (edgeRestriction G R) A =
      openEdges G (edgeRestrictionConfigurationEquiv G R A).val := by
  simp [openEdges, edgeRestrictionConfigurationEquiv_val, Finset.coe_map, Set.image_image]

/-- The two configurations have literally the same open graph on all original vertices. -/
theorem openGraph_edgeRestriction (R : Configuration G)
    (A : Configuration (edgeRestriction G R)) :
    openGraph (edgeRestriction G R) A =
      openGraph G (edgeRestrictionConfigurationEquiv G R A).val := by
  simp [openGraph, openEdges_edgeRestriction]

theorem componentSetoid_edgeRestriction (ξ : BoundaryCondition V) (R : Configuration G)
    (A : Configuration (edgeRestriction G R)) :
    componentSetoid (edgeRestriction G R) ξ A =
      componentSetoid G ξ (edgeRestrictionConfigurationEquiv G R A).val := by
  simp [componentSetoid, openGraph_edgeRestriction]

theorem componentCount_edgeRestriction [Finite V] (ξ : BoundaryCondition V)
    (R : Configuration G) (A : Configuration (edgeRestriction G R)) :
    componentCount (edgeRestriction G R) ξ A =
      componentCount G ξ (edgeRestrictionConfigurationEquiv G R A).val := by
  rw [componentCount, componentCount, componentSetoid_edgeRestriction]

@[simp] theorem card_edgeRestrictionConfigurationEquiv (R : Configuration G)
    (A : Configuration (edgeRestriction G R)) :
    (edgeRestrictionConfigurationEquiv G R A).val.card = A.card := by
  simp

/-- The exact number of genuinely sampled edges, on the same original vertex type. -/
theorem edgeRestriction_card [Finite V] (R : Configuration G) :
    Nat.card (edgeRestriction G R).edgeSet = Nat.card G.edgeSet - R.card := by
  let : Fintype G.edgeSet := Fintype.ofFinite _
  rw [Nat.card_congr (edgeRestrictionEdgeEquiv G R), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The ordinary FK weight on the actual deleted graph is the existing reduced
weight. No prewiring premise is needed for this exact change of carrier. -/
theorem weight_edgeRestriction [Finite V] (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (A : Configuration (edgeRestriction G R)) :
    weight (edgeRestriction G R) q ξ A =
      remainingWeight G q ξ R (edgeRestrictionConfigurationEquiv G R A) := by
  rw [weight, remainingWeight, edgeRestriction_card,
    card_edgeRestrictionConfigurationEquiv, componentCount_edgeRestriction]

section Finite

variable [Finite V]

local instance edgeRestrictionRemainingEdgeFintype (R : Configuration G) :
    Fintype (edgeRestriction G R).edgeSet := Fintype.ofFinite _
local instance edgeRestrictionConfigurationFintype (R : Configuration G) :
    Fintype (RemainingConfiguration G R) := Fintype.ofFinite _

/-- The entire FK law on the same-vertex deleted graph transports to the exact
remaining-edge law, permitting proved finite-graph inequalities to be reused. -/
theorem law_edgeRestriction_map (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) :
    (law (edgeRestriction G R) q ξ).map (edgeRestrictionConfigurationEquiv G R) =
      remainingLaw G q ξ R := by
  unfold law remainingLaw
  exact FiniteProbability.pmf_map_equiv_of_weight_eq (edgeRestrictionConfigurationEquiv G R)
    _ _ _ _ (weight_edgeRestriction G q ξ R)

end Finite

end

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-!
# FKG and boundary comparison for the actual remaining-edge law

The exact configuration order isomorphism transports the complete finite FK
inequalities from the same-vertex deleted graph. The edge set R is arbitrary;
no prewiring, conditional independence, or comparison premise is added.
-/

local instance remainingComparisonDeletedEdgeFintype (R : Configuration G) :
    Fintype (edgeRestriction G R).edgeSet := Fintype.ofFinite _
local instance remainingComparisonConfigurationFintype (R : Configuration G) :
    Fintype (RemainingConfiguration G R) := Fintype.ofFinite _

/-- Exact matching point masses under the proved configuration bijection. -/
theorem remainingLaw_apply_edgeRestriction (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (A : Configuration (edgeRestriction G R)) :
    remainingLaw G q ξ R (edgeRestrictionConfigurationEquiv G R A) =
      law (edgeRestriction G R) q ξ A := by
  rw [← law_edgeRestriction_map, FiniteProbability.map_equiv_apply, Equiv.symm_apply_apply]

/-- Reindexing any real observable gives its actual expectation on the deleted graph. -/
theorem remainingLaw_sum_toReal (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (f : RemainingConfiguration G R → ℝ) :
    ∑ A, (remainingLaw G q ξ R A).toReal * f A =
      ∑ C, configurationProbability (edgeRestriction G R) q ξ C *
        f (edgeRestrictionConfigurationEquiv G R C) := by
  rw [← (edgeRestrictionConfigurationEquiv G R).sum_comp]
  apply Finset.sum_congr rfl
  intro C hC
  rw [remainingLaw_apply_edgeRestriction, law_apply,
    ENNReal.toReal_ofReal (configurationProbability_pos _ _ _ _).le]

/-- Coarser boundary identifications increase every nonnegative increasing
observable of all actually sampled remaining edges. -/
theorem remainingLaw_boundary_comparison (q : Parameters) (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (R : Configuration G)
    (f : RemainingConfiguration G R → ℝ) (hf0 : ∀ A, 0 ≤ f A) (hf : Monotone f) :
    ∑ A, (remainingLaw G q ξ R A).toReal * f A ≤
      ∑ A, (remainingLaw G q η R A).toReal * f A := by
  rw [remainingLaw_sum_toReal, remainingLaw_sum_toReal]
  simpa [mul_comm] using configurationProbability_boundary_comparison q ξ η hξη
    (fun C => f (edgeRestrictionConfigurationEquiv G R C))
    (fun C => hf0 _) (hf.comp (edgeRestrictionConfigurationOrderIso G R).monotone)

/-- Nonnegative increasing observables are positively associated under the
existing normalized remaining-edge PMF. -/
theorem remainingLaw_positive_association (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (f g : RemainingConfiguration G R → ℝ)
    (hf0 : ∀ A, 0 ≤ f A) (hg0 : ∀ A, 0 ≤ g A) (hf : Monotone f) (hg : Monotone g) :
    (∑ A, (remainingLaw G q ξ R A).toReal * f A) *
      (∑ A, (remainingLaw G q ξ R A).toReal * g A) ≤
        ∑ A, (remainingLaw G q ξ R A).toReal * (f A * g A) := by
  simp [remainingLaw_sum_toReal]
  exact configurationProbability_positive_association q ξ
    (fun C => f (edgeRestrictionConfigurationEquiv G R C))
    (fun C => g (edgeRestrictionConfigurationEquiv G R C))
    (fun C => hf0 _) (fun C => hg0 _)
    (hf.comp (edgeRestrictionConfigurationOrderIso G R).monotone)
    (hg.comp (edgeRestrictionConfigurationOrderIso G R).monotone)

end

end PottsDiscontinuity.FK

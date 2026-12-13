module

public import PottsDiscontinuity.SixVertex.BlockPerronFrobenius
public import PottsDiscontinuity.TorusLoops.FiniteEnergy
public import PottsDiscontinuity.CorrLength.RotatedFreeLimit

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusRC

open Finset Torus SixVertex MeasureTheory Filter Topology CorrLength
open scoped Classical

section

variable {N M : ℕ}

/-!
# Connectivity and supermodularity for the indexed torus configurations

The map to simple-graph edge sets is used only for connectivity. It need not
be injective: loops and parallel indexed edges remain distinct in the weight.
-/

/-- The underlying simple connectivity graph, with every indexed edge open. -/
def fullDiamondGraph (hN : Even N) (hM : Even M) : SimpleGraph (FaceVertex N M true) :=
  diamondOpenGraph hN hM true (fun _ => true)

/-- Forget multiplicity and loops only when computing open connectivity. -/
def simpleConfiguration (hN : Even N) (hM : Even M)
    (A : RCConfig N M) : FK.Configuration (fullDiamondGraph hN hM) := 
  univ.filter fun e => ∃ v, A v = true ∧
    e.val = s(faceEndpoint hN hM true v false, faceEndpoint hN hM true v true)

theorem openGraph_simpleConfiguration (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    FK.openGraph (fullDiamondGraph hN hM) (simpleConfiguration hN hM A) =
      diamondOpenGraph hN hM true A := by
  ext u v
  rw [FK.openGraph_adj, diamondOpenGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨e, he, heq⟩
    obtain ⟨i, hi, hie⟩ := (mem_filter.mp he).2
    exact ⟨⟨i, hi, heq.symm.trans hie⟩, (fullDiamondGraph hN hM).mem_edgeSet.mp
      (by grind) |>.ne⟩
  · rintro ⟨⟨i, hi, hie⟩, huv⟩
    refine ⟨⟨s(u,v), ⟨⟨i, rfl, hie⟩, huv⟩⟩, mem_filter.mpr ⟨mem_univ _, ⟨i, hi, hie⟩⟩, rfl⟩

theorem clusterCount_eq_componentCount (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    clusterCount hN hM true A = FK.componentCount (fullDiamondGraph hN hM)
      (FK.BoundaryCondition.free ∅) (simpleConfiguration hN hM A) := by
  rw [FK.componentCount, FK.componentSetoid_free, openGraph_simpleConfiguration]
  rfl

theorem simpleConfiguration_mono (hN : Even N) (hM : Even M)
    {A B : RCConfig N M} (hAB : A ≤ B) :
    simpleConfiguration hN hM A ⊆ simpleConfiguration hN hM B := by
  intro e he
  obtain ⟨i, hi, hie⟩ := (mem_filter.mp he).2
  have hbi : B i = true := by
    have h := hAB i
    rw [hi] at h
    cases hB : B i
    · exact False.elim ((by decide : ¬ (true ≤ false)) (by simp_all))
    · rfl
  exact mem_filter.mpr ⟨mem_univ _, ⟨i, hbi, hie⟩⟩

theorem simpleConfiguration_sup (hN : Even N) (hM : Even M)
    (A B : RCConfig N M) :
    simpleConfiguration hN hM (A ⊔ B) =
      simpleConfiguration hN hM A ∪ simpleConfiguration hN hM B := by
  ext e
  simp only [simpleConfiguration, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, hi, he⟩
    have hior : A i = true ∨ B i = true := by
      simp_all
    grind
  · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
    · refine ⟨i, ?_, he⟩
      simp_all
    · refine ⟨i, ?_, he⟩
      simp_all

theorem simpleConfiguration_inf_subset (hN : Even N) (hM : Even M)
    (A B : RCConfig N M) :
    simpleConfiguration hN hM (A ⊓ B) ⊆
      simpleConfiguration hN hM A ∩ simpleConfiguration hN hM B :=
  subset_inter (simpleConfiguration_mono hN hM inf_le_left)
    (simpleConfiguration_mono hN hM inf_le_right)

/-- The indexed component count is supermodular even for small periods.
Forgetting parallel edges preserves unions but only gives an inclusion for
intersections; component-count antitonicity has the required direction. -/
theorem clusterCount_supermodular (hN : Even N) (hM : Even M)
    (A B : RCConfig N M) :
    clusterCount hN hM true A + clusterCount hN hM true B ≤
      clusterCount hN hM true (A ⊓ B) + clusterCount hN hM true (A ⊔ B) := by
  simp [clusterCount_eq_componentCount, simpleConfiguration_sup]
  have h := FK.componentCount_supermodular (FK.BoundaryCondition.free ∅)
    (simpleConfiguration hN hM A) (simpleConfiguration hN hM B)
  have hm := FK.componentCount_antitone
    (FK.BoundaryCondition.free ∅) (simpleConfiguration_inf_subset hN hM A B)
  omega

/-! # The large-period diamond torus is a simple graph -/

private theorem prv_ne_self_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    prv i ≠ i := by
  intro h
  by_cases hi : i.val = 0
  · have hp := PottsDiscontinuity.SixVertex.prv_val_zero i hi
    omega
  · have hp := PottsDiscontinuity.SixVertex.prv_val_of_pos i
      (Nat.pos_of_ne_zero hi)
    omega

private theorem prv_prv_ne_self_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    prv (prv i) ≠ i := by
  intro h
  by_cases hi0 : i.val = 0
  · have hprev := PottsDiscontinuity.SixVertex.prv_val_zero i hi0
    have hprevprev := PottsDiscontinuity.SixVertex.prv_val_of_pos
      (prv i) (by omega)
    omega
  · have hprev := PottsDiscontinuity.SixVertex.prv_val_of_pos i
      (Nat.pos_of_ne_zero hi0)
    by_cases hi1 : i.val = 1
    · have hprevprev := PottsDiscontinuity.SixVertex.prv_val_zero
        (prv i) (by omega)
      omega
    · have hprevprev := PottsDiscontinuity.SixVertex.prv_val_of_pos
        (prv i) (by omega)
      omega

private theorem torusEndpointX0 (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) :
    (faceEndpoint hN hM true v false).val.1 =
      if checker v then v.1 else prv v.1 := by
  cases hc : checker v <;> simp [faceEndpoint, faceEndpointRaw, hc]

private theorem torusEndpointX1 (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) :
    (faceEndpoint hN hM true v true).val.1 =
      if checker v then prv v.1 else v.1 := by
  cases hc : checker v <;> simp [faceEndpoint, faceEndpointRaw, hc]

private theorem torusEndpointY0 (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) :
    (faceEndpoint hN hM true v false).val.2 = v.2 := by
  cases hc : checker v <;> simp [faceEndpoint, faceEndpointRaw, hc]

private theorem torusEndpointY1 (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) :
    (faceEndpoint hN hM true v true).val.2 = prv v.2 := by
  cases hc : checker v <;> simp [faceEndpoint, faceEndpointRaw, hc]

private theorem torusEndpoints_ne (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (v : Fin N × Fin M) :
    faceEndpoint hN hM true v false ≠ faceEndpoint hN hM true v true := by
  intro h
  have hx := congrArg (fun z : FaceVertex N M true => z.val.1) h
  rw [torusEndpointX0, torusEndpointX1] at hx
  cases hc : checker v <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false] at hx
  · exact (prv_ne_self_of_two_le (by omega) v.1) hx
  · exact (prv_ne_self_of_two_le (by omega) v.1) hx.symm

private theorem torusEndpointPair_injective (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (v w : Fin N × Fin M)
    (he : Sym2.mk (faceEndpoint hN hM true v false)
          (faceEndpoint hN hM true v true) =
        Sym2.mk (faceEndpoint hN hM true w false)
          (faceEndpoint hN hM true w true)) : v = w := by
  rcases Sym2.eq_iff.mp he with ⟨h00, h11⟩ | ⟨h01, h10⟩
  · have h00x := congrArg (fun z : FaceVertex N M true => z.val.1) h00
    have h11x := congrArg (fun z : FaceVertex N M true => z.val.1) h11
    have h00y := congrArg (fun z : FaceVertex N M true => z.val.2) h00
    have h11y := congrArg (fun z : FaceVertex N M true => z.val.2) h11
    simp [torusEndpointX0, torusEndpointX1, torusEndpointY0,
      torusEndpointY1] at h00x h11x h00y h11y
    cases hv : checker v <;> cases hw : checker w <;>
      simp only [hv, hw, Bool.false_eq_true, ite_true, ite_false] at h00x h11x h00y h11y
    · grind
    · exact (prv_prv_ne_self_of_three_le (by omega) v.1 (by
          simp_all)).elim
    · exact (prv_prv_ne_self_of_three_le (by omega) v.1 (by
          simp_all)).elim
    · exact Prod.ext h00x h00y
  · have h01x := congrArg (fun z : FaceVertex N M true => z.val.1) h01
    have h10x := congrArg (fun z : FaceVertex N M true => z.val.1) h10
    have h01y := congrArg (fun z : FaceVertex N M true => z.val.2) h01
    have h10y := congrArg (fun z : FaceVertex N M true => z.val.2) h10
    simp [torusEndpointX0, torusEndpointX1, torusEndpointY0,
      torusEndpointY1] at h01x h10x h01y h10y
    cases hv : checker v <;> cases hw : checker w <;>
      simp only [hv, hw, Bool.false_eq_true, ite_true, ite_false] at h01x h10x h01y h10y
    · exact (prv_prv_ne_self_of_three_le (by omega) v.1 (by
          simp_all)).elim
    · exact (prv_prv_ne_self_of_three_le (by omega) v.2 (by
          simp_all)).elim
    · exact (prv_prv_ne_self_of_three_le (by omega) v.2 (by
          simp_all)).elim
    · exact (prv_prv_ne_self_of_three_le (by omega) v.1 (by
          simp_all)).elim

/-- The indexed medial site embeds as a simple edge of the primal diamond graph. -/
def torusIndexedEdgeEmbedding (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) :
    (Fin N × Fin M) ↪ (fullDiamondGraph hN hM).edgeSet where
  toFun v := ⟨Sym2.mk (faceEndpoint hN hM true v false)
      (faceEndpoint hN hM true v true), by
    rw [fullDiamondGraph, diamondOpenGraph, SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨⟨v, rfl, rfl⟩, ?_⟩
    intro hd
    simp [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hd
    exact torusEndpoints_ne hN hM hN4 v hd
  ⟩
  inj' := by
    intro v w hvw
    exact torusEndpointPair_injective hN hM hN4 hM4 v w
      (congrArg Subtype.val hvw)

/-- On periods at least four, every simple primal diamond edge has a unique
indexed medial site. -/
def torusIndexedEdgeEquiv (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) :
    (Fin N × Fin M) ≃ (fullDiamondGraph hN hM).edgeSet :=
  Equiv.ofBijective (torusIndexedEdgeEmbedding hN hM hN4 hM4) ⟨
    (torusIndexedEdgeEmbedding hN hM hN4 hM4).injective,
    by
      intro e
      have he := e.property
      simp only [fullDiamondGraph, diamondOpenGraph,
        SimpleGraph.edgeSet_fromEdgeSet] at he
      rcases he.1 with ⟨v, hv, hpair⟩
      exact ⟨v, Subtype.ext hpair.symm⟩⟩

def indexOpenSet (A : RCConfig N M) : Finset (Fin N × Fin M) :=
  Finset.univ.filter fun v => A v = true

def indexConfigurationEquiv (N M : ℕ) :
    RCConfig N M ≃ Finset (Fin N × Fin M) where
  toFun := indexOpenSet
  invFun := fun s v => decide (v ∈ s)
  left_inv := by
    intro A
    funext v
    simp [indexOpenSet]
  right_inv := by
    intro s
    ext v
    simp [indexOpenSet]

def finsetEquivOfEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃ Finset β where
  toFun := fun s => s.map e.toEmbedding
  invFun := fun s => s.map e.symm.toEmbedding
  left_inv := by
    intro s
    ext a
    simp
  right_inv := by
    intro s
    ext b
    simp

/-- The full indexed torus configuration is exactly a finite-graph edge set
once both periods are at least four. -/
def torusRCConfigurationEquiv (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) :
    RCConfig N M ≃ FK.Configuration (fullDiamondGraph hN hM) :=
  (indexConfigurationEquiv N M).trans
    (finsetEquivOfEquiv (torusIndexedEdgeEquiv hN hM hN4 hM4))

@[simp] theorem mem_torusRCConfigurationEquiv (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (A : RCConfig N M)
    (v : Fin N × Fin M) :
    torusIndexedEdgeEmbedding hN hM hN4 hM4 v ∈
        torusRCConfigurationEquiv hN hM hN4 hM4 A ↔ A v = true := by
  change torusIndexedEdgeEquiv hN hM hN4 hM4 v ∈
      (indexOpenSet A).map (torusIndexedEdgeEquiv hN hM hN4 hM4).toEmbedding ↔
        _
  rw [Finset.mem_map_equiv]
  simp [indexOpenSet]

theorem simpleConfiguration_eq_torusRCConfigurationEquiv
    (hN : Even N) (hM : Even M) (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (A : RCConfig N M) :
    simpleConfiguration hN hM A = torusRCConfigurationEquiv hN hM hN4 hM4 A := by
  ext e
  simp only [simpleConfiguration, Finset.mem_filter, Finset.mem_univ, true_and]
  let v := (torusIndexedEdgeEquiv hN hM hN4 hM4).symm e
  have hev : torusIndexedEdgeEmbedding hN hM hN4 hM4 v = e :=
    (torusIndexedEdgeEquiv hN hM hN4 hM4).apply_symm_apply e
  rw [← hev]
  constructor
  · rintro ⟨w, hw, hpair⟩
    have hwe : torusIndexedEdgeEmbedding hN hM hN4 hM4 w =
        torusIndexedEdgeEmbedding hN hM hN4 hM4 v := by
      apply Subtype.ext
      exact hpair.symm
    aesop
  · intro he
    have hv := (mem_torusRCConfigurationEquiv hN hM hN4 hM4 A v).1 he
    solve_by_elim

def torusRCFKParameters (q : Set.Ici (1 : ℝ)) : FK.Parameters :=
  ⟨q.val, q.property,
    ⟨(rcCriticalParameter q).val, criticalParameter_pos q, criticalParameter_lt_one q⟩⟩

local instance torusIndexedGraphFintype (hN : Even N) (hM : Even M) :
    Fintype (fullDiamondGraph hN hM).edgeSet := Fintype.ofFinite _

private theorem torusIndexedEdge_card (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) :
    Fintype.card (fullDiamondGraph hN hM).edgeSet = N * M := by
  rw [← Fintype.card_congr (torusIndexedEdgeEquiv hN hM hN4 hM4)]
  simp [Fintype.card_prod]

private theorem torusRCConfigurationEquiv_card (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (A : RCConfig N M) :
    (torusRCConfigurationEquiv hN hM hN4 hM4 A).card = openCount A := by
  simp [torusRCConfigurationEquiv, indexConfigurationEquiv, indexOpenSet,
    finsetEquivOfEquiv, openCount]

/-- For large even periods, the indexed torus weight `torusRCWeight`
(`Torus/DiamondGraph.lean`) is exactly the free FK
weight on the simple diamond torus graph. -/
theorem torusRCWeight_eq_fk_weight (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (A : RCConfig N M) :
    torusRCWeight hN hM q A =
      FK.weight (fullDiamondGraph hN hM) (torusRCFKParameters q)
        (FK.BoundaryCondition.free ∅)
        (torusRCConfigurationEquiv hN hM hN4 hM4 A) := by
  rw [Torus.torusRCWeight, FK.weight]
  have hcomp : clusterCount hN hM true A =
      FK.componentCount (fullDiamondGraph hN hM) (FK.BoundaryCondition.free ∅)
        (torusRCConfigurationEquiv hN hM hN4 hM4 A) := by
    rw [clusterCount_eq_componentCount,
      simpleConfiguration_eq_torusRCConfigurationEquiv]
  have hopen := torusRCConfigurationEquiv_card hN hM hN4 hM4 A
  have hclosed :
      Nat.card (fullDiamondGraph hN hM).edgeSet -
          (torusRCConfigurationEquiv hN hM hN4 hM4 A).card = closedCount A := by
    rw [Nat.card_eq_fintype_card, torusIndexedEdge_card hN hM hN4 hM4, hopen]
    have hsplit := openCount_add_closedCount A
    omega
  have hclosed' : Nat.card (fullDiamondGraph hN hM).edgeSet - openCount A =
      closedCount A := by
    omega
  rw [hcomp, hopen, hclosed', torusRCFKParameters, FK.edgeParameter]

end

section

attribute [local instance] FK.configurationMeasurableSpace
variable {N M : ℕ}

/-! # The large-period torus law as an ordinary finite FK law -/

local instance torusBridgeEdgeFintype (hN : Even N) (hM : Even M) :
    Fintype (fullDiamondGraph hN hM).edgeSet := Fintype.ofFinite _

/-- The free FK parameters corresponding to the critical torus parameter. -/
def torusRCBridgeParameters (q : Set.Ici (1 : ℝ)) : FK.Parameters :=
  torusRCFKParameters q

/-- Reindexing the torus PMF by the unique indexed-edge/simple-edge
equivalence gives the free finite FK PMF on the diamond torus. -/
theorem torusRCPMF_map_edgeEquiv (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1) :
    (torusRCPMF hN hM q).map (torusRCConfigurationEquiv hN hM hN4 hM4) =
      FK.law (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅) := FK.FiniteProbability.pmf_map_equiv_of_weight_eq
    (hw := torusRCWeight_pos hN hM q)
    (hv := FK.weight_pos (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
      (FK.BoundaryCondition.free ∅))
    (h := torusRCWeight_eq_fk_weight hN hM hN4 hM4 q)

/-- The indexed and graph partition functions agree under the edge bijection. -/
theorem torusRCPartition_eq_fk (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1) :
    torusRCPartition hN hM q =
      FK.partitionFunction (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅) := by
  let e := torusRCConfigurationEquiv hN hM hN4 hM4
  unfold torusRCPartition FK.partitionFunction FK.FiniteProbability.partition
  calc
    _ =
        ∑ A, FK.weight (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
          (FK.BoundaryCondition.free ∅) (e A) := by
            apply Finset.sum_congr rfl
            intro A _
            exact torusRCWeight_eq_fk_weight ..
    _ = _ := e.sum_comp _

/-- Every indexed configuration mass is the free FK configuration mass after
the unique edge reindexing. -/
theorem torusRCMass_eq_fk_configurationProbability (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (A : RCConfig N M) :
    torusRCMass hN hM q A =
      FK.configurationProbability (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅)
        (torusRCConfigurationEquiv hN hM hN4 hM4 A) := by
  rw [torusRCMass, FK.configurationProbability,
    torusRCWeight_eq_fk_weight,
    torusRCPartition_eq_fk hN hM hN4 hM4 q]
  rfl

/-- The torus probability measure is the image of the periodic free-boundary
FK measure under the edge-indexing equivalence. -/
theorem torusRCMeasure_map_edgeEquiv (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1) :
    Measure.map (torusRCConfigurationEquiv hN hM hN4 hM4)
        (torusRCMeasure hN hM q) =
      FK.measure (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅) := by
  have hmeasure := congrArg
    (fun p : PMF (FK.Configuration (fullDiamondGraph hN hM)) =>
      @PMF.toMeasure _ (FK.configurationMeasurableSpace (fullDiamondGraph hN hM)) p)
        (torusRCPMF_map_edgeEquiv hN hM hN4 hM4 q)
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete] at hmeasure
  assumption

/-- Event probabilities transport exactly through the indexed-edge equivalence. -/
theorem torusRCProbability_eq_fk_image (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (E : Set (RCConfig N M)) :
    torusRCProbability hN hM q E =
      (FK.measure (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅)).real
        (torusRCConfigurationEquiv hN hM hN4 hM4 '' E) := by
  rw [← torusRCMeasure_map_edgeEquiv hN hM hN4 hM4 q]
  unfold torusRCProbability Measure.real
  rw [Measure.map_apply Measurable.of_discrete MeasurableSpace.measurableSet_top, Set.preimage_image_eq _ (torusRCConfigurationEquiv hN hM hN4 hM4).injective]

end

section

variable {N M : ℕ}

/-! # Conditional finite-state laws on frozen torus edge fibers -/

local instance torusFiberGraphDecidableEq (hN : Even N) (hM : Even M) :
    DecidableEq (fullDiamondGraph hN hM).edgeSet := Classical.decEq _

local instance torusFiberRemainingFintype (hN : Even N) (hM : Even M)
    (R : FK.Configuration (fullDiamondGraph hN hM)) :
    Fintype (FK.RemainingConfiguration (fullDiamondGraph hN hM) R) := Fintype.ofFinite _

/-- The torus conditional law on the remaining edges when an exact state of
the removed edge set is fixed. We define it by normalizing the torus masses on
that fiber. -/
def torusRCFiberLaw (hN : Even N) (hM : Even M) (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (q : Set.Ici (1 : ℝ)) (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R) :
    PMF (FK.RemainingConfiguration (fullDiamondGraph hN hM) R) := FK.FiniteProbability.pmf
    (fun A => torusRCMass hN hM q
      ((torusRCConfigurationEquiv hN hM hN4 hM4).symm (A.val ∪ H.val)))
    (fun A => torusRCMass_pos hN hM q
      ((torusRCConfigurationEquiv hN hM hN4 hM4).symm (A.val ∪ H.val)))

private theorem torusRCFiberMass_eq_fk (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R)
    (A : FK.RemainingConfiguration (fullDiamondGraph hN hM) R) :
    torusRCMass hN hM q
        ((torusRCConfigurationEquiv hN hM hN4 hM4).symm (A.val ∪ H.val)) =
      FK.configurationProbability (fullDiamondGraph hN hM)
        (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
        (A.val ∪ H.val) := by
  simp [*, torusRCMass_eq_fk_configurationProbability]

/-- Conditioning the torus law on a complete exterior state gives exactly the
FK frozen-fiber law, hence the existing domain-Markov remaining-edge law with
the boundary partition induced by the frozen open edges. -/
theorem torusRCFiberLaw_eq_remainingLaw (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R) :
    torusRCFiberLaw hN hM hN4 hM4 q R H =
      FK.remainingLaw (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
        (FK.frozenBoundary (FK.BoundaryCondition.free ∅) H.val) R := by
  have hmass (A : FK.RemainingConfiguration (fullDiamondGraph hN hM) R) :=
    torusRCFiberMass_eq_fk hN hM hN4 hM4 q R H A
  have hden :
      ∑ A : FK.RemainingConfiguration (fullDiamondGraph hN hM) R,
        torusRCMass hN hM q
          ((torusRCConfigurationEquiv hN hM hN4 hM4).symm (A.val ∪ H.val)) =
      ∑ A : FK.RemainingConfiguration (fullDiamondGraph hN hM) R,
        FK.configurationProbability (fullDiamondGraph hN hM)
          (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
          (A.val ∪ H.val) := by
    simp [*]
  have hfiber : torusRCFiberLaw hN hM hN4 hM4 q R H =
      FK.frozenFiberLaw (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅) R H := by
    simp [torusRCFiberLaw, FK.frozenFiberLaw, FK.FiniteProbability.pmf_apply, FK.FiniteProbability.partition, hmass, hden]
  simp [hfiber, FK.frozenFiberLaw_eq_remainingLaw]

/-! # Conditional comparison and association on a torus edge fiber -/

local instance torusFiberComparisonRemainingFintype
    (hN : Even N) (hM : Even M)
    (R : FK.Configuration (fullDiamondGraph hN hM)) :
    Fintype (FK.RemainingConfiguration (fullDiamondGraph hN hM) R) := Fintype.ofFinite _

/-- For every fixed state of the removed torus edges, the conditional law on
the remaining edges dominates the free-boundary remaining law on that same
edge set for nonnegative increasing observables. -/
theorem torusRCFiberLaw_expectation_ge_free (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R)
    (f : FK.RemainingConfiguration (fullDiamondGraph hN hM) R → ℝ)
    (hf0 : ∀ A, 0 ≤ f A) (hf : Monotone f) :
    FK.FiniteProbability.expectation
        (torusRCFiberLaw hN hM hN4 hM4 q R H) f ≥
      FK.FiniteProbability.expectation
        (FK.remainingLaw (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
          (FK.BoundaryCondition.free ∅) R) f := by
  rw [torusRCFiberLaw_eq_remainingLaw]
  exact FK.remainingLaw_boundary_comparison (fullDiamondGraph hN hM)
    (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅)
    (FK.frozenBoundary (FK.BoundaryCondition.free ∅) H.val)
    (FK.boundary_le_frozenBoundary (FK.BoundaryCondition.free ∅) H.val)
    R f hf0 hf

/-- A fixed torus fiber has positive association for nonnegative increasing
observables, inherited from its exact FK remaining-edge law. -/
theorem torusRCFiberLaw_positive_association (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R)
    (f g : FK.RemainingConfiguration (fullDiamondGraph hN hM) R → ℝ)
    (hf0 : ∀ A, 0 ≤ f A) (hg0 : ∀ A, 0 ≤ g A)
    (hf : Monotone f) (hg : Monotone g) :
    FK.FiniteProbability.expectation
        (torusRCFiberLaw hN hM hN4 hM4 q R H) f *
      FK.FiniteProbability.expectation
        (torusRCFiberLaw hN hM hN4 hM4 q R H) g ≤
      FK.FiniteProbability.expectation
        (torusRCFiberLaw hN hM hN4 hM4 q R H) (fun A => f A * g A) := by
  rw [torusRCFiberLaw_eq_remainingLaw]
  apply FK.remainingLaw_positive_association <;> assumption

/-- Event probability of a PMF, expressed as its real expectation. -/
def torusRCFiberEventProbability {α : Type*} [Fintype α]
    (p : PMF α) (E : Set α) : ℝ :=
  FK.FiniteProbability.expectation p (E.indicator (fun _ => 1))

private theorem expectation_indicator_mul_indicator {α : Type*} [Fintype α]
    (p : PMF α) (E F : Set α) :
    FK.FiniteProbability.expectation p
        (fun A => E.indicator (fun _ => 1) A *
          F.indicator (fun _ => 1) A) =
      torusRCFiberEventProbability p (E ∩ F) := by
  grind [torusRCFiberEventProbability, FK.FiniteProbability.expectation, Set.indicator]

/-- On a fixed exterior-edge fiber, any increasing event has probability at
least its free-boundary probability on the same retained edge set. -/
theorem torusRCFiberEventProbability_ge_free (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R)
    (E : Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) R))
    (hE : IsUpperSet E) :
    torusRCFiberEventProbability (torusRCFiberLaw hN hM hN4 hM4 q R H) E ≥
      torusRCFiberEventProbability
        (FK.remainingLaw (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
          (FK.BoundaryCondition.free ∅) R) E := by
  apply torusRCFiberLaw_expectation_ge_free hN hM hN4 hM4 q R H
  · intro A
    by_cases hA : A ∈ E <;> simp [Set.indicator, hA]
  · intro A B hAB
    by_cases hA : A ∈ E
    · simp [Set.indicator, hA, hE hAB hA]
    · by_cases hB : B ∈ E <;> simp [Set.indicator, hA, hB]

theorem torusRCFiberEventProbability_nonneg {α : Type*} [Fintype α]
    (p : PMF α) (E : Set α) : 0 ≤ torusRCFiberEventProbability p E := by
  apply FK.FiniteProbability.expectation_nonneg
  grind [Set.indicator]

theorem torusRCFiberEventProbability_inter_ge_mul
    (hN : Even N) (hM : Even M) (hN4 : 4 ≤ N) (hM4 : 4 ≤ M)
    (q : Set.Ici 1) (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R)
    (E F : Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) R))
    (hE : IsUpperSet E) (hF : IsUpperSet F) :
    torusRCFiberEventProbability (torusRCFiberLaw hN hM hN4 hM4 q R H) E *
      torusRCFiberEventProbability (torusRCFiberLaw hN hM hN4 hM4 q R H) F ≤
    torusRCFiberEventProbability (torusRCFiberLaw hN hM hN4 hM4 q R H) (E ∩ F) := by
  have hindicator (S : Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) R))
      (hS : IsUpperSet S) :
      Monotone (S.indicator (fun _ => (1 : ℝ))) := by
    intro A B hAB
    by_cases hA : A ∈ S
    · simp [Set.indicator, hA, hS hAB hA]
    · by_cases hB : B ∈ S <;> simp [Set.indicator, hA, hB]
  rw [← expectation_indicator_mul_indicator]
  exact torusRCFiberLaw_positive_association hN hM hN4 hM4 q R H
    (E.indicator (fun _ => 1)) (F.indicator (fun _ => 1))
    (by
      intro A
      by_cases hA : A ∈ E <;> simp [Set.indicator, hA]) (by
      intro A
      by_cases hA : A ∈ F <;> simp [Set.indicator, hA]) (hindicator E hE) (hindicator F hF)

/-- FKG iterated over a finite family of increasing events on a fixed
conditioned torus fiber. Each factor can be replaced by a lower bound for its
free-boundary probability on the same retained edge set. -/
theorem torusRCFiberEventProbability_finset_inter_ge_prod
    {ι : Type*} [DecidableEq ι] (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R)
    (s : Finset ι)
    (E : ι → Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) R))
    (p : ι → ℝ)
    (hE : ∀ i, IsUpperSet (E i))
    (hp0 : ∀ i ∈ s, 0 ≤ p i)
    (hp : ∀ i ∈ s, p i ≤ torusRCFiberEventProbability
      (FK.remainingLaw (fullDiamondGraph hN hM) (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅) R) (E i)) :
    ∏ i ∈ s, p i ≤
      torusRCFiberEventProbability (torusRCFiberLaw hN hM hN4 hM4 q R H)
        {A | ∀ i ∈ s, A ∈ E i} := by
  induction s using Finset.induction_on with
  | empty =>
      simp [torusRCFiberEventProbability, FK.FiniteProbability.expectation_const]
  | @insert i s his ih =>
      have hs0 : ∀ j ∈ s, 0 ≤ p j := by
        intro j hj
        exact hp0 j (Finset.mem_insert_of_mem hj)
      have hmul := mul_le_mul ((hp i (Finset.mem_insert_self i s)).trans
          (torusRCFiberEventProbability_ge_free hN hM hN4 hM4 q R H
            (E i) (hE i))) (ih hs0 (by
              intro j hj
              exact hp j (Finset.mem_insert_of_mem hj)))
        (Finset.prod_nonneg hs0)
        (torusRCFiberEventProbability_nonneg _ (E i))
      have hassoc := torusRCFiberEventProbability_inter_ge_mul
        hN hM hN4 hM4 q R H (E i)
        {A | ∀ j ∈ s, A ∈ E j} (hE i) (by
          intro A B hAB hA j hj
          solve_by_elim)
      have hset : {A : FK.RemainingConfiguration (fullDiamondGraph hN hM) R |
          ∀ j ∈ insert i s, A ∈ E j} =
          E i ∩ {A | ∀ j ∈ s, A ∈ E j} := by
        ext A
        simp
      grind

end

end PottsDiscontinuity.TorusRC

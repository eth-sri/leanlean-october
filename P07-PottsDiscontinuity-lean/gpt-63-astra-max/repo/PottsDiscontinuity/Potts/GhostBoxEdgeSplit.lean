module

public import PottsDiscontinuity.FK.BoxComparison
public import PottsDiscontinuity.FK.EmbeddedBoundaryUpper
public import PottsDiscontinuity.Potts.SpinKernels

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Potts

open MeasureTheory Classical Filter

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-!
# Finite-energy lower bounds for closed edge sets

The FK single-edge finite-energy estimate iterates to a uniform lower bound
for every prescribed finite set of edges to be closed. In particular, four
specified edges have closed probability at least `(1 - p)^4`.
-/

/-- Configurations in which every edge in `F` is closed. -/
def allClosedEdges (F : Finset G.edgeSet) : Set (FK.Configuration G) :=
  {A | Disjoint F A}

/-- In any finite FK measure, each prescribed finite set of edges is closed
with probability at least `(1-p)` to the power of its cardinality. -/
theorem measure_allClosedEdges_lower_bound (q : FK.Parameters)
    (ξ : FK.BoundaryCondition V) (F : Finset G.edgeSet) :
    (1 - FK.edgeParameter q) ^ F.card ≤
      (FK.measure G q ξ (allClosedEdges F)).toReal := by
  let : DecidableEq G.edgeSet := Classical.decEq _
  induction F using Finset.induction_on with
  | empty =>
      simp [allClosedEdges]
  | @insert e F he ih =>
      have hrepr (z : Sym2 V) : z ∈ G.edgeSet →
          ∃ u v, ∃ huv : G.Adj u v, z = s(u, v) := by
        refine Sym2.inductionOn z ?_
        tauto
      obtain ⟨u, v, huv, hev⟩ := hrepr e.1 e.2
      have heq : e = ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := by
        apply Subtype.ext
        exact hev
      subst e
      have hstable : ∀ A : FK.Configuration G,
          A ∈ allClosedEdges F ↔
            A.erase ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ allClosedEdges F := by
        intro A
        constructor
        · intro h
          apply Finset.disjoint_left.mpr
          intro a haF haErase
          exact (Finset.disjoint_left.mp h) haF (Finset.mem_of_mem_erase haErase)
        · intro h
          apply Finset.disjoint_left.mpr
          intro a haF haA
          exact (Finset.disjoint_left.mp h) haF (Finset.mem_erase.mpr ⟨by
            intro hEq
            subst a
            contradiction, haA⟩)
      have hFE := FK.configurationProbability_edge_finite_energy_closed q ξ
        (allClosedEdges F) huv hstable
      have hEvent : allClosedEdges F ∩
          {A | ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∉ A} =
            allClosedEdges (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ F) := by
        ext A
        change Disjoint F A ∧
          ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∉ A ↔
            Disjoint (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ F) A
        grind
      rw [hEvent] at hFE
      have hpow : (1 - FK.edgeParameter q) ^ (insert ⟨s(u, v),
          G.mem_edgeSet.mpr huv⟩ F).card =
            (1 - FK.edgeParameter q) * (1 - FK.edgeParameter q) ^ F.card := by
        rw [Finset.card_insert_of_notMem he, pow_succ]
        ring
      rw [hpow]
      exact (mul_le_mul_of_nonneg_left ih (FK.one_sub_edgeParameter_pos q).le).trans hFE.1

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}
attribute [local instance] FK.configurationMeasurableSpace

/-! Conditional comparisons for the literal boundary correction. -/

/-- Conditioning an FK law on a decreasing event lowers every increasing
 event probability. The denominator is the actual probability of that event. -/
theorem conditioned_decreasing_event_le (q : FK.Parameters) (ξ : FK.BoundaryCondition V)
    (S B : Set (FK.Configuration G)) (hS : IsUpperSet S) (hB : IsLowerSet B)
    (hpos : 0 < (FK.measure G q ξ B).toReal) :
    (FK.measure G q ξ (S ∩ B)).toReal / (FK.measure G q ξ B).toReal ≤
      (FK.measure G q ξ S).toReal := by
  have hfkg := FK.measure_positive_association q ξ S Bᶜ hS hB.compl
  have hsplit := measureReal_inter_add_sdiff (μ := FK.measure G q ξ) (MeasurableSpace.measurableSet_top (s := Bᶜ))
  have hcompl := measureReal_compl (μ := FK.measure G q ξ)
    (MeasurableSpace.measurableSet_top (s := B))
  have hdiff : S \ Bᶜ = S ∩ B := by simp
  rw [hdiff] at hsplit
  simp [Measure.real, measure_univ, ENNReal.toReal_one] at hcompl
  rw [hcompl] at hfkg
  apply (div_le_iff₀ hpos).mpr
  change (FK.measure G q ξ (S ∩ Bᶜ)).toReal +
    (FK.measure G q ξ (S ∩ B)).toReal = (FK.measure G q ξ S).toReal at hsplit
  nlinarith

omit [Finite V] in
/-- The corner correction event is decreasing. -/
theorem isLowerSet_allClosedEdges (F : Finset G.edgeSet) : IsLowerSet (allClosedEdges F) := by
  intro A C hAC hC
  exact Finset.disjoint_of_subset_right hAC hC

/-- Algebraic form of the comparison squeeze, with a fixed positive lower
bound on the conditioning probabilities. -/
theorem conditioned_squeeze_bounds {u c g b δ : ℝ}
    (hδ : 0 < δ) (hδb : δ ≤ b) (hgu : g ≤ u) (hcu : u ≤ c)
    (hsplit : u ≤ b * g + (1 - b) * c) :
    u - (c - u) / δ ≤ g ∧ g ≤ u := by
  constructor
  · have := (le_div_iff₀ hδ).mpr (by nlinarith : (u - g) * δ ≤ c - u)
    linarith
  · exact hgu

/-- Ratio form of the numerical squeeze, retaining the joint mass as an atom. -/
theorem conditioned_ratio_squeeze_bounds {u c a b δ : ℝ}
    (hδ : 0 < δ) (hδb : δ ≤ b)
    (hau : a / b ≤ u) (huc : u ≤ c) (ht : u ≤ a + c * (1 - b)) :
    u - (c - u) / δ ≤ a / b ∧ a / b ≤ u := by
  apply conditioned_squeeze_bounds hδ hδb hau huc
  grind [mul_comm, div_mul_cancel₀]

end

section

variable {E D : Type*} [Fintype E] [Fintype D]

/-! Finite conditional probabilities and exterior-event decomposition. -/

local instance finiteConditioningMeasurable : MeasurableSpace E := ⊤
local instance finiteConditioningDiscrete : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩

theorem finite_filter_measure (p : PMF E) (B S : Set E)
    (h : ∃ a ∈ B, a ∈ p.support) :
    (p.filter B h).toMeasure S = p.toMeasure (S ∩ B) / p.toMeasure B := by
  have ht (a : E) : S.indicator (p.filter B h) a =
      (S ∩ B).indicator p a * (∑' b, B.indicator p b)⁻¹ := by
    by_cases hS : a ∈ S <;> by_cases hB : a ∈ B <;>
      simp [Set.indicator, PMF.filter_apply, hS, hB]
  simp [PMF.toMeasure_apply_fintype, ht, ← Finset.sum_mul, tsum_fintype, div_eq_mul_inv]

theorem finite_filter_measureReal (p : PMF E) (B S : Set E)
    (h : ∃ a ∈ B, a ∈ p.support) :
    (p.filter B h).toMeasure.real S = p.toMeasure.real (S ∩ B) / p.toMeasure.real B := by
  rw [Measure.real, finite_filter_measure, ENNReal.toReal_div]
  rfl

/-- Partitioning a finite probability by the value of a random variable. -/
theorem finite_measure_fibers (p : PMF E) (r : E → D) (S : Set E) (T : Set D) :
    p.toMeasure.real {e | e ∈ S ∧ r e ∈ T} =
      ∑ d : D, if d ∈ T then p.toMeasure.real (S ∩ {e | r e = d}) else 0 := by
  have h (U : Set E) : p.toMeasure.real U =
      ∑ e : E, if e ∈ U then (p e).toReal else 0 := by
    rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      aesop
    · intro e _
      by_cases he : e ∈ U <;> simp [Set.indicator, he, p.apply_ne_top]
  simp_rw [h]
  trans ∑ d : D, ∑ e : E,
    if d ∈ T then (if e ∈ S ∩ {e | r e = d} then (p e).toReal else 0) else 0
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    symm
    rw [Finset.sum_eq_single (r e)]
    · grind
    · grind
    · simp
  · apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∈ T <;> simp [hd]

end

section

variable {V W : Type*} [Finite V] [Finite W]

/-! Domain-Markov comparison retaining an arbitrary event on exterior edges. -/

variable (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W) (hGH : G.map f ≤ H)
attribute [local instance] FK.configurationMeasurableSpace
local instance outsideEdgeFintype : Fintype H.edgeSet := Fintype.ofFinite _
local instance outsideEdgeDecidable : DecidableEq H.edgeSet := Classical.decEq _
local instance outsideRemovedFintype (R : FK.Configuration H) :
    Fintype (FK.RemovedConfiguration H R) := Fintype.ofFinite _

/-- The joint probability of an increasing inner event and any outside event
is at most the wired-inner probability times the outside probability. -/
theorem embedded_joint_outside_le (q : FK.Parameters) (ξ : FK.BoundaryCondition W)
    (η : FK.BoundaryCondition V)
    (hpart : ∀ K : FK.RemovedConfiguration H (FK.subgraphRemovedEdges (G.map f) H),
      (FK.isolatedExtensionPullbackBoundary f (FK.frozenBoundary ξ K.val)).partition ≤
        η.partition)
    (S : Set (FK.Configuration G)) (hS : IsUpperSet S)
    (T : Set (FK.RemovedConfiguration H (FK.subgraphRemovedEdges (G.map f) H))) :
    (FK.measure H q ξ {C | FK.embeddedConfigurationRestriction G H f hGH C ∈ S ∧
      (FK.configurationSplitEquiv H (FK.subgraphRemovedEdges (G.map f) H) C).2 ∈ T}).toReal ≤
    (FK.measure G q η S).toReal *
      (FK.measure H q ξ {C |
        (FK.configurationSplitEquiv H (FK.subgraphRemovedEdges (G.map f) H) C).2 ∈ T}).toReal := by
  let R := FK.subgraphRemovedEdges (G.map f) H
  let r := fun C => (FK.configurationSplitEquiv H R C).2
  let U :=
    {C | FK.embeddedConfigurationRestriction G H f hGH C ∈ S}
  have hfiber (K : FK.RemovedConfiguration H R) :
      {C | r C = K} = FK.frozenStateEvent R K := by
    ext C
    exact Subtype.ext_iff
  have hbound (K : FK.RemovedConfiguration H R) :
      (FK.measure H q ξ (U ∩ {C | r C = K})).toReal ≤
      (FK.measure G q η S).toReal * (FK.measure H q ξ {C | r C = K}).toReal := by
    have hcond := FK.filteredConditionalEmbeddedEvent_measure_le_boundary
      G H f hGH q ξ K η (hpart K) S hS
    rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top MeasurableSpace.measurableSet_top] at hcond
    change ((FK.law H q ξ).filter (FK.frozenStateEvent R K)
      (FK.frozenStateEvent_support q ξ R K)).toMeasure.real U ≤ _ at hcond
    rw [finite_filter_measureReal] at hcond
    have hpos : 0 < (FK.measure H q ξ (FK.frozenStateEvent R K)).toReal := by
      apply ENNReal.toReal_pos
      · exact ((FK.measure_pos_iff H q ξ (FK.frozenStateEvent R K)).mpr
          ⟨K.val, Finset.inter_eq_left.mpr K.property⟩).ne'
      · exact measure_ne_top _ _
    rw [hfiber]
    exact (div_le_iff₀ hpos).mp hcond
  change (FK.law H q ξ).toMeasure.real {C | C ∈ U ∧ r C ∈ T} ≤
    (FK.measure G q η S).toReal * (FK.law H q ξ).toMeasure.real {C | r C ∈ T}
  rw [finite_measure_fibers]
  have hm := finite_measure_fibers (FK.law H q ξ) r Set.univ T
  simp [Set.mem_univ, true_and, Set.univ_inter] at hm
  rw [hm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro K _
  by_cases hK : K ∈ T
  · simp [hK, ite_true]
    exact hbound K
  · simp [hK]

/-- Exterior closed-edge corrections retain the wired-interior upper bound,
even after selecting the complement of the correction event. -/
theorem embedded_joint_not_allClosed_le (q : FK.Parameters) (ξ : FK.BoundaryCondition W)
    (B : Set V)
    (hclosed : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : W⦄, H.Adj (f x) y →
      ∃ z : V, f z = y ∧ G.Adj x z)
    (hξavoid : ∀ ⦃x : V⦄, x ∉ B → f x ∉ ξ.boundary)
    (F : Finset H.edgeSet) (hF : F ⊆ FK.subgraphRemovedEdges (G.map f) H)
    (S : Set (FK.Configuration G)) (hS : IsUpperSet S) :
    (FK.measure H q ξ ({C | FK.embeddedConfigurationRestriction G H f hGH C ∈ S} ∩
      (allClosedEdges F)ᶜ)).toReal ≤
    (FK.measure G q (FK.BoundaryCondition.wired B) S).toReal *
      (1 - (FK.measure H q ξ (allClosedEdges F)).toReal) := by
  let R := FK.subgraphRemovedEdges (G.map f) H
  let T : Set (FK.RemovedConfiguration H R) := {K | ¬ Disjoint F K.val}
  have hdisj (C : FK.Configuration H) : Disjoint F (C ∩ R) ↔ Disjoint F C := by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    grind
  have hcmp := embedded_joint_outside_le G H f hGH q ξ (FK.BoundaryCondition.wired B)
    (FK.isolatedExtensionPullback_frozenBoundary_partition_le_wired_of_closedInterior
      f hGH B hclosed ξ hξavoid) S hS T
  have ht (C : FK.Configuration H) := not_congr (hdisj C)
  have hevent : {C | (FK.configurationSplitEquiv H R C).2 ∈ T} =
      (allClosedEdges F)ᶜ := Set.ext ht
  have hjoint : {C | FK.embeddedConfigurationRestriction G H f hGH C ∈ S ∧
      (FK.configurationSplitEquiv H R C).2 ∈ T} =
      {C | FK.embeddedConfigurationRestriction G H f hGH C ∈ S} ∩ (allClosedEdges F)ᶜ := by
    ext C
    exact and_congr_right (fun _ => ht C)
  rw [hevent, hjoint] at hcmp
  have hc := measureReal_compl (μ := FK.measure H q ξ)
    (MeasurableSpace.measurableSet_top (s := allClosedEdges F))
  simp [Measure.real, measure_univ, ENNReal.toReal_one] at hc
  rw [hc] at hcmp
  exact hcmp

end

/-! Exact geometry of one ghost bond per boundary vertex of a square box. -/

theorem mem_box_iff (n : ℕ) (x : ℤ × ℤ) :
    x ∈ box n ↔ (-n ≤ x.1 ∧ x.1 ≤ n) ∧ -n ≤ x.2 ∧ x.2 ≤ n := by
  simp [box]

theorem box_subset_box_succ (n : ℕ) : box n ⊆ box (n + 1) := by
  intro x hx
  rw [mem_box_iff] at hx ⊢
  omega

theorem mem_vertexBoundary_box_iff (n : ℕ) (x : ℤ × ℤ) :
    x ∈ vertexBoundary (box n) ↔ x ∈ box n ∧
      (x.1 = -n ∨ x.1 = n ∨ x.2 = -n ∨ x.2 = n) := by
  constructor
  · rintro ⟨hx, y, hxy, hy⟩
    refine ⟨hx, ?_⟩
    rw [mem_box_iff] at hx
    rw [FK.squareLattice_adj_iff] at hxy
    by_contra h
    apply hy
    rw [mem_box_iff]
    omega
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rcases h with h | h | h | h
    · refine ⟨(x.1 - 1, x.2), ?_, ?_⟩
      · simp [FK.squareLattice_adj_iff]
      · rw [mem_box_iff]; omega
    · refine ⟨(x.1 + 1, x.2), ?_, ?_⟩
      · simp [FK.squareLattice_adj_iff]
      · rw [mem_box_iff]; omega
    · refine ⟨(x.1, x.2 - 1), ?_, ?_⟩
      · simp [FK.squareLattice_adj_iff]
      · rw [mem_box_iff]; omega
    · refine ⟨(x.1, x.2 + 1), ?_, ?_⟩
      · simp [FK.squareLattice_adj_iff]
      · rw [mem_box_iff]; omega

/-- The one-layer shell is exactly the wired boundary of the outer box. -/
theorem outer_shell_iff_boundary (n : ℕ) (x : ℤ × ℤ) (hx : x ∈ box (n + 1)) :
    x ∉ box n ↔ x ∈ vertexBoundary (box (n + 1)) := by
  rw [mem_vertexBoundary_box_iff, mem_box_iff, mem_box_iff]
  rw [mem_box_iff] at hx
  omega

/-- Retain the horizontal outward edge at corners, and the unique outward edge
at every other boundary vertex. This definition also selects one edge at radius zero. -/
def ghostOutwardNeighbor (n : ℕ) (x : BoundaryVertex (box n)) : ℤ × ℤ :=
  if x.val.val.1 = n then (n + 1, x.val.val.2)
  else if x.val.val.1 = -n then (-n - 1, x.val.val.2)
  else if x.val.val.2 = n then (x.val.val.1, n + 1)
  else (x.val.val.1, -n - 1)

theorem ghostOutwardNeighbor_adj (n : ℕ) (x : BoundaryVertex (box n)) :
    squareLattice.Adj x.val.val (ghostOutwardNeighbor n x) := by
  have hb := (mem_vertexBoundary_box_iff n x.val.val).mp x.property
  rw [FK.squareLattice_adj_iff]
  unfold ghostOutwardNeighbor
  split_ifs <;> dsimp <;> omega

theorem ghostOutwardNeighbor_not_mem (n : ℕ) (x : BoundaryVertex (box n)) :
    ghostOutwardNeighbor n x ∉ box n := by
  rw [mem_box_iff]
  unfold ghostOutwardNeighbor
  split_ifs <;> dsimp <;> omega

theorem ghostOutwardNeighbor_mem_outer (n : ℕ) (x : BoundaryVertex (box n)) :
    ghostOutwardNeighbor n x ∈ box (n + 1) := by
  have hx := (mem_box_iff n x.val.val).mp x.val.property
  rw [mem_box_iff]
  unfold ghostOutwardNeighbor
  split_ifs <;> dsimp <;> omega

abbrev OuterBoxEdge (n : ℕ) :=
  (squareLattice.induce (box (n + 1))).edgeSet

/-- The retained outward edge representing the boundary vertex's single ghost bond. -/
def ghostOutwardEdge (n : ℕ) (x : BoundaryVertex (box n)) : OuterBoxEdge n :=
  ⟨s(⟨x.val.val, box_subset_box_succ n x.val.property⟩,
      ⟨ghostOutwardNeighbor n x, ghostOutwardNeighbor_mem_outer n x⟩),
    (squareLattice.induce _).mem_edgeSet.mpr (ghostOutwardNeighbor_adj n x)⟩

theorem ghostOutwardEdge_injective (n : ℕ) : Function.Injective (ghostOutwardEdge n) := by
  intro x y h
  have he : s(x.val.val, ghostOutwardNeighbor n x) =
      s(y.val.val, ghostOutwardNeighbor n y) := 
    congrArg (fun e : OuterBoxEdge n => Sym2.map Subtype.val e.val) h
  rcases Sym2.eq_iff.mp he with ⟨hxy, _⟩ | ⟨hxy, _⟩
  · exact Subtype.ext (Subtype.ext hxy)
  · exact (ghostOutwardNeighbor_not_mem n y (hxy ▸ x.val.property)).elim

/-- Collapse exactly the outer wired boundary to the ghost. -/
def collapseOuterBox (n : ℕ) (x : ↥(box (n + 1) : Set (ℤ × ℤ))) :
    Option ↥(box n : Set (ℤ × ℤ)) :=
  if hx : x.val ∈ box n then some ⟨x.val, hx⟩ else none

@[simp] theorem collapseOuterBox_inner (n : ℕ) (x : ↥(box n : Set (ℤ × ℤ))) :
    collapseOuterBox n ⟨x.val, box_subset_box_succ n x.property⟩ = some x := by
  simp [collapseOuterBox]

@[simp] theorem collapseOuterBox_outward (n : ℕ) (x : BoundaryVertex (box n)) :
    collapseOuterBox n ⟨ghostOutwardNeighbor n x, ghostOutwardNeighbor_mem_outer n x⟩ = none := by
  simp [collapseOuterBox, ghostOutwardNeighbor_not_mem]

theorem collapseOuterBox_eq_none_iff (n : ℕ) (x : ↥(box (n + 1) : Set (ℤ × ℤ))) :
    collapseOuterBox n x = none ↔ x.val ∈ vertexBoundary (box (n + 1)) := by
  simp [collapseOuterBox, dite_eq_right_iff, Option.some_ne_none, imp_false, outer_shell_iff_boundary]

/-! The four corner edges omitted by the literal boundary term. -/

def cornerPoint (n : ℕ) (b : Bool × Bool) : ℤ × ℤ :=
  (if b.1 then n else -n, if b.2 then n else -n)

def cornerOutwardPoint (n : ℕ) (b : Bool × Bool) : ℤ × ℤ :=
  ((cornerPoint n b).1, if b.2 then n + 1 else -n - 1)

theorem cornerPoint_mem (n : ℕ) (b : Bool × Bool) : cornerPoint n b ∈ box n := by
  grind [mem_box_iff, cornerPoint]

theorem cornerOutwardPoint_mem (n : ℕ) (b : Bool × Bool) :
    cornerOutwardPoint n b ∈ box (n + 1) := by
  grind [mem_box_iff, cornerOutwardPoint, cornerPoint]

theorem cornerOutwardPoint_not_mem (n : ℕ) (b : Bool × Bool) :
    cornerOutwardPoint n b ∉ box n := by
  grind [mem_box_iff, cornerOutwardPoint, cornerPoint]

theorem cornerPoint_adj_outward (n : ℕ) (b : Bool × Bool) :
    squareLattice.Adj (cornerPoint n b) (cornerOutwardPoint n b) := by
  grind [FK.squareLattice_adj_iff, cornerOutwardPoint, cornerPoint]

/-- The vertical outward edge at a corner; the horizontal one is retained. -/
def cornerCutEdge (n : ℕ) (b : Bool × Bool) : OuterBoxEdge n :=
  ⟨s(⟨cornerPoint n b, box_subset_box_succ n (cornerPoint_mem n b)⟩,
      ⟨cornerOutwardPoint n b, cornerOutwardPoint_mem n b⟩),
    (squareLattice.induce _).mem_edgeSet.mpr (cornerPoint_adj_outward n b)⟩

theorem cornerPoint_injective (n : ℕ) (hn : 0 < n) : Function.Injective (cornerPoint n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  grind [cornerPoint]

theorem cornerCutEdge_injective (n : ℕ) (hn : 0 < n) : Function.Injective (cornerCutEdge n) := by
  intro b c h
  have he : s(cornerPoint n b, cornerOutwardPoint n b) =
      s(cornerPoint n c, cornerOutwardPoint n c) :=
    congrArg (fun e : OuterBoxEdge n => Sym2.map Subtype.val e.val) h
  rcases Sym2.eq_iff.mp he with ⟨hbc, _⟩ | ⟨hbc, _⟩
  · exact cornerPoint_injective n hn hbc
  · exact (cornerOutwardPoint_not_mem n c (hbc ▸ cornerPoint_mem n b)).elim

def cornerCutEdges (n : ℕ) : Finset (OuterBoxEdge n) := Finset.univ.image (cornerCutEdge n)

theorem card_cornerCutEdges (n : ℕ) (hn : 0 < n) : (cornerCutEdges n).card = 4 := by
  simp [cornerCutEdges, Finset.card_image_of_injective _ (cornerCutEdge_injective n hn)]

theorem cornerCutEdge_ne_ghostOutwardEdge (n : ℕ) (b : Bool × Bool)
    (x : BoundaryVertex (box n)) : cornerCutEdge n b ≠ ghostOutwardEdge n x := by
  intro h
  have he : s(cornerPoint n b, cornerOutwardPoint n b) =
      s(x.val.val, ghostOutwardNeighbor n x) :=
    congrArg (fun e : OuterBoxEdge n => Sym2.map Subtype.val e.val) h
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
  · have hfst := congrArg Prod.fst h2
    have hx := congrArg Prod.fst h1
    rcases b with ⟨b, c⟩
    cases b <;> cases c <;>
      dsimp [cornerOutwardPoint, cornerPoint] at hx hfst
    all_goals
      unfold ghostOutwardNeighbor at hfst
      split_ifs at hfst <;> dsimp at hfst <;> omega
  · exact (ghostOutwardNeighbor_not_mem n x (h1 ▸ cornerPoint_mem n b)).elim

/-- The event used in the outer wired conditioning, for positive inner radius. -/
def cornerClosureEvent (n : ℕ) : Set (FK.Configuration
    (squareLattice.induce (box (n + 1)))) :=
  allClosedEdges (cornerCutEdges n)

/-- The exact four-corner event has the uniform finite-energy lower bound. -/
theorem cornerClosureEvent_probability_lower_bound (q : FK.Parameters) (n : ℕ) (hn : 0 < n) :
    (1 - FK.edgeParameter q) ^ 4 ≤
      (FK.measure (squareLattice.induce (box (n + 1))) q
        (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box (n + 1))})
        (cornerClosureEvent n)).toReal := by
  have h := measure_allClosedEdges_lower_bound q
    (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box (n + 1))}) (cornerCutEdges n)
  rw [card_cornerCutEdges n hn] at h
  exact h

/-! Classification of the outer-box edges into literal bonds, cuts, and shell edges. -/

/-- Inclusion of the inner induced graph into the outer induced graph. -/
def innerBoxGraphEmbedding (n : ℕ) :
    squareLattice.induce (box n) ↪g
      squareLattice.induce (box (n + 1)) :=
  squareLattice.induceHomOfLE (fun _ hx => box_subset_box_succ n hx)

def innerBoxEdgeEmbedding (n : ℕ) :
    (squareLattice.induce (box n)).edgeSet ↪ OuterBoxEdge n :=
  (innerBoxGraphEmbedding n).mapEdgeSet

theorem innerBoxEdgeEmbedding_inside (n : ℕ)
    (e : (squareLattice.induce (box n)).edgeSet)
    (x : ↥(box (n + 1) : Set (ℤ × ℤ))) (hx : x ∈ (innerBoxEdgeEmbedding n e).val) :
    x.val ∈ box n := by
  obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hx
  exact ha ▸ a.property

def literalBondOuterEdge (n : ℕ) : LiteralBond (box n) → OuterBoxEdge n
  | .inl e => innerBoxEdgeEmbedding n e
  | .inr x => ghostOutwardEdge n x

theorem literalBondOuterEdge_injective (n : ℕ) : Function.Injective (literalBondOuterEdge n) := by
  intro a b h
  cases a with
  | inl e =>
      cases b with
      | inl f => exact congrArg Sum.inl ((innerBoxEdgeEmbedding n).injective h)
      | inr x =>
          exact (ghostOutwardNeighbor_not_mem n x
            (innerBoxEdgeEmbedding_inside n e _ (by
              rw [show innerBoxEdgeEmbedding n e = ghostOutwardEdge n x from h]
              exact Sym2.mem_mk_right ..))).elim
  | inr x =>
      cases b with
      | inl e =>
          exact (ghostOutwardNeighbor_not_mem n x
            (innerBoxEdgeEmbedding_inside n e _ (by
              rw [show innerBoxEdgeEmbedding n e = ghostOutwardEdge n x from h.symm]
              exact Sym2.mem_mk_right ..))).elim
      | inr y => exact congrArg Sum.inr (ghostOutwardEdge_injective n h)

/-- A crossing edge is either the retained ghost edge or the omitted vertical
edge at a corner. The positive-radius hypothesis excludes the singleton box. -/
theorem crossingEdge_classification (n : ℕ) (hn : 0 < n)
    (x : BoundaryVertex (box n)) (y : ℤ × ℤ)
    (hxy : squareLattice.Adj x.val.val y) (hy : y ∉ box n) :
    y = ghostOutwardNeighbor n x ∨
      ∃ b : Bool × Bool, x.val.val = cornerPoint n b ∧ y = cornerOutwardPoint n b := by
  have hx := (mem_box_iff n x.val.val).mp x.val.property
  rw [mem_box_iff] at hy
  rw [FK.squareLattice_adj_iff] at hxy
  by_cases hx1 : x.val.val.1 = n
  · by_cases hy1 : y.1 = n + 1
    · left
      rw [ghostOutwardNeighbor, ite_eq_left hx1]
      ext <;> (try dsimp) <;> omega
    · right
      by_cases hx2 : x.val.val.2 = n
      · refine ⟨(true, true), ?_, ?_⟩ <;> ext <;> dsimp [cornerPoint, cornerOutwardPoint] <;> omega
      · refine ⟨(true, false), ?_, ?_⟩ <;> ext <;> dsimp [cornerPoint, cornerOutwardPoint] <;> omega
  · by_cases hx1' : x.val.val.1 = -n
    · by_cases hy1 : y.1 = -n - 1
      · left
        rw [ghostOutwardNeighbor, ite_eq_right hx1, ite_eq_left hx1']
        ext <;> (try dsimp) <;> omega
      · right
        by_cases hx2 : x.val.val.2 = n
        · refine ⟨(false, true), ?_, ?_⟩ <;> ext <;> dsimp [cornerPoint, cornerOutwardPoint] <;> omega
        · refine ⟨(false, false), ?_, ?_⟩ <;> ext <;> dsimp [cornerPoint, cornerOutwardPoint] <;> omega
    · left
      rw [ghostOutwardNeighbor, ite_eq_right hx1, ite_eq_right hx1']
      split_ifs <;> ext <;> (try dsimp) <;> omega

def outerEdgeCoordinates (n : ℕ) (e : OuterBoxEdge n) : Sym2 (ℤ × ℤ) :=
  Sym2.map Subtype.val e.val

theorem outerEdgeCoordinates_injective (n : ℕ) : Function.Injective (outerEdgeCoordinates n) := by
  intro e f h
  apply Subtype.ext
  exact Sym2.map.injective
    Subtype.val_injective h

theorem literalBondOuterEdge_has_inner (n : ℕ) (b : LiteralBond (box n)) :
    ∃ x ∈ (literalBondOuterEdge n b).val, x.val ∈ box n := by
  cases b with
  | inl e =>
      refine ⟨innerBoxGraphEmbedding n e.val.out.1, ?_, e.val.out.1.property⟩
      exact Sym2.mem_map.mpr ⟨e.val.out.1, Sym2.out_fst_mem e.val, rfl⟩
  | inr x =>
      exact ⟨⟨x.val.val, box_subset_box_succ n x.val.property⟩,
        Sym2.mem_mk_left _ _, x.val.property⟩

theorem literalBondOuterEdge_ne_corner (n : ℕ) (b : LiteralBond (box n)) (c : Bool × Bool) :
    literalBondOuterEdge n b ≠ cornerCutEdge n c := by
  cases b with
  | inr x => exact (cornerCutEdge_ne_ghostOutwardEdge n c x).symm
  | inl e =>
      intro h
      exact cornerOutwardPoint_not_mem n c (innerBoxEdgeEmbedding_inside n e _ (by
        rw [show innerBoxEdgeEmbedding n e = cornerCutEdge n c from h]
        exact Sym2.mem_mk_right ..))

abbrev OuterShellEdge (n : ℕ) :=
  {e : OuterBoxEdge n // ∀ x ∈ e.val, x.val ∉ box n}

abbrev OuterEdgePiece (n : ℕ) := LiteralBond (box n) ⊕ ((Bool × Bool) ⊕ OuterShellEdge n)

def outerEdgeFromPiece (n : ℕ) : OuterEdgePiece n → OuterBoxEdge n
  | .inl b => literalBondOuterEdge n b
  | .inr (.inl b) => cornerCutEdge n b
  | .inr (.inr e) => e.val

private theorem literal_ne_shell (n : ℕ) (b : LiteralBond (box n)) (e : OuterShellEdge n) :
    literalBondOuterEdge n b ≠ e.val := by
  intro h
  obtain ⟨x, hx, hi⟩ := literalBondOuterEdge_has_inner n b
  simp_all [h, e.property]

private theorem corner_ne_shell (n : ℕ) (b : Bool × Bool) (e : OuterShellEdge n) :
    cornerCutEdge n b ≠ e.val := by
  intro h
  exact e.property _ (by
    rw [← h]
    exact Sym2.mem_mk_left ..) (cornerPoint_mem n b)

theorem outerEdgeFromPiece_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (outerEdgeFromPiece n) := by
  intro a b h
  cases a with
  | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (literalBondOuterEdge_injective n h)
      | inr b =>
          cases b with
          | inl c => exact (literalBondOuterEdge_ne_corner n a c h).elim
          | inr e => exact (literal_ne_shell n a e h).elim
  | inr a =>
      cases a with
      | inl c =>
          cases b with
          | inl a => exact (literalBondOuterEdge_ne_corner n a c h.symm).elim
          | inr b =>
              cases b with
              | inl d => exact congrArg (fun z => Sum.inr (Sum.inl z)) (cornerCutEdge_injective n hn h)
              | inr e => exact (corner_ne_shell n c e h).elim
      | inr e =>
          cases b with
          | inl a => exact (literal_ne_shell n a e h.symm).elim
          | inr b =>
              cases b with
              | inl c => exact (corner_ne_shell n c e h.symm).elim
              | inr f => exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext h)

private theorem crossingEdge_in_range (n : ℕ) (hn : 0 < n)
    (u v : ↥(box (n + 1) : Set (ℤ × ℤ)))
    (huv : squareLattice.Adj u.val v.val) (hu : u.val ∈ box n) (hv : v.val ∉ box n) :
    ∃ b : OuterEdgePiece n,
      outerEdgeFromPiece n b = ⟨s(u, v), (squareLattice.induce _).mem_edgeSet.mpr huv⟩ := by
  let x : BoundaryVertex (box n) := ⟨⟨u.val, hu⟩, hu, v.val, huv, hv⟩
  rcases crossingEdge_classification n hn x v.val huv hv with h | ⟨b, hb, hvb⟩
  · refine ⟨.inl (.inr x), ?_⟩
    apply outerEdgeCoordinates_injective n
    change s(u.val, ghostOutwardNeighbor n x) = s(u.val, v.val)
    simp_all
  · refine ⟨.inr (.inl b), ?_⟩
    apply outerEdgeCoordinates_injective n
    exact congrArg₂ Sym2.mk hb.symm hvb.symm

theorem outerEdgeFromPiece_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (outerEdgeFromPiece n) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
      have huv := (squareLattice.induce _).mem_edgeSet.mp he
      by_cases hu : u.val ∈ box n
      · by_cases hv : v.val ∈ box n
        · exact ⟨.inl (.inl ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), (squareLattice.induce _).mem_edgeSet.mpr huv⟩), rfl⟩
        · apply crossingEdge_in_range <;> assumption
      · by_cases hv : v.val ∈ box n
        · obtain ⟨b, hb⟩ := crossingEdge_in_range n hn v u huv.symm hv hu
          refine ⟨b, hb.trans ?_⟩
          simp
        · refine ⟨.inr (.inr ⟨⟨s(u, v), he⟩, ?_⟩), rfl⟩
          simp_all

/-- The exact edge-index decomposition used to sum out the wired shell and to
condition the four omitted corner bonds closed. -/
def outerBoxEdgeEquiv (n : ℕ) (hn : 0 < n) : OuterEdgePiece n ≃ OuterBoxEdge n :=
  Equiv.ofBijective (outerEdgeFromPiece n)
    ⟨outerEdgeFromPiece_injective n hn, outerEdgeFromPiece_surjective n hn⟩

section

variable {V : Type*}

/-! Infinite connection data with all infinite clusters in one marked class.
No assertion about uniqueness of infinite clusters is used or made. -/

/-- Collapse marked vertices to the distinguished ghost label; retain the
ordinary component label for every unmarked vertex. -/
def markedClusterLabel (R : Setoid V) (P : V → Prop) : Option V → Option (Quotient R)
  | none => none
  | some x => if P x then none else some (Quotient.mk R x)

/-- The partition obtained by merging all marked clusters with the ghost. -/
def markedClusterSetoid (R : Setoid V) (P : V → Prop) : Setoid (Option V) :=
  Setoid.ker (markedClusterLabel R P)

@[simp] theorem markedClusterSetoid_some_none (R : Setoid V) (P : V → Prop) (x : V) :
    markedClusterSetoid R P (some x) none ↔ P x := by
  change markedClusterLabel R P (some x) = markedClusterLabel R P none ↔ P x
  by_cases hx : P x <;> simp [markedClusterLabel, hx]

theorem markedClusterSetoid_some_some (R : Setoid V) (P : V → Prop)
    (hP : ∀ x y, R x y → (P x ↔ P y)) (x y : V) :
    markedClusterSetoid R P (some x) (some y) ↔ R x y ∨ P x ∧ P y := by
  change markedClusterLabel R P (some x) = markedClusterLabel R P (some y) ↔ _
  by_cases hx : P x <;> by_cases hy : P y
  · simp [markedClusterLabel, hx, hy]
  · have hr : ¬ R x y := fun h => hy ((hP x y h).mp hx)
    simp [markedClusterLabel, hx, hy, hr]
  · have hr : ¬ R x y := fun h => hx ((hP x y h).mpr hy)
    simp [markedClusterLabel, hx, hy, hr]
  · simp [markedClusterLabel, hx, hy, Quotient.eq]

/-- An open component reaches a vertex outside this finite box. -/
def clusterEscapesBox (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) (x : ℤ × ℤ) : Prop :=
  ∃ y, y ∉ box n ∧ H.Reachable x y

/-- The literal infinite-cluster event: infinitely many vertices are reachable. -/
def clusterIsInfinite (H : SimpleGraph (ℤ × ℤ)) (x : ℤ × ℤ) : Prop :=
  Set.Infinite {y | H.Reachable x y}

theorem clusterEscapesBox_saturated (H : SimpleGraph (ℤ × ℤ)) (n : ℕ)
    (x y : ℤ × ℤ) (hxy : H.Reachable x y) :
    clusterEscapesBox H n x ↔ clusterEscapesBox H n y := by
  constructor
  · rintro ⟨z, hz, hxz⟩
    exact ⟨z, hz, hxy.symm.trans hxz⟩
  · rintro ⟨z, hz, hyz⟩
    exact ⟨z, hz, hxy.trans hyz⟩

/-- Box escape is equivalent to infinitely many vertices in the component. -/
theorem clusterIsInfinite_iff_escapes (H : SimpleGraph (ℤ × ℤ)) (x : ℤ × ℤ) :
    clusterIsInfinite H x ↔ ∀ n, clusterEscapesBox H n x := by
  constructor
  · intro h n
    by_contra hn
    change ¬ ∃ y, y ∉ box n ∧ H.Reachable x y at hn
    push Not at hn
    apply h
    apply (box n).finite_toSet.subset
    grind
  · intro h hn
    obtain ⟨n, hn⟩ := (hn.eventually_all.mpr (fun y _ => FK.eventually_mem_box y)).exists
    obtain ⟨y, hy, hxy⟩ := h n
    grind

theorem clusterIsInfinite_saturated (H : SimpleGraph (ℤ × ℤ))
    (x y : ℤ × ℤ) (hxy : H.Reachable x y) :
    clusterIsInfinite H x ↔ clusterIsInfinite H y := by
  simp_rw [clusterIsInfinite_iff_escapes]
  exact forall_congr' (fun n => clusterEscapesBox_saturated H n x y hxy)

/-- The connection partition with the exterior of the finite box merged. -/
def exteriorMergedSetoid (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) : Setoid (Option (ℤ × ℤ)) :=
  markedClusterSetoid H.reachableSetoid (clusterEscapesBox H n)

/-- Finite clusters retain their actual connection classes, and every infinite
cluster belongs to the ghost class. Distinct infinite clusters are merged. -/
def infiniteMergedSetoid (H : SimpleGraph (ℤ × ℤ)) : Setoid (Option (ℤ × ℤ)) :=
  markedClusterSetoid H.reachableSetoid (clusterIsInfinite H)

@[simp] theorem infiniteMergedSetoid_some_none (H : SimpleGraph (ℤ × ℤ)) (x : ℤ × ℤ) :
    infiniteMergedSetoid H (some x) none ↔ clusterIsInfinite H x :=
  markedClusterSetoid_some_none _ _ _

theorem infiniteMergedSetoid_some_some (H : SimpleGraph (ℤ × ℤ)) (x y : ℤ × ℤ) :
    infiniteMergedSetoid H (some x) (some y) ↔
      H.Reachable x y ∨ clusterIsInfinite H x ∧ clusterIsInfinite H y :=
  markedClusterSetoid_some_some _ _ (clusterIsInfinite_saturated H) x y

theorem exteriorMergedSetoid_some_some (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) (x y : ℤ × ℤ) :
    exteriorMergedSetoid H n (some x) (some y) ↔
      H.Reachable x y ∨ clusterEscapesBox H n x ∧ clusterEscapesBox H n y :=
  markedClusterSetoid_some_some H.reachableSetoid (clusterEscapesBox H n)
    (clusterEscapesBox_saturated H n) x y

/-- Deterministic merged connection data is the decreasing exterior limit.
This statement makes no uniqueness assertion for infinite clusters. -/
theorem exteriorMergedSetoid_limit (H : SimpleGraph (ℤ × ℤ)) (a b : Option (ℤ × ℤ)) :
    (∀ n, exteriorMergedSetoid H n a b) ↔ infiniteMergedSetoid H a b := by
  cases a with
  | none =>
    cases b with
    | none => simp
    | some y =>
      have hswap (R : Setoid (Option (ℤ × ℤ))) : R none (some y) ↔ R (some y) none :=
        ⟨R.symm, R.symm⟩
      have hmid : (∀ n, exteriorMergedSetoid H n (some y) none) ↔
          infiniteMergedSetoid H (some y) none := by
        change (∀ n, markedClusterSetoid H.reachableSetoid (clusterEscapesBox H n) (some y) none) ↔
          _
        simp [clusterIsInfinite_iff_escapes]
      simp_all
  | some x =>
    cases b with
    | none =>
      change (∀ n, markedClusterSetoid H.reachableSetoid (clusterEscapesBox H n) (some x) none) ↔
        _
      simp [clusterIsInfinite_iff_escapes]
    | some y =>
      simp [exteriorMergedSetoid_some_some, infiniteMergedSetoid_some_some]
      by_cases hxy : H.Reachable x y
      · simp_all
      · simp [hxy, clusterIsInfinite_iff_escapes, forall_and]

end

/-! Finite wired connection graphs bracket the merged infinite relation. -/

/-- Restrict to the box and identify every exterior vertex with the ghost. -/
def boxGhostProjection (n : ℕ) : Option (ℤ × ℤ) → Option ↥(box n : Set (ℤ × ℤ))
  | none => none
  | some x => if hx : x ∈ box n then some ⟨x, hx⟩ else none

def boxGhostLift (n : ℕ) : Option ↥(box n : Set (ℤ × ℤ)) → Option (ℤ × ℤ) :=
  Option.map Subtype.val

/-- The actual induced open graph, with every boundary vertex joined to one ghost. -/
def finiteWiredConnectionGraph (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) :
    SimpleGraph (Option ↥(box n : Set (ℤ × ℤ))) where
  Adj
    | none, none => False
    | some x, some y => H.Adj x.val y.val
    | some x, none => x.val ∈ vertexBoundary (box n)
    | none, some y => y.val ∈ vertexBoundary (box n)
  symm := by
    constructor
    intro x y hxy
    cases x <;> cases y
    · exact hxy
    · exact hxy
    · exact hxy
    · exact hxy.symm
  loopless := by
    constructor
    intro x h
    cases x
    · exact h
    · exact H.irrefl h

/-- The finite wired partition read on the whole lattice and its ghost. -/
def localWiredSetoid (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) : Setoid (Option (ℤ × ℤ)) :=
  (finiteWiredConnectionGraph H n).reachableSetoid.comap (boxGhostProjection n)

private theorem localWiredSetoid_adj (H : SimpleGraph (ℤ × ℤ)) (hH : H ≤ squareLattice)
    (n : ℕ) {x y : ℤ × ℤ} (hxy : H.Adj x y) :
    localWiredSetoid H n (some x) (some y) := by
  change (finiteWiredConnectionGraph H n).Reachable
    (boxGhostProjection n (some x)) (boxGhostProjection n (some y))
  by_cases hx : x ∈ box n <;> by_cases hy : y ∈ box n
  · simp [boxGhostProjection, hx, hy, dite_true]
    exact (show (finiteWiredConnectionGraph H n).Adj (some ⟨x, hx⟩) (some ⟨y, hy⟩) from hxy).reachable
  · simp [boxGhostProjection, hx, hy, dite_true, dite_false]
    exact (show (finiteWiredConnectionGraph H n).Adj (some ⟨x, hx⟩) none from
      ⟨hx, y, hH hxy, hy⟩).reachable
  · simp [boxGhostProjection, hx, hy, dite_true, dite_false]
    exact (show (finiteWiredConnectionGraph H n).Adj none (some ⟨y, hy⟩) from
      ⟨hy, x, (hH hxy).symm, hx⟩).reachable
  · simp [boxGhostProjection, hx, hy, dite_false]

theorem localWiredSetoid_of_reachable (H : SimpleGraph (ℤ × ℤ)) (hH : H ≤ squareLattice)
    (n : ℕ) {x y : ℤ × ℤ} (hxy : H.Reachable x y) :
    localWiredSetoid H n (some x) (some y) := by
  have hle : H.reachableSetoid ≤ (localWiredSetoid H n).comap some :=
    FK.reachableSetoid_le_of_adj H _ (localWiredSetoid_adj H hH n)
  exact hle hxy

private theorem localWiredSetoid_of_outside (H : SimpleGraph (ℤ × ℤ)) (n : ℕ)
    {x : ℤ × ℤ} (hx : x ∉ box n) : localWiredSetoid H n (some x) none := by
  change (finiteWiredConnectionGraph H n).Reachable
    (boxGhostProjection n (some x)) (boxGhostProjection n none)
  simp [boxGhostProjection, hx, dite_false]

private theorem localWiredSetoid_of_escape (H : SimpleGraph (ℤ × ℤ)) (hH : H ≤ squareLattice)
    (n : ℕ) {x : ℤ × ℤ} (hx : clusterEscapesBox H n x) :
    localWiredSetoid H n (some x) none := by
  obtain ⟨y, hy, hxy⟩ := hx
  exact (localWiredSetoid H n).trans (localWiredSetoid_of_reachable H hH n hxy)
    (localWiredSetoid_of_outside H n hy)

/-- Merging the actual exterior can only add fewer connections than wiring
all vertices on the finite box boundary. -/
theorem exteriorMergedSetoid_le_localWired (H : SimpleGraph (ℤ × ℤ)) (hH : H ≤ squareLattice)
    (n : ℕ) : exteriorMergedSetoid H n ≤ localWiredSetoid H n := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => simp
    | some y =>
      exact (localWiredSetoid H n).symm (localWiredSetoid_of_escape H hH n
        (markedClusterSetoid_some_none _ _ y |>.mp
          ((exteriorMergedSetoid H n).symm hab)))
  | some x =>
    cases b with
    | none =>
      exact localWiredSetoid_of_escape H hH n ((markedClusterSetoid_some_none _ _ x).mp hab)
    | some y =>
      rcases (exteriorMergedSetoid_some_some H n x y).mp hab with hxy | ⟨hx, hy⟩
      · apply localWiredSetoid_of_reachable <;> assumption
      · exact (localWiredSetoid H n).trans (localWiredSetoid_of_escape H hH n hx)
          ((localWiredSetoid H n).symm (localWiredSetoid_of_escape H hH n hy))

private theorem finiteWired_reachable_le_exterior (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) :
    (finiteWiredConnectionGraph H (n + 1)).reachableSetoid ≤
      (exteriorMergedSetoid H n).comap (boxGhostLift (n + 1)) := by
  apply FK.reachableSetoid_le_of_adj
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => exact hab.elim
    | some y =>
      apply (exteriorMergedSetoid H n).symm
      exact (markedClusterSetoid_some_none _ _ _).mpr ⟨y.val,
        (outer_shell_iff_boundary n y.val y.property).mpr hab, .refl _⟩
  | some x =>
    cases b with
    | none =>
      exact (markedClusterSetoid_some_none _ _ _).mpr ⟨x.val,
        (outer_shell_iff_boundary n x.val x.property).mpr hab, .refl _⟩
    | some y => exact (exteriorMergedSetoid_some_some H n x.val y.val).mpr (Or.inl (show H.Adj x.val y.val from hab).reachable)

private theorem exterior_related_projection (H : SimpleGraph (ℤ × ℤ)) (n : ℕ)
    (a : Option (ℤ × ℤ)) :
    exteriorMergedSetoid H n a (boxGhostLift (n + 1) (boxGhostProjection (n + 1) a)) := by
  cases a with
  | none => solve_by_elim
  | some x =>
    by_cases hx : x ∈ box (n + 1)
    · simp [boxGhostProjection, hx, dite_true, boxGhostLift, Option.map_some]
    · have hxn := fun h => hx (box_subset_box_succ n h)
      simp [boxGhostProjection, hx, dite_false, boxGhostLift, Option.map_none]; exact (markedClusterSetoid_some_none _ _ _).mpr ⟨x, hxn, .refl _⟩

/-- Wiring the larger box adds no connections beyond merging all components
which reach the exterior of the smaller box. -/
theorem localWiredSetoid_succ_le_exterior (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) :
    localWiredSetoid H (n + 1) ≤ exteriorMergedSetoid H n := by
  intro a b hab
  exact (exteriorMergedSetoid H n).trans (exterior_related_projection H n a)
    ((exteriorMergedSetoid H n).trans (finiteWired_reachable_le_exterior H n hab)
      ((exteriorMergedSetoid H n).symm (exterior_related_projection H n b)))

/-- The finite wired partitions have precisely the merged infinite limit. -/
theorem localWiredSetoid_limit (H : SimpleGraph (ℤ × ℤ)) (hH : H ≤ squareLattice)
    (a b : Option (ℤ × ℤ)) :
    (∀ n, localWiredSetoid H n a b) ↔ infiniteMergedSetoid H a b := by
  constructor
  · intro h
    apply (exteriorMergedSetoid_limit H a b).mp
    intro n
    exact localWiredSetoid_succ_le_exterior H n (h (n + 1))
  · intro h n
    exact exteriorMergedSetoid_le_localWired H hH n ((exteriorMergedSetoid_limit H a b).mpr h n)

theorem localWiredSetoid_antitone (H : SimpleGraph (ℤ × ℤ)) (hH : H ≤ squareLattice) :
    Antitone (localWiredSetoid H) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (localWiredSetoid_succ_le_exterior H n).trans (exteriorMergedSetoid_le_localWired H hH n)

end PottsDiscontinuity.Potts

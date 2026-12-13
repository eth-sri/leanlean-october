module

public import PottsDiscontinuity.FK.LimitTranslation
public import PottsDiscontinuity.Potts.GhostBoxLaw
public import PottsDiscontinuity.Potts.SpinObservation

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Potts

open Classical MeasureTheory Filter Topology

section

attribute [local instance] FK.configurationMeasurableSpace

/-! The domain comparison for the actual frozen boxes and corner correction. -/

 theorem box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n := by
  intro x hx
  rw [mem_box_iff] at hx ⊢
  omega

def nestedBoxEmbedding {m n : ℕ} (h : m ≤ n) :
    ↥(box m : Set (ℤ × ℤ)) ↪ ↥(box n : Set (ℤ × ℤ)) :=
  (squareLattice.induceHomOfLE (fun _ hx => box_mono h hx)).toEmbedding

theorem nestedBox_map_le {m n : ℕ} (h : m ≤ n) :
    (squareLattice.induce (box m)).map (nestedBoxEmbedding h) ≤
      squareLattice.induce (box n) := by
  intro x y hxy
  rw [SimpleGraph.map_adj] at hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
  exact hab

theorem nestedBox_interior_closed {m n : ℕ} (h : m ≤ n)
    {x : ↥(box m : Set (ℤ × ℤ))} (hx : x.val ∉ vertexBoundary (box m))
    {y : ↥(box n : Set (ℤ × ℤ))}
    (hxy : (squareLattice.induce _).Adj (nestedBoxEmbedding h x) y) :
    ∃ z : ↥(box m : Set (ℤ × ℤ)), nestedBoxEmbedding h z = y ∧
      (squareLattice.induce _).Adj x z := ⟨⟨y.val, by
    by_contra hn
    exact hx ⟨x.property, y.val, hxy, hn⟩⟩, Subtype.ext rfl, hxy⟩

theorem nestedBox_avoids_boundary {m n : ℕ} (h : m ≤ n)
    {x : ↥(box m : Set (ℤ × ℤ))} (hx : x.val ∉ vertexBoundary (box m)) :
    (nestedBoxEmbedding h x).val ∉ vertexBoundary (box n) := by
  rintro ⟨_, y, hxy, hy⟩
  exact hx ⟨x.property, y, hxy, fun hym => hy (box_mono h hym)⟩

theorem cornerPoint_not_mem_smaller {m n : ℕ} (h : m < n) (b : Bool × Bool) :
    cornerPoint n b ∉ box m := by
  grind [mem_box_iff, cornerPoint]

/-- The four correction edges are exterior to every strictly smaller box. -/
theorem cornerCutEdges_subset_removed {m n : ℕ} (h : m < n) :
    cornerCutEdges n ⊆ FK.subgraphRemovedEdges
      ((squareLattice.induce (box m)).map
        (nestedBoxEmbedding (show m ≤ n + 1 by omega)))
      (squareLattice.induce (box (n + 1))) := by
  intro e he
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
  rw [FK.mem_subgraphRemovedEdges]
  intro he
  have he' := ((squareLattice.induce (box m)).map
    (nestedBoxEmbedding (show m ≤ n + 1 by omega))).mem_edgeSet.mp he
  rw [SimpleGraph.map_adj] at he'
  obtain ⟨x, y, _, hxb, _⟩ := he'
  have hx : x.val = cornerPoint n b := congrArg Subtype.val hxb
  exact cornerPoint_not_mem_smaller h b (hx ▸ x.property)

/-- Reading an event on a smaller frozen box from a larger configuration. -/
def nestedBoxEvent {m n : ℕ} (h : m ≤ n)
    (S : Set (FK.Configuration (squareLattice.induce (box m)))) :
    Set (FK.Configuration (squareLattice.induce (box n))) :=
  {C | FK.embeddedConfigurationRestriction _ _ (nestedBoxEmbedding h) (nestedBox_map_le h) C ∈ S}

theorem nestedBoxEvent_upper {m n : ℕ} (h : m ≤ n)
    (S : Set (FK.Configuration (squareLattice.induce (box m))))
    (hS : IsUpperSet S) : IsUpperSet (nestedBoxEvent h S) := by
  intro C D hCD hC
  exact hS (FK.embeddedConfigurationRestriction_monotone _ _ _ _ hCD) hC

/-- The lower-comparison input with all geometry discharged: the corner
correction lies outside the smaller box. -/
theorem corner_corrected_box_joint_comparison (θ : FK.Parameters) {m n : ℕ} (h : m < n)
    (S : Set (FK.Configuration (squareLattice.induce (box m))))
    (hS : IsUpperSet S) :
    (FK.measure _ θ (outerBoxWiring n)
      (nestedBoxEvent (show m ≤ n + 1 by omega) S ∩ (cornerClosureEvent n)ᶜ)).toReal ≤
    (FK.measure _ θ (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box m)}) S).toReal *
      (1 - (FK.measure _ θ (outerBoxWiring n) (cornerClosureEvent n)).toReal) := embedded_joint_not_allClosed_le _ _
    (nestedBoxEmbedding (show m ≤ n + 1 by omega)) (nestedBox_map_le _)
    θ (outerBoxWiring n) {x | x.val ∈ vertexBoundary (box m)}
    (fun _ hx _ => nestedBox_interior_closed _ hx)
    (fun _ => nestedBox_avoids_boundary _)
    (cornerCutEdges n) (cornerCutEdges_subset_removed h) S hS

/-- The upper-comparison input for the actual four-corner correction. -/
theorem corner_corrected_box_conditional_le (θ : FK.Parameters) {m n : ℕ} (h : m < n)
    (S : Set (FK.Configuration (squareLattice.induce (box m))))
    (hS : IsUpperSet S) :
    (FK.measure _ θ (outerBoxWiring n)
      (nestedBoxEvent (show m ≤ n + 1 by omega) S ∩ cornerClosureEvent n)).toReal /
        (FK.measure _ θ (outerBoxWiring n) (cornerClosureEvent n)).toReal ≤
    (FK.measure _ θ (outerBoxWiring n)
      (nestedBoxEvent (show m ≤ n + 1 by omega) S)).toReal := by
  apply conditioned_decreasing_event_le θ (outerBoxWiring n) _ _
    (nestedBoxEvent_upper _ S hS) (isLowerSet_allClosedEdges _)
  exact (pow_pos (FK.one_sub_edgeParameter_pos θ) 4).trans_le
    (cornerClosureEvent_probability_lower_bound θ n (by omega))

/-- Total probability and domain Markov give the other half of the squeeze. -/
theorem corner_corrected_box_total_comparison (θ : FK.Parameters) {m n : ℕ} (h : m < n)
    (S : Set (FK.Configuration (squareLattice.induce (box m))))
    (hS : IsUpperSet S) :
    (FK.measure _ θ (outerBoxWiring n)
      (nestedBoxEvent (show m ≤ n + 1 by omega) S)).toReal ≤
    (FK.measure _ θ (outerBoxWiring n)
      (nestedBoxEvent (show m ≤ n + 1 by omega) S ∩ cornerClosureEvent n)).toReal +
    (FK.measure _ θ (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box m)}) S).toReal *
      (1 - (FK.measure _ θ (outerBoxWiring n) (cornerClosureEvent n)).toReal) := by
  have hc := corner_corrected_box_joint_comparison θ h S hS
  have hs := measureReal_inter_add_sdiff (μ := FK.measure _ θ (outerBoxWiring n))
    (s := nestedBoxEvent (show m ≤ n + 1 by omega) S)
    (MeasurableSpace.measurableSet_top (s := cornerClosureEvent n))
  change _ + (FK.measure _ θ (outerBoxWiring n) (nestedBoxEvent (show m ≤ n + 1 by omega) S ∩ (cornerClosureEvent n)ᶜ)).toReal = _ at hs; simp [Measure.real] at hs; linarith

/-- Quantitative corner-conditioning squeeze on every increasing inner event. -/
theorem corner_corrected_box_squeeze (θ : FK.Parameters) {m n : ℕ} (h : m < n)
    (S : Set (FK.Configuration (squareLattice.induce (box m))))
    (hS : IsUpperSet S) :
    let E := nestedBoxEvent (show m ≤ n + 1 by omega) S
    let μ := FK.measure (squareLattice.induce (box (n + 1))) θ (outerBoxWiring n)
    let u := (μ E).toReal
    let c := (FK.measure _ θ (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box m)}) S).toReal
    let g := (μ (E ∩ cornerClosureEvent n)).toReal / (μ (cornerClosureEvent n)).toReal
    u - (c - u) / (1 - FK.edgeParameter θ) ^ 4 ≤ g ∧ g ≤ u := by
  dsimp
  exact conditioned_ratio_squeeze_bounds (pow_pos (FK.one_sub_edgeParameter_pos θ) 4)
    (cornerClosureEvent_probability_lower_bound θ n (by omega))
    (corner_corrected_box_conditional_le θ h S hS)
      (FK.embeddedConfigurationRestriction_preimage_measure_le_wired_of_closedInterior
        (nestedBoxEmbedding (show m ≤ n + 1 by omega)) (nestedBox_map_le _)
        θ (outerBoxWiring n) {x | x.val ∈ vertexBoundary (box m)}
        (fun _ hx _ => nestedBox_interior_closed _ hx)
        (fun _ => nestedBox_avoids_boundary _) S hS)
    (corner_corrected_box_total_comparison θ h S hS)

end

/-! Actual free connection data is the increasing limit of finite open paths. -/

/-- Retain precisely the open edges whose endpoints belong to the box.
Exterior vertices remain isolated vertices of the common carrier. -/
def localFreeGraph (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) : SimpleGraph (ℤ × ℤ) where
  Adj x y := H.Adj x y ∧ x ∈ box n ∧ y ∈ box n
  symm := by
    constructor
    rintro x y ⟨hxy, hx, hy⟩
    exact ⟨hxy.symm, hy, hx⟩
  loopless := by
    constructor
    intro x h
    exact H.irrefl h.1

theorem localFreeGraph_le (H : SimpleGraph (ℤ × ℤ)) (n : ℕ) : localFreeGraph H n ≤ H :=
  fun _ _ h => h.1

theorem localFreeGraph_mono (H : SimpleGraph (ℤ × ℤ)) : Monotone (localFreeGraph H) := by
  intro m n hmn x y hxy
  exact ⟨hxy.1, box_mono hmn hxy.2.1, box_mono hmn hxy.2.2⟩

theorem localFreeGraph_reachable_mono (H : SimpleGraph (ℤ × ℤ)) (x y : ℤ × ℤ) :
    Monotone (fun n => (localFreeGraph H n).Reachable x y) := by
  intro m n hmn hxy
  exact hxy.mono (localFreeGraph_mono H hmn)

/-- Every actual open path is contained in a finite box. -/
theorem reachable_iff_exists_localFree (H : SimpleGraph (ℤ × ℤ)) (x y : ℤ × ℤ) :
    H.Reachable x y ↔ ∃ n, (localFreeGraph H n).Reachable x y := by
  constructor
  · rintro ⟨w⟩
    have he : ∀ᶠ n : ℕ in atTop, ∀ z ∈ w.support, z ∈ box n := by
      simpa [List.mem_toFinset] using
        (eventually_all_finset w.support.toFinset).mpr (fun z _ => FK.eventually_mem_box z)
    obtain ⟨n, hn⟩ := he.exists
    let f : H.induce (box n) →g localFreeGraph H n :=
      { toFun := Subtype.val
        map_rel' := fun {a b} hab => ⟨hab, a.property, b.property⟩ }
    exact ⟨n, ⟨(w.induce (box n) hn).map f⟩⟩
  · rintro ⟨n, hxy⟩
    exact hxy.mono (localFreeGraph_le H n)

/-- On finitely many observed pairs, all actual connections eventually appear
simultaneously in the finite-box graph. -/
theorem finite_free_connections_eventually (H : SimpleGraph (ℤ × ℤ))
    (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ F,
      ((localFreeGraph H n).Reachable z.1 z.2 ↔ H.Reachable z.1 z.2) := by
  apply (eventually_all_finset F).mpr
  intro z _
  by_cases h : H.Reachable z.1 z.2
  · obtain ⟨m, hm⟩ := (reachable_iff_exists_localFree H z.1 z.2).mp h
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨fun _ => h, fun _ => localFreeGraph_reachable_mono H z.1 z.2 hn hm⟩
  · exact Filter.Eventually.of_forall (fun n =>
      ⟨fun hn => (h (hn.mono (localFreeGraph_le H n))).elim, fun hn => (h hn).elim⟩)

section

attribute [local instance] FK.configurationMeasurableSpace

/-! Whole-lattice extensions and cylinders for the literal ghost law. -/

/-- Open exterior extension, retaining all sampled internal bonds. -/
def openExtension (V : Finset (ℤ × ℤ))
    (C : FK.Configuration (squareLattice.induce V)) : FK.LatticeConfiguration :=
  fun e => decide (∀ f, FK.frozenEdgeEmbedding V f = e → f ∈ C)

@[simp] theorem openExtension_at (V : Finset (ℤ × ℤ))
    (C : FK.Configuration (squareLattice.induce V))
    (f : (squareLattice.induce V).edgeSet) :
    openExtension V C (FK.frozenEdgeEmbedding V f) = decide (f ∈ C) := by
  simp [openExtension]

/-- The literal ghost measure on a common edge-configuration space. -/
def ghostBoxConfiguration (n : ℕ) (ω : LiteralBond (box n) → Bool) : FK.LatticeConfiguration :=
  openExtension (box n) (FK.boolConfigurationEquiv _ (fun e => ω (.inl e)))

def ghostBoxProbabilityMeasure (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    ProbabilityMeasure FK.LatticeConfiguration :=
  ⟨((ghostRCLaw q hq (box n) β hβ).map (ghostBoxConfiguration n)).toMeasure,
    PMF.toMeasure.isProbabilityMeasure _⟩

/-- The same extension applied to the ordinary wired box law. -/
def openBoxProbabilityMeasure (θ : FK.Parameters) (n : ℕ) : ProbabilityMeasure FK.LatticeConfiguration :=
  FK.frozenExtendedProbabilityMeasure θ (box n) 1 (openExtension (box n))

theorem openBoxProbabilityMeasure_eq_wired (θ : FK.Parameters) (n : ℕ) :
    openBoxProbabilityMeasure θ n = FK.wiredBoxProbabilityMeasure θ (0, 0) n := by
  unfold openBoxProbabilityMeasure
  have key : ∀ (c : FK.LatticeVertex) (r : ℕ) (S : Finset (ℤ × ℤ)), FK.latticeBox c r = S →
      FK.frozenExtendedProbabilityMeasure θ S 1 (openExtension S) =
        FK.wiredBoxProbabilityMeasure θ c r := by
    rintro c r S rfl
    have hext : openExtension (FK.latticeBox c r) = FK.wiredBoxConfiguration c r := by
      funext C e
      unfold openExtension FK.wiredBoxConfiguration
      exact decide_eq_decide.mpr Iff.rfl
    aesop
  exact key (0, 0) n _ (FK.latticeBox_origin_eq_box n)

def openBoxCylinderEvent (n : ℕ) (F : Finset squareLattice.edgeSet) :
    Set (FK.Configuration (squareLattice.induce (box n))) :=
  {C | ∀ e ∈ F, ∀ f, FK.frozenEdgeEmbedding (box n) f = e → f ∈ C}

theorem openBoxCylinderEvent_upper (n : ℕ) (F : Finset squareLattice.edgeSet) :
    IsUpperSet (openBoxCylinderEvent n F) := by
  intro C D hCD hC e he f hf
  solve_by_elim

theorem openExtension_mem_allOpen (n : ℕ)
    (C : FK.Configuration (squareLattice.induce (box n)))
    (F : Finset squareLattice.edgeSet) :
    openExtension (box n) C ∈ FK.LatticeConfiguration.allOpen F ↔ C ∈ openBoxCylinderEvent n F := by
  simp [openExtension, FK.LatticeConfiguration.allOpen, openBoxCylinderEvent,
    Set.mem_ofPred_eq, decide_eq_true_eq]

theorem openBoxProbabilityMeasure_allOpen (θ : FK.Parameters) (n : ℕ)
    (F : Finset squareLattice.edgeSet) :
    (openBoxProbabilityMeasure θ n).toMeasure (FK.LatticeConfiguration.allOpen F) =
      FK.measure _ θ (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box n)})
        (openBoxCylinderEvent n F) := by
  change ((FK.law _ θ (FK.frozenBoundaryCondition (box n) 1)).map
    (openExtension (box n))).toMeasure _ = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top
    (FK.LatticeConfiguration.allOpen_isClopen F).isOpen.measurableSet]
  congr 1
  ext C
  exact openExtension_mem_allOpen ..

theorem nestedEdgeEmbedding_compatible {m n : ℕ} (h : m ≤ n)
    (e : (squareLattice.induce (box m)).edgeSet) :
    FK.frozenEdgeEmbedding (box n)
      (FK.embeddedEdgeEmbedding _ _ (nestedBoxEmbedding h) (nestedBox_map_le h) e) =
      FK.frozenEdgeEmbedding (box m) e := by
  apply Subtype.ext
  change Sym2.map Subtype.val (Sym2.map (nestedBoxEmbedding h) e.val) =
    _
  rw [Sym2.map_map]
  rfl

/-- Once the support lies in the smaller box, the local event is unchanged by restriction. -/
theorem nestedBoxEvent_openBoxCylinderEvent {m n : ℕ} (h : m ≤ n)
    (F : Finset squareLattice.edgeSet)
    (hF : ∀ e ∈ F, ∃ f, FK.frozenEdgeEmbedding (box m) f = e) :
    nestedBoxEvent h (openBoxCylinderEvent m F) = openBoxCylinderEvent n F := by
  ext C
  constructor
  · intro hC e he f hf
    obtain ⟨g, hg⟩ := hF e he
    have hread := hC e he g hg
    rw [FK.mem_embeddedConfigurationRestriction] at hread
    exact (FK.frozenEdgeEmbedding (box n)).injective ((nestedEdgeEmbedding_compatible h g).trans
        (hg.trans hf.symm)) ▸ hread
  · intro hC e he f hf
    simpa using hC e he _ ((nestedEdgeEmbedding_compatible h f).trans hf)

end

section

attribute [local instance] FK.configurationMeasurableSpace

/-! Exact conditional cylinder probabilities for the literal ghost boundary. -/

local instance conditionalBoundaryFintype (n : ℕ) : Fintype (BoundaryVertex (box n)) := Fintype.ofFinite _

local instance conditionalGhostMeasurable (n : ℕ) : MeasurableSpace (LiteralBond (box n) → Bool) := ⊤
local instance conditionalGhostDiscrete (n : ℕ) : DiscreteMeasurableSpace (LiteralBond (box n) → Bool) :=
  ⟨fun _ => trivial⟩

theorem nestedRestriction_bool_read (n : ℕ) (Ω : OuterBoxEdge n → Bool) :
    FK.embeddedConfigurationRestriction _ _ (nestedBoxEmbedding (Nat.le_succ n))
      (nestedBox_map_le (Nat.le_succ n)) (FK.boolConfigurationEquiv _ Ω) =
    FK.boolConfigurationEquiv _ (fun e => readLiteralBonds n Ω (.inl e)) := by
  ext e
  aesop

theorem ghostBoxProbabilityMeasure_allOpen_sum (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (n : ℕ) (F : Finset squareLattice.edgeSet) :
    (ghostBoxProbabilityMeasure q hq β hβ n).toMeasure.real (FK.LatticeConfiguration.allOpen F) =
      ∑ ω, ghostRCProbability q (box n) β ω *
        (if ghostBoxConfiguration n ω ∈ FK.LatticeConfiguration.allOpen F then 1 else 0) := by
  change (((ghostRCLaw q hq (box n) β hβ).map (ghostBoxConfiguration n)).toMeasure _).toReal = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top
    (FK.LatticeConfiguration.allOpen_isClopen F).isOpen.measurableSet,
    ← Measure.real, finite_pmf_measureReal_sum]
  apply Finset.sum_congr
  · rfl
  · intro ω _
    rw [ghostRCLaw_apply, ENNReal.toReal_ofReal (ghostRCProbability_nonneg q hq (box n) β hβ ω)]
    simp

/-- Every supported increasing cylinder has exactly the conditioned outer
wired probability, with the literal one-edge-per-boundary-vertex correction. -/
theorem ghostBoxProbabilityMeasure_allOpen_eq_conditional
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 0 < n)
    (F : Finset squareLattice.edgeSet)
    (hF : ∀ e ∈ F, ∃ f, FK.frozenEdgeEmbedding (box n) f = e) :
    (ghostBoxProbabilityMeasure q hq β hβ n).toMeasure.real (FK.LatticeConfiguration.allOpen F) =
      (FK.measure _ (fkParameters q hq β hβ) (outerBoxWiring n)
        (openBoxCylinderEvent (n + 1) F ∩ cornerClosureEvent n)).toReal /
      (FK.measure _ (fkParameters q hq β hβ) (outerBoxWiring n) (cornerClosureEvent n)).toReal := by
  let f := fun ω : LiteralBond (box n) → Bool =>
    if ghostBoxConfiguration n ω ∈ FK.LatticeConfiguration.allOpen F then (1 : ℝ) else 0
  rw [ghostBoxProbabilityMeasure_allOpen_sum,
    ← ghost_expectation_eq_conditioned_wired_box q hq β hβ n hn f]
  have hread (Ω : OuterBoxEdge n → Bool) :
      ghostBoxConfiguration n (readLiteralBonds n Ω) ∈ FK.LatticeConfiguration.allOpen F ↔
        FK.boolConfigurationEquiv _ Ω ∈ openBoxCylinderEvent (n + 1) F := by
    rw [ghostBoxConfiguration, openExtension_mem_allOpen, ← nestedRestriction_bool_read]
    exact Set.ext_iff.mp (nestedBoxEvent_openBoxCylinderEvent (Nat.le_succ n) F hF)
      _
  rw [fk_measureReal_eq_bool_sum, fk_measureReal_eq_bool_sum]
  apply congrArg₂
  · apply Finset.sum_congr
    · ext Ω; simp
    · intro Ω _
      have hp := FK.configurationProbability_eq_rcProb (fkParameters q hq β hβ) (box (n + 1)) 1 Ω
      change FK.configurationProbability _ _ (outerBoxWiring n) _ = _ at hp
      rw [hp]
      by_cases hB : outerCornerClosed n Ω
      · have hb := (outerCornerClosed_iff_mem n Ω).mp hB
        by_cases hA : ghostBoxConfiguration n (readLiteralBonds n Ω) ∈ FK.LatticeConfiguration.allOpen F
        · simp [hB, hb, (hread Ω).mp, f, hA]
        · simp [hB, hb, mt (hread Ω).mpr hA, f, hA]
      · simp [hB, mt (outerCornerClosed_iff_mem n Ω).mpr hB]
  · apply Finset.sum_congr
    · ext Ω; simp
    · intro Ω _
      have hp := FK.configurationProbability_eq_rcProb (fkParameters q hq β hβ) (box (n + 1)) 1 Ω
      change FK.configurationProbability _ _ (outerBoxWiring n) _ = _ at hp
      rw [hp]
      by_cases hB : outerCornerClosed n Ω
      · simp [hB, (outerCornerClosed_iff_mem n Ω).mp]
      · simp [hB, mt (outerCornerClosed_iff_mem n Ω).mpr hB]

end

section

attribute [local instance] FK.configurationMeasurableSpace

/-! The literal ghost edge law converges to the wired FK box limit. -/

/-- The explicit finite-energy comparison squeeze for every supported cylinder. -/
theorem ghostBox_allOpen_squeeze (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (n : ℕ) (hn : 1 ≤ n) (F : Finset squareLattice.edgeSet)
    (hF : ∀ e ∈ F, ∃ f, FK.frozenEdgeEmbedding (box (n - 1)) f = e) :
    let θ := fkParameters q hq β hβ
    let u := (openBoxProbabilityMeasure θ (n + 1)).toMeasure.real (FK.LatticeConfiguration.allOpen F)
    let c := (openBoxProbabilityMeasure θ (n - 1)).toMeasure.real (FK.LatticeConfiguration.allOpen F)
    let g := (ghostBoxProbabilityMeasure q hq β hβ n).toMeasure.real (FK.LatticeConfiguration.allOpen F)
    u - (c - u) / (1 - FK.edgeParameter θ) ^ 4 ≤ g ∧ g ≤ u := by
  dsimp
  have hmn : n - 1 < n := by omega
  have hF' : ∀ e ∈ F, ∃ f, FK.frozenEdgeEmbedding (box n) f = e := by
    intro e he
    obtain ⟨f, hf⟩ := hF e he
    exact ⟨FK.embeddedEdgeEmbedding _ _ (nestedBoxEmbedding (show n - 1 ≤ n by omega))
      (nestedBox_map_le _) f, (nestedEdgeEmbedding_compatible _ f).trans hf⟩
  have hs := corner_corrected_box_squeeze (fkParameters q hq β hβ) hmn (openBoxCylinderEvent (n - 1) F) (openBoxCylinderEvent_upper _ _)
  dsimp at hs
  rw [nestedBoxEvent_openBoxCylinderEvent (show n - 1 ≤ n + 1 by omega) F hF] at hs; rw [ghostBoxProbabilityMeasure_allOpen_eq_conditional q hq β hβ n (by omega) F hF']; simp only [Measure.real, openBoxProbabilityMeasure_allOpen]; exact hs

/-- All increasing cylinder probabilities of the literal ghost law converge
 to those of any weak wired-box limit. -/
theorem ghostBox_allOpen_tendsto (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0))
      atTop (𝓝 μ)) (F : Finset squareLattice.edgeSet) :
    Tendsto (fun n => (ghostBoxProbabilityMeasure q hq β hβ n).toMeasure.real
      (FK.LatticeConfiguration.allOpen F)) atTop (𝓝 (μ.toMeasure.real (FK.LatticeConfiguration.allOpen F))) := by
  let θ := fkParameters q hq β hβ
  have hw : Tendsto (fun n => (openBoxProbabilityMeasure θ n).toMeasure.real
      (FK.LatticeConfiguration.allOpen F)) atTop (𝓝 (μ.toMeasure.real (FK.LatticeConfiguration.allOpen F))) := by
    simpa [openBoxProbabilityMeasure_eq_wired, ProbabilityMeasure.measureReal_eq_coe_coeFn, Function.comp_def] using
      NNReal.continuous_coe.continuousAt.tendsto.comp (FK.LatticeConfiguration.tendsto_allOpen_of_weak hμ F)
  have hu := hw.comp (tendsto_add_atTop_nat 1)
  have hc := hw.comp (tendsto_sub_atTop_nat 1)
  have hl := hu.sub ((hc.sub hu).div_const ((1 - FK.edgeParameter θ) ^ 4))
  simp [sub_self, zero_div, sub_zero] at hl
  have hevent : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      ∀ e ∈ F, ∃ f, FK.frozenEdgeEmbedding (box (n - 1)) f = e := by
    have hs : ∀ᶠ m : ℕ in atTop, ∀ e ∈ F, ∃ f, FK.frozenEdgeEmbedding (box m) f = e := by
      apply (eventually_all_finset F).2
      intro e _
      exact (FK.eventually_edge_lift_box e).mono (fun n hn => by
        obtain ⟨f, hf⟩ := hn
        exact ⟨f, Subtype.ext hf⟩)
    exact (eventually_ge_atTop 1).and ((tendsto_sub_atTop_nat 1).eventually hs)
  have hb := hevent.mono (fun n hn => ghostBox_allOpen_squeeze q hq β hβ n hn.1 F hn.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)

/-! Local finite edge observations and their probabilities under box limits. -/

/-- Read precisely the internal bonds of the frozen box. -/
def boxObservation (n : ℕ) (ω : FK.LatticeConfiguration) :
    FK.Configuration (squareLattice.induce (box n)) :=
  FK.boolConfigurationEquiv _ (fun e => ω (FK.frozenEdgeEmbedding (box n) e))

def boxObservationEvent (n : ℕ)
    (S : Set (FK.Configuration (squareLattice.induce (box n)))) :
    Set FK.LatticeConfiguration := {ω | boxObservation n ω ∈ S}

theorem boxObservationEvent_isClopen (n : ℕ)
    (S : Set (FK.Configuration (squareLattice.induce (box n)))) :
    IsClopen (boxObservationEvent n S) := (isClopen_discrete {η | FK.boolConfigurationEquiv _ η ∈ S}).preimage
    (continuous_pi (fun e => continuous_apply (FK.frozenEdgeEmbedding (box n) e)))

theorem boxObservation_openExtension {m n : ℕ} (h : m ≤ n)
    (C : FK.Configuration (squareLattice.induce (box n))) :
    boxObservation m (openExtension (box n) C) =
      FK.embeddedConfigurationRestriction _ _ (nestedBoxEmbedding h) (nestedBox_map_le h) C := by
  ext e
  unfold boxObservation
  rw [FK.mem_embeddedConfigurationRestriction, FK.mem_boolConfigurationEquiv, ← nestedEdgeEmbedding_compatible, openExtension_at, decide_eq_true_eq]

theorem openBoxProbabilityMeasure_observation (θ : FK.Parameters) {m n : ℕ} (h : m ≤ n)
    (S : Set (FK.Configuration (squareLattice.induce (box m)))) :
    (openBoxProbabilityMeasure θ n).toMeasure (boxObservationEvent m S) =
      FK.measure _ θ (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box n)})
        (nestedBoxEvent h S) := by
  change ((FK.law _ θ (FK.frozenBoundaryCondition (box n) 1)).map
    (openExtension (box n))).toMeasure _ = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top
    (boxObservationEvent_isClopen m S).isOpen.measurableSet]
  congr 1
  ext C
  exact congrArg (fun A => A ∈ S) (boxObservation_openExtension h C) |>.to_iff

/-- Every increasing event on a finite box has wired-limit probability at
most its probability with that finite box boundary wired. -/
theorem wired_limit_observation_le (θ : FK.Parameters)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.wiredBoxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ))
    (m : ℕ) (S : Set (FK.Configuration (squareLattice.induce (box m))))
    (hS : IsUpperSet S) :
    μ.toMeasure.real (boxObservationEvent m S) ≤
      (FK.measure _ θ (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box m)}) S).toReal := by
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ
    (boxObservationEvent_isClopen m S)
  have hreal : Tendsto (fun n => (openBoxProbabilityMeasure θ n).toMeasure.real
      (boxObservationEvent m S)) atTop (𝓝 (μ.toMeasure.real (boxObservationEvent m S))) := by
    simpa [openBoxProbabilityMeasure_eq_wired, ProbabilityMeasure.measureReal_eq_coe_coeFn, Function.comp_def] using NNReal.continuous_coe.continuousAt.tendsto.comp ht
  apply le_of_tendsto hreal
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Measure.real, openBoxProbabilityMeasure_observation]
  exact FK.embeddedConfigurationRestriction_preimage_measure_le_wired_of_closedInterior
    (nestedBoxEmbedding hn) (nestedBox_map_le hn) θ
    (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box n)})
    {x | x.val ∈ vertexBoundary (box m)}
    (fun _ hx _ => nestedBox_interior_closed _ hx)
    (fun _ => nestedBox_avoids_boundary _) S hS

theorem nestedBoxEvent_refl (n : ℕ)
    (S : Set (FK.Configuration (squareLattice.induce (box n)))) :
    nestedBoxEvent (Nat.le_refl n) S = S := by
  ext C
  have hC : FK.embeddedConfigurationRestriction _ _ (nestedBoxEmbedding (Nat.le_refl n))
      (nestedBox_map_le (Nat.le_refl n)) C = C := by
    ext e
    rw [FK.mem_embeddedConfigurationRestriction]
    have he : FK.embeddedEdgeEmbedding _ _ (nestedBoxEmbedding (Nat.le_refl n))
        (nestedBox_map_le (Nat.le_refl n)) e = e := by
      apply Subtype.ext
      change _ = e.val
      have hf : (nestedBoxEmbedding (Nat.le_refl n) : _ → _) = id :=
        funext (fun x => Subtype.ext rfl)
      simp_all
    simp_all
  exact congrArg (fun A => A ∈ S) hC |>.to_iff

theorem openBoxProbabilityMeasure_observation_self (θ : FK.Parameters) (n : ℕ)
    (S : Set (FK.Configuration (squareLattice.induce (box n)))) :
    (openBoxProbabilityMeasure θ n).toMeasure (boxObservationEvent n S) =
      FK.measure _ θ (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box n)}) S := by
  simp [openBoxProbabilityMeasure_observation, nestedBoxEvent_refl]

@[simp] theorem boxObservation_openExtension_self (n : ℕ)
    (C : FK.Configuration (squareLattice.induce (box n))) :
    boxObservation n (openExtension (box n) C) = C := by
  ext e
  unfold boxObservation
  rw [FK.mem_boolConfigurationEquiv, openExtension_at, decide_eq_true_eq]

end

end PottsDiscontinuity.Potts

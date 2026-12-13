module

public import PottsDiscontinuity.Duality.FiniteClusterBoundary
public import PottsDiscontinuity.Potts.GhostBoxLimit

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Potts

open MeasureTheory Filter Topology Classical

section

variable {X : Type*} [MeasurableSpace X]

/-! Diagonal limits of increasing and decreasing connection approximations. -/

/-- Increasing finite-path events may grow with the volume if each finite law
is dominated by the limiting law on that event. -/
theorem increasing_event_diagonal_tendsto (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (E : ℕ → Set X) (hE : Monotone E)
    (hlocal : ∀ m, Tendsto (fun n => (μs n).toMeasure.real (E m)) atTop (𝓝 (μ.toMeasure.real (E m))))
    (hdom : ∀ n, (μs n).toMeasure.real (E n) ≤ μ.toMeasure.real (E n)) :
    Tendsto (fun n => (μs n).toMeasure.real (E n)) atTop (𝓝 (μ.toMeasure.real (⋃ n, E n))) := by
  have hcont : Tendsto (fun n => μ.toMeasure.real (E n)) atTop (𝓝 (μ.toMeasure.real (⋃ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hE)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := (hcont.eventually (lt_mem_nhds ha)).exists
    filter_upwards [(hlocal m).eventually (lt_mem_nhds hm), eventually_ge_atTop m] with n hn hmn
    exact hn.trans_le (measureReal_mono (hE hmn))
  · intro b hb
    filter_upwards [hcont.eventually (gt_mem_nhds hb)] with n hn
    grind

/-- Decreasing wired events may grow with the volume if every finite law
 dominates the limiting law on that event. -/
theorem decreasing_event_diagonal_tendsto (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (E : ℕ → Set X) (hE : Antitone E) (hmeas : ∀ n, MeasurableSet (E n))
    (hlocal : ∀ m, Tendsto (fun n => (μs n).toMeasure.real (E m)) atTop (𝓝 (μ.toMeasure.real (E m))))
    (hdom : ∀ n, μ.toMeasure.real (E n) ≤ (μs n).toMeasure.real (E n)) :
    Tendsto (fun n => (μs n).toMeasure.real (E n)) atTop (𝓝 (μ.toMeasure.real (⋂ n, E n))) := by
  have hcont : Tendsto (fun n => μ.toMeasure.real (E n)) atTop (𝓝 (μ.toMeasure.real (⋂ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet) hE ⟨0, measure_ne_top _ _⟩)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hcont.eventually (lt_mem_nhds ha)] with n hn
    grind
  · intro b hb
    obtain ⟨m, hm⟩ := (hcont.eventually (gt_mem_nhds hb)).exists
    filter_upwards [(hlocal m).eventually (gt_mem_nhds hm), eventually_ge_atTop m] with n hn hmn
    exact (measureReal_mono (hE hmn)).trans_lt hn

end

/-! Increasing clopen events encoding finite wired connection data. -/

/-- The frozen infinite open graph retains exactly the sampled lattice bonds. -/
theorem infiniteOpenGraph_adj_iff (ω : FK.LatticeConfiguration) (x y : ℤ × ℤ) :
    (rcInfiniteOpenGraph ω).Adj x y ↔
      ∃ h : squareLattice.Adj x y, ω ⟨s(x, y), squareLattice.mem_edgeSet.mpr h⟩ = true := by
  rw [rcInfiniteOpenGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · tauto
  · grind

theorem infiniteOpenGraph_le (ω : FK.LatticeConfiguration) : rcInfiniteOpenGraph ω ≤ squareLattice := by
  intro x y hxy
  exact ((infiniteOpenGraph_adj_iff ω x y).mp hxy).choose

/-- Wire the boundary of a sampled finite edge configuration to the ghost. -/
def wiredObservationGraph (n : ℕ)
    (C : FK.Configuration (squareLattice.induce (box n))) :
    SimpleGraph (Option ↥(box n : Set (ℤ × ℤ))) :=
  { Adj := fun a b => match a, b with
      | none, none => False
      | some x, some y => (FK.openGraph _ C).Adj x y
      | some x, none => x.val ∈ vertexBoundary (box n)
      | none, some y => y.val ∈ vertexBoundary (box n)
    symm := by
      constructor
      intro a b h
      cases a <;> cases b
      · exact h
      · exact h
      · exact h
      · exact h.symm
    loopless := by
      constructor
      intro a h
      cases a
      · exact h
      · exact SimpleGraph.irrefl _ h }

theorem wiredObservationGraph_eq (n : ℕ) (ω : FK.LatticeConfiguration) :
    wiredObservationGraph n (boxObservation n ω) = finiteWiredConnectionGraph (rcInfiniteOpenGraph ω) n := by
  ext a b
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      change (FK.openGraph _ (boxObservation n ω)).Adj x y ↔ (rcInfiniteOpenGraph ω).Adj x.val y.val
      unfold boxObservation
      rw [openGraph_bool_adj_iff, infiniteOpenGraph_adj_iff]
      rfl

/-- The finite FK event asserting the indicated connections, including marks. -/
def wiredDataFiniteEvent (n : ℕ) (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    Set (FK.Configuration (squareLattice.induce (box n))) :=
  {C | ∀ z ∈ F, (wiredObservationGraph n C).Reachable
    (boxGhostProjection n z.1) (boxGhostProjection n z.2)}

/-- Positive moments of the finite wired connection partition. -/
def wiredDataEvent (n : ℕ) (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    Set FK.LatticeConfiguration :=
  {ω | ∀ z ∈ F, localWiredSetoid (rcInfiniteOpenGraph ω) n z.1 z.2}

/-- Positive moments of the partition with every infinite cluster merged. -/
def infiniteMergedDataEvent (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    Set FK.LatticeConfiguration :=
  {ω | ∀ z ∈ F, infiniteMergedSetoid (rcInfiniteOpenGraph ω) z.1 z.2}

theorem wiredDataEvent_eq_observation (n : ℕ)
    (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    wiredDataEvent n F = boxObservationEvent n (wiredDataFiniteEvent n F) := by
  ext ω
  change _ ↔
    ∀ z ∈ F, (wiredObservationGraph n (boxObservation n ω)).Reachable
      (boxGhostProjection n z.1) (boxGhostProjection n z.2)
  rw [wiredObservationGraph_eq]
  rfl

theorem wiredDataEvent_isClopen (n : ℕ)
    (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) : IsClopen (wiredDataEvent n F) := by
  simp [wiredDataEvent_eq_observation, boxObservationEvent_isClopen]

theorem wiredDataEvent_antitone (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    Antitone (fun n => wiredDataEvent n F) := by
  intro m n hmn ω hω z hz
  exact localWiredSetoid_antitone _ (infiniteOpenGraph_le ω) hmn (hω z hz)

theorem iInter_wiredDataEvent (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    ⋂ n, wiredDataEvent n F = infiniteMergedDataEvent F := by
  ext ω
  simp only [Set.mem_iInter, wiredDataEvent, infiniteMergedDataEvent, Set.mem_ofPred_eq]
  constructor
  · intro h z hz
    exact (localWiredSetoid_limit _ (infiniteOpenGraph_le ω) _ _).mp (fun n => h n z hz)
  · intro h n z hz
    exact (localWiredSetoid_limit _ (infiniteOpenGraph_le ω) _ _).mpr (h z hz) n

theorem wiredDataFiniteEvent_upper (n : ℕ)
    (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) : IsUpperSet (wiredDataFiniteEvent n F) := by
  intro C D hCD hC z hz
  have hg : wiredObservationGraph n C ≤ wiredObservationGraph n D := by
    intro a b hab
    cases a <;> cases b
    · exact hab.elim
    · exact hab
    · exact hab
    · change (FK.openGraph _ C).Adj _ _ at hab
      change (FK.openGraph _ D).Adj _ _
      rw [FK.openGraph_adj] at hab ⊢
      obtain ⟨e, he, heq⟩ := hab
      exact ⟨e, hCD he, heq⟩
  exact (hC z hz).mono hg

/-! Convergence of wired connection data with every infinite cluster merged. -/

/-- Every finite collection of required wired connections converges to the
corresponding merged infinite-cluster event. No infinite-cluster uniqueness is used. -/
theorem wired_connection_moments_tendsto (θ : FK.Parameters)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.wiredBoxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ))
    (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    Tendsto (fun n => (openBoxProbabilityMeasure θ n).toMeasure.real (wiredDataEvent n F))
      atTop (𝓝 (μ.toMeasure.real (infiniteMergedDataEvent F))) := by
  rw [← iInter_wiredDataEvent]
  apply decreasing_event_diagonal_tendsto _ μ _ (wiredDataEvent_antitone F)
    (fun n => (wiredDataEvent_isClopen n F).isOpen.measurableSet)
  · intro m
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ (wiredDataEvent_isClopen m F)
    simpa [openBoxProbabilityMeasure_eq_wired, ProbabilityMeasure.measureReal_eq_coe_coeFn, Function.comp_def] using NNReal.continuous_coe.continuousAt.tendsto.comp ht
  · intro n
    rw [wiredDataEvent_eq_observation]
    simp only [Measure.real]
    rw [openBoxProbabilityMeasure_observation_self]
    exact wired_limit_observation_le θ μ hμ n (wiredDataFiniteEvent n F) (wiredDataFiniteEvent_upper n F)

/-! Exact marked-component relation in the conditioned outer ghost representation. -/

/-- A fixed genuine boundary vertex, also for the singleton box. -/
def boxBoundaryAnchor (n : ℕ) : ↥(box n : Set (ℤ × ℤ)) :=
  ⟨cornerPoint n (true, true), cornerPoint_mem n (true, true)⟩

theorem boxBoundaryAnchor_mem (n : ℕ) : (boxBoundaryAnchor n).val ∈ vertexBoundary (box n) := by
  rw [mem_vertexBoundary_box_iff]
  aesop

/-- Read the ghost as the fixed wired-boundary representative. -/
def wiredRepresentative (n : ℕ) : Option ↥(box n : Set (ℤ × ℤ)) → ↥(box n : Set (ℤ × ℤ)) :=
  fun a => a.elim (boxBoundaryAnchor n) id

/-- Adjoining a deterministic boundary ghost gives exactly the original wired
component relation, with the ghost represented by any fixed boundary vertex. -/
theorem wiredObservation_reachableSetoid (n : ℕ)
    (C : FK.Configuration (squareLattice.induce (box n))) :
    (wiredObservationGraph n C).reachableSetoid =
      (FK.componentSetoid _ (FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box n)}) C).comap
        (wiredRepresentative n) := by
  let G := squareLattice.induce (box n)
  let B : Set ↥(box n) := {x | x.val ∈ vertexBoundary (box n)}
  let R := (wiredObservationGraph n C).reachableSetoid
  have hcomp : FK.componentSetoid G (FK.BoundaryCondition.wired B) C ≤ R.comap some := by
    apply FK.componentSetoid_le
    · intro x y hxy
      exact (FK.reachableSetoid_le_of_adj (FK.openGraph G C) (R.comap some)
        (fun hxy => (show (wiredObservationGraph n C).Adj (some _) (some _) from hxy).reachable)) hxy
    · intro x y hxy
      rcases (FK.BoundaryCondition.wired_rel B x y).mp hxy with rfl | ⟨hx, hy⟩
      · simp
      · exact (show (wiredObservationGraph n C).Adj (some x) none from hx).reachable.trans
          (show (wiredObservationGraph n C).Adj none (some y) from hy).reachable
  have hbridge (a : Option ↥(box n)) : R a (some (wiredRepresentative n a)) := by
    cases a with
    | none => exact (show (wiredObservationGraph n C).Adj none (some (boxBoundaryAnchor n)) from
        boxBoundaryAnchor_mem n).reachable
    | some x => solve_by_elim
  apply le_antisymm
  · apply FK.reachableSetoid_le_of_adj
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact hab.elim
      | some y =>
        exact FK.boundary_component G (FK.BoundaryCondition.wired B) C
          (Or.inr ⟨boxBoundaryAnchor_mem n, hab⟩)
    | some x =>
      cases b with
      | none =>
        exact FK.boundary_component G (FK.BoundaryCondition.wired B) C
          (Or.inr ⟨hab, boxBoundaryAnchor_mem n⟩)
      | some y =>
        exact FK.actualConnected_component G (FK.BoundaryCondition.wired B) C
          (show (FK.openGraph G C).Adj x y from hab).reachable
  · intro a b hab
    exact R.trans (hbridge a) (R.trans (hcomp hab) (R.symm (hbridge b)))

/-- Collapse the full outer ghost and the wired shell to the literal inner ghost. -/
def collapseOuterGhost (n : ℕ) : Option ↥(box (n + 1) : Set (ℤ × ℤ)) →
    Option ↥(box n : Set (ℤ × ℤ)) := fun a => a.elim none (collapseOuterBox n)

/-- The finite ghost representation preserves marked connection data, including
connections to the ghost, after the four corner edges are closed. -/
theorem restored_wiredObservation_reachableSetoid (n : ℕ) (hn : 0 < n)
    (ω : LiteralBond (box n) → Bool) (η : OuterShellEdge n → Bool) :
    (wiredObservationGraph (n + 1)
      (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η))).reachableSetoid =
      (ghostOpenGraph (box n) ω).reachableSetoid.comap (collapseOuterGhost n) := by
  rw [wiredObservation_reachableSetoid]
  change (FK.componentSetoid _ (outerBoxWiring n)
    (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η))).comap (wiredRepresentative (n + 1)) = _
  rw [outer_componentSetoid_eq_ghost_comap]
  have hf : collapseOuterBox n ∘ wiredRepresentative (n + 1) = collapseOuterGhost n := by
    funext a
    cases a with
    | none => exact (collapseOuterBox_eq_none_iff n _).mpr (boxBoundaryAnchor_mem (n + 1))
    | some x => rfl
  change (ghostOpenGraph (box n) ω).reachableSetoid.comap
    (collapseOuterBox n ∘ wiredRepresentative (n + 1)) = _
  simp_all

section

attribute [local instance] FK.configurationMeasurableSpace

/-! Free finite-volume observations and their infinite-volume domination. -/

/-- Closed exterior extension of an actual free finite configuration. -/
def closedExtension (V : Finset (ℤ × ℤ))
    (C : FK.Configuration (squareLattice.induce V)) : FK.LatticeConfiguration :=
  fun e => decide (∃ f, FK.frozenEdgeEmbedding V f = e ∧ f ∈ C)

@[simp] theorem closedExtension_at (V : Finset (ℤ × ℤ))
    (C : FK.Configuration (squareLattice.induce V))
    (f : (squareLattice.induce V).edgeSet) :
    closedExtension V C (FK.frozenEdgeEmbedding V f) = decide (f ∈ C) := by
  have h : (∃ g, FK.frozenEdgeEmbedding V g = FK.frozenEdgeEmbedding V f ∧ g ∈ C) ↔ f ∈ C := by
    constructor
    · rintro ⟨g, hg, hmem⟩
      simp_all
    · tauto
  simp [closedExtension, h]

def closedBoxProbabilityMeasure (θ : FK.Parameters) (n : ℕ) : ProbabilityMeasure FK.LatticeConfiguration :=
  FK.frozenExtendedProbabilityMeasure θ (box n) 0 (closedExtension (box n))

theorem closedBoxProbabilityMeasure_eq_free (θ : FK.Parameters) (n : ℕ) :
    closedBoxProbabilityMeasure θ n = FK.boxProbabilityMeasure θ (0, 0) n := by
  unfold closedBoxProbabilityMeasure
  rw [← FK.latticeBox_origin_eq_box]
  have hext : closedExtension (FK.latticeBox (0, 0) n) = FK.boxConfiguration (0, 0) n := by
    funext C e
    unfold closedExtension FK.boxConfiguration
    apply Bool.decide_congr
    constructor
    · rintro ⟨f, hf, hmem⟩
      exact Finset.mem_map.mpr ⟨f, hmem, hf⟩
    · rintro h
      obtain ⟨f, hmem, hf⟩ := Finset.mem_map.mp h
      solve_by_elim
  rw [hext, FK.frozenExtendedProbabilityMeasure_free]

theorem boxObservation_closedExtension {m n : ℕ} (h : m ≤ n)
    (C : FK.Configuration (squareLattice.induce (box n))) :
    boxObservation m (closedExtension (box n) C) =
      FK.embeddedConfigurationRestriction _ _ (nestedBoxEmbedding h) (nestedBox_map_le h) C := by
  ext e
  unfold boxObservation
  rw [FK.mem_embeddedConfigurationRestriction, FK.mem_boolConfigurationEquiv, ← nestedEdgeEmbedding_compatible, closedExtension_at, decide_eq_true_eq]

theorem closedBoxProbabilityMeasure_observation (θ : FK.Parameters) {m n : ℕ} (h : m ≤ n)
    (S : Set (FK.Configuration (squareLattice.induce (box m)))) :
    (closedBoxProbabilityMeasure θ n).toMeasure (boxObservationEvent m S) =
      FK.measure _ θ (FK.BoundaryCondition.free {x | x.val ∈ vertexBoundary (box n)})
        (nestedBoxEvent h S) := by
  change ((FK.law _ θ (FK.frozenBoundaryCondition (box n) 0)).map
    (closedExtension (box n))).toMeasure _ = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top
    (boxObservationEvent_isClopen m S).isOpen.measurableSet]
  congr 1
  ext C
  exact congrArg (fun A => A ∈ S) (boxObservation_closedExtension h C) |>.to_iff

private theorem free_nested_event_comparison (θ : FK.Parameters) {m n : ℕ} (h : m ≤ n)
    (S : Set (FK.Configuration (squareLattice.induce (box m)))) (hS : IsUpperSet S) :
    (FK.measure _ θ (FK.BoundaryCondition.free {x | x.val ∈ vertexBoundary (box m)}) S).toReal ≤
      (FK.measure _ θ (FK.BoundaryCondition.free {x | x.val ∈ vertexBoundary (box n)})
        (nestedBoxEvent h S)).toReal := by
  let ind := S.indicator (fun _ => (1 : ℝ))
  have hi0 : ∀ C, 0 ≤ ind C := by intro C; by_cases h : C ∈ S <;> simp [ind, h]
  have him : Monotone ind := by
    intro C D hCD
    by_cases hC : C ∈ S
    · simp [ind, hC, hS hCD hC]
    · simp [ind, Set.indicator_of_notMem hC]
      exact hi0 D
  have hc := FK.embedded_free_expectation_le _ _ (nestedBoxEmbedding h) (nestedBox_map_le h)
    θ {x | x.val ∈ vertexBoundary (box m)} {x | x.val ∈ vertexBoundary (box n)} ind hi0 him
  simp [FK.measure_toReal_eq_indicator_sum]
  unfold FK.FiniteProbability.expectation at hc
  simp [FK.law_apply, ENNReal.toReal_ofReal (FK.configurationProbability_pos _ _ _ _).le] at hc
  exact hc

/-- Increasing finite free events are dominated by the free box limit. -/
theorem free_observation_le_limit (θ : FK.Parameters)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.boxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ))
    (m : ℕ) (S : Set (FK.Configuration (squareLattice.induce (box m))))
    (hS : IsUpperSet S) :
    (FK.measure _ θ (FK.BoundaryCondition.free {x | x.val ∈ vertexBoundary (box m)}) S).toReal ≤
      μ.toMeasure.real (boxObservationEvent m S) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ
    (boxObservationEvent_isClopen m S)
  have hreal : Tendsto (fun n => (closedBoxProbabilityMeasure θ n).toMeasure.real
      (boxObservationEvent m S)) atTop (𝓝 (μ.toMeasure.real (boxObservationEvent m S))) := by
    simpa [closedBoxProbabilityMeasure_eq_free, ProbabilityMeasure.measureReal_eq_coe_coeFn, Function.comp_def] using NNReal.continuous_coe.continuousAt.tendsto.comp ht
  apply ge_of_tendsto hreal
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Measure.real, closedBoxProbabilityMeasure_observation θ hn]
  apply free_nested_event_comparison <;> assumption

@[simp] theorem boxObservation_closedExtension_self (n : ℕ)
    (C : FK.Configuration (squareLattice.induce (box n))) :
    boxObservation n (closedExtension (box n) C) = C := by
  ext e
  unfold boxObservation
  rw [FK.mem_boolConfigurationEquiv, closedExtension_at, decide_eq_true_eq]

end

/-! Increasing finite-path events for free connection data. -/

/-- The finite free partition, with isolated exterior vertices retained. -/
def freeDataFiniteEvent (n : ℕ) (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    Set (FK.Configuration (squareLattice.induce (box n))) :=
  {C | ∀ z ∈ F, z.1 = z.2 ∨ ∃ (hx : z.1 ∈ box n) (hy : z.2 ∈ box n),
      (FK.openGraph _ C).Reachable ⟨z.1, hx⟩ ⟨z.2, hy⟩}

def freeDataEvent (n : ℕ) (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Set FK.LatticeConfiguration :=
  {ω | ∀ z ∈ F, (localFreeGraph (rcInfiniteOpenGraph ω) n).Reachable z.1 z.2}

def infiniteFreeDataEvent (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Set FK.LatticeConfiguration :=
  {ω | ∀ z ∈ F, (rcInfiniteOpenGraph ω).Reachable z.1 z.2}

private theorem localFreeGraph_eq_map (n : ℕ) (ω : FK.LatticeConfiguration) :
    localFreeGraph (rcInfiniteOpenGraph ω) n =
      (FK.openGraph _ (boxObservation n ω)).map (show ↥(box n : Set (ℤ × ℤ)) ↪ (ℤ × ℤ) from
        ⟨Subtype.val, Subtype.val_injective⟩) := by
  ext x y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨hxy, hx, hy⟩
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_, rfl, rfl⟩
    unfold boxObservation
    rw [openGraph_bool_adj_iff]
    obtain ⟨h, he⟩ := (infiniteOpenGraph_adj_iff ω x y).mp hxy
    solve_by_elim
  · rintro ⟨a, b, hab, rfl, rfl⟩
    refine ⟨?_, a.property, b.property⟩
    unfold boxObservation at hab
    rw [openGraph_bool_adj_iff] at hab
    obtain ⟨h, he⟩ := hab
    exact (infiniteOpenGraph_adj_iff ω a.val b.val).mpr ⟨h, he⟩

theorem freeDataEvent_eq_observation (n : ℕ) (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    freeDataEvent n F = boxObservationEvent n (freeDataFiniteEvent n F) := by
  ext ω
  change (∀ z ∈ F, (localFreeGraph (rcInfiniteOpenGraph ω) n).Reachable z.1 z.2) ↔ _
  rw [localFreeGraph_eq_map]
  constructor
  · intro h z hz
    rcases z with ⟨x, y⟩
    rcases (FK.reachable_isolatedExtension _ _ _ _).mp (h (x, y) hz) with heq | ⟨a, b, hab, ha, hb⟩
    · exact Or.inl heq
    · aesop
  · intro h z hz
    apply (FK.reachable_isolatedExtension _ _ _ _).mpr
    rcases h z hz with heq | ⟨hx, hy, hxy⟩
    · exact Or.inl heq
    · exact Or.inr ⟨⟨z.1, hx⟩, ⟨z.2, hy⟩, hxy, rfl, rfl⟩

theorem freeDataEvent_isClopen (n : ℕ) (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    IsClopen (freeDataEvent n F) := by
  simp [freeDataEvent_eq_observation, boxObservationEvent_isClopen]

theorem freeDataEvent_monotone (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    Monotone (fun n => freeDataEvent n F) := by
  intro m n hmn ω hω z hz
  exact localFreeGraph_reachable_mono _ _ _ hmn (hω z hz)

theorem iUnion_freeDataEvent (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    ⋃ n, freeDataEvent n F = infiniteFreeDataEvent F := by
  ext ω
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    intro z hz
    exact (hn z hz).mono (localFreeGraph_le _ n)
  · intro h
    obtain ⟨n, hn⟩ := (finite_free_connections_eventually (rcInfiniteOpenGraph ω) F).exists
    exact Set.mem_iUnion.mpr ⟨n, fun z hz => (hn z hz).mpr (h z hz)⟩

theorem freeDataFiniteEvent_upper (n : ℕ) (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    IsUpperSet (freeDataFiniteEvent n F) := by
  intro C D hCD hC z hz
  rcases hC z hz with heq | ⟨hx, hy, hxy⟩
  · exact Or.inl heq
  · exact Or.inr ⟨hx, hy, FK.actualConnected_mono hCD hxy⟩

theorem localFreeGraph_reachable_inside (n : ℕ) (ω : FK.LatticeConfiguration)
    (x y : ↥(box n : Set (ℤ × ℤ))) :
    (localFreeGraph (rcInfiniteOpenGraph ω) n).Reachable x.val y.val ↔
      (FK.openGraph _ (boxObservation n ω)).Reachable x y := by
  rw [localFreeGraph_eq_map]
  exact FK.reachable_isolatedExtension_apply ..

/-! Free connection-data limits use actual connections, without merging. -/

/-- Every finite collection of free connections converges to the actual
open-graph connections under the free box limit. -/
theorem free_connection_moments_tendsto (θ : FK.Parameters)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.boxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ))
    (F : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    Tendsto (fun n => (closedBoxProbabilityMeasure θ n).toMeasure.real (freeDataEvent n F))
      atTop (𝓝 (μ.toMeasure.real (infiniteFreeDataEvent F))) := by
  rw [← iUnion_freeDataEvent]
  apply increasing_event_diagonal_tendsto _ μ _ (freeDataEvent_monotone F)
  · intro m
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ (freeDataEvent_isClopen m F)
    simpa [closedBoxProbabilityMeasure_eq_free, ProbabilityMeasure.measureReal_eq_coe_coeFn, Function.comp_def] using NNReal.continuous_coe.continuousAt.tendsto.comp ht
  · intro n
    rw [freeDataEvent_eq_observation]
    simp only [Measure.real]
    rw [closedBoxProbabilityMeasure_observation θ (Nat.le_refl n), nestedBoxEvent_refl]
    exact free_observation_le_limit θ μ hμ n (freeDataFiniteEvent n F) (freeDataFiniteEvent_upper n F)

section

variable {X : Type*} [MeasurableSpace X]

/-! Transfer of connection-data limits through uniformly positive conditioning. -/

/-- A bounded density and the same local limit transfer a decreasing diagonal
 event limit. This applies to the four-corner conditioning with `δ = (1-p)^4`. -/
theorem decreasing_event_limit_of_density
    (μs νs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (E : ℕ → Set X) (hE : Antitone E) (hmeas : ∀ n, MeasurableSet (E n))
    (δ : ℝ) (hδ : 0 < δ)
    (hdensity : ∀ᶠ n : ℕ in atTop, ∀ S : Set X, MeasurableSet S →
      δ * (νs n).toMeasure.real S ≤ (μs n).toMeasure.real S)
    (hμlocal : ∀ m, Tendsto (fun n => (μs n).toMeasure.real (E m)) atTop (𝓝 (μ.toMeasure.real (E m))))
    (hνlocal : ∀ m, Tendsto (fun n => (νs n).toMeasure.real (E m)) atTop (𝓝 (μ.toMeasure.real (E m))))
    (hdiag : Tendsto (fun n => (μs n).toMeasure.real (E n)) atTop (𝓝 (μ.toMeasure.real (⋂ n, E n)))) :
    Tendsto (fun n => (νs n).toMeasure.real (E n)) atTop (𝓝 (μ.toMeasure.real (⋂ n, E n))) := by
  let L := μ.toMeasure.real (⋂ n, E n)
  have hcont : Tendsto (fun n => μ.toMeasure.real (E n)) atTop (𝓝 L) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet) hE ⟨0, measure_ne_top _ _⟩)
  have hlower (m : ℕ) : ∀ᶠ n : ℕ in atTop,
      (νs n).toMeasure.real (E m) -
        ((μs n).toMeasure.real (E m) - (μs n).toMeasure.real (E n)) / δ ≤
      (νs n).toMeasure.real (E n) := by
    filter_upwards [hdensity, eventually_ge_atTop m] with n hn hmn
    have hd := hn (E m \ E n) ((hmeas m).diff (hmeas n))
    rw [measureReal_sdiff (hE hmn) (hmeas n),
      measureReal_sdiff (hE hmn) (hmeas n)] at hd
    have hle : (νs n).toMeasure.real (E m) - (νs n).toMeasure.real (E n) ≤
        ((μs n).toMeasure.real (E m) - (μs n).toMeasure.real (E n)) / δ :=
      (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  have halimit : Tendsto (fun m => μ.toMeasure.real (E m) - (μ.toMeasure.real (E m) - L) / δ)
      atTop (𝓝 L) := by
    simpa using hcont.sub ((hcont.sub (tendsto_const_nhds (x := L))).div_const δ)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := (halimit.eventually (lt_mem_nhds ha)).exists
    have ht := (hνlocal m).sub (((hμlocal m).sub hdiag).div_const δ)
    filter_upwards [ht.eventually (lt_mem_nhds hm), hlower m] with n hn hlow
    exact hn.trans_le hlow
  · intro b hb
    obtain ⟨m, hm⟩ := (hcont.eventually (gt_mem_nhds hb)).exists
    filter_upwards [(hνlocal m).eventually (gt_mem_nhds hm), eventually_ge_atTop m] with n hn hmn
    exact (measureReal_mono (hE hmn)).trans_lt hn

end

section

attribute [local instance] FK.configurationMeasurableSpace

/-! The full conditioned outer law, including its boundary connection data. -/

 theorem cornerClosureEvent_support (θ : FK.Parameters) (n : ℕ) :
    ∃ C ∈ cornerClosureEvent n,
      C ∈ (FK.law (squareLattice.induce (box (n + 1))) θ (outerBoxWiring n)).support := by
  refine ⟨∅, Finset.disjoint_empty_right _, ?_⟩
  exact (FK.law_pos _ θ (outerBoxWiring n) ∅).ne'

/-- The actual outer FK law conditioned on the four closed corner bonds. -/
def conditionedOuterLaw (θ : FK.Parameters) (n : ℕ) :
    PMF (FK.Configuration (squareLattice.induce (box (n + 1)))) :=
  (FK.law _ θ (outerBoxWiring n)).filter (cornerClosureEvent n) (cornerClosureEvent_support θ n)

def conditionedOuterBoxProbabilityMeasure (θ : FK.Parameters) (n : ℕ) :
    ProbabilityMeasure FK.LatticeConfiguration :=
  ⟨((conditionedOuterLaw θ n).map (openExtension (box (n + 1)))).toMeasure,
    PMF.toMeasure.isProbabilityMeasure _⟩

/-- Exact conditional probability on the common whole-lattice carrier. -/
theorem conditionedOuterBox_allOpen (θ : FK.Parameters) (n : ℕ)
    (F : Finset squareLattice.edgeSet) :
    (conditionedOuterBoxProbabilityMeasure θ n).toMeasure.real (FK.LatticeConfiguration.allOpen F) =
      (FK.measure _ θ (outerBoxWiring n)
        (openBoxCylinderEvent (n + 1) F ∩ cornerClosureEvent n)).toReal /
      (FK.measure _ θ (outerBoxWiring n) (cornerClosureEvent n)).toReal := by
  change (((conditionedOuterLaw θ n).map (openExtension (box (n + 1)))).toMeasure _).toReal = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top
    (FK.LatticeConfiguration.allOpen_isClopen F).isOpen.measurableSet]
  change ((FK.law _ θ (outerBoxWiring n)).filter _ _).toMeasure.real _ = _
  rw [finite_filter_measureReal]
  congr 3
  grind [openExtension_mem_allOpen]

/-- The conditioned full outer laws have the same wired weak limit. -/
theorem conditionedOuterBox_tendsto (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0))
      atTop (𝓝 μ)) :
    Tendsto (conditionedOuterBoxProbabilityMeasure (fkParameters q hq β hβ)) atTop (𝓝 μ) := by
  have hemb := FK.continuous_cylinderProbabilityCoordinates.isClosedEmbedding (by
    intro μ ν h
    exact FK.LatticeConfiguration.probabilityMeasure_eq_of_allOpen (congrFun h))
  apply hemb.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro F
  apply NNReal.tendsto_coe.mp
  have hghost := ghostBox_allOpen_tendsto q hq β hβ μ hμ F
  have heq : ∀ᶠ n : ℕ in atTop,
      (conditionedOuterBoxProbabilityMeasure (fkParameters q hq β hβ) n).toMeasure.real
        (FK.LatticeConfiguration.allOpen F) =
      (ghostBoxProbabilityMeasure q hq β hβ n).toMeasure.real (FK.LatticeConfiguration.allOpen F) := by
    have hs : ∀ᶠ n : ℕ in atTop, ∀ e ∈ F, ∃ f, FK.frozenEdgeEmbedding (box n) f = e := by
      apply (eventually_all_finset F).mpr
      intro e _
      exact (FK.eventually_edge_lift_box e).mono (fun n hn => by
        obtain ⟨f, hf⟩ := hn
        exact ⟨f, Subtype.ext hf⟩)
    filter_upwards [hs, eventually_gt_atTop 0] with n hn hn0
    rw [conditionedOuterBox_allOpen, ghostBoxProbabilityMeasure_allOpen_eq_conditional q hq β hβ n hn0 F hn]
  have ht := hghost.congr' (heq.mono (fun _ h => h.symm))
  assumption

/-- The conditional density is bounded by the reciprocal of the four-edge
finite-energy constant, uniformly in the volume. -/
theorem conditionedOuterLaw_density (θ : FK.Parameters) (n : ℕ) (hn : 0 < n)
    (S : Set (FK.Configuration (squareLattice.induce (box (n + 1))))) :
    (1 - FK.edgeParameter θ) ^ 4 * (conditionedOuterLaw θ n).toMeasure.real S ≤
      (FK.measure _ θ (outerBoxWiring n) S).toReal := by
  change (1 - FK.edgeParameter θ) ^ 4 *
    ((FK.law _ θ (outerBoxWiring n)).filter _ _).toMeasure.real S ≤ _
  rw [finite_filter_measureReal]
  have hb := cornerClosureEvent_probability_lower_bound θ n hn
  have hbpos : 0 < (FK.measure _ θ (outerBoxWiring n) (cornerClosureEvent n)).toReal :=
    (pow_pos (FK.one_sub_edgeParameter_pos θ) 4).trans_le hb
  calc
    _ ≤ (FK.measure _ θ (outerBoxWiring n) (cornerClosureEvent n)).toReal *
        ((FK.measure _ θ (outerBoxWiring n) (S ∩ cornerClosureEvent n)).toReal /
          (FK.measure _ θ (outerBoxWiring n) (cornerClosureEvent n)).toReal) :=
      mul_le_mul_of_nonneg_right hb (div_nonneg ENNReal.toReal_nonneg hbpos.le)
    _ = (FK.measure _ θ (outerBoxWiring n) (S ∩ cornerClosureEvent n)).toReal := by
      rw [mul_comm, div_mul_cancel₀ _ hbpos.ne']
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)

theorem conditionedOuterBox_density (θ : FK.Parameters) (n : ℕ) (hn : 0 < n)
    (S : Set FK.LatticeConfiguration) (hS : MeasurableSet S) :
    (1 - FK.edgeParameter θ) ^ 4 * (conditionedOuterBoxProbabilityMeasure θ n).toMeasure.real S ≤
      (openBoxProbabilityMeasure θ (n + 1)).toMeasure.real S := by
  change (1 - FK.edgeParameter θ) ^ 4 *
    (((conditionedOuterLaw θ n).map (openExtension (box (n + 1)))).toMeasure S).toReal ≤
      (((FK.law _ θ (outerBoxWiring n)).map (openExtension (box (n + 1)))).toMeasure S).toReal
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top hS,
    PMF.toMeasure_map_apply _ _ _ measurable_from_top hS]
  apply conditionedOuterLaw_density <;> assumption

end

/-! Merged connection-data limits survive the literal corner correction. -/

 theorem iInter_wiredDataEvent_succ (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    ⋂ n, wiredDataEvent (n + 1) F = infiniteMergedDataEvent F := by
  rw [← iInter_wiredDataEvent]
  apply Set.Subset.antisymm
  · intro ω hω
    simp [Set.mem_iInter] at hω ⊢
    intro n
    exact wiredDataEvent_antitone F (Nat.le_succ n) (hω n)
  · grind [Set.mem_iInter]

/-- Positive moments of the full marked connection data under the actual
conditioned outer law converge to the merged infinite wired data. -/
theorem conditioned_connection_moments_tendsto
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0))
      atTop (𝓝 μ)) (F : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    Tendsto (fun n => (conditionedOuterBoxProbabilityMeasure (fkParameters q hq β hβ) n).toMeasure.real
      (wiredDataEvent (n + 1) F)) atTop (𝓝 (μ.toMeasure.real (infiniteMergedDataEvent F))) := by
  let θ := fkParameters q hq β hβ
  have hweak : Tendsto (fun n => openBoxProbabilityMeasure θ (n + 1)) atTop (𝓝 μ) := by
    simpa [openBoxProbabilityMeasure_eq_wired, Function.comp_def, θ] using hμ.comp (tendsto_add_atTop_nat 1)
  rw [← iInter_wiredDataEvent_succ]
  apply decreasing_event_limit_of_density (fun n => openBoxProbabilityMeasure θ (n + 1))
    (conditionedOuterBoxProbabilityMeasure θ) μ (fun n => wiredDataEvent (n + 1) F)
    ((wiredDataEvent_antitone F).comp_monotone (fun _ _ h => Nat.add_le_add_right h 1))
    (fun n => (wiredDataEvent_isClopen (n + 1) F).isOpen.measurableSet)
    ((1 - FK.edgeParameter θ) ^ 4) (pow_pos (FK.one_sub_edgeParameter_pos θ) 4)
  · filter_upwards [eventually_gt_atTop 0] with n hn S hS
    apply conditionedOuterBox_density <;> assumption
  · intro m
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak
      (wiredDataEvent_isClopen (m + 1) F)
    simpa
  · intro m
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (conditionedOuterBox_tendsto q hq β hβ μ hμ)
      (wiredDataEvent_isClopen (m + 1) F)
    simpa
  · rw [iInter_wiredDataEvent_succ]
    exact (wired_connection_moments_tendsto θ μ hμ F).comp (tendsto_add_atTop_nat 1)

end PottsDiscontinuity.Potts

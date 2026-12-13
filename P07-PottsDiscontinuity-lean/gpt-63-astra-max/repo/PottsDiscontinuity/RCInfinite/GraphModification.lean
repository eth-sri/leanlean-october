module

public import PottsDiscontinuity.Duality.FiniteClusterBoundary
public import PottsDiscontinuity.RCInfinite.Mixing

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.RCInfinite

open MeasureTheory Set FK Filter Topology
open scoped Classical ENNReal

/-- The actual open cluster of a vertex, including the vertex itself. -/
def cluster (ω : LatticeConfiguration) (x : LatticeVertex) : Set LatticeVertex :=
  {y | (rcInfiniteOpenGraph ω).Reachable x y}

def infiniteAt (x : LatticeVertex) : Set LatticeConfiguration :=
  {ω | (cluster ω x).Infinite}

def infiniteClusterEvent : Set LatticeConfiguration :=
  {ω | ∃ x : LatticeVertex, ω ∈ infiniteAt x}

theorem rcInfiniteOpenGraph_adj (ω : LatticeConfiguration) (x y : LatticeVertex) :
    (rcInfiniteOpenGraph ω).Adj x y ↔
      ∃ h : s(x, y) ∈ squareLattice.edgeSet, ω ⟨s(x, y), h⟩ = true := by
  rw [rcInfiniteOpenGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · exact And.left
  · rintro ⟨h, hh⟩
    exact ⟨⟨h, hh⟩, (squareLattice.mem_edgeSet.mp h).ne⟩

theorem measurableSet_open_adj (x y : LatticeVertex) :
    MeasurableSet {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Adj x y} := by
  by_cases h : squareLattice.Adj x y
  · have heq : {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Adj x y} =
        {ω | ω ⟨s(x, y), squareLattice.mem_edgeSet.mpr h⟩ = true} := by
      simp_all [mem_ofPred_eq, rcInfiniteOpenGraph_adj]
    rw [heq]
    exact (isCylinder_coordinate _ true).measurableSet
  · have heq : {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Adj x y} = ∅ := by
      simp_all [mem_ofPred_eq, mem_empty_iff_false, iff_false, rcInfiniteOpenGraph_adj]
    simp_all

def openChain : ℕ → LatticeConfiguration → LatticeVertex → LatticeVertex → Prop
  | 0, _, x, y => x = y
  | n + 1, ω, x, y => ∃ z, (rcInfiniteOpenGraph ω).Adj x z ∧ openChain n ω z y

theorem openChain_reachable {n : ℕ} {ω : LatticeConfiguration} {x y : LatticeVertex}
    (h : openChain n ω x y) : (rcInfiniteOpenGraph ω).Reachable x y := by
  induction n generalizing x with
  | zero => exact h ▸ SimpleGraph.Reachable.refl x
  | succ n ih =>
    obtain ⟨z, hxz, hzy⟩ := h
    exact hxz.reachable.trans (ih hzy)

theorem reachable_iff_openChain (ω : LatticeConfiguration) (x y : LatticeVertex) :
    (rcInfiniteOpenGraph ω).Reachable x y ↔ ∃ n, openChain n ω x y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => solve_by_elim
    | cons h w ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, h, hn⟩
  · rintro ⟨n, hn⟩
    exact openChain_reachable hn

theorem measurableSet_openChain (n : ℕ) (x y : LatticeVertex) :
    MeasurableSet {ω : LatticeConfiguration | openChain n ω x y} := by
  induction n generalizing x with
  | zero =>
    simp [openChain]
  | succ n ih =>
    convert MeasurableSet.iUnion (fun z : LatticeVertex =>
      (measurableSet_open_adj x z).inter (ih z)) using 1
    ext ω
    simp [openChain]

theorem measurableSet_open_reachable (x y : LatticeVertex) :
    MeasurableSet {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Reachable x y} := by
  convert MeasurableSet.iUnion (fun n : ℕ => measurableSet_openChain n x y) using 1
  ext ω
  simp [reachable_iff_openChain]

theorem infinite_cluster_iff (ω : LatticeConfiguration) (x : LatticeVertex) :
    (cluster ω x).Infinite ↔ ∀ F : Finset LatticeVertex,
      ∃ y, y ∉ F ∧ (rcInfiniteOpenGraph ω).Reachable x y := by
  constructor
  · intro h F
    obtain ⟨y, hy, hyF⟩ := h.exists_notMem_finset F
    solve_by_elim
  · intro h hfin
    obtain ⟨y, hyF, hy⟩ := h hfin.toFinset
    exact hyF (hfin.mem_toFinset.mpr hy)

theorem measurableSet_infiniteAt (x : LatticeVertex) : MeasurableSet (infiniteAt x) := by
  have hinner (F : Finset LatticeVertex) : MeasurableSet
      (⋃ y : {y : LatticeVertex // y ∉ F},
        {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Reachable x y.val}) :=
    MeasurableSet.iUnion fun y => measurableSet_open_reachable x y.val
  convert MeasurableSet.iInter hinner using 1
  ext ω
  simp [infiniteAt, mem_ofPred_eq, infinite_cluster_iff, mem_iInter, mem_iUnion,
    Subtype.exists, exists_prop]

theorem measurableSet_infiniteClusterEvent : MeasurableSet infiniteClusterEvent := by
  convert MeasurableSet.iUnion measurableSet_infiniteAt using 1
  ext ω
  simp [infiniteClusterEvent]

theorem edgeTranslate_at_translatedEdge (a : LatticeVertex) (ω : LatticeConfiguration) (e : Edge) :
    edgeTranslate a ω (translatedEdge a e) = ω e := by
  rw [latticeConfigurationTranslate_apply]
  congr 1
  apply Subtype.ext
  simp [translatedEdge, SimpleGraph.Iso.mapEdgeSet_apply,
    SimpleGraph.Hom.mapEdgeSet_coe, Sym2.map_map]
  have hc : latticeTranslate (-a) ∘ latticeTranslate a = id :=
    funext (latticeTranslate_neg_cancel a)
  change Sym2.map (latticeTranslate (-a) ∘ latticeTranslate a) e.val = e.val
  rw [hc, Sym2.map_id]
  rfl

/-- The open graph translates as a graph, including all original vertices. -/
def openGraphTranslationIso (a : LatticeVertex) (ω : LatticeConfiguration) :
    rcInfiniteOpenGraph ω ≃g rcInfiniteOpenGraph (edgeTranslate a ω) where
  toEquiv := (latticeTranslationIso a).toEquiv
  map_rel_iff' := by
    intro x y
    rw [rcInfiniteOpenGraph_adj, rcInfiniteOpenGraph_adj]
    by_cases h : squareLattice.Adj x y
    · have he := squareLattice.mem_edgeSet.mpr h
      have ht :=
        squareLattice.mem_edgeSet.mpr ((squareLattice_adj_translate_iff a x y).mpr h)
      have hstate := edgeTranslate_at_translatedEdge a ω ⟨s(x, y), he⟩
      exact ⟨fun ⟨_, hh⟩ => ⟨he, hstate ▸ hh⟩,
        fun ⟨_, hh⟩ => ⟨ht, hstate.symm ▸ hh⟩⟩
    · constructor
      · rintro ⟨he, _⟩; exact ((fun hh => h ((squareLattice_adj_translate_iff a x y).mp hh)) (squareLattice.mem_edgeSet.mp he)).elim
      · rintro ⟨he, _⟩; exact (h (squareLattice.mem_edgeSet.mp he)).elim

theorem cluster_translation (a : LatticeVertex) (ω : LatticeConfiguration) (x : LatticeVertex) :
    cluster (edgeTranslate a ω) (latticeTranslate a x) = latticeTranslate a '' cluster ω x := by
  ext y
  obtain ⟨z, rfl⟩ := (latticeTranslationIso a).surjective y
  constructor
  · intro hz
    exact ⟨z, (openGraphTranslationIso a ω).reachable_iff.mp hz, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    have hwz' := (latticeTranslationIso a).injective hwz
    subst w
    exact (openGraphTranslationIso a ω).reachable_iff.mpr hw

theorem infiniteAt_translation (a : LatticeVertex) (ω : LatticeConfiguration) (x : LatticeVertex) :
    edgeTranslate a ω ∈ infiniteAt (latticeTranslate a x) ↔ ω ∈ infiniteAt x := by
  change (cluster (edgeTranslate a ω) (latticeTranslate a x)).Infinite ↔ _
  rw [cluster_translation]
  exact Set.infinite_image_iff ((latticeTranslationIso a).injective.injOn)

theorem infiniteClusterEvent_eq_iUnion : infiniteClusterEvent = ⋃ x, infiniteAt x := by
  ext ω
  simp [infiniteClusterEvent]

theorem infiniteAt_preimage (a x : LatticeVertex) :
    edgeTranslate a ⁻¹' infiniteAt (latticeTranslate a x) = infiniteAt x := by
  ext ω
  exact infiniteAt_translation a ω x

theorem infiniteAt_measure_eq_origin
    (θ : Parameters)
    (i : Fin 2) (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    (x : LatticeVertex) : μ (infiniteAt x) = μ (infiniteAt (0, 0)) := by
  have hpre : edgeTranslate x ⁻¹' infiniteAt x = infiniteAt (0, 0) := by
    simpa [latticeTranslate] using infiniteAt_preimage x (0, 0)
  have hmap := congrArg (fun ν : Measure LatticeConfiguration => ν (infiniteAt x))
    (isRCInfiniteVolumeLimit_interior_translation_invariant θ i μ hμ x)
  rw [Measure.map_apply (edgeTranslate_measurable x) (measurableSet_infiniteAt x), hpre] at hmap
  exact hmap.symm

/-- Countable union and translation invariance identify positivity of the
existence event with positivity at the origin; uniqueness is not needed. -/
theorem infiniteCluster_pos_iff_origin_pos
    (θ : Parameters)
    (i : Fin 2) (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ) :
    0 < μ infiniteClusterEvent ↔ 0 < μ (infiniteAt (0, 0)) := by
  constructor
  · intro hpos
    by_contra hn
    exact hpos.ne' (by
      rw [infiniteClusterEvent_eq_iUnion]
      apply measure_iUnion_null
      intro x
      rw [infiniteAt_measure_eq_origin θ i μ hμ x, nonpos_iff_eq_zero.mp (not_lt.mp hn)])
  · intro hpos
    exact hpos.trans_le (measure_mono (by
      intro ω hω
      exact ⟨(0, 0), hω⟩))

/-- Prescribe exactly the states in a finite edge set. -/
def setEdges (F : Finset Edge) (ξ : Edge → Bool) (ω : LatticeConfiguration) : LatticeConfiguration :=
  fun e => if e ∈ F then ξ e else ω e

theorem lattice_horizontal_reachable (a b y : ℤ) : squareLattice.Reachable (a, y) (b, y) := by
  have haux (z : ℤ) : squareLattice.Reachable (a, y) (a + z, y) := by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      exact ih.trans (show squareLattice.Adj (a + n, y) (a + (n + 1), y) from by
        rw [squareLattice_adj_iff]
        omega).reachable
    | pred n ih =>
      exact ih.trans (show squareLattice.Adj (a + -n, y) (a + (-n - 1), y) from by
        rw [squareLattice_adj_iff]
        omega).reachable
  simpa using haux (b - a)

theorem lattice_vertical_reachable (x a b : ℤ) : squareLattice.Reachable (x, a) (x, b) := by
  have haux (z : ℤ) : squareLattice.Reachable (x, a) (x, a + z) := by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      exact ih.trans (show squareLattice.Adj (x, a + n) (x, a + (n + 1)) from by
        rw [squareLattice_adj_iff]
        omega).reachable
    | pred n ih =>
      exact ih.trans (show squareLattice.Adj (x, a + -n) (x, a + (-n - 1)) from by
        rw [squareLattice_adj_iff]
        omega).reachable
  simpa using haux (b - a)

theorem squareLattice_reachable (x y : LatticeVertex) : squareLattice.Reachable x y :=
  (lattice_horizontal_reachable x.1 y.1 x.2).trans (lattice_vertical_reachable y.1 x.2 y.2)

theorem rcInfiniteOpenGraph_edgeSet (ω : LatticeConfiguration) :
    (rcInfiniteOpenGraph ω).edgeSet = {e | ∃ h : e ∈ squareLattice.edgeSet, ω ⟨e, h⟩ = true} := by
  rw [rcInfiniteOpenGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact And.left
  · rintro ⟨h, hh⟩
    exact ⟨⟨h, hh⟩, squareLattice.not_isDiag_of_mem_edgeSet h⟩

/-- The finite set of original edges traversed by a lattice walk. -/
def latticeWalkEdges {x y : LatticeVertex} (w : squareLattice.Walk x y) : Finset Edge :=
  w.edges.toFinset.attach.map
    { toFun := fun e : ↥w.edges.toFinset => ⟨e.val, w.edges_subset_edgeSet
        (List.mem_toFinset.mp e.property)⟩
      inj' := fun _e _f h => Subtype.ext (congrArg (fun z : Edge => z.val) h) }

theorem mem_latticeWalkEdges {x y : LatticeVertex} (w : squareLattice.Walk x y) (e : Edge) :
    e ∈ latticeWalkEdges w ↔ e.val ∈ w.edges := by
  rw [latticeWalkEdges, Finset.mem_map]
  constructor
  · rintro ⟨f, _, hf⟩
    have hv : f.val = e.val := congrArg Subtype.val hf
    simpa [hv] using f.property
  · intro he
    refine ⟨⟨e.val, by simpa⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl

theorem opening_walk_reachable {x y : LatticeVertex} (w : squareLattice.Walk x y)
    (F : Finset Edge) (hF : latticeWalkEdges w ⊆ F) (ω : LatticeConfiguration) :
    (rcInfiniteOpenGraph (setEdges F (fun _ => true) ω)).Reachable x y := by
  apply (w.transfer (rcInfiniteOpenGraph (setEdges F (fun _ => true) ω)) _).reachable
  intro e he
  rw [rcInfiniteOpenGraph_edgeSet]
  have hG := w.edges_subset_edgeSet he
  refine ⟨hG, ?_⟩
  have heF : ⟨e, hG⟩ ∈ F := hF ((mem_latticeWalkEdges w _).mpr he)
  simp [setEdges, heF]

theorem opening_graph_mono (F : Finset Edge) (ω : LatticeConfiguration) :
    rcInfiniteOpenGraph ω ≤ rcInfiniteOpenGraph (setEdges F (fun _ => true) ω) := by
  intro x y hxy
  obtain ⟨he, hω⟩ := (rcInfiniteOpenGraph_adj ω x y).mp hxy
  apply (rcInfiniteOpenGraph_adj _ x y).mpr
  simp_all [setEdges, hω]

/-- Any prescribed finite family of vertices can be connected by opening a
fixed finite set of lattice edges, independently of the sampled field. -/
theorem exists_finite_opening_connects (n : ℕ) (xs : Fin n → LatticeVertex) :
    ∃ F : Finset Edge, ∀ ω : LatticeConfiguration, ∀ j k : Fin n,
      (rcInfiniteOpenGraph (setEdges F (fun _ => true) ω)).Reachable (xs j) (xs k) := by
  cases n with
  | zero => exact ⟨∅, fun _ j => Fin.elim0 j⟩
  | succ n =>
    have hwalk (j : Fin (n + 1)) : ∃ w : squareLattice.Walk (xs 0) (xs j), True := by
      obtain ⟨w⟩ := squareLattice_reachable (xs 0) (xs j)
      solve_by_elim
    choose w _ using hwalk
    let F := Finset.univ.biUnion fun j => latticeWalkEdges (w j)
    have hsubset (j : Fin (n + 1)) : latticeWalkEdges (w j) ⊆ F := by
      intro e he
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
    refine ⟨F, fun ω j k => ?_⟩
    exact (opening_walk_reachable (w j) F (hsubset j) ω).symm.trans
      (opening_walk_reachable (w k) F (hsubset k) ω)

/-- If new edges have both endpoints in a finite set, every new infinite
component contains an old infinite component. -/
theorem infinite_component_contains_old
    {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) (S : Finset V)
    (hnew : ∀ x y, H.Adj x y → ¬G.Adj x y → x ∈ S ∧ y ∈ S)
    (x : V) (hinf : {y | H.Reachable x y}.Infinite) :
    ∃ z, H.Reachable x z ∧ {y | G.Reachable z y}.Infinite := by
  have hwalk {u v : V} (w : H.Walk u v) :
      ∃ z, (z = u ∨ z ∈ S) ∧ G.Reachable z v := by
    induction w with
    | nil => simp
    | @cons u v t huv w ih =>
      obtain ⟨z, hz, hzt⟩ := ih
      rcases hz with hz | hz
      · subst z
        by_cases hold : G.Adj u v
        · exact ⟨u, Or.inl rfl, hold.reachable.trans hzt⟩
        · grind
      · grind
  let T := (insert x S).filter fun z => H.Reachable x z
  have hcover : {y | H.Reachable x y} ⊆ ⋃ z ∈ T, {y | G.Reachable z y} := by
    intro y hxy
    obtain ⟨w⟩ := hxy
    obtain ⟨z, hz, hzy⟩ := hwalk w
    refine mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨?_, hzy⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr hz, w.reachable.trans (hzy.mono hGH).symm⟩
  by_contra! hnone
  have hfinite : (⋃ z ∈ T, {y | G.Reachable z y}).Finite := by
    apply T.finite_toSet.biUnion
    intro z hz
    exact hnone z (Finset.mem_filter.mp hz).2
  exact hinf (hfinite.subset hcover)

def edgeEndpoints (F : Finset Edge) : Finset LatticeVertex :=
  F.biUnion fun e => e.val.toFinset

theorem opening_new_edge_endpoints (F : Finset Edge) (ω : LatticeConfiguration)
    (x y : LatticeVertex)
    (hnew : (rcInfiniteOpenGraph (setEdges F (fun _ => true) ω)).Adj x y)
    (hold : ¬(rcInfiniteOpenGraph ω).Adj x y) :
    x ∈ edgeEndpoints F ∧ y ∈ edgeEndpoints F := by
  obtain ⟨he, hω⟩ := (rcInfiniteOpenGraph_adj _ x y).mp hnew
  have hF : ⟨s(x, y), he⟩ ∈ F := by
    by_contra hF
    apply hold
    apply (rcInfiniteOpenGraph_adj _ x y).mpr
    exact ⟨he, by simpa [setEdges, hF] using hω⟩
  constructor
  · exact Finset.mem_biUnion.mpr ⟨⟨s(x, y), he⟩, hF, by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨⟨s(x, y), he⟩, hF, by simp⟩

theorem opening_infinite_component_contains_old (F : Finset Edge)
    (ω : LatticeConfiguration) (x : LatticeVertex)
    (hx : setEdges F (fun _ => true) ω ∈ infiniteAt x) :
    ∃ z, (rcInfiniteOpenGraph (setEdges F (fun _ => true) ω)).Reachable x z ∧
      ω ∈ infiniteAt z :=
  infinite_component_contains_old (opening_graph_mono F ω) (edgeEndpoints F)
    (opening_new_edge_endpoints F ω) x hx

end PottsDiscontinuity.RCInfinite

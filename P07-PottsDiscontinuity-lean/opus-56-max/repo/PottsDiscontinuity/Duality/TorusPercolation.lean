module

public import PottsDiscontinuity.TorusExploration.ConditionalConnectionBound
public import PottsDiscontinuity.TorusExploration.FiniteFreeComparison
public import PottsDiscontinuity.TorusRC.Crossing
public import PottsDiscontinuity.TorusRC.LiftedBoxes
public import PottsDiscontinuity.FK.EmbeddedBoundaryUpper
public import PottsDiscontinuity.Zhang.BoundaryLimit
public import PottsDiscontinuity.RCInfinite.Cylinders
public import PottsDiscontinuity.FK.ConditionalEmbeddedLaw
public import PottsDiscontinuity.FK.IncreasingEvents
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import PottsDiscontinuity.FK.ComponentSupermodular
public import PottsDiscontinuity.FK.WiredRemoval
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Measure.Real
public import PottsDiscontinuity.Duality.Decay
public import PottsDiscontinuity.FK.BoxCompactness
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PottsDiscontinuity.FK.ProbabilityProduct
public import PottsDiscontinuity.Frozen.Defs.IsTranslationErgodic
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Trim
public import PottsDiscontinuity.RCInfinite.ClusterEvents
public import PottsDiscontinuity.Infra.Mixing
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import PottsDiscontinuity.Duality.FreeAssociation
public import PottsDiscontinuity.Frozen.Defs.DiagonalSite
public import PottsDiscontinuity.Duality.Parameters

/-! # Percolation of the wired measure from the torus crossing estimate

If the wired measure did not percolate then, exploring clusters from outside a large box, connection
probabilities on large tori would be asymptotically bounded by the free two-point function, whose
exponential decay contradicts the uniform crossing estimate (3.19). No planar duality is needed. -/

@[expose] public noncomputable section

namespace PottsDiscontinuity.Duality
open FK FK.FiniteProbability MeasureTheory Filter Topology TorusExploration Torus TorusRC
open scoped Classical

section Finite
variable {V : Type*} [Finite V] (G : SimpleGraph V) (θ : Parameters)
local instance percEdgeFintype {V : Type*} [Finite V] (G : SimpleGraph V) : Fintype G.edgeSet := Fintype.ofFinite _

/-- Explore the clusters of `S`. A connection avoiding them is a free connection in the complement. -/
theorem connectivity_le_free_add_seeds (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (S : Finset V) (f : V → LatticeVertex)
    (hf : Set.InjOn f {a | a ∉ S})
    (hadj : ∀ a ∉ S, ∀ b ∉ S, G.Adj a b → squareLattice.Adj (f a) (f b)) (u v : V) :
    (measure G θ (.free ∅)).real (connectivityEvent G u v) ≤
      μ.real (CorrLength.connectionEvent (f u) (f v)) +
        (measure G θ (.free ∅)).real {A | ∃ s ∈ S, ActualConnected G A s u} := by
  let x n := if h : n < S.card then (S.equivFin.symm ⟨n, h⟩).val else u
  have hx : x S.card = u := by simp [x]
  have hS : prefixSeeds x S.card = S := by
    ext a
    simp only [prefixSeeds, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩; simp [x, hn]
    · exact fun ha => ⟨S.equivFin ⟨a, ha⟩, by simp, by simp [x]⟩
  let H := nextDistinctConnection G x (fun _ => v) S.card
  have hH : (measure G θ (.free ∅)).real H ≤ μ.real (CorrLength.connectionEvent (f u) (f v)) := by
    have := record_step_le (law G θ (.free ∅)) (fkLaw_full_support G θ _) (clusterRecord G (prefixSeeds x S.card))
      Set.univ H (by simp) _ fun A _ => nextDistinct_conditional_le G θ x (fun _ => v) S.card A
        (μ.real (CorrLength.connectionEvent (f u) (f v))) measureReal_nonneg fun hx' hy => by
        have hT (t : actualMultiClusterComplementSet G (prefixSeeds x S.card) A) : t.val ∉ S := fun h =>
          t.property ⟨t, hS.ge h, .rfl⟩
        have := finiteFree_connectivity_le_freeLimit (G.induce _) θ μ hμ ⟨fun t => f t.val, fun a b h => Subtype.ext (hf (hT a) (hT b) h)⟩
          (fun _ _ h => by obtain ⟨a, b, h', rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h; exact hadj _ (hT a) _ (hT b) h') ⟨x S.card, hx'⟩ ⟨v, hy⟩
        exact this.trans_eq (by change μ.real (CorrLength.connectionEvent (f (x S.card)) (f v)) = _; rw [hx])
    rw [Measure.real, fk_measureReal_eq_expectation]
    simpa [expectation_const] using this
  refine (measureReal_mono (s₂ := H ∪ {A | ∃ s ∈ S, ActualConnected G A s u}) fun A hA => ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hH le_rfl))
  by_cases h : ∃ s ∈ S, ActualConnected G A s u
  · exact .inr h
  · refine .inl ⟨hx.symm ▸ hA, fun i hi hc => h ⟨x i, ?_, hx ▸ hc⟩⟩
    simp [x, hi]

/-- Connections leaving an embedded box are dominated by boundary connections in the wired box. -/
theorem exit_le_wired {r : ℕ} (ψ : BoxVertex (0, 0) r ↪ V) (hψ : (boxGraph (0, 0) r).map ψ ≤ G)
    (hout : ∀ w b, G.Adj (ψ w) b → (∃ w', ψ w' = b ∧ (boxGraph (0, 0) r).Adj w w') ∨ w ∈ boxVertexBoundary (0, 0) r)
    (u : BoxVertex (0, 0) r) :
    (measure G θ (.free ∅)).real {A | ∃ s ∉ Set.range ψ, ActualConnected G A s (ψ u)} ≤
      (measure (boxGraph (0, 0) r) θ (.wired (boxVertexBoundary (0, 0) r))).real
        {B | ∃ w ∈ boxVertexBoundary (0, 0) r, ActualConnected _ B u w} := by
  refine (measureReal_mono (s₂ := {A | embeddedConfigurationRestriction _ G ψ hψ A ∈ {B | ∃ w ∈ boxVertexBoundary (0, 0) r,
    ActualConnected (boxGraph (0, 0) r) B u w}}) ?_).trans
    (embeddedConfigurationRestriction_preimage_measure_le_of_frozen_partition _ G ψ hψ θ (.free ∅) _ _ ?_ fun K => ?_)
  · rintro A ⟨s, hs, hc⟩
    obtain ⟨p⟩ := hc.symm
    have key {a b : V} (p : (openGraph G A).Walk a b) (hb : b ∉ Set.range ψ) : ∀ u, ψ u = a →
        ∃ w ∈ boxVertexBoundary (0, 0) r, ActualConnected (boxGraph (0, 0) r) (embeddedConfigurationRestriction _ G ψ hψ A) u w := by
      induction p with
      | nil => exact fun u h => (hb ⟨u, h⟩).elim
      | cons h p ih =>
        rintro u rfl
        rcases hout u _ (openGraph_le _ _ h) with ⟨w, rfl, hw⟩ | hu
        · obtain ⟨z, hz, hc⟩ := ih hb w rfl
          refine ⟨z, hz, .trans (SimpleGraph.Adj.reachable ?_) hc⟩
          rw [openGraph_adj] at h ⊢
          obtain ⟨e, he, heq⟩ := h
          refine ⟨⟨s(u, w), hw⟩, (mem_embeddedConfigurationRestriction _ _ _ _ _ _).2 ?_, rfl⟩
          rwa [show embeddedEdgeEmbedding _ G ψ hψ ⟨s(u, w), hw⟩ = e from Subtype.ext heq.symm]
        · exact ⟨u, hu, .rfl⟩
    exact key p hs u rfl
  · rintro A B hAB ⟨w, hw, hc⟩
    exact ⟨w, hw, actualConnected_mono hAB hc⟩
  · have key {a b : V} (p : (openGraph G K.val).Walk a b) : ∀ u, ψ u = a → a = b ∨ u ∈ boxVertexBoundary (0, 0) r := by
      cases p with
      | nil => exact fun _ _ => .inl rfl
      | cons h _ =>
        rintro u rfl
        refine .inr ((hout u _ (openGraph_le _ _ h)).resolve_left ?_)
        rintro ⟨w, rfl, hw⟩
        obtain ⟨e, he, heq⟩ := (openGraph_adj _ _ _ _).1 h
        refine (mem_subgraphRemovedEdges _).1 (K.property he) ?_
        rw [heq]
        exact (SimpleGraph.map_adj _ _ _ _).2 ⟨u, w, hw, rfl, rfl⟩
    intro a b hab
    change (componentSetoid G (.free ∅) K.val).r (ψ a) (ψ b) at hab
    rw [componentSetoid_free] at hab
    obtain ⟨p⟩ := hab
    rcases key p a rfl with h | ha
    · exact .inl (ψ.injective h)
    · exact (key p.reverse b rfl).elim (fun h => .inl (ψ.injective h.symm)) fun hb => .inr ⟨ha, hb⟩

end Finite

section OneArm

lemma origin_mem_box (k : ℕ) : ((0, 0) : LatticeVertex) ∈ latticeBox (0, 0) k := by simp [mem_latticeBox]

/-- The origin is connected to the boundary of the box of radius `k` inside that box. -/
def armIn (k : ℕ) : Set LatticeConfiguration :=
  {ω | ∃ y : (latticeBox (0, 0) k : Set LatticeVertex), Zhang.boxRadius y = k ∧
    ((rcInfiniteOpenGraph ω).induce _).Reachable ⟨(0, 0), origin_mem_box k⟩ y}

lemma armIn_cylinder (k : ℕ) : RCInfinite.IsCylinder (armIn k) := by
  let : Fintype (boxGraph (0, 0) k).edgeSet := Fintype.ofFinite _
  refine ⟨Finset.univ.map (boxEdgeEmbedding (0, 0) k), fun ω η h => ?_⟩
  have : (rcInfiniteOpenGraph ω).induce (latticeBox (0, 0) k : Set LatticeVertex) = (rcInfiniteOpenGraph η).induce _ := by
    ext x y
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, rcInfiniteOpenGraph_adj]
    refine exists_congr fun hxy => ?_
    rw [h ⟨s(x, y), hxy⟩ (by simpa using ⟨s(x, y), hxy, rfl⟩)]
  simp only [armIn, Set.mem_ofPred_eq, this]

lemma walk_armIn {ω : LatticeConfiguration} {x y : LatticeVertex} (p : (rcInfiniteOpenGraph ω).Walk x y) {k : ℕ}
    (hx : x ∈ latticeBox (0, 0) k) (hy : k ≤ Zhang.boxRadius y) :
    ∃ z : (latticeBox (0, 0) k : Set LatticeVertex), Zhang.boxRadius z = k ∧
      ((rcInfiniteOpenGraph ω).induce _).Reachable ⟨x, hx⟩ z := by
  induction p with
  | nil => exact ⟨⟨_, hx⟩, ((Zhang.boxRadius_le_iff _ _).2 hx).antisymm hy, .rfl⟩
  | @cons a b _ h p ih =>
    by_cases ha : Zhang.boxRadius a = k
    · exact ⟨⟨a, hx⟩, ha, .rfl⟩
    have hb : b ∈ latticeBox (0, 0) k := (Zhang.boxRadius_le_iff _ _).1 (by
      have := (Zhang.boxRadius_le_iff _ _).2 hx
      have := Zhang.boxRadius_step (squareLattice.mem_edgeSet.1 ((rcInfiniteOpenGraph_adj ω a b).1 h).1)
      omega)
    obtain ⟨z, hz, hc⟩ := ih hb hy
    exact ⟨z, hz, .trans (SimpleGraph.Adj.reachable (by exact h)) hc⟩

lemma boxRadius_of_boundary {r : ℕ} {w : BoxVertex (0, 0) r} (hw : w ∈ boxVertexBoundary (0, 0) r) :
    r ≤ Zhang.boxRadius w.val := by
  obtain ⟨_, y, hy, hn⟩ := hw
  have := Zhang.boxRadius_step hy
  rw [← Zhang.boxRadius_le_iff] at hn
  omega

/-- Without percolation, wired boxes have vanishing one-arm probability. -/
theorem tendsto_wired_arm (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 1 μ) (h0 : μ (RCInfinite.infiniteAt (0, 0)) = 0) :
    Tendsto (fun r => (measure (boxGraph (0, 0) r) θ (.wired (boxVertexBoundary (0, 0) r))).real
      {B | ∃ w ∈ boxVertexBoundary (0, 0) r, ActualConnected _ B ⟨(0, 0), origin_mem_box r⟩ w}) atTop (𝓝 0) := by
  have := hμ.1
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg, fun ε hε => ?_⟩
  have h1 : Tendsto (fun n => μ.real (Zhang.boundaryConnectionEvent n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((Zhang.tendsto_boundaryConnection_zero_iff μ).2 h0)
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const hε).exists
  have hsub : armIn k ⊆ Zhang.boundaryConnectionEvent k := by
    rintro ω ⟨y, hy, hc⟩
    exact ⟨y, hy, hc.map (SimpleGraph.Embedding.induce _).toHom⟩
  have hk' : μ.real (armIn k) < ε := (measureReal_mono hsub).trans_lt hk
  filter_upwards [(RCInfinite.tendsto_cylinder_probability θ 1 μ hμ (armIn_cylinder k)).eventually_lt_const hk',
    eventually_ge_atTop k] with r hr hkr
  refine lt_of_le_of_lt ?_ hr
  rw [RCInfinite.boxMeasure_wired]
  change _ ≤ ((law _ θ _).map (wiredBoxConfiguration (0, 0) r)).toMeasure.real _
  rw [measureReal_def, measureReal_def, PMF.toMeasure_map_apply _ _ _ measurable_from_top (armIn_cylinder k).measurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun B hB => ?_)
  obtain ⟨w, hw, ⟨p⟩⟩ := hB
  refine walk_armIn (p.map (f := ⟨Subtype.val, fun {a b} h => ?_⟩)) _ (hkr.trans (boxRadius_of_boundary hw))
  obtain ⟨e, he, heq⟩ := (openGraph_adj _ _ _ _).1 h
  rw [rcInfiniteOpenGraph_adj]
  have hab : (boxGraph (0, 0) r).Adj a b := openGraph_le _ _ h
  refine ⟨hab, (wiredBoxConfiguration_at (0, 0) r B ⟨s(a, b), hab⟩).trans (decide_eq_true ?_)⟩
  rwa [show (⟨s(a, b), hab⟩ : (boxGraph (0, 0) r).edgeSet) = e from Subtype.ext heq.symm]

end OneArm

section Projection
open CorrLength

/-- The site `x` seen from `c`, in rotated coordinates. -/
def siteFrom (c : RotatedVertex) (x : LatticeVertex) : RotatedVertex :=
  ⟨(c.val.1 + (x.1 - x.2), c.val.2 + (x.1 + x.2)), by obtain ⟨k, hk⟩ := c.property; exact ⟨k + x.1, by dsimp only; omega⟩⟩

lemma siteFrom_adj (c : RotatedVertex) (x y : LatticeVertex) :
    rotatedLattice.Adj (siteFrom c x) (siteFrom c y) ↔ squareLattice.Adj x y := by
  simp only [rotatedLattice, siteFrom, squareLattice_adj_iff, abs_eq (zero_le_one' ℤ)]
  omega

variable {T : ℕ} (hT : Even T) (hTp : 0 < T)

/-- The covering map from the plane to the torus, based at `c`. -/
def torusSite (c : RotatedVertex) (x : LatticeVertex) : FaceVertex T T true :=
  liftedFaceVertex hT hT hTp hTp (siteFrom c x)

lemma periodicCoordinate_congr {a b : ℤ} (h : a % T = b % T) : periodicCoordinate hTp a = periodicCoordinate hTp b :=
  Fin.ext (by simp only [periodicCoordinate, h])

lemma torusSite_inj (c : RotatedVertex) {x y : LatticeVertex} {r : ℕ} (hr : 4 * r < T) (hx : x ∈ latticeBox (0, 0) r)
    (hy : y ∈ latticeBox (0, 0) r) (h : torusSite hT hTp c x = torusSite hT hTp c y) : x = y := by
  simp only [mem_latticeBox] at hx hy
  have h₁ := periodicCoordinate_eq_of_interval hTp (c.val.1 - 2 * r) _ _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ (congrArg (·.val.1) h)
  have h₂ := periodicCoordinate_eq_of_interval hTp (c.val.2 - 2 * r) _ _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ (congrArg (·.val.2) h)
  all_goals simp only [siteFrom] at *
  · exact Prod.ext (by omega) (by omega)
  all_goals omega

lemma exists_lift_adj (c : RotatedVertex) (x : LatticeVertex) {b : FaceVertex T T true}
    (h : (fullDiamondGraph hT hT).Adj (torusSite hT hTp c x) b) :
    ∃ y, squareLattice.Adj x y ∧ torusSite hT hTp c y = b := by
  obtain ⟨⟨e, -, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
  have key (β : Bool) (h₁ : torusSite hT hTp c x = faceEndpoint hT hT true e β) (h₂ : b = faceEndpoint hT hT true e !β) :
      ∃ y, squareLattice.Adj x y ∧ torusSite hT hTp c y = b := by
    rw [← TorusTopology.edgeLift_projects hT hT hTp hTp] at h₁ h₂
    have hadj : rotatedLattice.Adj (TorusTopology.edgeLift e β) (TorusTopology.edgeLift e !β) := by
      cases β
      exacts [TorusTopology.edgeLift_adj e, (TorusTopology.edgeLift_adj e).symm]
    generalize TorusTopology.edgeLift e β = l at *
    generalize TorusTopology.edgeLift e (!β) = l' at *
    have e₁ := congrArg (fun z : FaceVertex T T true => (z.val.1.val : ℤ)) h₁
    have e₂ := congrArg (fun z : FaceVertex T T true => (z.val.2.val : ℤ)) h₁
    simp only [torusSite, liftedFaceVertex, periodicCoordinate_val, siteFrom] at e₁ e₂
    obtain ⟨k, hk⟩ := l.property
    obtain ⟨k', hk'⟩ := l'.property
    refine ⟨(x.1 + (k' - k), x.2 + (l'.val.2 - l.val.2 - (k' - k))), ?_, ?_⟩
    · rw [squareLattice_adj_iff]
      have h₃ := (abs_eq (zero_le_one' ℤ)).1 hadj.1
      have h₄ := (abs_eq (zero_le_one' ℤ)).1 hadj.2
      dsimp only
      omega
    · rw [h₂]
      refine Subtype.ext (Prod.ext (periodicCoordinate_congr hTp ?_) (periodicCoordinate_congr hTp ?_))
      · have h := Int.ModEq.add_right (l'.val.1 - l.val.1) e₁
        rw [add_sub_cancel] at h
        refine Eq.trans (congrArg (· % (T : ℤ)) ?_) h
        simp only [siteFrom]; omega
      · have h := Int.ModEq.add_right (l'.val.2 - l.val.2) e₂
        rw [add_sub_cancel] at h
        refine Eq.trans (congrArg (· % (T : ℤ)) ?_) h
        simp only [siteFrom]; omega
  rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [key false h₁ h₂, key true h₁ h₂]

/-- On a large torus, connection probabilities exceed the free ones by at most a wired one-arm probability. -/
theorem torus_connection_le (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (c : RotatedVertex) {r : ℕ} (hr : 4 * (r + 1) < T)
    (x : LatticeVertex) (hx : x ∈ latticeBox (0, 0) r) :
    (measure (fullDiamondGraph hT hT) θ (.free ∅)).real
        (connectivityEvent _ (torusSite hT hTp c (0, 0)) (torusSite hT hTp c x)) ≤
      μ.real (CorrLength.connectionEvent (0, 0) x) +
        (measure (boxGraph (0, 0) r) θ (.wired (boxVertexBoundary (0, 0) r))).real
          {B | ∃ w ∈ boxVertexBoundary (0, 0) r, ActualConnected _ B ⟨(0, 0), origin_mem_box r⟩ w} := by
  let ψ : BoxVertex (0, 0) r ↪ FaceVertex T T true :=
    ⟨fun w => torusSite hT hTp c w.val, fun a b h => Subtype.ext (torusSite_inj hT hTp c (by omega) a.property b.property h)⟩
  let f := Function.extend ψ Subtype.val fun _ => (0, 0)
  have hf w : f (ψ w) = w.val := ψ.injective.extend_apply _ _ w
  let : Fintype (FaceVertex T T true) := Fintype.ofFinite _
  let S : Finset (FaceVertex T T true) := Finset.univ.filter (· ∉ Set.range ψ)
  have hS a : a ∉ S ↔ a ∈ Set.range ψ := by simp [S]
  have hout w b (h : (fullDiamondGraph hT hT).Adj (ψ w) b) :
      ∃ y, squareLattice.Adj w.val y ∧ torusSite hT hTp c y = b := exists_lift_adj hT hTp c w.val h
  have h := connectivity_le_free_add_seeds (fullDiamondGraph hT hT) θ μ hμ S f ?_ ?_ (ψ ⟨(0, 0), origin_mem_box r⟩) (ψ ⟨x, hx⟩)
  · rw [hf, hf] at h
    refine h.trans (add_le_add le_rfl (le_trans (measureReal_mono ?_) (exit_le_wired _ θ ψ ?_ ?_ ⟨(0, 0), origin_mem_box r⟩)))
    · rintro A ⟨s, hs, hc⟩
      exact ⟨s, fun h => (hS s).2 h hs, hc⟩
    · intro a b h
      obtain ⟨u, v, h', rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
      exact adj_proj hT hTp ((siteFrom_adj c _ _).2 h') rfl
    · intro w b h
      obtain ⟨y, hy, rfl⟩ := hout w b h
      by_cases hyb : y ∈ latticeBox (0, 0) r
      · exact .inl ⟨⟨y, hyb⟩, rfl, hy⟩
      · exact .inr ⟨w.property, y, hy, hyb⟩
  · rintro a ha b hb h
    obtain ⟨a, rfl⟩ := (hS a).1 ha
    obtain ⟨b, rfl⟩ := (hS b).1 hb
    rw [hf, hf] at h
    rw [Subtype.ext h]
  · intro a ha b hb h
    obtain ⟨a, rfl⟩ := (hS a).1 ha
    obtain ⟨b, rfl⟩ := (hS b).1 hb
    obtain ⟨y, hy, hyb⟩ := hout a _ h
    have := a.property
    have hb' := b.property
    have hy' := (squareLattice_adj_iff _ _).1 hy
    rw [mem_latticeBox] at this hb'
    rw [hf, hf, ← torusSite_inj hT hTp c hr (x := y) (y := b.val) (by rw [mem_latticeBox]; push_cast; omega)
      (by rw [mem_latticeBox]; push_cast; omega) hyb]
    exact hy

end Projection

/-- **Percolation of the wired measure.** Otherwise the uniform crossing estimate on the torus would
contradict exponential decay of the free two-point function. -/
theorem wired_origin_pos_of_decay (q : Set.Ici (1 : ℝ)) (μ₀ μ₁ : Measure LatticeConfiguration)
    (hμ₀ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 0 μ₀)
    (hμ₁ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 1 μ₁)
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hdecay : ∀ x : LatticeVertex, μ₀.real (CorrLength.connectionEvent (0, 0) x) ≤ C * Real.exp (-c * (|(x.1 : ℝ)| + |(x.2 : ℝ)|))) :
    0 < μ₁ (infiniteClusterAt 0) := by
  by_contra h0
  have hθ : torusRCBridgeParameters q = criticalParameters q := rfl
  have harm := tendsto_wired_arm (criticalParameters q) μ₁ hμ₁ (nonpos_iff_eq_zero.1 (not_lt.1 h0))
  let κ : ℝ := 1 / (1 + q.val ^ 2)
  have hκ : 0 < κ := by positivity
  set arm : ℕ → ℝ := fun r => _ with harmdef
  have main (n : ℕ) (hn' : Odd n) (r : ℕ) (hr : 2 * n ≤ r) :
      κ ≤ ((3 * n + 1) ^ 2 : ℕ) * (C * Real.exp (-c * n) + arm r) := by
    have hn := hn'.pos
    have hT : Even (4 * r + 6) := ⟨2 * r + 3, by ring⟩
    have h4 : 4 ≤ 4 * r + 6 := by omega
    have hTp : 0 < 4 * r + 6 := by omega
    refine (squareCrossing_probability hT hTp q hn').trans ?_
    rw [torusRCProbability_eq_fk_image hT hT h4 h4, hθ]
    set P := FK.measure (fullDiamondGraph hT hT) (criticalParameters q) (.free ∅)
    let I := Finset.Icc (0 : ℤ) (3 * n) ×ˢ Finset.Icc (0 : ℤ) (3 * n)
    let W (p : ℤ × ℤ) : Set (Configuration (fullDiamondGraph hT hT)) :=
      {A | ∃ (ha : Even (p.1 + 0)) (hb : Even (p.2 + n)), A ∈ connectivityEvent _
        (liftedFaceVertex hT hT hTp hTp ⟨(p.1, 0), ha⟩) (liftedFaceVertex hT hT hTp hTp ⟨(p.2, n), hb⟩)}
    have hsub : torusRCConfigurationEquiv hT hT h4 h4 '' squareCrossing hTp n ⊆ ⋃ p ∈ I, W p := by
      rintro _ ⟨A, ⟨i, j, h⟩, rfl⟩
      have hj := (conn_mem h).1
      obtain ⟨hi, hu, hv, h⟩ := h
      refine Set.mem_biUnion (x := (i, j)) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hi.1.1, ?_⟩,
        Finset.mem_Icc.2 ⟨hj.1, ?_⟩⟩)) ⟨hu, hv, ?_⟩
      · have := hi.1.2; dsimp only at this ⊢; omega
      · have := hj.2; dsimp only at this ⊢; omega
      · change (openGraph _ (torusRCConfigurationEquiv hT hT h4 h4 A)).Reachable _ _
        rw [← simpleConfiguration_eq_torusRCConfigurationEquiv, openGraph_simpleConfiguration]
        let φ : region hTp A (Set.Icc 0 (n : ℤ) ×ˢ Set.Icc 0 (n : ℤ)) →g diamondOpenGraph hT hT true A :=
          ⟨proj hT hTp, fun h => adj_proj hT hTp h.1 h.2.1⟩
        exact h.map φ
    have hW p (hp : p ∈ I) : P.real (W p) ≤ C * Real.exp (-c * n) + arm r := by
      have hpos : 0 ≤ C * Real.exp (-c * n) + arm r := by positivity
      by_cases h : Even (p.1 + 0) ∧ Even (p.2 + (n : ℤ))
      · obtain ⟨ha, hb⟩ := h
        obtain ⟨i, hi⟩ := ha
        obtain ⟨j, hj⟩ := hb
        have hp' := Finset.mem_product.1 hp
        have hp₁ := Finset.mem_Icc.1 hp'.1
        have hp₂ := Finset.mem_Icc.1 hp'.2
        let x : LatticeVertex := (j - i, n - (j - i))
        have hx : x ∈ latticeBox (0, 0) r := by
          rw [mem_latticeBox]
          dsimp only [x]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
        have := torus_connection_le hT hTp (criticalParameters q) μ₀ hμ₀ ⟨(p.1, 0), ⟨i, hi⟩⟩ (r := r) (by omega) x hx
        refine (measureReal_mono ?_).trans (this.trans (add_le_add ?_ le_rfl))
        · rintro A ⟨ha, hb, h⟩
          have e₁ : siteFrom ⟨(p.1, 0), ⟨i, hi⟩⟩ (0, 0) = ⟨(p.1, 0), ha⟩ := Subtype.ext (by simp [siteFrom])
          have e₂ : siteFrom ⟨(p.1, 0), ⟨i, hi⟩⟩ x = ⟨(p.2, n), hb⟩ :=
            Subtype.ext (Prod.ext (by dsimp only [siteFrom, x]; omega) (by dsimp only [siteFrom, x]; omega))
          rwa [torusSite, torusSite, e₁, e₂]
        · refine (hdecay x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
          have : (n : ℝ) ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := by
            refine le_trans ?_ (add_le_add (le_abs_self _) (le_abs_self _))
            simp [x]
          nlinarith
      · rw [show W p = ∅ from Set.eq_empty_of_forall_notMem fun A ⟨ha, hb, _⟩ => h ⟨ha, hb⟩]
        simpa using hpos
    refine (measureReal_mono hsub).trans ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hW).trans_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Int.card_Icc, sq]
    congr 2 <;> simp <;> omega
  have lim (n : ℕ) (hn : Odd n) : κ ≤ ((3 * n + 1) ^ 2 : ℕ) * (C * Real.exp (-c * n)) := by
    refine ge_of_tendsto ?_ ((eventually_ge_atTop (2 * n)).mono fun r => main n hn r)
    have := ((tendsto_const_nhds (x := C * Real.exp (-c * n))).add harm).const_mul (((3 * n + 1) ^ 2 : ℕ) : ℝ)
    rwa [add_zero] at this
  have hz : Tendsto (fun n : ℕ => ((3 * n + 1) ^ 2 : ℕ) * (C * Real.exp (-c * n))) atTop (𝓝 0) := by
    have hr : |Real.exp (-c)| < 1 := by rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have := (((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr).const_mul (9 * C)).add
      ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr).const_mul (6 * C))).add
      ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hr).const_mul C)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    rw [mul_comm (-c), Real.exp_nat_mul]
    push_cast
    ring
  exact hκ.not_ge (ge_of_tendsto' (hz.comp (tendsto_atTop_mono (f := id) (g := fun j => 2 * j + 1) (fun j => by
    simp only [id]; omega) tendsto_id)) fun j => lim _ ⟨j, rfl⟩)

end PottsDiscontinuity.Duality

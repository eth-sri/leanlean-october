module

public import PottsDiscontinuity.TorusRC.LowerEstimate

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusRC

open Filter Topology CorrLength FK MeasureTheory Torus
open scoped Classical

/-! # Logarithmic limits of block-product lower bounds -/

/-- The integer number of complete blocks has asymptotic density 1/d. -/
theorem tendsto_completeBlocks_div (d : ℕ) (hd : 0 < d) :
    Tendsto (fun M : ℕ => ((M/d:ℕ):ℝ)/M) atTop (𝓝 (1/d)) := by
  have hlim := ((tendsto_const_nhds (x := 1)).sub (tendsto_mod_div_atTop_nhds_zero_nat hd)).div_const d
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hsplit : ((M%d:ℕ):ℝ)+d*(M/d:ℕ) = M := by
    exact_mod_cast Nat.mod_add_div M d
  field_simp
  nlinarith

/-! # Actual connectivity under closed extension and embedded restriction -/

/-- Mapping a finite edge configuration retains exactly its open graph. -/
theorem openGraph_map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (A : Configuration G) :
    openGraph H (A.map f.mapEdgeSet) = (openGraph G A).map f.toEmbedding := by
  apply SimpleGraph.edgeSet_injective
  rw [openGraph_edgeSet,SimpleGraph.edgeSet_map,openGraph_edgeSet]
  simp [openEdges, Finset.coe_map, Set.image_image]

/-- The infinite-carrier finite-witness event under closed extension is
exactly connectivity by the sampled finite edge set. -/
theorem boxConfiguration_connection_iff (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (u v : BoxVertex c r) :
    boxConfiguration c r A ∈ connectionEvent u.val v.val ↔
      ActualConnected (boxGraph c r) A u v := by
  have hw : boxConfiguration c r A ∈ connectionEvent u.val v.val ↔
      ActualConnected squareLattice (A.map (boxEdgeEmbedding c r)) u.val v.val := by
    constructor
    · rintro ⟨F,hF,hopen⟩
      apply actualConnected_mono (fun e he => (boxConfiguration_open_iff c r A e).mp (hopen e he)) hF
    · intro h
      refine ⟨A.map (boxEdgeEmbedding c r),h,?_⟩
      intro e he
      exact (boxConfiguration_open_iff c r A e).mpr he
  rw [hw]
  change (openGraph FK.squareLattice (A.map (boxGraphEmbedding c r).mapEdgeSet)).Reachable
    ((boxGraphEmbedding c r).toEmbedding u) ((boxGraphEmbedding c r).toEmbedding v) ↔ _
  rw [openGraph_map_embedding,reachable_isolatedExtension_apply]
  rfl

/-- Connections in the exact embedded restriction remain actual connections
in the full sampled graph. No boundary identifications are used. -/
theorem actualConnected_embeddedRestriction {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : V ↪ W) (hGH : G.map f ≤ H)
    (A : Configuration H) (u v : V)
    (h : ActualConnected G (embeddedConfigurationRestriction G H f hGH A) u v) :
    ActualConnected H A (f u) (f v) := by
  let B := embeddedConfigurationRestriction G H f hGH A
  have he : ActualConnected H (embeddedConfigurationEmbedding G H f hGH B) (f u) (f v) := by
    change (openGraph H (subgraphConfigurationEmbedding hGH
      (isolatedExtensionConfigurationEquiv G f B))).Reachable _ _
    rw [openGraph_subgraphConfigurationEmbedding]
    exact (actualConnected_isolatedExtension G f B u v).mpr h
  exact actualConnected_mono
    (embeddedConfigurationEmbedding_restriction_subset G H f hGH A) he

section

/-! # Event expectations and lower semicontinuity of connection probabilities -/

/-- The finite event expectation is exactly the real measure of the event. -/
theorem torusRCFiberEventProbability_eq_measureReal {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (E : Set α) :
    torusRCFiberEventProbability p E = p.toMeasure.real E := by
  unfold torusRCFiberEventProbability FiniteProbability.expectation Measure.real
  rw [PMF.toMeasure_apply_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ E <;> simp [Set.indicator,ha]
  · intro a _
    by_cases ha : a ∈ E <;> simp [Set.indicator,ha,p.apply_ne_top]

attribute [local instance] configurationMeasurableSpace

local instance eventMeasureBoxEdges (c : LatticeVertex) (r : ℕ) :
    Fintype (boxGraph c r).edgeSet := Fintype.ofFinite _

/-- The finite induced-box connection event has the exact probability of the
finite-witness event under the closed-extended finite-box law. -/
theorem boxProbabilityMeasure_connection_eq (θ : Parameters) (c : LatticeVertex)
    (r : ℕ) (u v : BoxVertex c r) :
    (boxProbabilityMeasure θ c r).toMeasure.real (connectionEvent u.val v.val) =
      torusRCFiberEventProbability (law (boxGraph c r) θ (BoundaryCondition.free ∅))
        {A | ActualConnected (boxGraph c r) A u v} := by
  rw [torusRCFiberEventProbability_eq_measureReal]
  unfold Measure.real
  change (((law (boxGraph c r) θ (BoundaryCondition.free ∅)).map
    (boxConfiguration c r)).toMeasure (connectionEvent u.val v.val)).toReal = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top (connectionEvent_isMeasurableSet _ _)]
  congr 1
  congr 1
  ext A
  exact boxConfiguration_connection_iff ..

/-- Finite-witness connection is an open event in the edge product topology. -/
theorem connectionEvent_isOpen (u v : LatticeVertex) : IsOpen (connectionEvent u v) := by
  rw [connectionEvent_eq_iUnion_connectionApprox]
  exact isOpen_iUnion fun k => (connectionApprox_isClopen u v k).isOpen

/-- Weak convergence makes every strict lower bound on an open-event limit
probability hold eventually for the finite measures. -/
theorem open_probability_eventually_gt {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (μs : ℕ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω)
    (hweak : Tendsto μs atTop (𝓝 μ)) (E : Set Ω) (hE : IsOpen E)
    (t : ℝ) (ht : 0 ≤ t) (htμ : t < μ.toMeasure.real E) :
    ∀ᶠ k in atTop, t < (μs k).toMeasure.real E := by
  have h := eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_iff_lt_toReal ht (measure_ne_top _ _)).mpr htμ).trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hE))
  filter_upwards [h] with k hk
  exact (ENNReal.ofReal_lt_iff_lt_toReal ht (measure_ne_top _ _)).mp hk

end

section

/-! # Comparison of rotated-lattice image boxes with native lifted square boxes -/

/-- An image box of radius r lies in the native square of radius 2r. -/
theorem squareBox_mem_liftedBox (r R : ℕ) (hR : 2*r ≤ R)
    (v : BoxVertex (0,0) r) : inLiftedBox R rotatedLatticeOrigin (squareToRotatedVertex v.val) := by
  have hv := (mem_latticeBox (0,0) v.val r).mp v.property
  dsimp [inLiftedBox,rotatedLatticeOrigin,squareToRotatedVertex]; constructor <;> apply abs_le.mpr <;> constructor <;> omega

/-- The original square-lattice coordinates, embedded in the actual native
rotated square; this retains the induced graph and every sampled edge. -/
def squareBoxToLiftedBox (r R : ℕ) (hR : 2*r ≤ R) :
    BoxVertex (0,0) r ↪ LiftedBoxVertex rotatedLatticeOrigin R where
  toFun v := ⟨squareToRotatedVertex v.val,squareBox_mem_liftedBox r R hR v⟩
  inj' := by
    intro u v h
    apply Subtype.ext
    simpa [rotatedToSquare_squareToRotated] using congrArg (fun z : LiftedBoxVertex rotatedLatticeOrigin R =>
      rotatedToSquareVertex z.val) h

theorem squareBoxGraph_map_le_liftedBox (r R : ℕ) (hR : 2*r ≤ R) :
    (boxGraph (0,0) r).map (squareBoxToLiftedBox r R hR) ≤
      liftedBoxGraph rotatedLatticeOrigin R := by
  intro x y hxy
  rw [SimpleGraph.map_adj] at hxy
  obtain ⟨u,v,huv,rfl,rfl⟩ := hxy
  change rotatedLattice.Adj (squareToRotatedVertex u.val) (squareToRotatedVertex v.val)
  rw [rotatedLattice_adj_iff_square,rotatedToSquare_squareToRotated,rotatedToSquare_squareToRotated]
  exact huv

local instance squareBoxComparisonEdgeFintype (r : ℕ) : Fintype (boxGraph (0,0) r).edgeSet :=
  Fintype.ofFinite _

/-- Every finite square-box connection probability is dominated by the
native lifted-box free law once the image box fits. -/
theorem squareBox_connection_probability_le_native (θ : Parameters)
    (r R : ℕ) (hR : 2*r ≤ R) (u v : BoxVertex (0,0) r) :
    torusRCFiberEventProbability (law (boxGraph (0,0) r) θ (BoundaryCondition.free ∅))
      {A | ActualConnected (boxGraph (0,0) r) A u v} ≤
    liftedBoxFreeConnectionProbability θ rotatedLatticeOrigin R
      (squareToRotatedVertex u.val) (squareToRotatedVertex v.val) := by
  let G := boxGraph (0,0) r
  let H := liftedBoxGraph rotatedLatticeOrigin R
  let f := squareBoxToLiftedBox r R hR
  let hGH := squareBoxGraph_map_le_liftedBox r R hR
  let E := {A | ActualConnected G A u v}
  let F : Configuration G → ℝ := E.indicator (fun _ => 1)
  have hF : Monotone F := by
    intro A B hAB
    by_cases hA : A ∈ E
    · have hB : B ∈ E := actualConnected_mono hAB hA
      simp [F,hA,hB]
    · by_cases hB : B ∈ E <;> simp [F,hA,hB]
  have h := embedded_free_expectation_le G H f hGH θ ∅ ∅ F (by
    intro A
    by_cases hA : A ∈ E <;> simp [F,hA]) hF
  apply h.trans
  let : Fintype H.edgeSet := Fintype.ofFinite _
  apply FiniteProbability.expectation_mono
  intro A
  by_cases hA : embeddedConfigurationRestriction G H f hGH A ∈ E
  · have hconn := actualConnected_embeddedRestriction f hGH A u v hA
    have hevent : A ∈ liftedBoxFreeConnectionEvent rotatedLatticeOrigin R
        (squareToRotatedVertex u.val) (squareToRotatedVertex v.val) :=
      ⟨squareBox_mem_liftedBox r R hR u,squareBox_mem_liftedBox r R hR v,hconn⟩
    simp [F,Set.indicator,hA,hevent]
  · simp [F,Set.indicator_of_notMem hA]
    by_cases hB : A ∈ liftedBoxFreeConnectionEvent rotatedLatticeOrigin R
      (squareToRotatedVertex u.val) (squareToRotatedVertex v.val) <;>
      simp [Set.indicator,hB]

end

/-! # Cofinal native squares recover the exact rotated free connection probability -/

theorem rotatedDiagonalProbability_pos (θ : Parameters) (n : ℕ) :
    0 < (rotatedDiagonalConnectionProbability θ n:ℝ) := by
  rw [rotatedDiagonalConnectionProbability_eq]
  exact freeBoxLimit_connection_positive ..

/-- Every strict lower bound on the infinite-volume connection probability
`rotatedDiagonalConnectionProbability` (`CorrLength/RotatedFreeLimit.lean`)
holds eventually for the native square free-box probabilities. Only cofinal
domain inclusion and the proved free-box exhaustion theorem
`FK.freeBoxLimit_existsUnique` are used. -/
theorem liftedBoxFreeDiagonalProbability_eventually_gt (θ : Parameters) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t)
    (htp : t < rotatedDiagonalConnectionProbability θ n) :
    ∀ᶠ R in atTop, t < liftedBoxFreeConnectionProbability θ rotatedLatticeOrigin R
      rotatedLatticeOrigin (rotatedDiagonalSite n) := by
  have hevent := open_probability_eventually_gt _ (Classical.choose (freeBoxLimit_existsUnique θ))
    ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1 (fun _ => (0,0)) (fun r => r)
        origin_latticeBox_nested origin_latticeBox_exhaustive)
    (connectionEvent (0,0) (n,n)) (connectionEvent_isOpen _ _) t ht (by
      rw [rotatedDiagonalConnectionProbability_eq] at htp
      assumption)
  obtain ⟨r,hr,hrn⟩ := (hevent.and (eventually_ge_atTop n)).exists
  let u : BoxVertex (0,0) r := ⟨(0,0),center_mem_latticeBox _ _⟩
  let v : BoxVertex (0,0) r := ⟨(n,n),by
    simp [*, mem_latticeBox]⟩
  have hru : squareToRotatedVertex u.val = rotatedLatticeOrigin := rfl
  have hrv : squareToRotatedVertex v.val = rotatedDiagonalSite n := by
    ext <;> dsimp [squareToRotatedVertex,v,rotatedDiagonalSite] <;> ring
  filter_upwards [eventually_ge_atTop (2*r)] with R hR
  have hcomp := squareBox_connection_probability_le_native θ r R hR u v
  rw [hru,hrv,← boxProbabilityMeasure_connection_eq] at hcomp
  exact hr.trans_le hcomp

/-! # The width limit in the lower bound of Lemma 3.15 -/

/-- Source-compatible widths, divisible by eight. -/
def eightfoldPeriod (k : ℕ) : ℕ := 8*(k+1)

theorem eightfoldPeriod_even (k : ℕ) : Even (eightfoldPeriod k) :=
  ⟨4*(k+1),by dsimp [eightfoldPeriod]; omega⟩

theorem eightfoldPeriod_dvd (k : ℕ) : 8 ∣ eightfoldPeriod k := ⟨k+1,rfl⟩

end PottsDiscontinuity.TorusRC

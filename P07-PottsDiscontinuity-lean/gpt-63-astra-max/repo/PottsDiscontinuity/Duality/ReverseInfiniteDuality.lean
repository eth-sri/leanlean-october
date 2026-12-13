module

public import PottsDiscontinuity.Duality.FiniteClusterBoundary
public import PottsDiscontinuity.FK.LimitTranslation

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Namespaces/imports adapted to the shared FK library. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Probability statements use independent p and its true dual parameter. -/

namespace PottsDiscontinuity.FK

open MeasureTheory

/-- The literal counterclockwise quarter-turn `(x,y) ↦ (-y,x)`. -/
def latticeQuarterTurn (v : LatticeVertex) : LatticeVertex := (-v.2, v.1)

/-- The inverse quarter-turn `(x,y) ↦ (y,-x)`. -/
def latticeQuarterTurnInv (v : LatticeVertex) : LatticeVertex := (v.2, -v.1)

@[simp] theorem latticeQuarterTurnInv_quarterTurn (v : LatticeVertex) :
    latticeQuarterTurnInv (latticeQuarterTurn v) = v := by
  ext <;> simp [latticeQuarterTurn, latticeQuarterTurnInv]

@[simp] theorem latticeQuarterTurn_quarterTurnInv (v : LatticeVertex) :
    latticeQuarterTurn (latticeQuarterTurnInv v) = v := by
  ext <;> simp [latticeQuarterTurn, latticeQuarterTurnInv]

lemma squareLattice_adj_quarterTurn_iff (u v : LatticeVertex) :
    squareLattice.Adj (latticeQuarterTurn u) (latticeQuarterTurn v) ↔
      squareLattice.Adj u v := by
  simp [squareLattice_adj_iff, latticeQuarterTurn]
  omega

/-- The actual graph isomorphism for the literal quarter-turn. -/
def latticeQuarterTurnIso : squareLattice ≃g squareLattice where
  toFun := latticeQuarterTurn
  invFun := latticeQuarterTurnInv
  left_inv := latticeQuarterTurnInv_quarterTurn
  right_inv := latticeQuarterTurn_quarterTurnInv
  map_rel_iff' := by
    intro u v
    exact squareLattice_adj_quarterTurn_iff u v

lemma mem_latticeBox_quarterTurn_iff (c v : LatticeVertex) (r : ℕ) :
    latticeQuarterTurn v ∈ latticeBox (latticeQuarterTurn c) r ↔
      v ∈ latticeBox c r := by
  rw [mem_latticeBox, mem_latticeBox]
  simp [latticeQuarterTurn]
  omega

/-- A graph isomorphism preserving the lattice boxes induces the corresponding
finite induced-graph isomorphism. -/
def boxGraphIsoOfLatticeIso
    (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r)
    (c : LatticeVertex) (r : ℕ) : boxGraph c r ≃g boxGraph (e c) r where
  toEquiv :=
    { toFun := fun v => ⟨e v.1, (hbox c v.1 r).2 v.2⟩
      invFun := fun v => ⟨e.symm v.1, (hbox c (e.symm v.1) r).mp (by simp)⟩
      left_inv := by intro v; apply Subtype.ext; exact e.left_inv v.1
      right_inv := by intro v; apply Subtype.ext; exact e.right_inv v.1 }
  map_rel_iff' := by
    intro u v
    exact e.map_rel_iff'

/-- Push configurations on the whole lattice along the original-edge map of a
lattice graph isomorphism. -/
def latticeConfigurationIsoHomeomorph (e : squareLattice ≃g squareLattice) :
    LatticeConfiguration ≃ₜ LatticeConfiguration :=
  Homeomorph.piCongrLeft (Y := fun _ : squareLattice.edgeSet => Bool)
    (SimpleGraph.Iso.mapEdgeSet e)

@[simp] theorem latticeConfigurationIsoHomeomorph_apply
    (e : squareLattice ≃g squareLattice) (ω : LatticeConfiguration)
    (b : squareLattice.edgeSet) :
    latticeConfigurationIsoHomeomorph e ω b =
      ω (SimpleGraph.Iso.mapEdgeSet e.symm b) := by
  simp [latticeConfigurationIsoHomeomorph, Homeomorph.piCongrLeft,
    Equiv.piCongrLeft, SimpleGraph.Iso.mapEdgeSet,
    SimpleGraph.Hom.mapEdgeSet]

theorem latticeConfigurationIsoHomeomorph_measurable
    (e : squareLattice ≃g squareLattice) :
    Measurable (latticeConfigurationIsoHomeomorph e) :=
  (latticeConfigurationIsoHomeomorph e).continuous_toFun.measurable

lemma boxEdgeEmbedding_iso_commute
    (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r)
    (c : LatticeVertex) (r : ℕ) (b : (boxGraph c r).edgeSet) :
    boxEdgeEmbedding (e c) r
        (SimpleGraph.Iso.mapEdgeSet (boxGraphIsoOfLatticeIso e hbox c r) b) =
      SimpleGraph.Iso.mapEdgeSet e (boxEdgeEmbedding c r b) := by
  apply Subtype.ext
  simp [boxEdgeEmbedding, boxGraphEmbedding,
    SimpleGraph.Embedding.mapEdgeSet_apply, SimpleGraph.Iso.mapEdgeSet_apply,
    SimpleGraph.Hom.mapEdgeSet_coe, RelEmbedding.coe_toRelHom,
    RelIso.coe_toRelEmbedding]
  rw [Sym2.map_map, Sym2.map_map]
  rfl

lemma boxEmbeddedEdgeSet_iso_commute
    (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r)
    (c : LatticeVertex) (r : ℕ) (A : Configuration (boxGraph c r)) :
    (configurationIso (boxGraphIsoOfLatticeIso e hbox c r) A).map
      (boxEdgeEmbedding (e c) r) =
      (A.map (boxEdgeEmbedding c r)).map
        (SimpleGraph.Iso.mapEdgeSet e).toEmbedding := by
  change (A.map (configurationIsoEdgeEquiv (boxGraphIsoOfLatticeIso e hbox c r)).toEmbedding).map
      (boxEdgeEmbedding (e c) r) =
    _
  rw [Finset.map_map, Finset.map_map]
  have hEmb :
      (configurationIsoEdgeEquiv (boxGraphIsoOfLatticeIso e hbox c r)).toEmbedding.trans
          (boxEdgeEmbedding (e c) r) =
        (boxEdgeEmbedding c r).trans
          (SimpleGraph.Iso.mapEdgeSet e).toEmbedding := by
    apply Function.Embedding.ext
    exact boxEdgeEmbedding_iso_commute e hbox c r
  simp_all

theorem boxConfiguration_iso_commute
    (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r)
    (c : LatticeVertex) (r : ℕ) (A : Configuration (boxGraph c r)) :
    boxConfiguration (e c) r (configurationIso (boxGraphIsoOfLatticeIso e hbox c r) A) =
      latticeConfigurationIsoHomeomorph e (boxConfiguration c r A) := by
  funext b
  simp only [boxConfiguration, latticeConfigurationIsoHomeomorph_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [boxEmbeddedEdgeSet_iso_commute, Finset.mem_map_equiv]
  rfl

theorem boxLaw_iso_map
    (q : Parameters) (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r)
    (c : LatticeVertex) (r : ℕ) :
    PMF.map (latticeConfigurationIsoHomeomorph e).toEquiv (boxLaw q c r) =
      boxLaw q (e c) r := by
  rw [boxLaw, boxLaw, PMF.map_comp]
  have hcomp :
      (latticeConfigurationIsoHomeomorph e).toEquiv ∘ boxConfiguration c r =
        boxConfiguration (e c) r ∘ configurationIso (boxGraphIsoOfLatticeIso e hbox c r) := by
    funext A
    exact (boxConfiguration_iso_commute e hbox c r A).symm
  rw [hcomp, ← PMF.map_comp, law_configurationIso_map, boundaryConditionIso_free_empty]

theorem boxProbabilityMeasure_iso_map
    (q : Parameters) (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r)
    (c : LatticeVertex) (r : ℕ) :
    ProbabilityMeasure.map (boxProbabilityMeasure q c r)
      (latticeConfigurationIsoHomeomorph e) =
        boxProbabilityMeasure q (e c) r := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (latticeConfigurationIsoHomeomorph e) (boxLaw q c r).toMeasure =
    _
  rw [PMF.toMeasure_map _ _ (latticeConfigurationIsoHomeomorph_measurable e)]
  exact congrArg PMF.toMeasure (boxLaw_iso_map q e hbox c r)

end PottsDiscontinuity.FK

namespace PottsDiscontinuity.FK.Internal

open MeasureTheory Filter Topology

/-- A lattice graph isomorphism preserving centered box radii preserves the
unique weak limit of all nested exhaustive free-box laws. -/
theorem freeBoxLimit_latticeIso_invariant
    (q : Parameters) (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r) :
    ProbabilityMeasure.map
        (Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q))
        (latticeConfigurationIsoHomeomorph e) =
      Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q) := by
  let ν :=
    ProbabilityMeasure.map
      (Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q)) (latticeConfigurationIsoHomeomorph e)
  have hboxInvCenter (c v : LatticeVertex) (r : ℕ) :
      e v ∈ latticeBox c r ↔ v ∈ latticeBox (e.symm c) r := by
    simpa using hbox (e.symm c) v r
  have hνproperty :
      ∀ (c : ℕ → LatticeVertex) (r : ℕ → ℕ),
        (∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1))) →
        (∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) →
        Tendsto (fun n => boxProbabilityMeasure q (c n) (r n)) atTop (𝓝 ν) := by
    intro c r hnest hexhaust
    have hexhaustTransformed : ∀ v : LatticeVertex,
        ∃ n, v ∈ latticeBox (e.symm (c n)) (r n) := by
      intro v
      obtain ⟨n, hn⟩ := hexhaust (e v)
      refine ⟨n, ?_⟩
      exact (hboxInvCenter (c n) v (r n)).mp hn
    have hmap : Tendsto
        (fun n => ProbabilityMeasure.map
          (boxProbabilityMeasure q (e.symm (c n)) (r n))
          (latticeConfigurationIsoHomeomorph e)) atTop (𝓝 ν) :=
      ((ProbabilityMeasure.continuous_map
        (latticeConfigurationIsoHomeomorph e).continuous_toFun).continuousAt.tendsto).comp
          ((Classical.choose_spec (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q)).1 (fun n => e.symm (c n)) r (by
            grind) hexhaustTransformed)
    have hterms :
        (fun n => ProbabilityMeasure.map
          (boxProbabilityMeasure q (e.symm (c n)) (r n))
          (latticeConfigurationIsoHomeomorph e)) =
        (fun n => boxProbabilityMeasure q (c n) (r n)) := by
      funext n
      simpa using boxProbabilityMeasure_iso_map q e hbox (e.symm (c n)) (r n)
    rw [hterms] at hmap
    exact hmap
  have huniq :=
    (Classical.choose_spec (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q)).2 ν hνproperty
  assumption

end PottsDiscontinuity.FK.Internal

namespace PottsDiscontinuity.Duality

open MeasureTheory Filter Topology FK FK.Medial

/-! Positive association for actual, unbounded free connectivity events. -/

/-- Any frozen free box limit is the existing unique free weak limit. -/
lemma free_limit_eq_selected (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) :
    μ = (Classical.choose (freeBoxLimit_existsUnique θ)).toMeasure := by
  let ν := Classical.choose (freeBoxLimit_existsUnique θ)
  exact rc_limit_unique θ.toP θ.toQ 0 μ ν.toMeasure hμ
    (isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1
      (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested origin_latticeBox_exhaustive))

lemma free_clopen_positive_association (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (s t : Set LatticeConfiguration) (hs : IsClopen s) (ht : IsClopen t)
    (hsu : IsUpperSet s) (htu : IsUpperSet t) :
    μ s * μ t ≤ μ (s ∩ t) := by
  have := hμ.1
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (measure_ne_top μ s) (measure_ne_top μ t))
    (measure_ne_top μ (s ∩ t))).1
  rw [ENNReal.toReal_mul, free_limit_eq_selected θ μ hμ]
  exact Internal.freeBoxLimit_clopen_positive_association θ s t hs ht hsu htu

/-- FKG for whole-plane actual connection events, obtained by finite-path
approximation from the proved clopen FKG inequality. -/
theorem free_connection_positive_association
    (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (u v x y : LatticeVertex) :
    μ (connectionEvent u v) * μ (connectionEvent x y) ≤
      μ (connectionEvent u v ∩ connectionEvent x y) := by
  rw [measure_connectionEvent_eq_iSup, measure_connectionEvent_eq_iSup,
    ENNReal.iSup_mul]
  apply iSup_le
  intro S
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro T
  exact (free_clopen_positive_association θ μ hμ _ _
    (finiteConnectionUnion_isClopen u v S) (finiteConnectionUnion_isClopen x y T)
    (finiteConnectionUnion_isUpperSet u v S) (finiteConnectionUnion_isUpperSet x y T)).trans
    (measure_mono (Set.inter_subset_inter (by
      rw [connectionEvent_eq_iUnion]
      exact Set.subset_iUnion ..) (by
      rw [connectionEvent_eq_iUnion]
      exact Set.subset_iUnion ..)))

/-- Positive association and actual path concatenation give the two-point
supermultiplicativity inequality. -/
theorem free_connection_mul_le (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (u v w : LatticeVertex) :
    μ (connectionEvent u v) * μ (connectionEvent v w) ≤ μ (connectionEvent u w) := by
  refine (free_connection_positive_association θ μ hμ u v v w).trans (measure_mono ?_)
  intro ω hω
  exact hω.1.trans hω.2

/-- Every lattice graph symmetry preserving all centered boxes preserves the
actual free infinite-volume measure. -/
theorem free_limit_map_latticeIso
    (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r) :
    μ.map (latticeConfigurationIsoHomeomorph e) = μ := by
  rw [free_limit_eq_selected θ μ hμ]
  exact congrArg ProbabilityMeasure.toMeasure
    (Internal.freeBoxLimit_latticeIso_invariant θ e hbox)

end PottsDiscontinuity.Duality

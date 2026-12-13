module

public import PottsDiscontinuity.FK.BoxComparison
public import PottsDiscontinuity.FK.EmbeddedBoundaryUpper

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
The exterior extension is open and the finite boundary is wired. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
The finite laws use wired vertex boundaries and open exterior extension. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
The comparison is reversed for wired boundaries and open exterior extension.
The interior-closure and outer-boundary avoidance proofs are original. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
The all-open comparison is antitone for wired laws with open exterior extension. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Applied to the proved common wired-box limit and wired finite translation identity. -/

namespace PottsDiscontinuity.FK.Internal

open MeasureTheory Filter Topology

private theorem allOpen_mono_nnreal (q : Parameters) (a b : LatticeVertex)
    (r s : ℕ) (hab : latticeBox a r ⊆ latticeBox b s)
    (F : Finset squareLattice.edgeSet) :
    boxProbabilityMeasure q a r (LatticeConfiguration.allOpen F) ≤
      boxProbabilityMeasure q b s (LatticeConfiguration.allOpen F) := by
  simp_all [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, boxProbabilityMeasure_allOpen_mono, ENNReal.coe_le_coe.mp]

/-- The exact common weak limit of the original finite free FK laws along every
nested exhaustive sequence of lattice boxes. -/
theorem freeBoxLimit_existsUnique {q : Parameters} :
    ∃! μ : ProbabilityMeasure LatticeConfiguration,
      ∀ (c : ℕ → LatticeVertex) (r : ℕ → ℕ),
        (∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1))) →
        (∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) →
        Tendsto (fun n => boxProbabilityMeasure q (c n) (r n)) atTop (𝓝 μ) := by
  let originLaw :=
    boxProbabilityMeasure q (0, 0)
  have originMonotone : ∀ F : Finset squareLattice.edgeSet,
      Monotone (fun n => originLaw n (LatticeConfiguration.allOpen F)) := by
    intro F m n hmn
    exact allOpen_mono_nnreal q (0, 0) (0, 0) m n (latticeBox_mono (0, 0) hmn) F
  obtain ⟨μ, hμ, hμunique⟩ := probabilityMeasures_tendsto_of_monotone_allOpen originMonotone
  have hproperty :
      ∀ (c : ℕ → LatticeVertex) (r : ℕ → ℕ),
        (∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1))) →
        (∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) →
        Tendsto (fun n => boxProbabilityMeasure q (c n) (r n)) atTop (𝓝 μ) := by
    intro c r hnest hexhaust
    have arbitraryMonotone : ∀ F : Finset squareLattice.edgeSet,
        Monotone (fun n => boxProbabilityMeasure q (c n) (r n)
          (LatticeConfiguration.allOpen F)) := by
      intro F m n hmn
      exact allOpen_mono_nnreal q (c m) (c n) (r m) (r n) (latticeBox_subset_of_nested hnest hmn) F
    obtain ⟨ν, hν, hνunique⟩ :=
      probabilityMeasures_tendsto_of_monotone_allOpen arbitraryMonotone
    have hμF (F : Finset squareLattice.edgeSet) :=
      LatticeConfiguration.tendsto_allOpen_of_weak hμ F
    have hνF (F : Finset squareLattice.edgeSet) :=
      LatticeConfiguration.tendsto_allOpen_of_weak hν F
    have hνleμ (F : Finset squareLattice.edgeSet) :
        ν (LatticeConfiguration.allOpen F) ≤ μ (LatticeConfiguration.allOpen F) := by
      have hfixed (j : ℕ) :
          boxProbabilityMeasure q (c j) (r j) (LatticeConfiguration.allOpen F) ≤
            μ (LatticeConfiguration.allOpen F) := by
        obtain ⟨N, hN⟩ := latticeBox_subset_eventually_of_nested_exhaustive
          origin_latticeBox_nested origin_latticeBox_exhaustive (c j) (r j)
        apply le_of_tendsto_of_tendsto tendsto_const_nhds (hμF F)
        exact eventually_atTop.2 ⟨N, fun n hn =>
          allOpen_mono_nnreal q (c j) (0, 0) (r j) n (hN n hn) F⟩
      exact le_of_tendsto' (hνF F) hfixed
    have hμleν (F : Finset squareLattice.edgeSet) :
        μ (LatticeConfiguration.allOpen F) ≤ ν (LatticeConfiguration.allOpen F) := by
      have hfixed (j : ℕ) :
          originLaw j (LatticeConfiguration.allOpen F) ≤ ν (LatticeConfiguration.allOpen F) := by
        obtain ⟨N, hN⟩ := latticeBox_subset_eventually_of_nested_exhaustive
          hnest hexhaust (0, 0) j
        apply le_of_tendsto_of_tendsto tendsto_const_nhds (hνF F)
        exact eventually_atTop.2 ⟨N, fun n hn =>
          allOpen_mono_nnreal q (0, 0) (c n) j (r n) (hN n hn) F⟩
      exact le_of_tendsto' (hμF F) hfixed
    have hμν : μ = ν := by
      apply LatticeConfiguration.probabilityMeasure_eq_of_allOpen
      intro F
      exact le_antisymm (hμleν F) (hνleμ F)
    rw [hμν]
    exact hν
  refine ⟨μ, hproperty, ?_⟩
  intro ν hν
  exact tendsto_nhds_unique (hν (fun _ => (0, 0)) (fun n => n)
    origin_latticeBox_nested origin_latticeBox_exhaustive) hμ

end PottsDiscontinuity.FK.Internal

namespace PottsDiscontinuity.FK

open MeasureTheory Filter Topology

theorem freeBoxLimit_existsUnique (q : Parameters) :
    ∃! μ : ProbabilityMeasure LatticeConfiguration,
      ∀ (c : ℕ → LatticeVertex) (r : ℕ → ℕ),
        (∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1))) →
        (∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) →
        Tendsto (fun n => boxProbabilityMeasure q (c n) (r n)) atTop (𝓝 μ) :=
PottsDiscontinuity.FK.Internal.freeBoxLimit_existsUnique

end PottsDiscontinuity.FK

namespace PottsDiscontinuity.FK.Internal

open MeasureTheory Filter Topology
open scoped Classical

/-- The unique source-defined free-box weak limit is invariant under every
integer translation of the original lattice configuration. -/
theorem freeBoxLimit_translation_invariant (q : Parameters) (a : LatticeVertex) :
    ProbabilityMeasure.map
        (Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q))
        (latticeConfigurationTranslate a) =
      Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q) := by
  let μ := Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q)
  have hproperty := (Classical.choose_spec (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q)).1
  have hshift : Tendsto (boxProbabilityMeasure q a) atTop (𝓝 μ) := by
    apply hproperty (fun _ => a)
    · simp [latticeBox_mono]
    · intro v
      obtain ⟨n, hn⟩ := origin_latticeBox_exhaustive (latticeTranslate (-a) v)
      refine ⟨n, ?_⟩
      simpa [latticeTranslate] using
        (mem_latticeBox_translate_iff a (0, 0) (latticeTranslate (-a) v) n).mpr hn
  have hmap : Tendsto
      (fun n => ProbabilityMeasure.map (boxProbabilityMeasure q (0, 0) n)
        (latticeConfigurationTranslate a)) atTop
      (𝓝 (ProbabilityMeasure.map μ (latticeConfigurationTranslate a))) :=
    ((ProbabilityMeasure.continuous_map
      (latticeConfigurationTranslationHomeomorph a).continuous_toFun).continuousAt.tendsto).comp
      (hproperty (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested origin_latticeBox_exhaustive)
  have hterms :
      (fun n => ProbabilityMeasure.map (boxProbabilityMeasure q (0, 0) n)
        (latticeConfigurationTranslate a)) =
      boxProbabilityMeasure q a := by
    funext n
    simpa [latticeTranslate] using boxProbabilityMeasure_translation_map q a (0, 0) n
  rw [hterms] at hmap
  have hEq := tendsto_nhds_unique hmap hshift
  assumption

section

attribute [local instance] configurationMeasurableSpace

theorem boxConfiguration_mono (c : LatticeVertex) (r : ℕ)
    {A B : Configuration (boxGraph c r)} (hAB : A ≤ B) :
    boxConfiguration c r A ≤ boxConfiguration c r B := by
  intro e
  by_cases hA : e ∈ A.map (boxEdgeEmbedding c r)
  · simp [boxConfiguration, hA, (Finset.map_subset_map.2 hAB) hA]
  · simp [boxConfiguration, hA]

private theorem boxProbabilityMeasure_apply_preimage (q : Parameters)
    (c : LatticeVertex) (r : ℕ) (s : Set LatticeConfiguration)
    (hs : MeasurableSet s) :
    (boxProbabilityMeasure q c r : Measure LatticeConfiguration) s =
      measure (boxGraph c r) q (BoundaryCondition.free ∅)
        {A | boxConfiguration c r A ∈ s} := by
  change ((law (boxGraph c r) q (BoundaryCondition.free ∅)).map
    (boxConfiguration c r)).toMeasure s = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top hs]
  rfl

private theorem boxProbabilityMeasure_finite_positive_association
    (q : Parameters) (c : LatticeVertex) (r : ℕ)
    (s t : Set LatticeConfiguration) (hsUpper : IsUpperSet s)
    (htUpper : IsUpperSet t) (hsMeas : MeasurableSet s) (htMeas : MeasurableSet t) :
    (boxProbabilityMeasure q c r : Measure LatticeConfiguration).real s *
      (boxProbabilityMeasure q c r : Measure LatticeConfiguration).real t ≤
        (boxProbabilityMeasure q c r : Measure LatticeConfiguration).real (s ∩ t) := by
  have h := measure_positive_association q (BoundaryCondition.free ∅) ({A | boxConfiguration c r A ∈ s}) ({A | boxConfiguration c r A ∈ t}) (by
    intro A B hAB hA
    exact hsUpper (boxConfiguration_mono c r hAB) hA) (by
    intro A B hAB hA
    exact htUpper (boxConfiguration_mono c r hAB) hA)
  rw [Measure.real_def, Measure.real_def, Measure.real_def,
    boxProbabilityMeasure_apply_preimage q c r s hsMeas, boxProbabilityMeasure_apply_preimage q c r t htMeas, boxProbabilityMeasure_apply_preimage q c r (s ∩ t) (hsMeas.inter htMeas)]
  assumption

/-- Positive association under the unique free-box law for any two increasing clopen events of the original lattice configuration space. -/
theorem freeBoxLimit_clopen_positive_association (q : Parameters)
    (s t : Set LatticeConfiguration) (hsClopen : IsClopen s)
    (htClopen : IsClopen t) (hsUpper : IsUpperSet s) (htUpper : IsUpperSet t) :
    (Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q) s : ℝ) *
      Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q) t ≤
        Classical.choose (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q) (s ∩ t) := by
  have hweak :=
    (Classical.choose_spec (PottsDiscontinuity.FK.freeBoxLimit_existsUnique q)).1
      (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested origin_latticeBox_exhaustive
  have hfinite (n : ℕ) :
      (boxProbabilityMeasure q (0, 0) n) s *
        (boxProbabilityMeasure q (0, 0) n) t ≤
          (boxProbabilityMeasure q (0, 0) n) (s ∩ t) := by
    have h := boxProbabilityMeasure_finite_positive_association q (0, 0) n s t
      hsUpper htUpper hsClopen.2.measurableSet htClopen.2.measurableSet
    assumption
  have hlimit := le_of_tendsto_of_tendsto' ((NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak hsClopen)).mul (NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak htClopen))) (NNReal.continuous_coe.continuousAt.tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak
        (hsClopen.inter htClopen))) hfinite
  assumption

end

end PottsDiscontinuity.FK.Internal

namespace PottsDiscontinuity.FK

open MeasureTheory Filter Topology
open scoped Classical

section

/-! Wired finite-box FK laws on the common whole-lattice carrier. -/

/-- The frozen vertex boundary, on the vertex carrier of a translated box. -/
def boxVertexBoundary (c : LatticeVertex) (r : ℕ) : Set (BoxVertex c r) :=
  {x | x.val ∈ vertexBoundary (latticeBox c r)}

/-- Extend an actual box configuration by open edges outside the box. -/
def wiredBoxConfiguration (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) : LatticeConfiguration := 
  fun e => decide (∀ f, boxEdgeEmbedding c r f = e → f ∈ A)

theorem wiredBoxConfiguration_open_iff (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (e : squareLattice.edgeSet) :
    wiredBoxConfiguration c r A e = true ↔
      ∀ f, boxEdgeEmbedding c r f = e → f ∈ A := by
  rw [wiredBoxConfiguration, decide_eq_true_eq]

/-- Open extension preserves every edge state sampled in the finite graph. -/
@[simp] theorem wiredBoxConfiguration_at (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (e : (boxGraph c r).edgeSet) :
    wiredBoxConfiguration c r A (boxEdgeEmbedding c r e) = decide (e ∈ A) := by
  have h : (∀ f, boxEdgeEmbedding c r f = boxEdgeEmbedding c r e → f ∈ A) ↔ e ∈ A := by
    constructor
    · exact fun h => h e rfl
    · intro he f hf
      exact (boxEdgeEmbedding c r).injective hf ▸ he
  simp [wiredBoxConfiguration, h]

theorem wiredBoxConfiguration_outside (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (e : squareLattice.edgeSet)
    (he : e ∉ Set.range (boxEdgeEmbedding c r)) :
    wiredBoxConfiguration c r A e = true := by
  rw [wiredBoxConfiguration_open_iff]
  tauto

/-- The exact finite wired law, followed by the open exterior extension. -/
def wiredBoxLaw (θ : Parameters) (c : LatticeVertex) (r : ℕ) : PMF LatticeConfiguration :=
  (law (boxGraph c r) θ (BoundaryCondition.wired (boxVertexBoundary c r))).map
    (wiredBoxConfiguration c r)

/-- The wired box law as a probability measure on the natural product space. -/
def wiredBoxProbabilityMeasure (θ : Parameters) (c : LatticeVertex) (r : ℕ) :
    ProbabilityMeasure LatticeConfiguration :=
  ⟨(wiredBoxLaw θ c r).toMeasure, PMF.toMeasure.isProbabilityMeasure _⟩

/-- The finite event seen by an all-open cylinder under open extension. -/
def wiredBoxCylinderEvent (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) : Set (Configuration (boxGraph c r)) :=
  {A | ∀ e ∈ F, ∀ f, boxEdgeEmbedding c r f = e → f ∈ A}

theorem wiredBoxCylinderEvent_upper (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) : IsUpperSet (wiredBoxCylinderEvent c r F) := by
  intro A B hAB hA e he f hf
  solve_by_elim

theorem wiredBoxConfiguration_mem_allOpen (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (F : Finset squareLattice.edgeSet) :
    wiredBoxConfiguration c r A ∈ LatticeConfiguration.allOpen F ↔
      A ∈ wiredBoxCylinderEvent c r F := by
  simp [LatticeConfiguration.allOpen, wiredBoxCylinderEvent, Set.mem_ofPred_eq,
    wiredBoxConfiguration_open_iff]

attribute [local instance] configurationMeasurableSpace

/-- A common-carrier all-open probability is exactly the finite wired event probability. -/
theorem wiredBoxProbabilityMeasure_allOpen (θ : Parameters) (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) :
    (wiredBoxProbabilityMeasure θ c r : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F) =
      measure (boxGraph c r) θ (BoundaryCondition.wired (boxVertexBoundary c r))
        (wiredBoxCylinderEvent c r F) := by
  change ((law (boxGraph c r) θ (BoundaryCondition.wired (boxVertexBoundary c r))).map
    (wiredBoxConfiguration c r)).toMeasure _ = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top
    (LatticeConfiguration.allOpen_isClopen F).isOpen.measurableSet]
  congr 1
  ext A
  exact wiredBoxConfiguration_mem_allOpen ..

end

/-- Translation preserves the frozen vertex boundary of every lattice box. -/
theorem mem_vertexBoundary_latticeBox_translate_iff (a c v : LatticeVertex) (r : ℕ) :
    latticeTranslate a v ∈ vertexBoundary (latticeBox (latticeTranslate a c) r) ↔
      v ∈ vertexBoundary (latticeBox c r) := by
  simp only [vertexBoundary, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv, w, hadj, hw⟩
    have hcancel : latticeTranslate a (latticeTranslate (-a) w) = w :=
      (latticeTranslationIso a).apply_symm_apply w
    refine ⟨(mem_latticeBox_translate_iff a c v r).mp hv,
      latticeTranslate (-a) w, ?_, ?_⟩
    · apply (squareLattice_adj_translate_iff a v (latticeTranslate (-a) w)).mp
      simp_all
    · intro hm
      apply hw
      simpa [hcancel] using (mem_latticeBox_translate_iff a c (latticeTranslate (-a) w) r).mpr hm
  · rintro ⟨hv, w, hadj, hw⟩
    refine ⟨(mem_latticeBox_translate_iff a c v r).mpr hv,
      latticeTranslate a w, (squareLattice_adj_translate_iff a v w).mpr hadj, ?_⟩
    exact fun hm => hw ((mem_latticeBox_translate_iff a c w r).mp hm)

/-- Transporting a wired box boundary gives the translated wired partition. -/
theorem boundaryConditionIso_wired_box_partition (a c : LatticeVertex) (r : ℕ) :
    (boundaryConditionIso (boxVertexTranslationIso a c r)
      (BoundaryCondition.wired (boxVertexBoundary c r))).partition =
        (BoundaryCondition.wired (boxVertexBoundary (latticeTranslate a c) r)).partition := by
  let e := boxVertexTranslationIso a c r
  have hmem (u : BoxVertex (latticeTranslate a c) r) :
      e.symm u ∈ boxVertexBoundary c r ↔
        u ∈ boxVertexBoundary (latticeTranslate a c) r := by
    change _ ↔
      u.val ∈ vertexBoundary (latticeBox (latticeTranslate a c) r)
    have hcancel : latticeTranslate a (latticeTranslate (-a) u.val) = u.val :=
      (latticeTranslationIso a).apply_symm_apply u.val
    exact ((mem_vertexBoundary_latticeBox_translate_iff a c
      (latticeTranslate (-a) u.val) r).trans Iff.rfl).symm.trans (by simp_all)
  apply Setoid.ext
  intro u v
  exact or_congr e.symm.injective.eq_iff (and_congr (hmem u) (hmem v))

/-- Open extension commutes with the actual lattice-edge translation. -/
theorem wiredBoxConfiguration_translation_commute (a c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) :
    wiredBoxConfiguration (latticeTranslate a c) r
        (configurationIso (boxVertexTranslationIso a c r) A) =
      latticeConfigurationTranslate a (wiredBoxConfiguration c r A) := by
  let E := SimpleGraph.Iso.mapEdgeSet (latticeTranslationIso a)
  let I := SimpleGraph.Iso.mapEdgeSet (boxVertexTranslationIso a c r)
  funext e
  obtain ⟨e, rfl⟩ := E.surjective e
  have htranslate (ω : LatticeConfiguration) :
      latticeConfigurationTranslate a ω (E e) = ω e := Homeomorph.piCongrLeft_apply_apply ..
  rw [htranslate]
  apply Bool.eq_iff_iff.mpr
  rw [wiredBoxConfiguration_open_iff, wiredBoxConfiguration_open_iff]
  constructor
  · intro h f hf
    have hm := h (I f) (by
      rw [boxEdgeEmbedding_translation, hf])
    change I f ∈ A.map I.toEmbedding at hm
    rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hm
  · intro h f hf
    obtain ⟨g, rfl⟩ := I.surjective f
    have hm := h g (by
      apply E.injective
      exact (boxEdgeEmbedding_translation a c r g).symm.trans hf)
    change I g ∈ A.map I.toEmbedding
    rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply]

private theorem pmf_map_commute {α β γ δ : Type*}
    (μ : PMF α) (ν : PMF β) (f : α → γ) (g : β → δ)
    (e : α → β) (T : γ → δ) (he : μ.map e = ν)
    (hcomm : ∀ x, g (e x) = T (f x)) :
    (μ.map f).map T = ν.map g := by
  rw [← he, PMF.map_comp, PMF.map_comp]
  aesop

/-- The finite wired PMF translates to the box with translated center. -/
theorem wiredBoxLaw_translation_map (θ : Parameters) (a c : LatticeVertex) (r : ℕ) :
    PMF.map (latticeConfigurationTranslate a) (wiredBoxLaw θ c r) =
      wiredBoxLaw θ (latticeTranslate a c) r := pmf_map_commute
    (law (boxGraph c r) θ (BoundaryCondition.wired (boxVertexBoundary c r)))
    (law (boxGraph (latticeTranslate a c) r) θ
      (BoundaryCondition.wired (boxVertexBoundary (latticeTranslate a c) r)))
    (wiredBoxConfiguration c r) (wiredBoxConfiguration (latticeTranslate a c) r)
    (configurationIso (boxVertexTranslationIso a c r)) (latticeConfigurationTranslate a)
    ((law_configurationIso_map θ (boxVertexTranslationIso a c r)
      (BoundaryCondition.wired (boxVertexBoundary c r))).trans
        (law_eq_of_boundary_partition_eq θ _ _
          (boundaryConditionIso_wired_box_partition a c r)))
    (wiredBoxConfiguration_translation_commute a c r)

/-- Translation of the finite wired law as a probability measure. -/
theorem wiredBoxProbabilityMeasure_translation_map (θ : Parameters)
    (a c : LatticeVertex) (r : ℕ) :
    ProbabilityMeasure.map (wiredBoxProbabilityMeasure θ c r)
        (latticeConfigurationTranslate a) =
      wiredBoxProbabilityMeasure θ (latticeTranslate a c) r := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (latticeConfigurationTranslate a) (wiredBoxLaw θ c r).toMeasure =
    _
  rw [PMF.toMeasure_map _ _ (latticeConfigurationTranslate_measurable a)]
  exact congrArg PMF.toMeasure (wiredBoxLaw_translation_map θ a c r)

/-! Wired box laws decrease on increasing cylinder events as the domain grows. -/

private theorem boxInterior_neighbor_closed {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s)
    {x : BoxVertex c r} (hx : x ∉ boxVertexBoundary c r)
    {y : BoxVertex d s} (hxy : (boxGraph d s).Adj (boxVertexEmbedding hbox x) y) :
    ∃ z : BoxVertex c r, boxVertexEmbedding hbox z = y ∧ (boxGraph c r).Adj x z := ⟨⟨y.val, by
    by_contra hn
    apply hx
    exact ⟨x.property, y.val, hxy, hn⟩⟩, Subtype.ext rfl, hxy⟩

private theorem boxInterior_avoids_outerBoundary {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s)
    {x : BoxVertex c r} (hx : x ∉ boxVertexBoundary c r) :
    boxVertexEmbedding hbox x ∉
      (BoundaryCondition.wired (boxVertexBoundary d s)).boundary := by
  rintro ⟨_, y, hxy, hy⟩
  apply hx
  exact ⟨x.property, y, hxy, fun hys => hy (hbox hys)⟩

private theorem wiredBoxEdgeEmbedding_compatible {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s)
    (hGH : (boxGraph c r).map (boxVertexEmbedding hbox) ≤ boxGraph d s)
    (e : (boxGraph c r).edgeSet) :
    boxEdgeEmbedding d s (embeddedEdgeEmbedding (boxGraph c r) (boxGraph d s)
      (boxVertexEmbedding hbox) hGH e) = boxEdgeEmbedding c r e := by
  apply Subtype.ext
  change Sym2.map (fun v : BoxVertex d s => v.val)
      (Sym2.map (boxVertexEmbedding hbox) e.val) =
    _
  rw [Sym2.map_map]
  rfl

private theorem wiredBoxCylinderEvent_restrict_of_large
    {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s)
    (hGH : (boxGraph c r).map (boxVertexEmbedding hbox) ≤ boxGraph d s)
    (F : Finset squareLattice.edgeSet) (A : Configuration (boxGraph d s))
    (hA : A ∈ wiredBoxCylinderEvent d s F) :
    embeddedConfigurationRestriction (boxGraph c r) (boxGraph d s)
      (boxVertexEmbedding hbox) hGH A ∈ wiredBoxCylinderEvent c r F := by
  intro e he f hf
  rw [mem_embeddedConfigurationRestriction]
  exact hA e he
    (embeddedEdgeEmbedding (boxGraph c r) (boxGraph d s) (boxVertexEmbedding hbox) hGH f)
    ((wiredBoxEdgeEmbedding_compatible hbox hGH f).trans hf)

/-- Wired all-open cylinder probabilities decrease under box containment.
Open exterior extension makes this valid even before the cylinder lies inside
the smaller finite volume. -/
theorem wiredBoxProbabilityMeasure_allOpen_antitone (θ : Parameters)
    (c d : LatticeVertex) (r s : ℕ)
    (hbox : latticeBox c r ⊆ latticeBox d s) (F : Finset squareLattice.edgeSet) :
    (wiredBoxProbabilityMeasure θ d s : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F) ≤
      (wiredBoxProbabilityMeasure θ c r : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F) := by
  let f := boxVertexEmbedding hbox
  have hGH := boxGraph_map_boxVertexEmbedding hbox
  rw [wiredBoxProbabilityMeasure_allOpen, wiredBoxProbabilityMeasure_allOpen]
  simpa using (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
    (wiredBoxCylinderEvent_restrict_of_large hbox hGH F))).trans
    (embeddedConfigurationRestriction_preimage_measure_le_wired_of_closedInterior
      f hGH θ (BoundaryCondition.wired (boxVertexBoundary d s)) (boxVertexBoundary c r)
      (fun _ hx _ => boxInterior_neighbor_closed hbox hx)
      (fun _ => boxInterior_avoids_outerBoundary hbox)
      (wiredBoxCylinderEvent c r F) (wiredBoxCylinderEvent_upper c r F))

/-! A common weak limit of wired FK laws along every nested exhaustive box sequence. -/

private theorem wiredAllOpen_antitone_nnreal (θ : Parameters)
    (c d : LatticeVertex) (r s : ℕ)
    (hbox : latticeBox c r ⊆ latticeBox d s) (F : Finset squareLattice.edgeSet) :
    wiredBoxProbabilityMeasure θ d s (LatticeConfiguration.allOpen F) ≤
      wiredBoxProbabilityMeasure θ c r (LatticeConfiguration.allOpen F) := by
  simp_all [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, wiredBoxProbabilityMeasure_allOpen_antitone, ENNReal.coe_le_coe.mp]

/-- The wired finite-volume laws have a unique common weak limit along every
nested exhaustive sequence of translated square boxes. -/
theorem wiredBoxLimit_existsUnique (θ : Parameters) :
    ∃! μ : ProbabilityMeasure LatticeConfiguration,
      ∀ (c : ℕ → LatticeVertex) (r : ℕ → ℕ),
        (∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1))) →
        (∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) →
        Tendsto (fun n => wiredBoxProbabilityMeasure θ (c n) (r n)) atTop (𝓝 μ) := by
  let originLaw :=
    wiredBoxProbabilityMeasure θ (0, 0)
  have originAntitone : ∀ F : Finset squareLattice.edgeSet,
      Antitone (fun n => originLaw n (LatticeConfiguration.allOpen F)) := by
    intro F m n hmn
    exact wiredAllOpen_antitone_nnreal θ (0, 0) (0, 0) m n
      (latticeBox_mono (0, 0) hmn) F
  obtain ⟨μ, hμ, _⟩ := probabilityMeasures_tendsto_of_antitone_allOpen originAntitone
  have hproperty :
      ∀ (c : ℕ → LatticeVertex) (r : ℕ → ℕ),
        (∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1))) →
        (∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) →
        Tendsto (fun n => wiredBoxProbabilityMeasure θ (c n) (r n)) atTop (𝓝 μ) := by
    intro c r hnest hexhaust
    have arbitraryAntitone : ∀ F : Finset squareLattice.edgeSet,
        Antitone (fun n => wiredBoxProbabilityMeasure θ (c n) (r n)
          (LatticeConfiguration.allOpen F)) := by
      intro F m n hmn
      exact wiredAllOpen_antitone_nnreal θ (c m) (c n) (r m) (r n)
        (latticeBox_subset_of_nested hnest hmn) F
    obtain ⟨ν, hν, _⟩ := probabilityMeasures_tendsto_of_antitone_allOpen arbitraryAntitone
    have hμF (F : Finset squareLattice.edgeSet) :=
      LatticeConfiguration.tendsto_allOpen_of_weak hμ F
    have hνF (F : Finset squareLattice.edgeSet) :=
      LatticeConfiguration.tendsto_allOpen_of_weak hν F
    have hμleν (F : Finset squareLattice.edgeSet) :
        μ (LatticeConfiguration.allOpen F) ≤ ν (LatticeConfiguration.allOpen F) := by
      have hfixed (j : ℕ) :
          μ (LatticeConfiguration.allOpen F) ≤
            wiredBoxProbabilityMeasure θ (c j) (r j) (LatticeConfiguration.allOpen F) := by
        obtain ⟨N, hN⟩ := latticeBox_subset_eventually_of_nested_exhaustive
          origin_latticeBox_nested origin_latticeBox_exhaustive (c j) (r j)
        apply le_of_tendsto_of_tendsto (hμF F) tendsto_const_nhds
        exact eventually_atTop.2 ⟨N, fun n hn =>
          wiredAllOpen_antitone_nnreal θ (c j) (0, 0) (r j) n (hN n hn) F⟩
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (hνF F)
        (Eventually.of_forall hfixed)
    have hνleμ (F : Finset squareLattice.edgeSet) :
        ν (LatticeConfiguration.allOpen F) ≤ μ (LatticeConfiguration.allOpen F) := by
      have hfixed (j : ℕ) :
          ν (LatticeConfiguration.allOpen F) ≤ originLaw j (LatticeConfiguration.allOpen F) := by
        obtain ⟨N, hN⟩ := latticeBox_subset_eventually_of_nested_exhaustive
          hnest hexhaust (0, 0) j
        apply le_of_tendsto_of_tendsto (hνF F) tendsto_const_nhds
        exact eventually_atTop.2 ⟨N, fun n hn =>
          wiredAllOpen_antitone_nnreal θ (0, 0) (c n) j (r n) (hN n hn) F⟩
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (hμF F)
        (Eventually.of_forall hfixed)
    have hμν : μ = ν := by
      apply LatticeConfiguration.probabilityMeasure_eq_of_allOpen
      intro F
      exact le_antisymm (hμleν F) (hνleμ F)
    rw [hμν]
    exact hν
  refine ⟨μ, hproperty, ?_⟩
  intro ν hν
  exact tendsto_nhds_unique (hν (fun _ => (0, 0)) (fun n => n)
    origin_latticeBox_nested origin_latticeBox_exhaustive) hμ

/-- In particular, the canonical wired boxes converge weakly to a probability measure. -/
theorem wiredBoxProbabilityMeasure_exists_limit (θ : Parameters) :
    ∃ μ : ProbabilityMeasure LatticeConfiguration,
      Tendsto (wiredBoxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ) := by
  obtain ⟨μ, hμ, _⟩ := wiredBoxLimit_existsUnique θ
  exact ⟨μ, hμ (fun _ => (0, 0)) (fun n => n)
    origin_latticeBox_nested origin_latticeBox_exhaustive⟩

/-- The unique source-defined wired-box weak limit is invariant under every
integer translation of the original lattice configuration. -/
theorem wiredBoxLimit_translation_invariant (q : Parameters) (a : LatticeVertex) :
    ProbabilityMeasure.map
        (Classical.choose (PottsDiscontinuity.FK.wiredBoxLimit_existsUnique q))
        (latticeConfigurationTranslate a) =
      Classical.choose (PottsDiscontinuity.FK.wiredBoxLimit_existsUnique q) := by
  let μ := Classical.choose (PottsDiscontinuity.FK.wiredBoxLimit_existsUnique q)
  have hproperty := (Classical.choose_spec (PottsDiscontinuity.FK.wiredBoxLimit_existsUnique q)).1
  have hshift : Tendsto (wiredBoxProbabilityMeasure q a) atTop (𝓝 μ) := by
    apply hproperty (fun _ => a)
    · simp [latticeBox_mono]
    · intro v
      obtain ⟨n, hn⟩ := origin_latticeBox_exhaustive (latticeTranslate (-a) v)
      refine ⟨n, ?_⟩
      simpa [latticeTranslate] using
        (mem_latticeBox_translate_iff a (0, 0) (latticeTranslate (-a) v) n).mpr hn
  have hmap : Tendsto
      (fun n => ProbabilityMeasure.map (wiredBoxProbabilityMeasure q (0, 0) n)
        (latticeConfigurationTranslate a)) atTop
      (𝓝 (ProbabilityMeasure.map μ (latticeConfigurationTranslate a))) :=
    ((ProbabilityMeasure.continuous_map
      (latticeConfigurationTranslationHomeomorph a).continuous_toFun).continuousAt.tendsto).comp
      (hproperty (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested origin_latticeBox_exhaustive)
  have hterms :
      (fun n => ProbabilityMeasure.map (wiredBoxProbabilityMeasure q (0, 0) n)
        (latticeConfigurationTranslate a)) =
      wiredBoxProbabilityMeasure q a := by
    funext n
    simpa [latticeTranslate] using wiredBoxProbabilityMeasure_translation_map q a (0, 0) n
  rw [hterms] at hmap
  have hEq := tendsto_nhds_unique hmap hshift
  assumption

/- Original assembly of the ported finite-box limits and the exact frozen cylinder bridge. -/

/-- The origin-centered ported box is exactly the frozen box. -/
theorem latticeBox_origin_eq_box (n : ℕ) : latticeBox (0, 0) n = box n := by
  simp [latticeBox, box, zero_sub]

/-- The generic frozen-law extension agrees with the ported free finite-box law. -/
theorem frozenExtendedProbabilityMeasure_free (θ : Parameters) (c : LatticeVertex) (r : ℕ) :
    frozenExtendedProbabilityMeasure θ (latticeBox c r) 0 (boxConfiguration c r) =
      boxProbabilityMeasure θ c r := rfl

/-- Every weak limit of the ported free origin-box laws has the exact frozen characterization. -/
theorem isRCInfiniteVolumeLimit_of_freeBox_tendsto (θ : Parameters)
    (μ : ProbabilityMeasure LatticeConfiguration)
    (hμ : Tendsto (boxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ)) :
    IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ.toMeasure := by
  refine isRCInfiniteVolumeLimit_of_extended_tendsto θ 0
    (latticeBox (0, 0)) latticeBox_origin_eq_box
    (boxConfiguration (0, 0)) ?_ μ ?_
  · exact boxConfiguration_at (0, 0)
  · assumption

/-- Every weak limit of the ported wired origin-box laws has the exact frozen characterization. -/
theorem isRCInfiniteVolumeLimit_of_wiredBox_tendsto (θ : Parameters)
    (μ : ProbabilityMeasure LatticeConfiguration)
    (hμ : Tendsto (wiredBoxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ)) :
    IsRCInfiniteVolumeLimit θ.toP θ.toQ 1 μ.toMeasure := by
  refine isRCInfiniteVolumeLimit_of_extended_tendsto θ 1
    (latticeBox (0, 0)) latticeBox_origin_eq_box
    (wiredBoxConfiguration (0, 0)) ?_ μ ?_
  · exact wiredBoxConfiguration_at (0, 0)
  · assumption

/-- For independent interior edge probabilities and cluster weights at least one,
both frozen boundary conditions have infinite-volume limits. -/
theorem exists_isRCInfiniteVolumeLimit_interior (θ : Parameters) (i : Fin 2) :
    ∃ μ, IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ := by
  fin_cases i
  · obtain ⟨μ, hμ, _⟩ := Internal.freeBoxLimit_existsUnique
    exact ⟨μ.toMeasure, isRCInfiniteVolumeLimit_of_freeBox_tendsto θ μ
      (hμ (fun _ => (0, 0)) (fun n => n)
        origin_latticeBox_nested origin_latticeBox_exhaustive)⟩
  · obtain ⟨μ, hμ⟩ := wiredBoxProbabilityMeasure_exists_limit θ
    exact ⟨μ.toMeasure, isRCInfiniteVolumeLimit_of_wiredBox_tendsto θ μ hμ⟩

/-!
# Translation invariance on the exact frozen carrier

Uniqueness of the frozen cylinder characterization transfers the invariance of
the canonical free and wired limits to every measure satisfying that
characterization.
-/

/-- Every interior-parameter frozen limit is invariant under every lattice translation. -/
theorem isRCInfiniteVolumeLimit_interior_translation_invariant
    (θ : Parameters) (i : Fin 2) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ) (a : LatticeVertex) :
    μ.map (latticeConfigurationTranslate a) = μ := by
  fin_cases i
  · let ν := Classical.choose (freeBoxLimit_existsUnique θ)
    rw [rc_limit_unique θ.toP θ.toQ 0 μ ν.toMeasure hμ
      (isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1
        (fun _ => (0, 0)) (fun n => n)
        origin_latticeBox_nested origin_latticeBox_exhaustive))]
    exact congrArg ProbabilityMeasure.toMeasure
      (Internal.freeBoxLimit_translation_invariant θ a)
  · let ν := Classical.choose (wiredBoxLimit_existsUnique θ)
    rw [rc_limit_unique θ.toP θ.toQ 1 μ ν.toMeasure hμ
      (isRCInfiniteVolumeLimit_of_wiredBox_tendsto θ ν ((Classical.choose_spec (wiredBoxLimit_existsUnique θ)).1
        (fun _ => (0, 0)) (fun n => n)
        origin_latticeBox_nested origin_latticeBox_exhaustive))]
    exact congrArg ProbabilityMeasure.toMeasure (wiredBoxLimit_translation_invariant θ a)

end PottsDiscontinuity.FK

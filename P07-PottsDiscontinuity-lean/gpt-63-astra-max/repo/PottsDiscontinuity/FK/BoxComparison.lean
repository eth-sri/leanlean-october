module

public import PottsDiscontinuity.FK.SubgraphComparison
public import PottsDiscontinuity.Infra.Lambda

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
The monotone cylinder argument is adapted to antitone cylinder probabilities. -/

namespace PottsDiscontinuity.FK

open MeasureTheory Filter Topology Set FiniteProbability
open scoped Classical

/-! The square lattice and its finite closed boxes.

The vertex carrier of each induced graph is the entire box, including isolated
vertices. These boxes are lattice infrastructure, not a definition of the marked
Jordan-domain approximations in Theorem 1.1.
-/

/-- Vertices of the unscaled square lattice. -/
abbrev LatticeVertex := ℤ × ℤ

/-- Horizontal or vertical unit-step adjacency on the square lattice. -/
abbrev squareLattice : SimpleGraph LatticeVertex :=
  PottsDiscontinuity.squareLattice

instance : DecidableRel squareLattice.Adj := by
  intro u v
  unfold squareLattice PottsDiscontinuity.squareLattice
  infer_instance

lemma squareLattice_adj_iff (u v : LatticeVertex) :
    squareLattice.Adj u v ↔
      (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2 ∨
      u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2) := by
  change |u.1 - v.1| + |u.2 - v.2| = 1 ↔ _
  simp [abs_eq_max_neg]
  omega

/-- Translation by an integer lattice vector. -/
def latticeTranslate (a v : LatticeVertex) : LatticeVertex :=
  (v.1 + a.1, v.2 + a.2)

lemma latticeTranslate_neg_cancel (a v : LatticeVertex) :
    latticeTranslate (-a) (latticeTranslate a v) = v := by
  simp [latticeTranslate]

lemma squareLattice_adj_translate_iff (a u v : LatticeVertex) :
    squareLattice.Adj (latticeTranslate a u) (latticeTranslate a v) ↔
      squareLattice.Adj u v := by
  simp [squareLattice_adj_iff, latticeTranslate]
  omega

/-- Every integer translation is a graph automorphism of the square lattice. -/
def latticeTranslationIso (a : LatticeVertex) : squareLattice ≃g squareLattice where
  toFun := latticeTranslate a
  invFun := latticeTranslate (-a)
  left_inv := latticeTranslate_neg_cancel a
  right_inv v := by ext <;> dsimp [latticeTranslate] <;> omega
  map_rel_iff' := squareLattice_adj_translate_iff a _ _

/-- The closed integer box with center `c` and coordinate radius `r`. -/
def latticeBox (c : LatticeVertex) (r : ℕ) : Finset LatticeVertex :=
  Finset.Icc (c.1 - r) (c.1 + r) ×ˢ
    Finset.Icc (c.2 - r) (c.2 + r)

lemma mem_latticeBox (c v : LatticeVertex) (r : ℕ) :
    v ∈ latticeBox c r ↔
      (c.1 - r ≤ v.1 ∧ v.1 ≤ c.1 + r) ∧
      c.2 - r ≤ v.2 ∧ v.2 ≤ c.2 + r := by
  simp [latticeBox]

lemma center_mem_latticeBox (c : LatticeVertex) (r : ℕ) : c ∈ latticeBox c r := by
  rw [mem_latticeBox]
  omega

lemma latticeBox_mono (c : LatticeVertex) {r s : ℕ} (hrs : r ≤ s) :
    latticeBox c r ⊆ latticeBox c s := by
  intro v hv
  rw [mem_latticeBox] at hv ⊢
  omega

lemma mem_latticeBox_translate_iff (a c v : LatticeVertex) (r : ℕ) :
    latticeTranslate a v ∈ latticeBox (latticeTranslate a c) r ↔
      v ∈ latticeBox c r := by
  simp [mem_latticeBox, latticeTranslate]
  omega

/-- All vertices of a finite box, regardless of whether they meet an open edge. -/
abbrev BoxVertex (c : LatticeVertex) (r : ℕ) := {v : LatticeVertex // v ∈ latticeBox c r}

/-- The induced square-lattice graph on the full box carrier. -/
def boxGraph (c : LatticeVertex) (r : ℕ) : SimpleGraph (BoxVertex c r) :=
  squareLattice.induce (latticeBox c r)

instance (c : LatticeVertex) (r : ℕ) : DecidableRel (boxGraph c r).Adj := by
  unfold boxGraph
  infer_instance

/-!
# Cofinality of increasing lattice boxes

Nested exhaustive sequences of finite lattice boxes eventually contain each
fixed finite lattice box. The canonical origin-centered boxes are nested and
exhaust the square lattice.
-/

/-- Nesting propagates box containment to every later index. -/
theorem latticeBox_subset_of_nested {c : ℕ → LatticeVertex} {r : ℕ → ℕ}
    (hnest : ∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1)))
    {m n : ℕ} (hmn : m ≤ n) :
    latticeBox (c m) (r m) ⊆ latticeBox (c n) (r n) := by
  induction hmn with
  | refl => exact subset_rfl
  | @step n hmn ih => exact ih.trans (hnest n)

/-- A nested exhaustive sequence of boxes eventually contains any fixed box. -/
theorem latticeBox_subset_eventually_of_nested_exhaustive
    {c : ℕ → LatticeVertex} {r : ℕ → ℕ}
    (hnest : ∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1)))
    (hexhaust : ∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n))
    (a : LatticeVertex) (R : ℕ) :
    ∃ N, ∀ n ≥ N, latticeBox a R ⊆ latticeBox (c n) (r n) := by
  refine ⟨(latticeBox a R).sup (fun v => Classical.choose (hexhaust v)), fun n hn v hv => ?_⟩
  exact (latticeBox_subset_of_nested hnest ((Finset.le_sup hv).trans hn)) (Classical.choose_spec (hexhaust v))

/-- The canonical origin-centered boxes are nested. -/
theorem origin_latticeBox_nested (n : ℕ) :
    latticeBox (0, 0) n ⊆ latticeBox (0, 0) (n + 1) :=
  latticeBox_mono (0, 0) (Nat.le_succ n)

/-- Every lattice vertex lies in some canonical origin-centered box. -/
theorem origin_latticeBox_exhaustive (v : LatticeVertex) :
    ∃ n, v ∈ latticeBox (0, 0) n := by
  refine ⟨max v.1.natAbs v.2.natAbs, ?_⟩
  rw [mem_latticeBox]
  omega

/-!
# The actual finite-box FK laws on the whole-lattice configuration carrier

Every finite box is its genuine induced square-lattice graph. A sampled box
configuration is extended by closed edges outside that graph, with no change to
its original finite free FK law. These are finite-box laws on a common carrier;
no infinite-volume limit or convergence is assumed or defined here.
-/

/-- One open/closed state for each original unordered square-lattice edge. -/
abbrev LatticeConfiguration := squareLattice.edgeSet → Bool

/-- Inclusion of the genuine box-induced graph into the original lattice. -/
def boxGraphEmbedding (c : LatticeVertex) (r : ℕ) : boxGraph c r ↪g squareLattice where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

/-- Each original box edge is retained as that same unordered lattice edge. -/
def boxEdgeEmbedding (c : LatticeVertex) (r : ℕ) :
    (boxGraph c r).edgeSet ↪ squareLattice.edgeSet :=
  (boxGraphEmbedding c r).mapEdgeSet

/-- Literal closed extension of the sampled box configuration to all lattice edges. -/
def boxConfiguration (c : LatticeVertex) (r : ℕ) (A : Configuration (boxGraph c r)) :
    LatticeConfiguration := fun e => decide (e ∈ A.map (boxEdgeEmbedding c r))

theorem boxConfiguration_open_iff (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (e : squareLattice.edgeSet) :
    boxConfiguration c r A e = true ↔ e ∈ A.map (boxEdgeEmbedding c r) := by
  rw [boxConfiguration, decide_eq_true_eq]

@[simp] theorem boxConfiguration_at (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (e : (boxGraph c r).edgeSet) :
    boxConfiguration c r A (boxEdgeEmbedding c r e) = decide (e ∈ A) := by
  simp [boxConfiguration]

/-- No edge outside the original induced box edge set is artificially opened. -/
theorem boxConfiguration_outside (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (e : squareLattice.edgeSet)
    (he : e ∉ Set.range (boxEdgeEmbedding c r)) : boxConfiguration c r A e = false := by
  simp only [boxConfiguration, decide_eq_false_iff_not]
  intro h
  obtain ⟨a, ha, hmap⟩ := Finset.mem_map.mp h
  tauto

/-- The actual free finite-box FK law, pushed to a common whole-lattice carrier. -/
def boxLaw (q : Parameters) (c : LatticeVertex) (r : ℕ) : PMF LatticeConfiguration :=
  (law (boxGraph c r) q (BoundaryCondition.free ∅)).map (boxConfiguration c r)

/-!
# Subsequence compactness for the actual finite-box configuration laws

The whole-lattice edge-state space is a countable product of the discrete finite
space Bool. Its probability measures carry their usual topology of weak
convergence. Complete mathlib compactness and metrizability theorems yield
subsequential limits for the actual closed-extended box laws. No uniqueness or
full-volume convergence is claimed here, and this is not tightness of rescaled
interface curves or loop collections.
-/

/-- The original free FK box PMF on the natural product measurable space. -/
def boxProbabilityMeasure (q : Parameters) (c : LatticeVertex) (r : ℕ) :
    ProbabilityMeasure LatticeConfiguration :=
  ⟨(boxLaw q c r).toMeasure, PMF.toMeasure.isProbabilityMeasure _⟩

section

/-!
# Actual finite all-open cylinders

The events refer to finitely many original whole-lattice edges. They are clopen
in the natural product topology, so weak limits preserve their probabilities.
Their finite-box probabilities are exactly the corresponding original FK events.
No existence or uniqueness of a full infinite-volume limit is asserted here.
-/

namespace LatticeConfiguration

/-- All edges of this finite original lattice-edge set are open. -/
def allOpen (F : Finset squareLattice.edgeSet) : Set LatticeConfiguration :=
  {ω | ∀ e ∈ F, ω e = true}

@[simp] theorem allOpen_empty : allOpen ∅ = Set.univ := by
  ext ω
  simp [allOpen]

@[simp] theorem allOpen_insert (e : squareLattice.edgeSet) (F : Finset squareLattice.edgeSet) :
    allOpen (insert e F) = {ω | ω e = true} ∩ allOpen F := by
  ext ω
  simp [allOpen]

/-- These actual finite-edge events are simultaneously open and closed. -/
theorem allOpen_isClopen (F : Finset squareLattice.edgeSet) : IsClopen (allOpen F) := by
  induction F using Finset.induction_on with
  | empty => simpa using isClopen_univ
  | insert e F he ih =>
    rw [allOpen_insert]
    exact ((isClopen_discrete ({true})).preimage (continuous_apply e)).inter ih

/-- A weakly convergent family has convergent probabilities for each genuine
finite all-open cylinder, since its boundary is empty. -/
theorem tendsto_allOpen_of_weak {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure LatticeConfiguration}
    {μ : ProbabilityMeasure LatticeConfiguration} (hμ : Tendsto μs l (𝓝 μ))
    (F : Finset squareLattice.edgeSet) :
    Tendsto (fun i => μs i (allOpen F)) l (𝓝 (μ (allOpen F))) :=
  ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ (allOpen_isClopen F)

end LatticeConfiguration

attribute [local instance] configurationMeasurableSpace

/-- Restricting a finite all-open cylinder to a box configuration tests literal
inclusion of the selected original edges in its embedded open-edge set. -/
theorem boxConfiguration_mem_allOpen (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (F : Finset squareLattice.edgeSet) :
    boxConfiguration c r A ∈ LatticeConfiguration.allOpen F ↔
      F ⊆ A.map (boxEdgeEmbedding c r) := by
  simp [LatticeConfiguration.allOpen, Set.mem_ofPred_eq,
    boxConfiguration_open_iff, Finset.subset_iff]

/-- The probability on the common carrier equals the original normalized
finite FK measure of the exact all-open event. -/
theorem boxProbabilityMeasure_allOpen (q : Parameters) (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) :
    (boxProbabilityMeasure q c r : Measure LatticeConfiguration) (LatticeConfiguration.allOpen F) =
      measure (boxGraph c r) q (BoundaryCondition.free ∅)
        {A | F ⊆ A.map (boxEdgeEmbedding c r)} := by
  change ((law (boxGraph c r) q (BoundaryCondition.free ∅)).map
    (boxConfiguration c r)).toMeasure _ = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top
    (LatticeConfiguration.allOpen_isClopen F).isOpen.measurableSet]
  congr 1
  ext A
  exact boxConfiguration_mem_allOpen ..

end

section

/-!
# Monotonicity of free box all-open cylinder probabilities

The comparison is on the actual induced graphs. A smaller box configuration is
read from the larger sample along the vertex embedding, preserving the original
lattice edges and their states.
-/

local instance boxComparisonLargeEdgeFintype (c : LatticeVertex) (r : ℕ) :
    Fintype (boxGraph c r).edgeSet := Fintype.ofFinite _

/-- The actual inclusion of vertex carriers induced by containment of boxes. -/
def boxVertexEmbedding {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s) : BoxVertex c r ↪ BoxVertex d s where
  toFun v := ⟨v.val, hbox v.property⟩
  inj' := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun w : BoxVertex d s => w.val) h

/-- The induced small graph maps into the actual induced large graph. -/
theorem boxGraph_map_boxVertexEmbedding {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s) :
    (boxGraph c r).map (boxVertexEmbedding hbox) ≤ boxGraph d s := by
  intro x y hxy
  rw [SimpleGraph.map_adj] at hxy
  rcases hxy with ⟨u, v, huv, rfl, rfl⟩
  assumption

def boxCylinderEvent (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) : Set (Configuration (boxGraph c r)) :=
  {A | F ⊆ A.map (boxEdgeEmbedding c r)}

private theorem boxCylinderEvent_upper (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) :
    IsUpperSet (boxCylinderEvent c r F) := by
  intro A B hAB hA
  exact hA.trans (Finset.map_subset_map.mpr hAB)

private theorem boxCylinderEvent_indicator_nonneg (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) :
    ∀ A, 0 ≤ (boxCylinderEvent c r F).indicator (fun _ => (1 : ℝ)) A := by
  grind [Set.indicator]

private theorem boxCylinderEvent_indicator_mono (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) :
    Monotone ((boxCylinderEvent c r F).indicator (fun _ => (1 : ℝ))) := by
  intro A B hAB
  by_cases hA : A ∈ boxCylinderEvent c r F
  · have hB := boxCylinderEvent_upper c r F hAB hA
    simp_all
  · simp [Set.indicator_of_notMem hA]
    exact boxCylinderEvent_indicator_nonneg ..

private theorem boxEdgeEmbedding_compatible {c d : LatticeVertex} {r s : ℕ}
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

private theorem boxCylinderEvent_restrict_iff {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s)
    (hGH : (boxGraph c r).map (boxVertexEmbedding hbox) ≤ boxGraph d s)
    (F : Finset squareLattice.edgeSet)
    (hF : ∀ e ∈ F, e ∈ Set.range (boxEdgeEmbedding c r))
    (A : Configuration (boxGraph d s)) :
    A ∈ boxCylinderEvent d s F ↔
      embeddedConfigurationRestriction (boxGraph c r) (boxGraph d s)
        (boxVertexEmbedding hbox) hGH A ∈ boxCylinderEvent c r F := by
  constructor
  · intro hA e he
    obtain ⟨x, hx⟩ := Set.mem_range.mp (hF e he)
    obtain ⟨y, hy, hye⟩ := Finset.mem_map.mp (hA he)
    have hcompat := boxEdgeEmbedding_compatible hbox hGH x
    have hyx : embeddedEdgeEmbedding (boxGraph c r) (boxGraph d s)
        (boxVertexEmbedding hbox) hGH x = y := by
      apply (boxEdgeEmbedding d s).injective
      grind
    have hy' : embeddedEdgeEmbedding (boxGraph c r) (boxGraph d s)
        (boxVertexEmbedding hbox) hGH x ∈ A := by simp [*]
    have hrestrict := (mem_embeddedConfigurationRestriction _ _ _ _ A x).mpr hy'
    apply Finset.mem_map.mpr
    exact ⟨x, hrestrict, hx⟩
  · intro hA e he
    obtain ⟨x, hx⟩ := Set.mem_range.mp (hF e he)
    obtain ⟨y, hy, hye⟩ := Finset.mem_map.mp (hA he)
    have hyx := (boxEdgeEmbedding c r).injective (hye.trans hx.symm)
    have hy' := (mem_embeddedConfigurationRestriction _ _ _ _ A x).mp (by rw [← hyx]; exact hy)
    have hcompat := boxEdgeEmbedding_compatible hbox hGH x
    apply Finset.mem_map.mpr
    exact ⟨embeddedEdgeEmbedding (boxGraph c r) (boxGraph d s)
      (boxVertexEmbedding hbox) hGH x, hy', hcompat.trans hx⟩

private theorem boxCylinder_toReal_eq_expectation (q : Parameters)
    (c : LatticeVertex) (r : ℕ) (F : Finset squareLattice.edgeSet) :
    ((boxProbabilityMeasure q c r : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F)).toReal =
      expectation (law (boxGraph c r) q (BoundaryCondition.free ∅))
        ((boxCylinderEvent c r F).indicator (fun _ => 1)) := by
  rw [boxProbabilityMeasure_allOpen, measure_toReal_eq_indicator_sum]
  unfold expectation
  apply Finset.sum_congr rfl
  intro A hA
  have hp := configurationProbability_pos (boxGraph c r) q (BoundaryCondition.free ∅) A
  simp only [law_apply, ENNReal.toReal_ofReal hp.le]
  rfl

/-- Free FK all-open cylinder probabilities increase under containment of the
actual induced square boxes. The finite edge set may extend outside the smaller
box, in which case its smaller-box probability is zero. -/
theorem boxProbabilityMeasure_allOpen_mono (q : Parameters)
    (c d : LatticeVertex) (r s : ℕ)
    (hbox : latticeBox c r ⊆ latticeBox d s)
    (F : Finset squareLattice.edgeSet) :
    (boxProbabilityMeasure q c r : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F) ≤
      (boxProbabilityMeasure q d s : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F) := by
  let f := boxVertexEmbedding hbox
  have hGH := boxGraph_map_boxVertexEmbedding hbox
  by_cases hF : ∀ e ∈ F, e ∈ Set.range (boxEdgeEmbedding c r)
  · have hcmp := embedded_free_expectation_le (boxGraph c r) (boxGraph d s) f hGH q
      ∅ ∅ ((boxCylinderEvent c r F).indicator (fun _ => 1))
      (boxCylinderEvent_indicator_nonneg c r F) (boxCylinderEvent_indicator_mono c r F)
    have hleft := boxCylinder_toReal_eq_expectation q c r F
    have hright := boxCylinder_toReal_eq_expectation q d s F
    have hlarge :
        expectation (law (boxGraph d s) q (BoundaryCondition.free ∅))
          (fun A => (boxCylinderEvent c r F).indicator (fun _ => 1)
            (embeddedConfigurationRestriction (boxGraph c r) (boxGraph d s) f hGH A)) =
          expectation (law (boxGraph d s) q (BoundaryCondition.free ∅))
            ((boxCylinderEvent d s F).indicator (fun _ => 1)) := by
      unfold expectation
      apply Finset.sum_congr rfl
      intro A hA
      have heq := boxCylinderEvent_restrict_iff hbox hGH F hF A
      by_cases h : A ∈ boxCylinderEvent d s F
      · have hr : embeddedConfigurationRestriction (boxGraph c r) (boxGraph d s)
            f hGH A ∈ boxCylinderEvent c r F := heq.mp h
        simp [Set.indicator, h, hr]
      · have hr : embeddedConfigurationRestriction (boxGraph c r) (boxGraph d s)
            f hGH A ∉ boxCylinderEvent c r F := by
          intro hs
          exact h (heq.mpr hs)
        simp [Set.indicator, h, hr]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (by
      linarith)

  · push Not at hF
    obtain ⟨e, heF, heRange⟩ := hF
    have hempty : boxCylinderEvent c r F = ∅ := by
      ext A
      constructor
      · intro hA
        obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp (hA heF)
        solve_by_elim
      · simp
    rw [boxProbabilityMeasure_allOpen]
    change measure (boxGraph c r) q (BoundaryCondition.free ∅)
      (boxCylinderEvent c r F) ≤ _
    simp [*]

end

section

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Translation identifies every vertex of a finite lattice box with the
corresponding vertex in the translated-center box. -/
def boxVertexTranslationIso (a c : LatticeVertex) (r : ℕ) :
    boxGraph c r ≃g boxGraph (latticeTranslate a c) r where
  toEquiv :=
    { toFun := fun v => ⟨latticeTranslate a v.val,
        (mem_latticeBox_translate_iff a c v.val r).mpr v.property⟩
      invFun := fun v => ⟨latticeTranslate (-a) v.val,
        by
          simpa [latticeTranslate_neg_cancel] using
            (mem_latticeBox_translate_iff (-a) (latticeTranslate a c) v.val r).mpr v.property⟩
      left_inv := by
        intro v
        apply Subtype.ext
        exact latticeTranslate_neg_cancel a v.val
      right_inv := by
        intro v
        apply Subtype.ext
        ext <;> dsimp [latticeTranslate] <;> omega }
  map_rel_iff' := by
    intro u v
    exact squareLattice_adj_translate_iff a u.val v.val

/-- Translation of a whole-lattice edge state: its value at an edge is the
old value at that edge translated back by `a`. -/
def latticeConfigurationTranslationHomeomorph (a : LatticeVertex) :
    LatticeConfiguration ≃ₜ LatticeConfiguration :=
  Homeomorph.piCongrLeft (Y := fun _ : squareLattice.edgeSet => Bool)
    (SimpleGraph.Iso.mapEdgeSet (latticeTranslationIso a))

def latticeConfigurationTranslate (a : LatticeVertex) : LatticeConfiguration ≃ LatticeConfiguration :=
  (latticeConfigurationTranslationHomeomorph a).toEquiv

theorem latticeConfigurationTranslate_measurable (a : LatticeVertex) :
    Measurable (latticeConfigurationTranslate a) :=
  (latticeConfigurationTranslationHomeomorph a).continuous_toFun.measurable

theorem boundaryConditionIso_free_empty (e : G ≃g H) :
    boundaryConditionIso e (BoundaryCondition.free (∅)) =
      BoundaryCondition.free (∅) := by
  cases e
  simp only [boundaryConditionIso, BoundaryCondition.free, Setoid.comap]
  congr 1
  · simp
  · apply Setoid.ext
    simp

@[simp] theorem latticeConfigurationTranslate_apply (a : LatticeVertex)
    (ω : LatticeConfiguration) (e : squareLattice.edgeSet) :
    latticeConfigurationTranslate a ω e =
      ω (SimpleGraph.Iso.mapEdgeSet (latticeTranslationIso (-a)) e) := by
  simp [latticeConfigurationTranslate, latticeConfigurationTranslationHomeomorph,
    Homeomorph.piCongrLeft, Equiv.piCongrLeft, SimpleGraph.Iso.mapEdgeSet,
    SimpleGraph.Hom.mapEdgeSet, latticeTranslationIso, latticeTranslate]

theorem boxEdgeEmbedding_translation (a c : LatticeVertex) (r : ℕ)
    (e : (boxGraph c r).edgeSet) :
    boxEdgeEmbedding (latticeTranslate a c) r
        (SimpleGraph.Iso.mapEdgeSet (boxVertexTranslationIso a c r) e) =
      SimpleGraph.Iso.mapEdgeSet (latticeTranslationIso a) (boxEdgeEmbedding c r e) := by
  apply Subtype.ext
  simp [boxEdgeEmbedding, boxGraphEmbedding, SimpleGraph.Embedding.mapEdgeSet_apply,
    SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet_coe,
    RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding]
  rw [Sym2.map_map, Sym2.map_map]
  rfl

theorem boxEmbeddedEdgeSet_translation (a c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) :
    (configurationIso (boxVertexTranslationIso a c r) A).map
      (boxEdgeEmbedding (latticeTranslate a c) r) =
      (A.map (boxEdgeEmbedding c r)).map
        (SimpleGraph.Iso.mapEdgeSet (latticeTranslationIso a)).toEmbedding := by
  change (A.map (configurationIsoEdgeEquiv (boxVertexTranslationIso a c r)).toEmbedding).map
      (boxEdgeEmbedding (latticeTranslate a c) r) =
    _
  rw [Finset.map_map, Finset.map_map]
  have hEmb :
      (configurationIsoEdgeEquiv (boxVertexTranslationIso a c r)).toEmbedding.trans
          (boxEdgeEmbedding (latticeTranslate a c) r) =
        (boxEdgeEmbedding c r).trans
          (SimpleGraph.Iso.mapEdgeSet (latticeTranslationIso a)).toEmbedding := by
    apply Function.Embedding.ext
    exact boxEdgeEmbedding_translation a c r
  simp_all

theorem boxConfiguration_translation_commute (a c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) :
    boxConfiguration (latticeTranslate a c) r (configurationIso (boxVertexTranslationIso a c r) A) =
      latticeConfigurationTranslate a (boxConfiguration c r A) := by
  funext e
  simp only [boxConfiguration, latticeConfigurationTranslate_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [boxEmbeddedEdgeSet_translation, Finset.mem_map_equiv]
  rfl

/-- The finite free box PMF translates exactly to the same-radius box at the
translated center. -/
theorem boxLaw_translation_map (q : Parameters) (a c : LatticeVertex) (r : ℕ) :
    PMF.map (latticeConfigurationTranslate a) (boxLaw q c r) =
      boxLaw q (latticeTranslate a c) r := by
  rw [boxLaw, boxLaw, PMF.map_comp]
  have hcomp :
      latticeConfigurationTranslate a ∘ boxConfiguration c r =
        boxConfiguration (latticeTranslate a c) r ∘ configurationIso (boxVertexTranslationIso a c r) := by
    funext A
    exact (boxConfiguration_translation_commute a c r A).symm
  rw [hcomp, ← PMF.map_comp, law_configurationIso_map, boundaryConditionIso_free_empty]

/-- The same exact translation identity for the associated probability
measures, using the measurable product homeomorphism. -/
theorem boxProbabilityMeasure_translation_map (q : Parameters)
    (a c : LatticeVertex) (r : ℕ) :
    ProbabilityMeasure.map (boxProbabilityMeasure q c r) (latticeConfigurationTranslate a) =
      boxProbabilityMeasure q (latticeTranslate a c) r := by
  apply MeasureTheory.ProbabilityMeasure.toMeasure_injective
  change Measure.map (latticeConfigurationTranslate a) (boxLaw q c r).toMeasure =
    _
  rw [PMF.toMeasure_map _ _ (latticeConfigurationTranslate_measurable a)]
  exact congrArg PMF.toMeasure (boxLaw_translation_map q a c r)

end

/-!
# Determination by finite all-open cylinders

On the natural product measurable space of whole-lattice edge states, the
probability of every finite all-open cylinder determines the probability law.
-/

namespace LatticeConfiguration

/-- The π-system of finite all-open cylinders. -/
def allOpenCylinders : Set (Set LatticeConfiguration) :=
  {s | ∃ F : Finset squareLattice.edgeSet, allOpen F = s}

theorem isPiSystem_allOpenCylinders : IsPiSystem allOpenCylinders := by
  intro s hs t ht hne
  rcases hs with ⟨F, rfl⟩
  rcases ht with ⟨G, rfl⟩
  refine ⟨F ∪ G, ?_⟩
  ext ω
  change (∀ e ∈ F ∪ G, ω e = true) ↔ (∀ e ∈ F, ω e = true) ∧
    ∀ e ∈ G, ω e = true
  grind

/-- Finite all-open cylinders generate the natural product σ-algebra. -/
theorem generateFrom_allOpenCylinders :
    MeasurableSpace.generateFrom allOpenCylinders =
      MeasurableSpace.pi := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    rcases hs with ⟨F, rfl⟩
    induction F using Finset.induction_on with
    | empty => simp
    | @insert e F he ih =>
      rw [allOpen_insert]
      exact (measurable_pi_apply e (measurableSet_singleton true)).inter ih
  · rw [MeasurableSpace.pi]
    refine iSup_le fun e => ?_
    let cylinderDeterminationGeneratedMeasurableSpace :=
      MeasurableSpace.generateFrom allOpenCylinders
    exact (measurable_to_bool (by
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨{e}, by ext ω; simp [allOpen]⟩)).comap_le

/-- Probability measures on the whole-lattice edge-state space are determined
by their values on every finite all-open cylinder. -/
theorem probabilityMeasure_eq_of_allOpen {μ ν : ProbabilityMeasure LatticeConfiguration}
    (h : ∀ F : Finset squareLattice.edgeSet,
      μ (allOpen F) = ν (allOpen F)) : μ = ν := by
  apply Subtype.ext
  exact @ext_of_generate_finite LatticeConfiguration MeasurableSpace.pi
    μ ν
    allOpenCylinders generateFrom_allOpenCylinders.symm isPiSystem_allOpenCylinders inferInstance
    (fun s hs => by
      rcases hs with ⟨F, rfl⟩
      grind [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]) (by simp)
end LatticeConfiguration

/-!
# Weak convergence from monotone finite cylinders

On the compact whole-lattice configuration space, monotonicity of every finite
all-open cylinder probability forces weak convergence of the probability laws.
-/

/-- The coordinate map recording every finite all-open cylinder probability. -/
def cylinderProbabilityCoordinates (μ : ProbabilityMeasure LatticeConfiguration) :
    Finset squareLattice.edgeSet → NNReal :=
  fun F => μ (LatticeConfiguration.allOpen F)

theorem continuous_cylinderProbabilityCoordinates :
    Continuous cylinderProbabilityCoordinates := by
  refine continuous_pi fun F => ?_
  rw [continuous_iff_continuousAt]
  intro μ
  exact LatticeConfiguration.tendsto_allOpen_of_weak tendsto_id F

/-- If every finite all-open cylinder probability is monotone along a sequence,
then the sequence converges weakly to a unique probability measure. -/
theorem probabilityMeasures_tendsto_of_monotone_allOpen
    {μs : ℕ → ProbabilityMeasure LatticeConfiguration}
    (hmono : ∀ F : Finset squareLattice.edgeSet,
      Monotone (fun n => μs n (LatticeConfiguration.allOpen F))) :
    ∃! μ : ProbabilityMeasure LatticeConfiguration, Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨μ, φ, hφ, hweak⟩ := CompactSpace.tendsto_subseq μs
  have hlimit (F : Finset squareLattice.edgeSet) :
      μ (LatticeConfiguration.allOpen F) =
        ⨆ n, μs n (LatticeConfiguration.allOpen F) := by
    let f := fun n => μs n (LatticeConfiguration.allOpen F)
    have ht := tendsto_atTop_ciSup (hmono F) (by
      refine ⟨1, ?_⟩
      rintro x ⟨n, rfl⟩
      exact ProbabilityMeasure.apply_le_one ..)
    exact tendsto_nhds_unique (LatticeConfiguration.tendsto_allOpen_of_weak hweak F) (ht.comp hφ.tendsto_atTop)
  let κ := cylinderProbabilityCoordinates
  have hκtendsto : Tendsto (fun n => κ (μs n)) atTop (𝓝 (κ μ)) := by
    apply tendsto_pi_nhds.2
    intro F
    change Tendsto (fun n => μs n (LatticeConfiguration.allOpen F)) atTop (𝓝 (μ (LatticeConfiguration.allOpen F)))
    rw [hlimit]
    exact tendsto_atTop_ciSup (hmono F) (by
      refine ⟨1, ?_⟩
      rintro x ⟨n, rfl⟩
      exact ProbabilityMeasure.apply_le_one ..)
  have hfull := (continuous_cylinderProbabilityCoordinates.isClosedEmbedding (by
    intro μ₁ μ₂ h
    apply LatticeConfiguration.probabilityMeasure_eq_of_allOpen
    solve_by_elim)).tendsto_nhds_iff.mpr hκtendsto
  refine ⟨μ, hfull, ?_⟩
  intro ν hν
  exact tendsto_nhds_unique hν hfull

/-- If every finite all-open cylinder probability is antitone along a sequence,
then the sequence converges weakly to a unique probability measure. -/
theorem probabilityMeasures_tendsto_of_antitone_allOpen
    {μs : ℕ → ProbabilityMeasure LatticeConfiguration}
    (hanti : ∀ F : Finset squareLattice.edgeSet,
      Antitone (fun n => μs n (LatticeConfiguration.allOpen F))) :
    ∃! μ : ProbabilityMeasure LatticeConfiguration, Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨μ, φ, hφ, hweak⟩ := CompactSpace.tendsto_subseq μs
  have hlimit (F : Finset squareLattice.edgeSet) :
      μ (LatticeConfiguration.allOpen F) =
        ⨅ n, μs n (LatticeConfiguration.allOpen F) := by
    let f := fun n => μs n (LatticeConfiguration.allOpen F)
    have ht := tendsto_atTop_ciInf (hanti F) ⟨0, fun _ _ => zero_le⟩
    exact tendsto_nhds_unique (LatticeConfiguration.tendsto_allOpen_of_weak hweak F) (ht.comp hφ.tendsto_atTop)
  let κ := cylinderProbabilityCoordinates
  have hκtendsto : Tendsto (fun n => κ (μs n)) atTop (𝓝 (κ μ)) := by
    apply tendsto_pi_nhds.2
    intro F
    change Tendsto (fun n => μs n (LatticeConfiguration.allOpen F)) atTop (𝓝 (μ (LatticeConfiguration.allOpen F)))
    rw [hlimit]
    exact tendsto_atTop_ciInf (hanti F) ⟨0, fun _ _ => zero_le⟩
  have hfull := (continuous_cylinderProbabilityCoordinates.isClosedEmbedding (by
    intro μ₁ μ₂ h
    apply LatticeConfiguration.probabilityMeasure_eq_of_allOpen
    solve_by_elim)).tendsto_nhds_iff.mpr hκtendsto
  refine ⟨μ, hfull, ?_⟩
  intro ν hν
  exact tendsto_nhds_unique hν hfull

/-- Every fixed lattice vertex lies in all sufficiently large frozen boxes. -/
theorem eventually_mem_box (x : ℤ × ℤ) : ∀ᶠ n : ℕ in atTop, x ∈ box n := by
  filter_upwards [eventually_ge_atTop (max x.1.natAbs x.2.natAbs)] with n hn
  simp [box, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Every fixed lattice edge has a lift to the induced graph on every sufficiently large box. -/
theorem eventually_edge_lift_box (e : squareLattice.edgeSet) :
    ∀ᶠ n : ℕ in atTop,
      ∃ f : (squareLattice.induce (box n)).edgeSet,
        Sym2.map Subtype.val f.1 = e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
      filter_upwards [eventually_mem_box x, eventually_mem_box y] with n hx hy
      refine ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩, rfl⟩
      exact he

section

/- Original bridge proofs for the frozen random-cluster cylinder definition.
The graph-edge embedding follows the same source. -/

/-- The original whole-lattice edge represented by an edge of a finite induced domain. -/
def frozenEdgeEmbedding (S : Finset (ℤ × ℤ)) :
    (squareLattice.induce S).edgeSet ↪ squareLattice.edgeSet :=
  (show squareLattice.induce S ↪g squareLattice from
    { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }).mapEdgeSet

/-- A finite prescribed pattern on the original lattice edges. -/
def patternCylinder (A : Finset squareLattice.edgeSet)
    (ξ : squareLattice.edgeSet → Bool) : Set LatticeConfiguration :=
  {ω | ∀ e ∈ A, ω e = ξ e}

/-- Every finite edge pattern is clopen in the product topology. -/
theorem patternCylinder_isClopen (A : Finset squareLattice.edgeSet)
    (ξ : squareLattice.edgeSet → Bool) : IsClopen (patternCylinder A ξ) := by
  induction A using Finset.induction_on with
  | empty => simpa [patternCylinder] using isClopen_univ
  | insert e A he ih =>
      have h : patternCylinder (insert e A) ξ =
          {ω : LatticeConfiguration | ω e = ξ e} ∩ patternCylinder A ξ := by
        ext ω
        simp [patternCylinder]
      rw [h]
      exact ((isClopen_discrete ({ξ e})).preimage (continuous_apply e)).inter ih

/-- The exact frozen finite law, mapped by any chosen whole-lattice extension. -/
def frozenExtendedProbabilityMeasure (θ : Parameters) (S : Finset (ℤ × ℤ)) (i : Fin 2)
    (ext : Configuration (squareLattice.induce S) → LatticeConfiguration) :
    ProbabilityMeasure LatticeConfiguration :=
  ⟨((law _ θ (frozenBoundaryCondition S i)).map ext).toMeasure,
    PMF.toMeasure.isProbabilityMeasure _⟩

attribute [local instance] configurationMeasurableSpace

/-- Once the pattern lies in the domain, extension gives exactly the frozen finite cylinder sum. -/
theorem frozenExtendedProbabilityMeasure_pattern (θ : Parameters)
    (S : Finset (ℤ × ℤ)) (i : Fin 2)
    (ext : Configuration (squareLattice.induce S) → LatticeConfiguration)
    (hExt : ∀ C f, ext C (frozenEdgeEmbedding S f) = decide (f ∈ C))
    (A : Finset squareLattice.edgeSet) (ξ : squareLattice.edgeSet → Bool)
    (hA : ∀ e ∈ A, ∃ f, frozenEdgeEmbedding S f = e) :
    (frozenExtendedProbabilityMeasure θ S i ext).toMeasure.real (patternCylinder A ξ) =
      ∑ ω : (squareLattice.induce S).edgeSet → Bool,
        if ∀ e ∈ A, ∃ f : (squareLattice.induce S).edgeSet,
            Sym2.map Subtype.val f.1 = e.1 ∧ ω f = ξ e
        then rcProb S θ.toP θ.toQ i ω else 0 := by
  have hpoint (ω : (squareLattice.induce S).edgeSet → Bool) :
      ext (boolConfigurationEquiv _ ω) ∈ patternCylinder A ξ ↔
        ∀ e ∈ A, ∃ f : (squareLattice.induce S).edgeSet,
          Sym2.map Subtype.val f.1 = e.1 ∧ ω f = ξ e := by
    have hvalue (f : (squareLattice.induce S).edgeSet) :
        ext (boolConfigurationEquiv _ ω) (frozenEdgeEmbedding S f) = ω f := by
      simp [hExt]
    constructor
    · intro h e he
      obtain ⟨f, hf⟩ := hA e he
      refine ⟨f, congrArg Subtype.val hf, ?_⟩
      rw [← hvalue, hf]
      exact h e he
    · intro h e he
      obtain ⟨f, hf, hω⟩ := h e he
      have hf' : frozenEdgeEmbedding S f = e := Subtype.ext hf
      rw [← hf', hvalue]
      simp [*]
  change (((law _ θ (frozenBoundaryCondition S i)).map ext).toMeasure
    (patternCylinder A ξ)).toReal = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top
    (patternCylinder_isClopen A ξ).isOpen.measurableSet]
  change (measure _ θ (frozenBoundaryCondition S i) (ext ⁻¹' patternCylinder A ξ)).toReal = _
  rw [measure_toReal_eq_indicator_sum]
  symm
  refine Finset.sum_bij (fun ω _ => boolConfigurationEquiv _ ω) ?_ ?_ ?_ ?_
  · intro ω _
    simp [Finset.mem_univ]
  · simp
  · intro C _
    exact ⟨(boolConfigurationEquiv _).symm C, Finset.mem_univ _,
      (boolConfigurationEquiv _).apply_symm_apply C⟩
  · intro ω _
    rw [configurationProbability_eq_rcProb]
    simp only [Set.indicator, Set.mem_preimage, hpoint]
    split <;> simp

/-- Weak convergence of extensions preserving sampled edges implies the exact frozen cylinder limit. -/
theorem isRCInfiniteVolumeLimit_of_extended_tendsto (θ : Parameters) (i : Fin 2)
    (S : ℕ → Finset (ℤ × ℤ)) (hS : ∀ n, S n = box n)
    (ext : ∀ n, Configuration (squareLattice.induce (S n : Set (ℤ × ℤ))) → LatticeConfiguration)
    (hExt : ∀ n C f, ext n C (frozenEdgeEmbedding (S n) f) = decide (f ∈ C))
    (μ : ProbabilityMeasure LatticeConfiguration)
    (hμ : Tendsto (fun n => frozenExtendedProbabilityMeasure θ (S n) i (ext n))
      atTop (𝓝 μ)) : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ.toMeasure := by
  have hS' := funext hS
  subst S
  constructor
  · exact μ.prop
  · intro A ξ
    have hconv := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ
      (patternCylinder_isClopen A ξ)
    have hreal : Tendsto
        (fun n => (frozenExtendedProbabilityMeasure θ (box n) i (ext n)).toMeasure.real
          (patternCylinder A ξ)) atTop (𝓝 (μ.toMeasure.real (patternCylinder A ξ))) := NNReal.continuous_coe.continuousAt.tendsto.comp hconv
    refine hreal.congr' ?_
    filter_upwards [(eventually_all_finset A).2 fun e _ => eventually_edge_lift_box e] with n hn
    rw [frozenExtendedProbabilityMeasure_pattern θ (box n) i (ext n)
      (hExt n) A ξ (by
        intro e he
        obtain ⟨f, hf⟩ := hn e he
        exact ⟨f, Subtype.ext hf⟩)]
    refine Finset.sum_congr ?_ ?_
    · ext ω
      simp
    · intro ω _
      split_ifs <;> rfl

end

end PottsDiscontinuity.FK

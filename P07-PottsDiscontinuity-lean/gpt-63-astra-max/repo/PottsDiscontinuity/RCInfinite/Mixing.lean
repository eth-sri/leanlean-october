module

public import PottsDiscontinuity.RCInfinite.Cylinders

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.RCInfinite

open MeasureTheory Filter Topology Set FK
open scoped Classical symmDiff

section

attribute [local instance] configurationMeasurableSpace

local instance edgeDecidableEq {V : Type*} (G : SimpleGraph V) : DecidableEq G.edgeSet :=
  Classical.decEq _

def boxExtension (i : Fin 2) (c : LatticeVertex) (r : ℕ)
    (C : Configuration (boxGraph c r)) : LatticeConfiguration :=
  if i = 0 then boxConfiguration c r C else wiredBoxConfiguration c r C

def boxBoundary (i : Fin 2) (c : LatticeVertex) (r : ℕ) : BoundaryCondition (BoxVertex c r) :=
  if i = 0 then BoundaryCondition.free ∅ else BoundaryCondition.wired (boxVertexBoundary c r)

@[simp] theorem boxExtension_at (i : Fin 2) (c : LatticeVertex) (r : ℕ)
    (C : Configuration (boxGraph c r)) (e : (boxGraph c r).edgeSet) :
    boxExtension i c r C (boxEdgeEmbedding c r e) = decide (e ∈ C) := by
  fin_cases i <;> simp [boxExtension]

theorem boxMeasure_apply (θ : Parameters) (i : Fin 2) (c : LatticeVertex) (r : ℕ)
    {A : Set LatticeConfiguration} (hA : MeasurableSet A) :
    (boxMeasure θ i c r : Measure LatticeConfiguration) A =
      measure (boxGraph c r) θ (boxBoundary i c r) (boxExtension i c r ⁻¹' A) := by
  unfold boxMeasure boxBoundary boxExtension
  split_ifs
  · exact PMF.toMeasure_map_apply _ _ _ measurable_from_top hA
  · exact PMF.toMeasure_map_apply _ _ _ measurable_from_top hA

theorem eventually_edge_in_box (e : Edge) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (boxGraph (0, 0) n).edgeSet,
      boxEdgeEmbedding (0, 0) n f = e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    filter_upwards [eventually_mem_box x, eventually_mem_box y] with n hx hy
    exact ⟨⟨s(⟨x, by rwa [latticeBox_origin_eq_box]⟩, ⟨y, by rwa [latticeBox_origin_eq_box]⟩), he⟩, rfl⟩

end

section

attribute [local instance] configurationMeasurableSpace

attribute [local instance] edgeDecidableEq

/-- The original lattice edges belonging to a finite induced box. -/
def boxEdges (c : LatticeVertex) (r : ℕ) : Set Edge := Set.range (boxEdgeEmbedding c r)

variable {c d : LatticeVertex} {r s : ℕ}

abbrev boxRestriction (hbox : latticeBox c r ⊆ latticeBox d s) :=
  embeddedConfigurationRestriction (boxGraph c r) (boxGraph d s)
    (boxVertexEmbedding hbox) (boxGraph_map_boxVertexEmbedding hbox)

abbrev boxRemovedEdges (hbox : latticeBox c r ⊆ latticeBox d s) :=
  subgraphRemovedEdges ((boxGraph c r).map (boxVertexEmbedding hbox)) (boxGraph d s)

def boxOutsideState (hbox : latticeBox c r ⊆ latticeBox d s)
    (C : Configuration (boxGraph d s)) : RemovedConfiguration (boxGraph d s) (boxRemovedEdges hbox) :=
  (configurationSplitEquiv (boxGraph d s) (boxRemovedEdges hbox) C).2

theorem boxEdgeEmbedding_compatible (hbox : latticeBox c r ⊆ latticeBox d s)
    (e : (boxGraph c r).edgeSet) :
    boxEdgeEmbedding d s (embeddedEdgeEmbedding (boxGraph c r) (boxGraph d s)
      (boxVertexEmbedding hbox) (boxGraph_map_boxVertexEmbedding hbox) e) =
        boxEdgeEmbedding c r e := by
  apply Subtype.ext
  change Sym2.map (fun v : BoxVertex d s => v.val)
      (Sym2.map (boxVertexEmbedding hbox) e.val) =
    _
  rw [Sym2.map_map]
  rfl

theorem boxExtension_restriction_agrees (hbox : latticeBox c r ⊆ latticeBox d s)
    (i : Fin 2) (C : Configuration (boxGraph d s)) (e : Edge) (he : e ∈ boxEdges c r) :
    boxExtension i c r (boxRestriction hbox C) e = boxExtension i d s C e := by
  obtain ⟨f, rfl⟩ := he
  rw [boxExtension_at, ← boxEdgeEmbedding_compatible hbox f, boxExtension_at]
  simp

theorem outer_edge_mem_removed (hbox : latticeBox c r ⊆ latticeBox d s)
    (e : (boxGraph d s).edgeSet) (he : boxEdgeEmbedding d s e ∉ boxEdges c r) :
    e ∈ boxRemovedEdges hbox := by
  rw [mem_subgraphRemovedEdges]
  intro hmap
  let em : ((boxGraph c r).map (boxVertexEmbedding hbox)).edgeSet := ⟨e.val, hmap⟩
  let f := (isolatedExtensionEdgeEquiv (boxGraph c r) (boxVertexEmbedding hbox)).symm em
  have hf : embeddedEdgeEmbedding (boxGraph c r) (boxGraph d s)
      (boxVertexEmbedding hbox) (boxGraph_map_boxVertexEmbedding hbox) f = e := by
    apply Subtype.ext
    rw [embeddedEdgeEmbedding_coe]
    exact congrArg Subtype.val
      ((isolatedExtensionEdgeEquiv (boxGraph c r) (boxVertexEmbedding hbox)).apply_symm_apply em)
  apply he
  refine ⟨f, ?_⟩
  rw [← boxEdgeEmbedding_compatible hbox f, hf]

theorem boxExtension_outside_agrees (hbox : latticeBox c r ⊆ latticeBox d s)
    (i : Fin 2) (C : Configuration (boxGraph d s)) (e : Edge) (he : e ∉ boxEdges c r) :
    boxExtension i d s C e = boxExtension i d s (boxOutsideState hbox C).val e := by
  by_cases heouter : e ∈ boxEdges d s
  · obtain ⟨f, rfl⟩ := heouter
    have hf := outer_edge_mem_removed hbox f he
    rw [boxExtension_at, boxExtension_at]
    apply Bool.eq_iff_iff.mpr
    simp [decide_eq_true_eq]
    change _ ↔ f ∈ C ∩ boxRemovedEdges hbox
    simp_all
  · unfold boxExtension
    split_ifs
    ·
      simp [boxConfiguration_outside d s _ e heouter]
    ·
      simp [wiredBoxConfiguration_outside d s _ e heouter]

theorem box_inside_event (hbox : latticeBox c r ⊆ latticeBox d s) (i : Fin 2)
    {A : Set LatticeConfiguration} (hA : DependsOn (boxEdges c r) A) :
    boxExtension i d s ⁻¹' A =
      boxRestriction hbox ⁻¹' (boxExtension i c r ⁻¹' A) := by
  ext C
  exact (hA (boxExtension i c r (boxRestriction hbox C)) (boxExtension i d s C)
    (boxExtension_restriction_agrees hbox i C)).symm

theorem box_outside_event (hbox : latticeBox c r ⊆ latticeBox d s) (i : Fin 2)
    {B : Set LatticeConfiguration} (hB : DependsOn (boxEdges c r)ᶜ B) :
    boxExtension i d s ⁻¹' B =
      boxOutsideState hbox ⁻¹'
        {K | boxExtension i d s K.val ∈ B} := by
  ext C
  exact hB (boxExtension i d s C) (boxExtension i d s (boxOutsideState hbox C).val)
    (boxExtension_outside_agrees hbox i C)

theorem box_allOpen_upper (i : Fin 2) (F : Finset Edge)
    (hF : (F : Set Edge) ⊆ boxEdges c r) :
    IsUpperSet (boxExtension i c r ⁻¹' LatticeConfiguration.allOpen F) := by
  intro C D hCD hC e he
  obtain ⟨f, hf⟩ := hF he
  have hCf := hC e he
  rw [← hf, boxExtension_at] at hCf ⊢
  simp [decide_eq_true_eq] at hCf ⊢
  exact hCD hCf

theorem boxInterior_neighbor_closed (hbox : latticeBox c r ⊆ latticeBox d s)
    {x : BoxVertex c r} (hx : x ∉ boxVertexBoundary c r)
    {y : BoxVertex d s} (hxy : (boxGraph d s).Adj (boxVertexEmbedding hbox x) y) :
    ∃ z : BoxVertex c r, boxVertexEmbedding hbox z = y ∧ (boxGraph c r).Adj x z := ⟨⟨y.val, by
    by_contra hn
    exact hx ⟨x.property, y.val, hxy, hn⟩⟩, Subtype.ext rfl, hxy⟩

theorem boxInterior_avoids_outerBoundary (hbox : latticeBox c r ⊆ latticeBox d s)
    {x : BoxVertex c r} (hx : x ∉ boxVertexBoundary c r) :
    boxVertexEmbedding hbox x ∉
      (BoundaryCondition.wired (boxVertexBoundary d s)).boundary := by
  rintro ⟨_, y, hxy, hy⟩
  exact hx ⟨x.property, y, hxy, fun hys => hy (hbox hys)⟩

theorem box_joint_le_of_partitions (θ : Parameters) (i : Fin 2)
    (hbox : latticeBox c r ⊆ latticeBox d s) (A B : Set LatticeConfiguration)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hin : DependsOn (boxEdges c r) A) (hout : DependsOn (boxEdges c r)ᶜ B)
    (hupper : IsUpperSet ((boxExtension i c r) ⁻¹' A))
    (hpart : ∀ K : RemovedConfiguration (boxGraph d s) (boxRemovedEdges hbox),
      (isolatedExtensionPullbackBoundary (boxVertexEmbedding hbox)
        (frozenBoundary (boxBoundary i d s) K.val)).partition ≤ (boxBoundary i c r).partition) :
    (boxMeasure θ i d s : Measure LatticeConfiguration).real (A ∩ B) ≤
      (boxMeasure θ i c r : Measure LatticeConfiguration).real A *
        (boxMeasure θ i d s : Measure LatticeConfiguration).real B := by
  simp [Measure.real]
  rw [boxMeasure_apply θ i d s (hA.inter hB), boxMeasure_apply θ i c r hA,
    boxMeasure_apply θ i d s hB, Set.preimage_inter,
    box_inside_event hbox i hin, box_outside_event hbox i hout]
  apply embedded_joint_le <;> assumption

theorem box_joint_ge_of_partitions (θ : Parameters) (i : Fin 2)
    (hbox : latticeBox c r ⊆ latticeBox d s) (A B : Set LatticeConfiguration)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hin : DependsOn (boxEdges c r) A) (hout : DependsOn (boxEdges c r)ᶜ B)
    (hupper : IsUpperSet ((boxExtension i c r) ⁻¹' A))
    (hpart : ∀ K : RemovedConfiguration (boxGraph d s) (boxRemovedEdges hbox),
      (boxBoundary i c r).partition ≤ (isolatedExtensionPullbackBoundary
        (boxVertexEmbedding hbox) (frozenBoundary (boxBoundary i d s) K.val)).partition) :
    (boxMeasure θ i c r : Measure LatticeConfiguration).real A *
        (boxMeasure θ i d s : Measure LatticeConfiguration).real B ≤
      (boxMeasure θ i d s : Measure LatticeConfiguration).real (A ∩ B) := by
  simp [Measure.real]
  rw [boxMeasure_apply θ i d s (hA.inter hB), boxMeasure_apply θ i c r hA,
    boxMeasure_apply θ i d s hB, Set.preimage_inter,
    box_inside_event hbox i hin, box_outside_event hbox i hout]
  apply embedded_joint_ge <;> assumption

theorem allOpen_dependsOn_box (F : Finset Edge) (hF : (F : Set Edge) ⊆ boxEdges c r) :
    DependsOn (boxEdges c r) (LatticeConfiguration.allOpen F) := by
  intro ω η hω
  constructor <;> intro h e he
  · rw [← hω e (hF he)]; exact h e he
  · rw [hω e (hF he)]; exact h e he

/-- Wired finite-volume comparison, with an arbitrary event of the exterior
edges retained in the joint probability. -/
theorem wired_box_joint_le (θ : Parameters) (hbox : latticeBox c r ⊆ latticeBox d s)
    (F : Finset Edge) (hF : (F : Set Edge) ⊆ boxEdges c r)
    (B : Set LatticeConfiguration) (hB : MeasurableSet B)
    (hout : DependsOn (boxEdges c r)ᶜ B) :
    (wiredBoxProbabilityMeasure θ d s : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F ∩ B) ≤
      (wiredBoxProbabilityMeasure θ c r : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F) *
        (wiredBoxProbabilityMeasure θ d s : Measure LatticeConfiguration).real B := by
  apply box_joint_le_of_partitions θ 1 hbox _ B
    (isCylinder_allOpen F).measurableSet hB (allOpen_dependsOn_box F hF) hout
    (box_allOpen_upper 1 F hF)
  intro K
  exact isolatedExtensionPullback_frozenBoundary_partition_le_wired_of_closedInterior (boxVertexEmbedding hbox) (boxGraph_map_boxVertexEmbedding hbox) (boxVertexBoundary c r) (fun _ hx _ => boxInterior_neighbor_closed hbox hx) (BoundaryCondition.wired (boxVertexBoundary d s)) (fun _ => boxInterior_avoids_outerBoundary hbox) K

/-- The matching lower bound for free finite-volume laws. -/
theorem free_box_joint_ge (θ : Parameters) (hbox : latticeBox c r ⊆ latticeBox d s)
    (F : Finset Edge) (hF : (F : Set Edge) ⊆ boxEdges c r)
    (B : Set LatticeConfiguration) (hB : MeasurableSet B)
    (hout : DependsOn (boxEdges c r)ᶜ B) :
    (boxProbabilityMeasure θ c r : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F) *
        (boxProbabilityMeasure θ d s : Measure LatticeConfiguration).real B ≤
      (boxProbabilityMeasure θ d s : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F ∩ B) := by
  apply box_joint_ge_of_partitions θ 0 hbox _ B
    (isCylinder_allOpen F).measurableSet hB (allOpen_dependsOn_box F hF) hout
    (box_allOpen_upper 0 F hF)
  intro K x y hxy
  subst y; exact (isolatedExtensionPullbackBoundary (boxVertexEmbedding hbox) (frozenBoundary (boxBoundary 0 d s) K.val)).partition.iseqv.refl x

end

section

theorem wired_limit_joint_le (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 1 μ)
    (m : ℕ) (F : Finset Edge) (hF : (F : Set Edge) ⊆ boxEdges (0, 0) m)
    (B : Set LatticeConfiguration) (hB : IsCylinder B)
    (hout : DependsOn (boxEdges (0, 0) m)ᶜ B) :
    μ.real (LatticeConfiguration.allOpen F ∩ B) ≤
      (wiredBoxProbabilityMeasure θ (0, 0) m : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F) * μ.real B := by
  apply le_of_tendsto_of_tendsto
    (tendsto_cylinder_probability θ 1 μ hμ ((isCylinder_allOpen F).inter hB))
    (tendsto_const_nhds.mul (tendsto_cylinder_probability θ 1 μ hμ hB))
  filter_upwards [eventually_ge_atTop m] with n hn
  exact wired_box_joint_le θ (latticeBox_mono (0, 0) hn) F hF B hB.measurableSet hout

theorem free_limit_joint_ge (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (m : ℕ) (F : Finset Edge) (hF : (F : Set Edge) ⊆ boxEdges (0, 0) m)
    (B : Set LatticeConfiguration) (hB : IsCylinder B)
    (hout : DependsOn (boxEdges (0, 0) m)ᶜ B) :
    (boxProbabilityMeasure θ (0, 0) m : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F) * μ.real B ≤
      μ.real (LatticeConfiguration.allOpen F ∩ B) := by
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (tendsto_cylinder_probability θ 0 μ hμ hB))
    (tendsto_cylinder_probability θ 0 μ hμ ((isCylinder_allOpen F).inter hB))
  filter_upwards [eventually_ge_atTop m] with n hn
  exact free_box_joint_ge θ (latticeBox_mono (0, 0) hn) F hF B hB.measurableSet hout

section Arithmetic
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem abs_covariance_le_of_upper (A B : Set X) (hB : MeasurableSet B) (u : ℝ)
    (h : μ.real (A ∩ B) ≤ u * μ.real B)
    (hc : μ.real (A ∩ Bᶜ) ≤ u * μ.real Bᶜ) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ u - μ.real A := by
  have hsumB : μ.real B + μ.real Bᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hB
  have hsumA : μ.real (A ∩ B) + μ.real (A ∩ Bᶜ) = μ.real A := by
    have ht := measureReal_inter_add_sdiff (μ := μ) hB
    assumption
  have hbc : μ.real Bᶜ = 1 - μ.real B := by linarith
  have hjc : μ.real (A ∩ Bᶜ) = μ.real A - μ.real (A ∩ B) := by linarith
  rw [hbc, hjc] at hc
  have hδ : 0 ≤ u - μ.real A := by linarith
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hδ (measureReal_nonneg (μ := μ) (s := B))]
  · nlinarith [mul_nonneg hδ (sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := B)))]

theorem abs_covariance_le_of_lower (A B : Set X) (hB : MeasurableSet B) (l : ℝ)
    (h : l * μ.real B ≤ μ.real (A ∩ B))
    (hc : l * μ.real Bᶜ ≤ μ.real (A ∩ Bᶜ)) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ μ.real A - l := by
  have hsumB : μ.real B + μ.real Bᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hB
  have hsumA : μ.real (A ∩ B) + μ.real (A ∩ Bᶜ) = μ.real A := by
    have ht := measureReal_inter_add_sdiff (μ := μ) hB
    assumption
  have hbc : μ.real Bᶜ = 1 - μ.real B := by linarith
  have hjc : μ.real (A ∩ Bᶜ) = μ.real A - μ.real (A ∩ B) := by linarith
  rw [hbc, hjc] at hc
  have hδ : 0 ≤ μ.real A - l := by linarith
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hδ (sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := B)))]
  · nlinarith [mul_nonneg hδ (measureReal_nonneg (μ := μ) (s := B))]

end Arithmetic

/-- Uniform decorrelation from the exterior of a box. The right side is the
single-cylinder box-limit error and is independent of the exterior event. -/
theorem cylinder_exterior_covariance_bound (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    (m : ℕ) (F : Finset Edge) (hF : (F : Set Edge) ⊆ boxEdges (0, 0) m)
    (B : Set LatticeConfiguration) (hB : IsCylinder B)
    (hout : DependsOn (boxEdges (0, 0) m)ᶜ B) :
    |μ.real (LatticeConfiguration.allOpen F ∩ B) -
      μ.real (LatticeConfiguration.allOpen F) * μ.real B| ≤
      |(boxMeasure θ i (0, 0) m : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F) - μ.real (LatticeConfiguration.allOpen F)| := by
  have := hμ.1
  fin_cases i
  · have h := abs_covariance_le_of_lower μ _ B hB.measurableSet _
      (free_limit_joint_ge θ μ hμ m F hF B hB hout)
      (free_limit_joint_ge θ μ hμ m F hF Bᶜ hB.compl hout.compl)
    have hh := neg_le_abs
      ((boxProbabilityMeasure θ (0, 0) m : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F) - μ.real (LatticeConfiguration.allOpen F))
    simp only [neg_sub] at hh
    exact h.trans hh
  · exact (abs_covariance_le_of_upper μ _ B hB.measurableSet _ (wired_limit_joint_le θ μ hμ m F hF B hB hout) (wired_limit_joint_le θ μ hμ m F hF Bᶜ hB.compl hout.compl)).trans (le_abs_self _)

end

/-- Translate a bond field by `a`; the new value at `e` is the old value at `e-a`. -/
abbrev edgeTranslate (a : LatticeVertex) : LatticeConfiguration ≃ LatticeConfiguration :=
  latticeConfigurationTranslate a

theorem edgeTranslate_measurable (a : LatticeVertex) : Measurable (edgeTranslate a) :=
  latticeConfigurationTranslate_measurable a

abbrev translatedEdge (a : LatticeVertex) : Edge ≃ Edge :=
  (latticeTranslationIso a).mapEdgeSet

theorem mem_boxEdges_iff (c : LatticeVertex) (r : ℕ) (e : Edge) :
    e ∈ boxEdges c r ↔ ∀ x ∈ e.val, x ∈ latticeBox c r := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hx; exact hv ▸ v.property
  · intro h
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact ⟨⟨s(⟨x, h x (by simp)⟩, ⟨y, h y (by simp)⟩), he⟩, rfl⟩

theorem eventually_finset_in_box (F : Finset Edge) :
    ∀ᶠ n : ℕ in atTop, (F : Set Edge) ⊆ boxEdges (0, 0) n := by
  have h := (eventually_all_finset F).2 (fun e _ => eventually_edge_in_box e)
  assumption

theorem IsCylinder.preimage_translate {A : Set LatticeConfiguration} (hA : IsCylinder A)
    (a : LatticeVertex) : IsCylinder (edgeTranslate a ⁻¹' A) := by
  obtain ⟨F, hF⟩ := hA
  refine ⟨F.map (translatedEdge (-a)).toEmbedding, ?_⟩
  intro ω η hω
  apply hF
  intro e he
  simpa using hω _ (Finset.mem_map.mpr ⟨e, he, rfl⟩)

theorem limit_translate_real (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    (a : LatticeVertex) {B : Set LatticeConfiguration} (hB : MeasurableSet B) :
    μ.real (edgeTranslate a ⁻¹' B) = μ.real B := by
  simp [Measure.real, ← Measure.map_apply (edgeTranslate_measurable a) hB, isRCInfiniteVolumeLimit_interior_translation_invariant θ i μ hμ a]

def covariance (μ : Measure LatticeConfiguration) (A B : Set LatticeConfiguration) : ℝ :=
  μ.real (A ∩ B) - μ.real A * μ.real B

theorem covariance_change_right (μ : Measure LatticeConfiguration) [IsProbabilityMeasure μ]
    {A B C : Set LatticeConfiguration} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    |covariance μ A B - covariance μ A C| ≤ 2 * μ.real (B ∆ C) := by
  have hjoint := abs_measureReal_sub_le_symmDiff μ (hA.inter hB) (hA.inter hC)
  have hprod : |μ.real A * (μ.real B - μ.real C)| ≤ μ.real (B ∆ C) := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    have hm := mul_le_mul_of_nonneg_left
      (abs_measureReal_sub_le_symmDiff μ hB hC) (measureReal_nonneg (μ := μ) (s := A))
    nlinarith [mul_nonneg (sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := A)))
      (measureReal_nonneg (μ := μ) (s := B ∆ C))]
  calc
    _ =
        |(μ.real (A ∩ B) - μ.real (A ∩ C)) - μ.real A * (μ.real B - μ.real C)| := by
          unfold covariance
          congr 1
          ring
    _ ≤ |μ.real (A ∩ B) - μ.real (A ∩ C)| + |μ.real A * (μ.real B - μ.real C)| := by
      simpa using abs_sub_le (μ.real (A ∩ B) - μ.real (A ∩ C)) 0 (μ.real A * (μ.real B - μ.real C))
    _ ≤ μ.real (B ∆ C) + μ.real (B ∆ C) := add_le_add (hjoint.trans (measureReal_mono (by
      intro x hx
      grind))) hprod
    _ = _ := by ring

theorem translatedEdge_not_mem_box_of_far {e : Edge} {m k : ℕ} {a : LatticeVertex}
    (he : e ∈ boxEdges (0, 0) k) (ha : a ∉ latticeBox (0, 0) (m + k)) :
    translatedEdge (-a) e ∉ boxEdges (0, 0) m := by
  intro ht
  obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective e.val
  have hx : x ∈ e.val := by simp [← hxy]
  have hxk := (mem_boxEdges_iff (0, 0) k e).mp he x hx
  have hxt : latticeTranslate (-a) x ∈ (translatedEdge (-a) e).val := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  have hxm := (mem_boxEdges_iff (0, 0) m _).mp ht _ hxt
  apply ha
  simp [mem_latticeBox, latticeTranslate, Prod.fst_neg, Prod.snd_neg, zero_sub, zero_add] at hxk hxm ⊢
  omega

theorem eventually_cylinder_translate_outside_cofinite (m : ℕ)
    {B : Set LatticeConfiguration} (hB : IsCylinder B) :
    ∀ᶠ a : LatticeVertex in cofinite,
      DependsOn (boxEdges (0, 0) m)ᶜ (edgeTranslate a ⁻¹' B) := by
  obtain ⟨F, hF⟩ := hB
  obtain ⟨k, hk⟩ := (eventually_finset_in_box F).exists
  filter_upwards [(latticeBox (0, 0) (m + k)).eventually_cofinite_notMem] with a ha
  intro ω η hω
  apply hF
  intro e he
  simpa using hω _ (translatedEdge_not_mem_box_of_far (hk he) ha)

theorem allOpen_cylinder_covariance_cofinite (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    (F : Finset Edge) {B : Set LatticeConfiguration} (hB : IsCylinder B) :
    Tendsto (fun a : LatticeVertex => covariance μ (LatticeConfiguration.allOpen F)
      (edgeTranslate a ⁻¹' B)) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have herror : Tendsto (fun m =>
      |(boxMeasure θ i (0, 0) m : Measure LatticeConfiguration).real
        (LatticeConfiguration.allOpen F) - μ.real (LatticeConfiguration.allOpen F)|)
      atTop (𝓝 0) := by
    simpa [abs_zero] using ((tendsto_cylinder_probability θ i μ hμ (isCylinder_allOpen F)).sub (tendsto_const_nhds (x := μ.real (LatticeConfiguration.allOpen F)))).abs
  obtain ⟨m, hFm, hm⟩ := ((eventually_finset_in_box F).and (herror.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_cylinder_translate_outside_cofinite m hB] with a ha
  have hbound := cylinder_exterior_covariance_bound θ i μ hμ m F hFm
    (edgeTranslate a ⁻¹' B) (hB.preimage_translate a) ha
  simpa [covariance] using hbound.trans_lt hm

theorem allOpen_measurable_covariance_cofinite (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    (F : Finset Edge) {B : Set LatticeConfiguration} (hB : MeasurableSet B) :
    Tendsto (fun a : LatticeVertex => covariance μ (LatticeConfiguration.allOpen F)
      (edgeTranslate a ⁻¹' B)) cofinite (𝓝 0) := by
  have := hμ.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC, hCB⟩ := exists_cylinder_approx μ hB (show 0 < ε / 4 by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp
    (allOpen_cylinder_covariance_cofinite θ i μ hμ F hC)) (ε / 2) (half_pos hε)] with a ha
  have hchange := covariance_change_right μ (isCylinder_allOpen F).measurableSet
    ((edgeTranslate_measurable a) hB) ((edgeTranslate_measurable a) hC.measurableSet)
  have hmass : μ.real ((edgeTranslate a ⁻¹' B) ∆ (edgeTranslate a ⁻¹' C)) =
      μ.real (C ∆ B) := by
    rw [← Set.preimage_symmDiff, limit_translate_real θ i μ hμ a (hB.symmDiff hC.measurableSet),
      symmDiff_comm]
  rw [hmass] at hchange
  grind [Real.dist_eq]

theorem allOpen_measurable_joint_cofinite (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    (F : Finset Edge) {B : Set LatticeConfiguration} (hB : MeasurableSet B) :
    Tendsto (fun a : LatticeVertex => μ.real (LatticeConfiguration.allOpen F ∩
      edgeTranslate a ⁻¹' B)) cofinite
      (𝓝 (μ.real (LatticeConfiguration.allOpen F) * μ.real B)) := by
  have hmean (a : LatticeVertex) := limit_translate_real θ i μ hμ a hB
  simpa [covariance, hmean, sub_add_cancel] using (allOpen_measurable_covariance_cofinite θ i μ hμ F hB).add
    (tendsto_const_nhds (x := μ.real (LatticeConfiguration.allOpen F) * μ.real B))

/-- On the compact bond space, convergence on all-open generators implies
weak convergence. No monotonicity premise is needed when the limit is given. -/
theorem probabilityMeasures_tendsto_of_allOpen_real {ι : Type*} {l : Filter ι}
    {νs : ι → ProbabilityMeasure LatticeConfiguration} {ν : ProbabilityMeasure LatticeConfiguration}
    (h : ∀ F : Finset Edge, Tendsto
      (fun j => (νs j).toMeasure.real (LatticeConfiguration.allOpen F)) l
      (𝓝 (ν.toMeasure.real (LatticeConfiguration.allOpen F)))) : Tendsto νs l (𝓝 ν) := by
  let κ : ProbabilityMeasure LatticeConfiguration → (Finset Edge → ℝ) :=
    fun η F => η.toMeasure.real (LatticeConfiguration.allOpen F)
  have hcont : Continuous κ := by
    apply continuous_pi
    intro F
    apply continuous_iff_continuousAt.mpr
    intro η
    exact (NNReal.continuous_coe.tendsto _).comp (LatticeConfiguration.tendsto_allOpen_of_weak tendsto_id F)
  apply (hcont.isClosedEmbedding (by
    intro η ζ heq
    apply LatticeConfiguration.probabilityMeasure_eq_of_allOpen
    intro F
    simpa [κ] using congrFun heq F)).tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr h

/-- The actual normalized restriction to an event of positive mass. -/
def conditionalLaw (μ : Measure LatticeConfiguration) [IsFiniteMeasure μ]
    (B : Set LatticeConfiguration) (hB : μ B ≠ 0) : ProbabilityMeasure LatticeConfiguration :=
  ⟨ProbabilityTheory.cond μ B, ProbabilityTheory.cond_isProbabilityMeasure hB⟩

theorem conditionalLaw_real (μ : Measure LatticeConfiguration) [IsFiniteMeasure μ]
    (B : Set LatticeConfiguration) (hB : μ B ≠ 0)
    {A : Set LatticeConfiguration} (hA : MeasurableSet A) :
    (conditionalLaw μ B hB).toMeasure.real A = (μ.real B)⁻¹ * μ.real (A ∩ B) := by
  change (ProbabilityTheory.cond μ B A).toReal = _
  rw [ProbabilityTheory.cond_apply' hA μ, ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm]
  rfl

theorem cylinder_measurable_joint_cofinite (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    {A B : Set LatticeConfiguration} (hA : IsCylinder A) (hB : MeasurableSet B) :
    Tendsto (fun a : LatticeVertex => μ.real (A ∩ (edgeTranslate a) ⁻¹' B)) cofinite
      (𝓝 (μ.real A * μ.real B)) := by
  have hprob := hμ.1
  have hmass (a : LatticeVertex) : μ ((edgeTranslate a) ⁻¹' B) = μ B := by
    rw [← Measure.map_apply (edgeTranslate_measurable a) hB,
      isRCInfiniteVolumeLimit_interior_translation_invariant θ i μ hμ a]
  by_cases hzero : μ B = 0
  · have hjoint (a : LatticeVertex) : μ (A ∩ (edgeTranslate a) ⁻¹' B) = 0 :=
      measure_mono_null inter_subset_right (by simp [*])
    simp [Measure.real, hjoint, hzero, ENNReal.toReal_zero]
  have hbne : μ.real B ≠ 0 := by
    intro hh
    exact hzero (((ENNReal.toReal_eq_zero_iff (μ B)).mp hh).resolve_right (measure_ne_top μ B))
  let ν := fun a =>
    conditionalLaw μ ((edgeTranslate a) ⁻¹' B) (by simp_all)
  have hformula (a : LatticeVertex) {S : Set LatticeConfiguration} (hS : MeasurableSet S) :
      (ν a).toMeasure.real S = (μ.real B)⁻¹ * μ.real (S ∩ (edgeTranslate a) ⁻¹' B) := by
    simpa only [ν, limit_translate_real θ i μ hμ a hB] using conditionalLaw_real μ (edgeTranslate a ⁻¹' B)
      (show μ (edgeTranslate a ⁻¹' B) ≠ 0 by simp_all) hS
  let μp : ProbabilityMeasure LatticeConfiguration := ⟨μ, hprob⟩
  have hgen (F : Finset Edge) : Tendsto
      (fun a => (ν a).toMeasure.real (LatticeConfiguration.allOpen F)) cofinite
      (𝓝 (μp.toMeasure.real (LatticeConfiguration.allOpen F))) := by
    have hcancel : (μ.real B)⁻¹ *
        (μ.real (LatticeConfiguration.allOpen F) * μ.real B) = μ.real (LatticeConfiguration.allOpen F) := by
      calc
        _ = μ.real (LatticeConfiguration.allOpen F) * ((μ.real B)⁻¹ * μ.real B) := by ring
        _ = _ := by simp [*]
    simpa only [hformula _ (isCylinder_allOpen F).measurableSet, hcancel, μp,
      ProbabilityMeasure.coe_mk] using (tendsto_const_nhds (x := (μ.real B)⁻¹)).mul
        (allOpen_measurable_joint_cofinite θ i μ hμ F hB)
  have hNN := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (probabilityMeasures_tendsto_of_allOpen_real hgen) hA.isClopen
  have hreal : Tendsto (fun a => (ν a).toMeasure.real A) cofinite (𝓝 (μ.real A)) := (NNReal.continuous_coe.tendsto _).comp hNN
  have hjoint (a : LatticeVertex) : μ.real (A ∩ edgeTranslate a ⁻¹' B) =
      μ.real B * (ν a).toMeasure.real A := by
    rw [hformula a hA.measurableSet, ← mul_assoc, mul_inv_cancel₀ hbne, one_mul]
  simpa only [← hjoint, mul_comm] using
    (tendsto_const_nhds (x := μ.real B)).mul hreal

theorem covariance_comm (μ : Measure LatticeConfiguration) (A B : Set LatticeConfiguration) :
    covariance μ A B = covariance μ B A := by
  simp [covariance, inter_comm, mul_comm]

theorem measurable_covariance_cofinite (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    {A B : Set LatticeConfiguration} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun a : LatticeVertex => covariance μ A (edgeTranslate a ⁻¹' B)) cofinite (𝓝 0) := by
  have := hμ.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC, hCA⟩ := exists_cylinder_approx μ hA (show 0 < ε / 4 by positivity)
  have hmean (a : LatticeVertex) := limit_translate_real θ i μ hμ a hB
  have hlimC : Tendsto (fun a : LatticeVertex => covariance μ C (edgeTranslate a ⁻¹' B))
      cofinite (𝓝 0) := by
    simpa [covariance, hmean] using (cylinder_measurable_joint_cofinite θ i μ hμ hC hB).sub
      (tendsto_const_nhds (x := μ.real C * μ.real B))
  filter_upwards [(Metric.tendsto_nhds.mp hlimC) (ε / 2) (half_pos hε)] with a ha
  have hchange := covariance_change_right μ ((edgeTranslate_measurable a) hB)
    hA hC.measurableSet
  grind [covariance_comm, symmDiff_comm, Real.dist_eq]

/-- Strong mixing as the translation vector leaves every finite subset of
the lattice, for arbitrary measurable events. -/
theorem measurable_joint_cofinite (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    {A B : Set LatticeConfiguration} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun a : LatticeVertex => μ.real (A ∩ edgeTranslate a ⁻¹' B)) cofinite
      (𝓝 (μ.real A * μ.real B)) := by
  have hmean (a : LatticeVertex) := limit_translate_real θ i μ hμ a hB
  simpa [covariance, hmean, sub_add_cancel] using (measurable_covariance_cofinite θ i μ hμ hA hB).add
    (tendsto_const_nhds (x := μ.real A * μ.real B))

def IsEdgeTranslationMixing (μ : Measure LatticeConfiguration) : Prop :=
  (∀ a : LatticeVertex, μ.map (edgeTranslate a) = μ) ∧
    ∀ A B : Set LatticeConfiguration, MeasurableSet A → MeasurableSet B →
      Tendsto (fun a : LatticeVertex => μ.real (A ∩ edgeTranslate a ⁻¹' B)) cofinite
        (𝓝 (μ.real A * μ.real B))

theorem isRCInfiniteVolumeLimit_interior_edge_mixing (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ) :
    IsEdgeTranslationMixing μ :=
  ⟨isRCInfiniteVolumeLimit_interior_translation_invariant θ i μ hμ,
    fun _ _ => measurable_joint_cofinite θ i μ hμ⟩

end PottsDiscontinuity.RCInfinite

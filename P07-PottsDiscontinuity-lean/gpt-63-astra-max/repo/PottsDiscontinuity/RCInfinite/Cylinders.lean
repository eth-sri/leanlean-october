module

public import PottsDiscontinuity.FK.LimitTranslation

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.RCInfinite

open MeasureTheory Set FK FK.FiniteProbability Filter Topology MeasurableSpace
open scoped Classical symmDiff ENNReal

section

section General
variable {α β : Type*}

/-- Exact disintegration of a PMF over the fibers of an observation. -/
theorem pmf_eq_bind_fiber_filter (p : PMF α) (f : α → β)
    (hf : ∀ b, ∃ a ∈ {x | f x = b}, a ∈ p.support) :
    p = (p.map f).bind (fun b => p.filter {x | f x = b} (hf b)) := by
  have hden (b : β) : ∑' x, ({x | f x = b}).indicator p x = (p.map f) b := by
    simp [Set.indicator, eq_comm]
  ext a
  symm
  rw [PMF.bind_apply]
  have hterm (b : β) : (p.map f) b * (p.filter {x | f x = b} (hf b)) a =
      if b = f a then p a else 0 := by
    rw [PMF.filter_apply, hden]
    by_cases hb : b = f a
    · subst b
      obtain ⟨x, hx, hxp⟩ := hf (f a)
      simp only [Set.indicator_of_mem (show a ∈ {x | f x = f a} from rfl), ite_true]
      calc
        _ =
            p a * ((p.map f) (f a) * ((p.map f) (f a))⁻¹) := by ac_rfl
        _ = p a := by rw [ENNReal.mul_inv_cancel
          ((PMF.mem_support_map_iff f p (f a)).2 ⟨x, hxp, hx⟩) ((p.map f).apply_ne_top (f a)), mul_one]
    · have hab : a ∉ {x | f x = b} := fun h => hb h.symm
      simp [Set.indicator_of_notMem hab, hb]
  simp_rw [hterm]
  simp

variable [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem pmf_measureReal_eq_expectation (p : PMF α) (A : Set α) :
    (p.toMeasure A).toReal = expectation p (A.indicator (fun _ => 1)) := by
  rw [PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun a _ => by
    by_cases ha : a ∈ A <;> simp [Set.indicator, ha, p.apply_ne_top])]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases ha : a ∈ A <;> simp [Set.indicator, ha]

/-- A joint event is the average of its conditional probabilities, restricted
to the selected observed states. -/
theorem pmf_joint_fiber_sum (p : PMF α) (f : α → β)
    (hf : ∀ b, ∃ a ∈ {x | f x = b}, a ∈ p.support) (S : Set α) (T : Set β) :
    (p.toMeasure (S ∩ f ⁻¹' T)).toReal =
      ∑ b, ((p.map f) b).toReal *
        (if b ∈ T then ((p.filter {x | f x = b} (hf b)).toMeasure S).toReal else 0) := by
  rw [pmf_measureReal_eq_expectation]
  conv_lhs => rw [pmf_eq_bind_fiber_filter p f hf, expectation_bind]
  unfold expectation
  apply Finset.sum_congr rfl
  intro b hb
  congr 1
  change expectation (p.filter {x | f x = b} (hf b))
      ((S ∩ f ⁻¹' T).indicator (fun _ => 1)) = _
  rw [← pmf_measureReal_eq_expectation]
  by_cases hbT : b ∈ T
  · simp only [hbT, ite_true]
    apply congrArg ENNReal.toReal
    apply PMF.toMeasure_apply_eq_of_inter_support_eq _
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
    ext a
    simp_all
  · simp only [hbT, ite_false]
    rw [ENNReal.toReal_eq_zero_iff]
    left
    apply (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).2
    apply Set.disjoint_left.mpr
    simp_all

theorem pmf_joint_le_of_fiber_le (p : PMF α) (f : α → β)
    (hf : ∀ b, ∃ a ∈ {x | f x = b}, a ∈ p.support)
    (S : Set α) (T : Set β) (c : ℝ)
    (h : ∀ b, ((p.filter {x | f x = b} (hf b)).toMeasure S).toReal ≤ c) :
    (p.toMeasure (S ∩ f ⁻¹' T)).toReal ≤ c * (p.toMeasure (f ⁻¹' T)).toReal := by
  rw [pmf_joint_fiber_sum p f hf S T]
  have hmass : (p.toMeasure (f ⁻¹' T)).toReal =
      ∑ b, ((p.map f) b).toReal * (if b ∈ T then 1 else 0) := by
    rw [pmf_measureReal_eq_expectation]
    have hmap := expectation_map p f (T.indicator (fun _ => 1))
    exact hmap.symm
  rw [hmass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  by_cases hbT : b ∈ T
  · simp only [hbT, ite_true, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (h b) (ENNReal.toReal_nonneg (a := (p.map f) b))]
  · simp [hbT]

theorem pmf_joint_ge_of_fiber_ge (p : PMF α) (f : α → β)
    (hf : ∀ b, ∃ a ∈ {x | f x = b}, a ∈ p.support)
    (S : Set α) (T : Set β) (c : ℝ)
    (h : ∀ b, c ≤ ((p.filter {x | f x = b} (hf b)).toMeasure S).toReal) :
    c * (p.toMeasure (f ⁻¹' T)).toReal ≤ (p.toMeasure (S ∩ f ⁻¹' T)).toReal := by
  rw [pmf_joint_fiber_sum p f hf S T]
  have hmass : (p.toMeasure (f ⁻¹' T)).toReal =
      ∑ b, ((p.map f) b).toReal * (if b ∈ T then 1 else 0) := by
    rw [pmf_measureReal_eq_expectation]
    have hmap := expectation_map p f (T.indicator (fun _ => 1))
    exact hmap.symm
  rw [hmass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  by_cases hbT : b ∈ T
  · simp only [hbT, ite_true, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (h b) (ENNReal.toReal_nonneg (a := (p.map f) b))]
  · simp [hbT]

end General

section Embedded
variable {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W) (hGH : G.map f ≤ H)

attribute [local instance] configurationMeasurableSpace

local instance innerEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance outerEdgeDecidableEq : DecidableEq H.edgeSet := Classical.decEq _
local instance removedFintype (R : Configuration H) : Fintype (RemovedConfiguration H R) :=
  Fintype.ofFinite _

theorem embedded_filter_probability (θ : Parameters) (ξ : BoundaryCondition W)
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H))
    (S : Set (Configuration G)) :
    ((law H θ ξ).filter
      (frozenStateEvent (subgraphRemovedEdges (G.map f) H) K)
      (frozenStateEvent_support θ ξ (subgraphRemovedEdges (G.map f) H) K)).toMeasure
        (embeddedConfigurationRestriction G H f hGH ⁻¹' S) =
      measure G θ (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)) S := by
  have h := congrArg (fun p : PMF (Configuration G) => p.toMeasure S)
    (law_filter_frozen_map_embeddedRestriction G H f hGH θ ξ K)
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top MeasurableSpace.measurableSet_top] at h
  exact h

omit [Finite W] in
theorem split_second_fiber (R : Configuration H) (K : RemovedConfiguration H R) :
    {C | (configurationSplitEquiv H R C).2 = K} = frozenStateEvent R K := by
  ext C
  exact Subtype.ext_iff

/-- The conditional upper comparison remains valid after intersecting with an
arbitrary event of the exterior edge state. -/
theorem embedded_joint_le (θ : Parameters) (ξ : BoundaryCondition W)
    (η : BoundaryCondition V) (S : Set (Configuration G)) (hS : IsUpperSet S)
    (hpart : ∀ K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H),
      (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)).partition ≤ η.partition)
    (T : Set (RemovedConfiguration H (subgraphRemovedEdges (G.map f) H))) :
    (measure H θ ξ
      ((embeddedConfigurationRestriction G H f hGH ⁻¹' S) ∩
        (fun C => (configurationSplitEquiv H (subgraphRemovedEdges (G.map f) H) C).2) ⁻¹' T)).toReal ≤
      (measure G θ η S).toReal *
        (measure H θ ξ
          ((fun C => (configurationSplitEquiv H (subgraphRemovedEdges (G.map f) H) C).2) ⁻¹' T)).toReal := by
  let R := subgraphRemovedEdges (G.map f) H
  let out :=
    fun C => (configurationSplitEquiv H R C).2
  apply pmf_joint_le_of_fiber_le (law H θ ξ) out (by
    intro K
    simpa [out, split_second_fiber] using frozenStateEvent_support θ ξ R K)
    (embeddedConfigurationRestriction G H f hGH ⁻¹' S) T (measure G θ η S).toReal
  intro K
  have heq : {C | out C = K} = frozenStateEvent R K := split_second_fiber H R K
  simp only [heq]
  rw [embedded_filter_probability]
  exact measure_boundary_comparison θ _ η (hpart K) S hS

/-- The conditional lower comparison with the free law also remains valid
after intersecting with an arbitrary exterior-state event. -/
theorem embedded_joint_ge (θ : Parameters) (ξ : BoundaryCondition W)
    (η : BoundaryCondition V) (S : Set (Configuration G)) (hS : IsUpperSet S)
    (hpart : ∀ K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H),
      η.partition ≤ (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)).partition)
    (T : Set (RemovedConfiguration H (subgraphRemovedEdges (G.map f) H))) :
    (measure G θ η S).toReal *
        (measure H θ ξ
          ((fun C => (configurationSplitEquiv H (subgraphRemovedEdges (G.map f) H) C).2) ⁻¹' T)).toReal ≤
      (measure H θ ξ
        ((embeddedConfigurationRestriction G H f hGH ⁻¹' S) ∩
          (fun C => (configurationSplitEquiv H (subgraphRemovedEdges (G.map f) H) C).2) ⁻¹' T)).toReal := by
  let R := subgraphRemovedEdges (G.map f) H
  let out :=
    fun C => (configurationSplitEquiv H R C).2
  apply pmf_joint_ge_of_fiber_ge (law H θ ξ) out (by
    intro K
    simpa [out, split_second_fiber] using frozenStateEvent_support θ ξ R K)
    (embeddedConfigurationRestriction G H f hGH ⁻¹' S) T (measure G θ η S).toReal
  intro K
  have heq : {C | out C = K} = frozenStateEvent R K := split_second_fiber H R K
  simp only [heq]
  rw [embedded_filter_probability]
  exact measure_boundary_comparison θ η _ (hpart K) S hS

end Embedded

end

/-- Every frozen free limit is also the weak limit along each nested exhaustive
sequence of translated square boxes. -/
theorem free_box_exhaustion
    (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (c : ℕ → LatticeVertex) (r : ℕ → ℕ)
    (hnest : ∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1)))
    (hexhaust : ∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) :
    Tendsto (fun n => boxProbabilityMeasure θ (c n) (r n)) atTop
      (𝓝 ⟨μ, hμ.1⟩) := by
  let ν : ProbabilityMeasure LatticeConfiguration := ⟨μ, hμ.1⟩
  obtain ⟨ν₀, hν₀, _⟩ := freeBoxLimit_existsUnique (q := θ)
  change Tendsto (fun n => boxProbabilityMeasure θ (c n) (r n)) atTop (𝓝 ν)
  rw [ProbabilityMeasure.toMeasure_injective (PottsDiscontinuity.rc_limit_unique θ.toP θ.toQ 0
      ν.toMeasure ν₀.toMeasure hμ
        (isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν₀ (hν₀ (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested
              origin_latticeBox_exhaustive)))]
  solve_by_elim

/-- Every frozen wired limit is also the weak limit along each nested exhaustive
sequence of translated square boxes. -/
theorem wired_box_exhaustion
    (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit θ.toP θ.toQ 1 μ)
    (c : ℕ → LatticeVertex) (r : ℕ → ℕ)
    (hnest : ∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1)))
    (hexhaust : ∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) :
    Tendsto (fun n => wiredBoxProbabilityMeasure θ (c n) (r n)) atTop
      (𝓝 ⟨μ, hμ.1⟩) := by
  let ν : ProbabilityMeasure LatticeConfiguration := ⟨μ, hμ.1⟩
  obtain ⟨ν₀, hν₀, _⟩ := wiredBoxLimit_existsUnique θ
  change Tendsto (fun n => wiredBoxProbabilityMeasure θ (c n) (r n)) atTop (𝓝 ν)
  rw [ProbabilityMeasure.toMeasure_injective (PottsDiscontinuity.rc_limit_unique θ.toP θ.toQ 1
      ν.toMeasure ν₀.toMeasure hμ
        (isRCInfiniteVolumeLimit_of_wiredBox_tendsto θ ν₀ (hν₀ (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested
              origin_latticeBox_exhaustive)))]
  solve_by_elim

abbrev Edge := squareLattice.edgeSet

/-- An event reads only the coordinates in `E`. The set `E` need not be finite. -/
def DependsOn (E : Set Edge) (A : Set LatticeConfiguration) : Prop :=
  ∀ ω η, (∀ e ∈ E, ω e = η e) → (ω ∈ A ↔ η ∈ A)

/-- A finite-coordinate event on the original lattice edges. -/
def IsCylinder (A : Set LatticeConfiguration) : Prop :=
  ∃ F : Finset Edge, DependsOn F A

theorem DependsOn.compl {E : Set Edge} {A : Set LatticeConfiguration}
    (h : DependsOn E A) : DependsOn E Aᶜ := by
  intro ω η hω
  exact not_congr (h ω η hω)

theorem DependsOn.inter {E F : Set Edge} {A B : Set LatticeConfiguration}
    (hA : DependsOn E A) (hB : DependsOn F B) : DependsOn (E ∪ F) (A ∩ B) := by
  intro ω η hω
  exact and_congr (hA ω η (fun e he => hω e (Or.inl he)))
    (hB ω η (fun e he => hω e (Or.inr he)))

theorem IsCylinder.compl {A : Set LatticeConfiguration} (h : IsCylinder A) :
    IsCylinder Aᶜ := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, hF.compl⟩

theorem IsCylinder.inter {A B : Set LatticeConfiguration}
    (hA : IsCylinder A) (hB : IsCylinder B) : IsCylinder (A ∩ B) := by
  obtain ⟨E, hE⟩ := hA
  obtain ⟨F, hF⟩ := hB
  exact ⟨E ∪ F, by simpa using hE.inter hF⟩

theorem isCylinder_coordinate (e : Edge) (b : Bool) :
    IsCylinder {ω : LatticeConfiguration | ω e = b} := by
  refine ⟨{e}, ?_⟩
  intro ω η hω
  simp_all

theorem isCylinder_allOpen (F : Finset Edge) :
    IsCylinder (LatticeConfiguration.allOpen F) := by
  refine ⟨F, ?_⟩
  intro ω η hω
  change _ ↔ ∀ e ∈ F, η e = true
  constructor <;> intro h e he
  · rw [← hω e he]; exact h e he
  · simp [*]

theorem IsCylinder.isClopen {A : Set LatticeConfiguration} (hA : IsCylinder A) :
    IsClopen A := by
  obtain ⟨F, hF⟩ := hA
  let restrict : LatticeConfiguration → (F → Bool) := fun ω e => ω e
  let extend : (F → Bool) → LatticeConfiguration :=
    fun ξ e => if he : e ∈ F then ξ ⟨e, he⟩ else false
  have heq : A = restrict ⁻¹' (extend ⁻¹' A) := by
    ext ω
    exact hF ω (extend (restrict ω)) (by
      aesop)
  rw [heq]
  exact (isClopen_discrete (extend ⁻¹' A)).preimage (continuous_pi fun e => continuous_apply e.val)

theorem IsCylinder.measurableSet {A : Set LatticeConfiguration} (hA : IsCylinder A) :
    MeasurableSet A := hA.isClopen.isOpen.measurableSet

/-- The two actual finite-box laws, with their respective exterior extensions. -/
def boxMeasure (θ : Parameters) (i : Fin 2) (c : LatticeVertex) (r : ℕ) :
    ProbabilityMeasure LatticeConfiguration :=
  if i = 0 then boxProbabilityMeasure θ c r else wiredBoxProbabilityMeasure θ c r

theorem boxMeasure_tendsto (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ) :
    Tendsto (boxMeasure θ i (0, 0)) atTop
      (𝓝 ⟨μ, hμ.1⟩) := by
  fin_cases i
  · exact free_box_exhaustion θ μ hμ (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested origin_latticeBox_exhaustive
  · exact wired_box_exhaustion θ μ hμ (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested origin_latticeBox_exhaustive

theorem tendsto_cylinder_probability (θ : Parameters) (i : Fin 2)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ)
    {A : Set LatticeConfiguration} (hA : IsCylinder A) :
    Tendsto (fun n => (boxMeasure θ i (0, 0) n : Measure LatticeConfiguration).real A)
      atTop (𝓝 (μ.real A)) := 
  (NNReal.continuous_coe.tendsto _).comp (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (boxMeasure_tendsto θ i μ hμ) hA.isClopen)

/-- A cylinder whose finite support lies in the specified edge set. -/
def SupportedCylinder (E : Set Edge) (A : Set LatticeConfiguration) : Prop :=
  ∃ F : Finset Edge, (F : Set Edge) ⊆ E ∧ DependsOn F A

theorem SupportedCylinder.isCylinder {E : Set Edge} {A : Set LatticeConfiguration}
    (h : SupportedCylinder E A) : IsCylinder A := by
  obtain ⟨F, _, hF⟩ := h
  solve_by_elim

theorem SupportedCylinder.compl {E : Set Edge} {A : Set LatticeConfiguration}
    (h : SupportedCylinder E A) : SupportedCylinder E Aᶜ := by
  obtain ⟨F, hFE, hF⟩ := h
  exact ⟨F, hFE, hF.compl⟩

theorem SupportedCylinder.union {E : Set Edge} {A B : Set LatticeConfiguration}
    (hA : SupportedCylinder E A) (hB : SupportedCylinder E B) : SupportedCylinder E (A ∪ B) := by
  obtain ⟨F, hFE, hF⟩ := hA
  obtain ⟨G, hGE, hG⟩ := hB
  refine ⟨F ∪ G, ?_, ?_⟩
  · simp_all
  · intro ω η hω
    exact or_congr (hF ω η (fun e he => hω e (by simp [he])))
      (hG ω η (fun e he => hω e (by simp [he])))

theorem supportedCylinder_isSetAlgebra (E : Set Edge) :
    IsSetAlgebra {A | SupportedCylinder E A} where
  empty_mem := ⟨∅, by simp, fun _ _ _ => Iff.rfl⟩
  compl_mem := fun {_} h => h.compl
  union_mem := fun {_ _} hA => hA.union

/-- The sigma algebra of events which read only edges in `E`. -/
abbrev edgeSigma (E : Set Edge) : MeasurableSpace LatticeConfiguration :=
  generateFrom {A | SupportedCylinder E A}

theorem edgeSigma_le (E : Set Edge) :
    edgeSigma E ≤ MeasurableSpace.pi :=
  generateFrom_le fun _ h => h.isCylinder.measurableSet

def edgeProjection (E : Set Edge) (ω : LatticeConfiguration) : LatticeConfiguration :=
  fun e => if e ∈ E then ω e else false

theorem edgeProjection_measurable (E : Set Edge) :
    @Measurable LatticeConfiguration LatticeConfiguration (edgeSigma E) inferInstance
      (edgeProjection E) := by
  let := edgeSigma E
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ E
  · have hcoord : @Measurable LatticeConfiguration Bool (edgeSigma E) inferInstance
        (fun ω => ω e) := by
      apply measurable_to_bool
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{e}, ?_, ?_⟩
      · simpa using he
      · intro ω η hω
        simp_all
    simpa [edgeProjection, he] using hcoord
  · simp [edgeProjection, he]

theorem DependsOn.measurable_edgeSigma {E : Set Edge} {A : Set LatticeConfiguration}
    (hdep : DependsOn E A) (hA : MeasurableSet A) : MeasurableSet[edgeSigma E] A := by
  have heq : A = edgeProjection E ⁻¹' A := by
    ext ω
    exact hdep ω (edgeProjection E ω) (by
      intro e he
      simp [edgeProjection, he])
  rw [heq]
  exact edgeProjection_measurable E hA

/-- Approximation can preserve an arbitrary allowed set of coordinates. In
particular, an event independent of one edge admits independent cylinders as
approximants. -/
theorem exists_supportedCylinder_approx (μ : Measure LatticeConfiguration) [IsFiniteMeasure μ]
    (E : Set Edge) {A : Set LatticeConfiguration} (hA : MeasurableSet A)
    (hdep : DependsOn E A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C, SupportedCylinder E C ∧ μ (C ∆ A) < ε := by
  have hAE := hdep.measurable_edgeSigma hA
  obtain ⟨C, hC, hCA⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    LatticeConfiguration (edgeSigma E) (μ.trim (edgeSigma_le E)) inferInstance
    {C | SupportedCylinder E C} (supportedCylinder_isSetAlgebra E).isSetRing
    (by
      refine ⟨{univ}, Set.countable_singleton _, ?_, by simp⟩
      simpa using (supportedCylinder_isSetAlgebra E).univ_mem) rfl A hAE ε hε
  refine ⟨C, hC, ?_⟩
  rwa [trim_measurableSet_eq (edgeSigma_le E) ((MeasurableSpace.measurableSet_generateFrom hC).symmDiff hAE)] at hCA

theorem exists_cylinder_approx (μ : Measure LatticeConfiguration) [IsFiniteMeasure μ]
    {A : Set LatticeConfiguration} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, IsCylinder C ∧ μ.real (C ∆ A) < ε := by
  obtain ⟨C, hC, hCA⟩ := exists_supportedCylinder_approx μ univ hA
    (fun ω η hω => by
      have hh := funext fun e => hω e (mem_univ _)
      simp_all) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨C, hC.isCylinder, ?_⟩
  simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hCA

theorem abs_measureReal_sub_le_symmDiff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) := by
  have h := (MeasuredSets.lipschitzWith_measureReal (μ := μ)).dist_le_mul
    ⟨A, hA⟩ ⟨B, hB⟩
  aesop

end PottsDiscontinuity.RCInfinite

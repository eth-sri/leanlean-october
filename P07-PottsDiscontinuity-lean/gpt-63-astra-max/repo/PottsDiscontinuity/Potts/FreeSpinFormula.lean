module

public import PottsDiscontinuity.Potts.GhostCylinderPartition

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Potts

open Classical MeasureTheory Filter Topology

/-- Equality of two finite-valued spins is the disjoint sum over their common colour. -/
theorem measureReal_same_colour_sum {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    [MeasurableSingletonClass C] [Fintype C] (μ : Measure X) [IsFiniteMeasure μ]
    (f g : X → C) (hf : Measurable f) (hg : Measurable g) :
    μ.real {x | f x = g x} = ∑ c : C, μ.real {x | f x = c ∧ g x = c} := by
  have he : {x | f x = g x} = ⋃ c ∈ Finset.univ, {x | f x = c ∧ g x = c} := by
    ext x
    aesop
  rw [he]
  exact measureReal_biUnion_finset (by
    intro c _ d _ hcd
    grind) (fun c _ =>
    (hf (measurableSet_singleton c)).inter (hg (measurableSet_singleton c)))

section

/-!
# Free Edwards–Sokal coupling for the frozen finite Potts law

Boundary index zero makes every literal boundary field vanish, because the
spin palette is `{1,...,q}`. The spin and bond marginals below are the frozen
`pottsProb` and `rcProb`, with no change of Hamiltonian or vertex carrier.
-/

local instance freeVertexDecidableEq (V : Finset (ℤ × ℤ)) :
    DecidableEq ↥(V : Set (ℤ × ℤ)) := fun _ _ => Classical.propDecidable _

local instance freeVertexFintype (V : Finset (ℤ × ℤ)) :
    Fintype ↥(V : Set (ℤ × ℤ)) := Fintype.ofFinite _

local instance freeEdgeDecidableEq (V : Finset (ℤ × ℤ)) :
    DecidableEq (squareLattice.induce V).edgeSet :=
  fun _ _ => Classical.propDecidable _

local instance freeEdgeFintype (V : Finset (ℤ × ℤ)) :
    Fintype (squareLattice.induce V).edgeSet := Fintype.ofFinite _

/-- With boundary index zero, the literal boundary field is identically zero. -/
theorem freeGibbsWeight_eq (q : ℕ) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (σ : SpinConfiguration q V) :
    constraintGibbsWeight β (edgeAgreement (squareLattice.induce V)) σ =
      Real.exp (-β * pottsHamiltonian q V 0 σ) := by
  have hz (x : ↥V) : ¬ (σ x : ℕ) = 0 := by
    grind
  simp only [constraintGibbsWeight, pottsHamiltonian, Fin.val_zero, hz, and_false,
    ↓reduceIte, Finset.sum_const_zero, sub_zero, neg_mul_neg, edgeAgreement]
  congr 1
  apply congrArg
  apply Finset.sum_congr (by ext e; simp)
  intro e _
  congr 1

/-- The free normalized graph Gibbs weight is the exact frozen Potts mass. -/
theorem freeGibbsProbability_eq_pottsProb (q : ℕ) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (σ : SpinConfiguration q V) :
    constraintGibbsWeight β (edgeAgreement (squareLattice.induce V)) σ /
        ∑ τ : SpinConfiguration q V,
          constraintGibbsWeight β (edgeAgreement (squareLattice.induce V)) τ =
      pottsProb q V β 0 σ := by
  simp only [freeGibbsWeight_eq, pottsProb]
  congr 1
  apply Finset.sum_congr (by ext τ; simp)
  intro τ _
  rfl

theorem freeConfigurationProbability_eq_rcProb (q : ℕ) (hq : 2 ≤ q)
    (V : Finset (ℤ × ℤ)) (β : ℝ) (hβ : 0 < β)
    (ω : (squareLattice.induce V).edgeSet → Bool) :
    FK.configurationProbability _ (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅)
        (FK.boolConfigurationEquiv _ ω) =
      rcProb V (fkParameters q hq β hβ).toP (fkParameters q hq β hβ).toQ 0 ω :=
  FK.configurationProbability_eq_rcProb (fkParameters q hq β hβ) V 0 ω

theorem pottsProb_free_event_eq_clusterMixture (q : ℕ) (hq : 2 ≤ q)
    (V : Finset (ℤ × ℤ)) (β : ℝ) (hβ : 0 < β) (s : Set (SpinConfiguration q V)) :
    (∑ σ : SpinConfiguration q V, if σ ∈ s then pottsProb q V β 0 σ else 0) =
      ∑ ω : (squareLattice.induce V).edgeSet → Bool,
        rcProb V (fkParameters q hq β hβ).toP (fkParameters q hq β hβ).toQ 0 ω *
          ∑ σ : SpinConfiguration q V,
            if σ ∈ s then clusterColoringProbability (rcOpenGraph V ω).reachableSetoid σ else 0 := by
  simpa only [freeGibbsProbability_eq_pottsProb, freeConfigurationProbability_eq_rcProb,
    FK.rcOpenGraph_eq] using
    graphGibbsProbability_event_eq_clusterMixture
      (squareLattice.induce V) q hq β hβ s

/-- Exact free cylinder formula: the integrand depends only on the connection
partition of the observed vertices. -/
theorem pottsProb_free_cylinder (q : ℕ) (hq : 2 ≤ q)
    (V : Finset (ℤ × ℤ)) (β : ℝ) (hβ : 0 < β)
    {A : Type*} (v : A → ↥(V : Set (ℤ × ℤ))) (ξ : A → Set.Icc 1 q) :
    (∑ σ : SpinConfiguration q V, if ∀ a, σ (v a) = ξ a then pottsProb q V β 0 σ else 0) =
      ∑ ω : (squareLattice.induce V).edgeSet → Bool,
        rcProb V (fkParameters q hq β hβ).toP (fkParameters q hq β hβ).toQ 0 ω *
          clusterCylinderProbability (rcOpenGraph V ω).reachableSetoid v ξ := by
  let : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  simpa [Set.mem_ofPred_eq, clusterColoringProbability_cylinder] using
    pottsProb_free_event_eq_clusterMixture q hq V β hβ {σ | ∀ a, σ (v a) = ξ a}

end

/-! Literal positive-boundary Potts limits and merged Edwards–Sokal colouring. -/

theorem wired_potts_cylinder_tendsto (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (φ : ProbabilityMeasure FK.LatticeConfiguration)
    (hφ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0)) atTop (𝓝 φ))
    (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) :
    Tendsto (fun n => (pottsBoxProbabilityMeasure q hq β hβ i n).toMeasure.real (spinCylinder q A ξ))
      atTop (𝓝 (wiredESCylinder q φ.toMeasure i hi A ξ)) := by
  have ht := wired_partitionExpectation_tendsto q hq β hβ φ hφ
    (Option.map (fun a : ↥A => a.val))
    (fun R => pinnedClusterCylinderProbability R some (fun a : ↥A => ξ a.val) none (boundaryColor q i hi))
  apply ht.congr'
  have hs : ∀ᶠ n : ℕ in atTop, A ⊆ box n :=
    (eventually_all_finset A).mpr (fun x _ => FK.eventually_mem_box x)
  filter_upwards [hs, eventually_gt_atTop 0] with n hn hn0
  rw [← spinObservationEvent_subtype]
  exact ((pottsBoxProbabilityMeasure_observed q hq β hβ i n (fun a : ↥A => a.val)
    (fun a => hn a.property) (fun a : ↥A => ξ a.val)).trans
    (potts_ghost_cylinder_eq_partitionExpectation q hq β hβ i hi n hn0 (fun a : ↥A => a.val)
      (fun a => hn a.property) (fun a : ↥A => ξ a.val))).symm

/-- The paper's literal boundary Hamiltonian has a full Potts box limit; its
cylinders are given by colouring finite wired clusters uniformly and every
infinite cluster with the prescribed boundary colour. -/
theorem exists_wired_potts_limit_with_colouring (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) :
    ∃ (φ : ProbabilityMeasure FK.LatticeConfiguration) (μ : ProbabilityMeasure (SpinSpace q)),
      IsRCInfiniteVolumeLimit (fkParameters q hq β hβ).toP (fkParameters q hq β hβ).toQ 1 φ.toMeasure ∧
      IsPottsInfiniteVolumeLimit q β i μ.toMeasure ∧
      IsWiredEdwardsSokalColouring q φ.toMeasure i hi μ.toMeasure := by
  obtain ⟨φ, hφ⟩ := FK.wiredBoxProbabilityMeasure_exists_limit (fkParameters q hq β hβ)
  obtain ⟨μ, hμ, hcyl⟩ := potts_limit_of_cylinder_limits q hq β hβ i
    (wiredESCylinder q φ.toMeasure i hi) (wired_potts_cylinder_tendsto q hq β hβ i hi φ hφ)
  exact ⟨φ, μ, FK.isRCInfiniteVolumeLimit_of_wiredBox_tendsto _ φ hφ, hμ, μ.prop, hcyl⟩

section

variable {A : Type*} [Fintype A]

theorem infiniteFreePartition_measurableSet (v : A → ℤ × ℤ) (R : Setoid A) :
    MeasurableSet {ω | infiniteFreePartition v ω = R} := by
  apply partition_event_measurable
  intro a b
  have he : {ω | infiniteFreePartition v ω a b} = infiniteFreeDataEvent {(v a, v b)} := by
    ext ω; simp [infiniteFreeDataEvent]; rfl
  rw [he, ← iUnion_freeDataEvent]
  exact MeasurableSet.iUnion (fun n => (freeDataEvent_isClopen n _).isOpen.measurableSet)

theorem infiniteWiredPartition_measurableSet (v : A → Option (ℤ × ℤ)) (R : Setoid A) :
    MeasurableSet {ω | infiniteWiredPartition v ω = R} := by
  apply partition_event_measurable
  intro a b
  have he : {ω | infiniteWiredPartition v ω a b} = infiniteMergedDataEvent {(v a, v b)} := by
    ext ω; simp [infiniteMergedDataEvent]; rfl
  rw [he, ← iInter_wiredDataEvent]
  exact MeasurableSet.iInter (fun n => (wiredDataEvent_isClopen n _).isOpen.measurableSet)

end

section

attribute [local instance] FK.configurationMeasurableSpace

/-! The exact finite free Potts cylinder is a function of the observed FK partition. -/

local instance cylinderVertexDecidableEq (V : Finset (ℤ × ℤ)) :
    DecidableEq ↥(V : Set (ℤ × ℤ)) := fun _ _ => Classical.propDecidable _
local instance cylinderVertexFintype (V : Finset (ℤ × ℤ)) :
    Fintype ↥(V : Set (ℤ × ℤ)) := Fintype.ofFinite _
local instance cylinderEdgeDecidableEq (V : Finset (ℤ × ℤ)) :
    DecidableEq (squareLattice.induce V).edgeSet := fun _ _ => Classical.propDecidable _
local instance cylinderEdgeFintype (V : Finset (ℤ × ℤ)) :
    Fintype (squareLattice.induce V).edgeSet := Fintype.ofFinite _
local instance freeCylinderDiscrete {V : Type*} (G : SimpleGraph V) :
    DiscreteMeasurableSpace (FK.Configuration G) := ⟨fun _ => trivial⟩

variable {A : Type*} [Fintype A]

theorem potts_free_cylinder_eq_partitionExpectation
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (n : ℕ)
    (v : A → ℤ × ℤ) (hv : ∀ a, v a ∈ box n) (ξ : A → Set.Icc 1 q) :
    (∑ σ : SpinConfiguration q (box n),
      if ∀ a, σ ⟨v a, hv a⟩ = ξ a then pottsProb q (box n) β 0 σ else 0) =
    partitionExpectation (closedBoxProbabilityMeasure (fkParameters q hq β hβ) n).toMeasure
      (observedFreePartition v n) (fun R => clusterCylinderProbability R id ξ) := by
  trans ∑ ω : (squareLattice.induce (box n)).edgeSet → Bool,
    rcProb (box n) (fkParameters q hq β hβ).toP (fkParameters q hq β hβ).toQ 0 ω *
      clusterCylinderProbability (rcOpenGraph (box n) ω).reachableSetoid (fun a => ⟨v a, hv a⟩) ξ
  · apply Eq.trans _ (pottsProb_free_cylinder q hq (box n) β hβ (fun a => ⟨v a, hv a⟩) ξ)
    apply Finset.sum_congr
    · rfl
    · intro σ _
      split_ifs <;> rfl
  symm
  change partitionExpectation (((FK.law _ (fkParameters q hq β hβ)
    (FK.frozenBoundaryCondition (box n) 0)).map (closedExtension (box n))).toMeasure)
    (observedFreePartition v n) _ = _
  rw [partitionExpectation_map _ _ measurable_from_top _ _ (by
    intro a b
    have he : {ω | observedFreePartition v n ω a b} = freeDataEvent n {(v a, v b)} := by
      ext ω; simp [freeDataEvent]; rfl
    rw [he]
    exact (freeDataEvent_isClopen _ _).isOpen.measurableSet), partitionExpectation_pmf,
    ← (FK.boolConfigurationEquiv (squareLattice.induce (box n))).sum_comp]
  apply Finset.sum_congr
  · rfl
  · intro ω _
    rw [FK.law_apply, ENNReal.toReal_ofReal (FK.configurationProbability_pos _ _ _ _).le,
      FK.configurationProbability_eq_rcProb]
    have hR : observedFreePartition v n
        (closedExtension (box n) (FK.boolConfigurationEquiv _ ω)) =
        (rcOpenGraph (box n) ω).reachableSetoid.comap (fun a => ⟨v a, hv a⟩) := by
      apply Setoid.ext
      intro a b
      change (localFreeGraph (rcInfiniteOpenGraph (closedExtension (box n) (FK.boolConfigurationEquiv _ ω))) n).Reachable
        (v a) (v b) ↔ _
      rw [localFreeGraph_reachable_inside n _ ⟨v a, hv a⟩ ⟨v b, hv b⟩,
        boxObservation_closedExtension_self, FK.rcOpenGraph_eq]
      rfl
    simp [Function.comp_def, hR, clusterCylinderProbability_factor]

end

section

/-! Free Potts box limits and their Edwards–Sokal colouring identification. -/

local instance freeLimitVertexDecidableEq (V : Finset (ℤ × ℤ)) :
    DecidableEq ↥(V : Set (ℤ × ℤ)) := fun _ _ => Classical.propDecidable _
local instance freeLimitVertexFintype (V : Finset (ℤ × ℤ)) :
    Fintype ↥(V : Set (ℤ × ℤ)) := Fintype.ofFinite _

theorem free_potts_cylinder_tendsto (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (φ : ProbabilityMeasure FK.LatticeConfiguration)
    (hφ : Tendsto (FK.boxProbabilityMeasure (fkParameters q hq β hβ) (0, 0)) atTop (𝓝 φ))
    (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) :
    Tendsto (fun n => (pottsBoxProbabilityMeasure q hq β hβ 0 n).toMeasure.real (spinCylinder q A ξ))
      atTop (𝓝 (freeESCylinder q φ.toMeasure A ξ)) := by
  have ht := free_partitionExpectation_tendsto (fkParameters q hq β hβ) φ hφ
    (fun a : ↥A => a.val) (fun R => clusterCylinderProbability R id (fun a : ↥A => ξ a.val))
  apply ht.congr'
  have hs : ∀ᶠ n : ℕ in atTop, A ⊆ box n :=
    (eventually_all_finset A).mpr (fun x _ => FK.eventually_mem_box x)
  filter_upwards [hs] with n hn
  rw [← spinObservationEvent_subtype]
  exact ((pottsBoxProbabilityMeasure_observed q hq β hβ 0 n (fun a : ↥A => a.val)
    (fun a => hn a.property) (fun a : ↥A => ξ a.val)).trans
    (potts_free_cylinder_eq_partitionExpectation q hq β hβ n (fun a : ↥A => a.val)
      (fun a => hn a.property) (fun a : ↥A => ξ a.val))).symm

/-- An actual free RC box limit and an actual free Potts box limit, with the
law of every Potts cylinder given by independent uniform cluster colouring. -/
theorem exists_free_potts_limit_with_colouring (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) :
    ∃ (φ : ProbabilityMeasure FK.LatticeConfiguration) (μ : ProbabilityMeasure (SpinSpace q)),
      IsRCInfiniteVolumeLimit (fkParameters q hq β hβ).toP (fkParameters q hq β hβ).toQ 0 φ.toMeasure ∧
      IsPottsInfiniteVolumeLimit q β 0 μ.toMeasure ∧
      IsFreeEdwardsSokalColouring q φ.toMeasure μ.toMeasure := by
  obtain ⟨φ, hφ, _⟩ := FK.Internal.freeBoxLimit_existsUnique
  have hw := hφ (fun _ => (0, 0)) (fun n => n)
    FK.origin_latticeBox_nested FK.origin_latticeBox_exhaustive
  obtain ⟨μ, hμ, hcyl⟩ := potts_limit_of_cylinder_limits q hq β hβ 0
    (freeESCylinder q φ.toMeasure) (free_potts_cylinder_tendsto q hq β hβ φ hw)
  exact ⟨φ, μ, FK.isRCInfiniteVolumeLimit_of_freeBox_tendsto _ φ hw, hμ, μ.prop, hcyl⟩

end

section

/-! General finite observations of any free Potts box limit. -/

local instance freeObservationVertexDecidableEq (V : Finset (ℤ × ℤ)) :
    DecidableEq ↥(V : Set (ℤ × ℤ)) := fun _ _ => Classical.propDecidable _
local instance freeObservationVertexFintype (V : Finset (ℤ × ℤ)) :
    Fintype ↥(V : Set (ℤ × ℤ)) := Fintype.ofFinite _

/-- The colouring formula holds for any finite family of observations, including
repeated vertices, under any frozen free Potts box limit. -/
theorem free_spin_observation_formula {A : Type*} [Fintype A]
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (φ : ProbabilityMeasure FK.LatticeConfiguration)
    (hφ : Tendsto (FK.boxProbabilityMeasure (fkParameters q hq β hβ) (0, 0)) atTop (𝓝 φ))
    (μ : ProbabilityMeasure (SpinSpace q)) (hμ : IsPottsInfiniteVolumeLimit q β 0 μ.toMeasure)
    (v : A → ℤ × ℤ) (ξ : A → Set.Icc 1 q) :
    μ.toMeasure.real (spinObservationEvent q v ξ) =
      partitionExpectation φ.toMeasure (infiniteFreePartition v) (fun R => clusterCylinderProbability R id ξ) := by
  have hp := free_partitionExpectation_tendsto (fkParameters q hq β hβ) φ hφ v
    (fun R => clusterCylinderProbability R id ξ)
  have hfinite : Tendsto (fun n => (pottsBoxProbabilityMeasure q hq β hβ 0 n).toMeasure.real
      (spinObservationEvent q v ξ)) atTop
      (𝓝 (partitionExpectation φ.toMeasure (infiniteFreePartition v) (fun R => clusterCylinderProbability R id ξ))) := by
    apply hp.congr'
    filter_upwards [Filter.eventually_all.mpr (fun a => FK.eventually_mem_box (v a))] with n hn
    exact ((pottsBoxProbabilityMeasure_observed q hq β hβ 0 n v hn ξ).trans
      (potts_free_cylinder_eq_partitionExpectation q hq β hβ n v hn ξ)).symm
  exact tendsto_nhds_unique (NNReal.continuous_coe.continuousAt.tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (box_tendsto_of_isPottsInfiniteVolumeLimit q hq β hβ 0 μ hμ) (spinObservationEvent_isClopen q v ξ))) hfinite

end

/-! Corrected consequence 3: the free spin correlation and actual RC connectivity. -/

/-- The corrected free two-spin formula, including coincident vertices. The
RC law is the free box limit at `p = 1 - exp (-β)`. -/
theorem free_spin_correlation (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (φ : ProbabilityMeasure FK.LatticeConfiguration)
    (hφ : Tendsto (FK.boxProbabilityMeasure (fkParameters q hq β hβ) (0, 0)) atTop (𝓝 φ))
    (μ : ProbabilityMeasure (SpinSpace q)) (hμ : IsPottsInfiniteVolumeLimit q β 0 μ.toMeasure)
    (x y : ℤ × ℤ) :
    μ.toMeasure.real {σ | σ x = σ y} =
      1 / q + (1 - 1 / q) *
        φ.toMeasure.real {ω | (rcInfiniteOpenGraph ω).Reachable x y} := by
  let v : Bool → ℤ × ℤ := fun b => if b then y else x
  have hp (c : Set.Icc 1 q) : μ.toMeasure.real {σ | σ x = c ∧ σ y = c} =
      ((q : ℝ) ^ 2)⁻¹ + ((q : ℝ)⁻¹ - ((q : ℝ) ^ 2)⁻¹) *
        φ.toMeasure.real {ω | (rcInfiniteOpenGraph ω).Reachable x y} := by
    have he : {σ : SpinSpace q | σ x = c ∧ σ y = c} = spinObservationEvent q v (fun _ => c) := by
      simp [spinObservationEvent, v]
    rw [he, free_spin_observation_formula q hq β hβ φ hφ μ hμ v (fun _ => c)]
    have hk : (fun R : Setoid Bool => clusterCylinderProbability R id (fun _ => c)) =
        fun R => ((q : ℝ) ^ 2)⁻¹ + ((q : ℝ)⁻¹ - ((q : ℝ) ^ 2)⁻¹) *
          (if R false true then 1 else 0) := by
      funext R
      rw [free_two_point_kernel]
      by_cases h : R false true <;> simp only [h, ite_true, ite_false] <;> ring
    rw [hk, partitionExpectation_affine_indicator φ.toMeasure (infiniteFreePartition v)
      (infiniteFreePartition_measurableSet v)]
    rfl
  rw [measureReal_same_colour_sum μ.toMeasure (fun σ : SpinSpace q => σ x) (fun σ => σ y)
    (measurable_pi_apply x) (measurable_pi_apply y)]
  simp_rw [hp]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_pottsColors, nsmul_eq_mul]
  field_simp

/-! General finite marked observations of any literal positive-boundary Potts limit. -/

theorem wired_spin_observation_formula {A : Type*} [Fintype A]
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (φ : ProbabilityMeasure FK.LatticeConfiguration)
    (hφ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0)) atTop (𝓝 φ))
    (μ : ProbabilityMeasure (SpinSpace q)) (hμ : IsPottsInfiniteVolumeLimit q β i μ.toMeasure)
    (v : A → ℤ × ℤ) (ξ : A → Set.Icc 1 q) :
    μ.toMeasure.real (spinObservationEvent q v ξ) =
      partitionExpectation φ.toMeasure (infiniteWiredPartition (Option.map v))
        (fun R => pinnedClusterCylinderProbability R some ξ none (boundaryColor q i hi)) := by
  have hp := wired_partitionExpectation_tendsto q hq β hβ φ hφ (Option.map v)
    (fun R => pinnedClusterCylinderProbability R some ξ none (boundaryColor q i hi))
  have hfinite : Tendsto (fun n => (pottsBoxProbabilityMeasure q hq β hβ i n).toMeasure.real
      (spinObservationEvent q v ξ)) atTop
      (𝓝 (partitionExpectation φ.toMeasure (infiniteWiredPartition (Option.map v))
        (fun R => pinnedClusterCylinderProbability R some ξ none (boundaryColor q i hi)))) := by
    apply hp.congr'
    filter_upwards [Filter.eventually_all.mpr (fun a => FK.eventually_mem_box (v a)), eventually_gt_atTop 0] with n hn hn0
    exact ((pottsBoxProbabilityMeasure_observed q hq β hβ i n v hn ξ).trans
      (potts_ghost_cylinder_eq_partitionExpectation q hq β hβ i hi n hn0 v hn ξ)).symm
  exact tendsto_nhds_unique (NNReal.continuous_coe.continuousAt.tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (box_tendsto_of_isPottsInfiniteVolumeLimit q hq β hβ i μ hμ) (spinObservationEvent_isClopen q v ξ))) hfinite

/-! Corrected consequence 2: the boundary-colour probability and wired percolation. -/

/-- The corrected `(1 - 1/q)` coefficient, for any observed vertex. The RC law
is the wired box limit at `p = 1 - exp (-β)`. -/
theorem wired_spin_probability (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (φ : ProbabilityMeasure FK.LatticeConfiguration)
    (hφ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0)) atTop (𝓝 φ))
    (μ : ProbabilityMeasure (SpinSpace q)) (hμ : IsPottsInfiniteVolumeLimit q β i μ.toMeasure)
    (x : ℤ × ℤ) :
    μ.toMeasure.real {σ | (σ x : ℕ) = i} =
      1 / q + (1 - 1 / q) *
        φ.toMeasure.real {ω | clusterIsInfinite (rcInfiniteOpenGraph ω) x} := by
  let v : Unit → ℤ × ℤ := fun _ => x
  let c := boundaryColor q i hi
  have he : {σ : SpinSpace q | (σ x : ℕ) = i} = spinObservationEvent q v (fun _ => c) := by
    simp [spinObservationEvent, v, c, boundaryColor, Subtype.ext_iff]
  rw [he, wired_spin_observation_formula q hq β hβ i hi φ hφ μ hμ v (fun _ => c)]
  have hk : (fun R : Setoid (Option Unit) => pinnedClusterCylinderProbability R some (fun _ => c) none c) =
      fun R => (q : ℝ)⁻¹ + (1 - (q : ℝ)⁻¹) * (if R (some PUnit.unit) none then 1 else 0) := by
    funext R
    rw [wired_one_point_kernel]
    by_cases h : R (some PUnit.unit) none <;> simp only [h, ite_true, ite_false] <;> ring
  rw [hk, partitionExpectation_affine_indicator φ.toMeasure (infiniteWiredPartition (Option.map v))
    (infiniteWiredPartition_measurableSet (Option.map v))]
  have hE : {ω | infiniteWiredPartition (Option.map v) ω (some PUnit.unit) none} =
      {ω | clusterIsInfinite (rcInfiniteOpenGraph ω) x} := by
    ext ω
    exact infiniteMergedSetoid_some_none ..
  simp [hE]

/-- The origin-spin version of corrected consequence 2 in Theorem 3.19. -/
theorem wired_origin_spin_probability (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (φ : ProbabilityMeasure FK.LatticeConfiguration)
    (hφ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0)) atTop (𝓝 φ))
    (μ : ProbabilityMeasure (SpinSpace q)) (hμ : IsPottsInfiniteVolumeLimit q β i μ.toMeasure) :
    μ.toMeasure.real {σ | (σ (0, 0) : ℕ) = i} =
      1 / q + (1 - 1 / q) *
        φ.toMeasure.real {ω | clusterIsInfinite (rcInfiniteOpenGraph ω) (0, 0)} :=
  wired_spin_probability q hq β hβ i hi φ hφ μ hμ (0, 0)

end PottsDiscontinuity.Potts

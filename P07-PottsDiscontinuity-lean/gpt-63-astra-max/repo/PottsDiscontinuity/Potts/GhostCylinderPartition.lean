module

public import PottsDiscontinuity.Potts.ConditionedConnectionLimit

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Potts

open Classical MeasureTheory Filter Topology

section

variable {A : Type*} [Fintype A]

/-! Distributions and expectations of finite observed connection partitions. -/

def observedFreePartition (v : A → ℤ × ℤ) (n : ℕ) (ω : FK.LatticeConfiguration) : Setoid A :=
  (localFreeGraph (rcInfiniteOpenGraph ω) n).reachableSetoid.comap v

def infiniteFreePartition (v : A → ℤ × ℤ) (ω : FK.LatticeConfiguration) : Setoid A :=
  (rcInfiniteOpenGraph ω).reachableSetoid.comap v

def observedWiredPartition (v : A → Option (ℤ × ℤ)) (n : ℕ) (ω : FK.LatticeConfiguration) : Setoid A :=
  (localWiredSetoid (rcInfiniteOpenGraph ω) (n + 1)).comap v

def infiniteWiredPartition (v : A → Option (ℤ × ℤ)) (ω : FK.LatticeConfiguration) : Setoid A :=
  (infiniteMergedSetoid (rcInfiniteOpenGraph ω)).comap v

omit [Fintype A] in
private theorem observedFree_moment_event (v : A → ℤ × ℤ) (n : ℕ) (F : Finset (A × A)) :
    {ω | ∀ z ∈ F, observedFreePartition v n ω z.1 z.2} =
      freeDataEvent n (F.image (fun z => (v z.1, v z.2))) := by
  ext ω
  change (∀ z ∈ F, (localFreeGraph (rcInfiniteOpenGraph ω) n).Reachable (v z.1) (v z.2)) ↔ _
  constructor
  · intro h z hz
    grind
  · intro h z hz
    exact h _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)

omit [Fintype A] in
private theorem infiniteFree_moment_event (v : A → ℤ × ℤ) (F : Finset (A × A)) :
    {ω | ∀ z ∈ F, infiniteFreePartition v ω z.1 z.2} =
      infiniteFreeDataEvent (F.image (fun z => (v z.1, v z.2))) := by
  ext ω
  change (∀ z ∈ F, (rcInfiniteOpenGraph ω).Reachable (v z.1) (v z.2)) ↔ _
  constructor
  · intro h z hz
    grind
  · intro h z hz
    exact h _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)

omit [Fintype A] in
private theorem observedWired_moment_event (v : A → Option (ℤ × ℤ)) (n : ℕ) (F : Finset (A × A)) :
    {ω | ∀ z ∈ F, observedWiredPartition v n ω z.1 z.2} =
      wiredDataEvent (n + 1) (F.image (fun z => (v z.1, v z.2))) := by
  ext ω
  change (∀ z ∈ F, localWiredSetoid (rcInfiniteOpenGraph ω) (n + 1) (v z.1) (v z.2)) ↔ _
  constructor
  · intro h z hz
    grind
  · intro h z hz
    exact h _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)

omit [Fintype A] in
private theorem infiniteWired_moment_event (v : A → Option (ℤ × ℤ)) (F : Finset (A × A)) :
    {ω | ∀ z ∈ F, infiniteWiredPartition v ω z.1 z.2} =
      infiniteMergedDataEvent (F.image (fun z => (v z.1, v z.2))) := by
  ext ω
  change (∀ z ∈ F, infiniteMergedSetoid (rcInfiniteOpenGraph ω) (v z.1) (v z.2)) ↔ _
  constructor
  · intro h z hz
    grind
  · intro h z hz
    exact h _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)

theorem free_observed_partition_tendsto (θ : FK.Parameters)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.boxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ))
    (v : A → ℤ × ℤ) (R : Setoid A) :
    Tendsto (fun n => (closedBoxProbabilityMeasure θ n).toMeasure.real
      {ω | observedFreePartition v n ω = R}) atTop
      (𝓝 (μ.toMeasure.real {ω | infiniteFreePartition v ω = R})) := by
  apply partition_probability_tendsto
  · intro n a b
    have he : {ω | observedFreePartition v n ω a b} = freeDataEvent n {(v a, v b)} := by
      ext ω; simp [freeDataEvent]; rfl
    rw [he]
    exact (freeDataEvent_isClopen _ _).isOpen.measurableSet
  · intro a b
    have he : {ω | infiniteFreePartition v ω a b} = infiniteFreeDataEvent {(v a, v b)} := by
      ext ω; simp [infiniteFreeDataEvent]; rfl
    rw [he, ← iUnion_freeDataEvent]
    exact MeasurableSet.iUnion (fun n => (freeDataEvent_isClopen n _).isOpen.measurableSet)
  · intro F
    simp_rw [observedFree_moment_event, infiniteFree_moment_event]
    apply free_connection_moments_tendsto <;> assumption

theorem wired_observed_partition_tendsto (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0))
      atTop (𝓝 μ)) (v : A → Option (ℤ × ℤ)) (R : Setoid A) :
    Tendsto (fun n => (conditionedOuterBoxProbabilityMeasure (fkParameters q hq β hβ) n).toMeasure.real
      {ω | observedWiredPartition v n ω = R}) atTop
      (𝓝 (μ.toMeasure.real {ω | infiniteWiredPartition v ω = R})) := by
  apply partition_probability_tendsto
  · intro n a b
    have he : {ω | observedWiredPartition v n ω a b} = wiredDataEvent (n + 1) {(v a, v b)} := by
      ext ω; simp [wiredDataEvent]; rfl
    rw [he]
    exact (wiredDataEvent_isClopen _ _).isOpen.measurableSet
  · intro a b
    have he : {ω | infiniteWiredPartition v ω a b} = infiniteMergedDataEvent {(v a, v b)} := by
      ext ω; simp [infiniteMergedDataEvent]; rfl
    rw [he, ← iInter_wiredDataEvent]
    exact MeasurableSet.iInter (fun n => (wiredDataEvent_isClopen n _).isOpen.measurableSet)
  · intro F
    simp_rw [observedWired_moment_event, infiniteWired_moment_event]
    apply conditioned_connection_moments_tendsto <;> assumption

/-- Every function of the free observed partition, including its colouring
kernel, has convergent expectation. -/
theorem free_partitionExpectation_tendsto (θ : FK.Parameters)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.boxProbabilityMeasure θ (0, 0)) atTop (𝓝 μ))
    (v : A → ℤ × ℤ) (K : Setoid A → ℝ) :
    Tendsto (fun n => partitionExpectation (closedBoxProbabilityMeasure θ n).toMeasure
      (observedFreePartition v n) K) atTop
      (𝓝 (partitionExpectation μ.toMeasure (infiniteFreePartition v) K)) :=
  partitionExpectation_tendsto _ μ _ _ K (free_observed_partition_tendsto θ μ hμ v)

/-- Every function of the merged wired observed partition has convergent expectation. -/
theorem wired_partitionExpectation_tendsto (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (μ : ProbabilityMeasure FK.LatticeConfiguration)
    (hμ : Tendsto (FK.wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0))
      atTop (𝓝 μ)) (v : A → Option (ℤ × ℤ)) (K : Setoid A → ℝ) :
    Tendsto (fun n => partitionExpectation
      (conditionedOuterBoxProbabilityMeasure (fkParameters q hq β hβ) n).toMeasure
      (observedWiredPartition v n) K) atTop
      (𝓝 (partitionExpectation μ.toMeasure (infiniteWiredPartition v) K)) :=
  partitionExpectation_tendsto _ μ _ _ K (wired_observed_partition_tendsto q hq β hβ μ hμ v)

end

/-! Edwards–Sokal infinite-colouring laws characterized on every finite cylinder.
The kernels are the independent uniform component-colouring kernels. In the
wired case the ghost class contains all infinite clusters and has fixed colour. -/

/-- The cylinder probability of independent uniform colouring of actual free components. -/
def freeESCylinder (q : ℕ) (φ : Measure FK.LatticeConfiguration)
    (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) : ℝ :=
  partitionExpectation φ (infiniteFreePartition (fun a : ↥A => a.val))
    (fun R => clusterCylinderProbability R id (fun a : ↥A => ξ a.val))

/-- The cylinder probability with every infinite wired component coloured `i`
and all finite components independently uniform. -/
def wiredESCylinder (q : ℕ) (φ : Measure FK.LatticeConfiguration)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) : ℝ :=
  partitionExpectation φ (infiniteWiredPartition (Option.map (fun a : ↥A => a.val)))
    (fun R => pinnedClusterCylinderProbability R some (fun a : ↥A => ξ a.val) none (boundaryColor q i hi))

/-- Equality on all finite cylinders with independent uniform colouring of the free RC components. -/
def IsFreeEdwardsSokalColouring (q : ℕ) (φ : Measure FK.LatticeConfiguration)
    (μ : Measure (SpinSpace q)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ A ξ, μ.real (spinCylinder q A ξ) = freeESCylinder q φ A ξ

/-- Equality on all finite cylinders with finite components uniformly coloured
and all infinite components in the single ghost class coloured `i`. -/
def IsWiredEdwardsSokalColouring (q : ℕ) (φ : Measure FK.LatticeConfiguration)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (μ : Measure (SpinSpace q)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ A ξ, μ.real (spinCylinder q A ξ) = wiredESCylinder q φ i hi A ξ

section

attribute [local instance] FK.configurationMeasurableSpace

/-! The conditioned outer law preserves the full marked ghost connection data. -/

local instance connectionBoundaryFintype (n : ℕ) : Fintype (BoundaryVertex (box n)) := Fintype.ofFinite _
local instance connectionOuterEdgeFintype (n : ℕ) : Fintype (OuterBoxEdge n) := Fintype.ofFinite _

/-- Every state in the conditioning event has a unique literal/shell decomposition. -/
theorem outerClosed_eq_restore (n : ℕ) (hn : 0 < n) (Ω : OuterBoxEdge n → Bool)
    (hΩ : outerCornerClosed n Ω) :
    restoreGhostBonds n hn (readLiteralBonds n Ω) (fun e : OuterShellEdge n => Ω e.val) = Ω := by
  have h := (outerBondEquiv n hn).left_inv Ω
  change restoreOuterBonds n hn (readLiteralBonds n Ω) (fun b => Ω (cornerCutEdge n b))
    (fun e => Ω e.val) = Ω at h
  rw [funext hΩ] at h
  exact h

/-- Every event whose restored value is determined by the literal bonds has
its exact ghost-law probability under the conditioned outer law. -/
theorem conditionedOuterLaw_event_eq_ghost
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 0 < n)
    (S : Set (FK.Configuration (squareLattice.induce (box (n + 1)))))
    (T : Set (LiteralBond (box n) → Bool))
    (hST : ∀ ω η, FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η) ∈ S ↔ ω ∈ T) :
    (conditionedOuterLaw (fkParameters q hq β hβ) n).toMeasure.real S =
      ∑ ω, ghostRCProbability q (box n) β ω * (if ω ∈ T then 1 else 0) := by
  change ((FK.law _ (fkParameters q hq β hβ) (outerBoxWiring n)).filter _ _).toMeasure.real S = _
  rw [finite_filter_measureReal,
    ← ghost_expectation_eq_conditioned_wired_box q hq β hβ n hn
    (fun ω => if ω ∈ T then 1 else 0)]
  change (FK.measure _ (fkParameters q hq β hβ) (outerBoxWiring n)
      (S ∩ cornerClosureEvent n)).toReal /
    (FK.measure _ (fkParameters q hq β hβ) (outerBoxWiring n) (cornerClosureEvent n)).toReal = _
  rw [fk_measureReal_eq_bool_sum, fk_measureReal_eq_bool_sum]
  apply congrArg₂ (fun a b => a / b)
  · apply Finset.sum_congr
    · ext Ω; simp
    · intro Ω _
      have hp := FK.configurationProbability_eq_rcProb (fkParameters q hq β hβ) (box (n + 1)) 1 Ω
      change FK.configurationProbability _ _ (outerBoxWiring n) _ = _ at hp
      rw [hp]
      by_cases hB : outerCornerClosed n Ω
      · have hb := (outerCornerClosed_iff_mem n Ω).mp hB
        have hst : FK.boolConfigurationEquiv _ Ω ∈ S ↔ readLiteralBonds n Ω ∈ T := by
          rw [← outerClosed_eq_restore n hn Ω hB]
          simp [readLiteralBonds_restore, hST]
        simp [*]
      · simp [mt (outerCornerClosed_iff_mem n Ω).mpr hB, hB]
  · apply Finset.sum_congr
    · ext Ω; simp
    · intro Ω _
      have hp := FK.configurationProbability_eq_rcProb (fkParameters q hq β hβ) (box (n + 1)) 1 Ω
      change FK.configurationProbability _ _ (outerBoxWiring n) _ = _ at hp
      rw [hp]
      by_cases hB : outerCornerClosed n Ω
      · simp [hB, (outerCornerClosed_iff_mem n Ω).mp]
      · simp [hB, mt (outerCornerClosed_iff_mem n Ω).mpr hB]

theorem collapseOuterGhost_projection (n : ℕ) (a : Option (ℤ × ℤ)) :
    collapseOuterGhost n (boxGhostProjection (n + 1) a) = boxGhostProjection n a := by
  cases a with
  | none => rfl
  | some x =>
    by_cases hx : x ∈ box n
    · simp [boxGhostProjection, collapseOuterGhost, collapseOuterBox, hx, box_subset_box_succ n hx]
    · by_cases hxo : x ∈ box (n + 1) <;>
        simp [boxGhostProjection, collapseOuterGhost, collapseOuterBox, hx, hxo]

end

section

attribute [local instance] FK.configurationMeasurableSpace

/-! Exact expectations of marked partitions under the literal ghost representation. -/

local instance partitionBoundaryFintype (n : ℕ) : Fintype (BoundaryVertex (box n)) := Fintype.ofFinite _

/-- The exact conditioned law transports every function of a finite marked
partition to the literal ghost law. -/
theorem conditionedOuterLaw_partitionExpectation {A : Type*} [Fintype A]
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 0 < n)
    (r : FK.Configuration (squareLattice.induce (box (n + 1))) → Setoid A)
    (g : (LiteralBond (box n) → Bool) → Setoid A) (K : Setoid A → ℝ)
    (hrg : ∀ ω η, r (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η)) = g ω) :
    partitionExpectation (conditionedOuterLaw (fkParameters q hq β hβ) n).toMeasure r K =
      ∑ ω, ghostRCProbability q (box n) β ω * K (g ω) := by
  unfold partitionExpectation
  have hprob (R : Setoid A) := conditionedOuterLaw_event_eq_ghost q hq β hβ n hn
    {C | r C = R} {ω | g ω = R} (fun ω η => by
      simp_all)
  simp_rw [hprob, Finset.sum_mul]
  simp [Finset.sum_comm]

end

section

/-!
# Exact ghost cylinder formula for the frozen Potts law

The spin carrier remains the original finite vertex set. Extending by the
fixed ghost colour identifies its compatible cylinder patterns with the
marked component-colouring patterns. Consequently the finite Potts cylinder
formula uses only the connection partition of the observed vertices and ghost.
-/

local instance ghostCylinderLiteralBondDecidableEq (V : Finset (ℤ × ℤ)) :
    DecidableEq (LiteralBond V) := fun _ _ => Classical.propDecidable _

local instance ghostCylinderBoundaryVertexFintype (V : Finset (ℤ × ℤ)) :
    Fintype (BoundaryVertex V) := Fintype.ofFinite _

/-- The literal colouring correspondence preserves every observed spin. -/
def literalCylinderEquiv (q : ℕ) (V : Finset (ℤ × ℤ))
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (ω : LiteralBond V → Bool)
    {A : Type*} (v : A → ↥(V : Set (ℤ × ℤ))) (ξ : A → Set.Icc 1 q) :
    {σ : SpinConfiguration q V //
      (∀ e, ω e = true → literalAgreement q V i σ e) ∧ ∀ a, σ (v a) = ξ a} ≃
      {τ : PinnedClusterColoring (ghostOpenGraph V ω).reachableSetoid none (boundaryColor q i hi) //
        ∀ a, τ.val.val (some (v a)) = ξ a} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun σ : SpinConfiguration q V => ∀ e, ω e = true → literalAgreement q V i σ e)
    (fun σ => ∀ a, σ (v a) = ξ a)).symm.trans
      ((literalColoringEquiv q V i hi ω).subtypeEquiv (fun _ => Iff.rfl))

/-- Number of original spin configurations realizing a compatible cylinder
under the literal ghost-bond constraints. -/
theorem card_literalAgreement_cylinder (q : ℕ) (V : Finset (ℤ × ℤ))
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (ω : LiteralBond V → Bool)
    {A : Type*} (v : A → ↥(V : Set (ℤ × ℤ))) (ξ : A → Set.Icc 1 q) :
    Nat.card {σ : SpinConfiguration q V //
      (∀ e, ω e = true → literalAgreement q V i σ e) ∧ ∀ a, σ (v a) = ξ a} =
      if (ghostOpenGraph V ω).reachableSetoid.comap (markedMap (some ∘ v) none) ≤
          Setoid.ker (markedMap ξ (boundaryColor q i hi)) then
        q ^ (ghostComponentCount V ω -
          observedClassCount (ghostOpenGraph V ω).reachableSetoid (markedMap (some ∘ v) none))
      else 0 := by
  rw [Nat.card_congr (literalCylinderEquiv q V i hi ω v ξ),
    card_pinnedClusterColoring_cylinder, card_pottsColors]
  rfl

/-- The original-spin cylinder mass under uniform ghost-pinned component
colours depends only on the marked connection partition. -/
theorem ghostColoringProbability_cylinder (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ))
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (ω : LiteralBond V → Bool)
    {A : Type*} (v : A → ↥(V : Set (ℤ × ℤ))) (ξ : A → Set.Icc 1 q) :
    (∑ σ : SpinConfiguration q V,
      if ∀ a, σ (v a) = ξ a then ghostColoringProbability q V i hi ω σ else 0) =
      pinnedClusterCylinderProbability (ghostOpenGraph V ω).reachableSetoid
        (some ∘ v) ξ none (boundaryColor q i hi) := by
  have ht (σ : SpinConfiguration q V) :
      (if ∀ a, σ (v a) = ξ a then ghostColoringProbability q V i hi ω σ else 0) =
      if (∀ e, ω e = true → literalAgreement q V i σ e) ∧ ∀ a, σ (v a) = ξ a then
        ((q : ℝ) ^ (ghostComponentCount V ω - 1))⁻¹ else 0 := by
    unfold ghostColoringProbability
    simp [← literalAgreement_iff_ghost q V i hi]
    by_cases ho : ∀ a, σ (v a) = ξ a <;> simp [ho]
  simp only [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_literalAgreement_cylinder q V i hi ω v ξ, pinnedClusterCylinderProbability, card_pottsColors]
  by_cases hξ : (ghostOpenGraph V ω).reachableSetoid.comap (markedMap (some ∘ v) none) ≤
      Setoid.ker (markedMap ξ (boundaryColor q i hi))
  · simp [hξ, ↓reduceIte, Nat.cast_pow]
    have hm := observedClassCount_marked_pos (ghostOpenGraph V ω).reachableSetoid (some ∘ v) none
    have hmk : observedClassCount (ghostOpenGraph V ω).reachableSetoid
        (markedMap (some ∘ v) none) ≤ ghostComponentCount V ω :=
      observedClassCount_le (ghostOpenGraph V ω).reachableSetoid _
    have he : ghostComponentCount V ω -
          observedClassCount (ghostOpenGraph V ω).reachableSetoid (markedMap (some ∘ v) none) =
        (ghostComponentCount V ω - 1) -
          (observedClassCount (ghostOpenGraph V ω).reachableSetoid (markedMap (some ∘ v) none) - 1) := by
      omega
    rw [he, pow_sub₀ _ (by positivity) (Nat.sub_le_sub_right hmk 1), mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), one_mul]
  · simp [hξ]

/-- Exact cylinder formula for the frozen finite Potts law with its literal
one-field-term-per-boundary-vertex Hamiltonian and positive boundary colour. -/
theorem pottsProb_ghost_cylinder (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    {A : Type*} (v : A → ↥(V : Set (ℤ × ℤ))) (ξ : A → Set.Icc 1 q) :
    (∑ σ : SpinConfiguration q V,
      if ∀ a, σ (v a) = ξ a then pottsProb q V β i σ else 0) =
      ∑ ω : LiteralBond V → Bool, ghostRCProbability q V β ω *
        pinnedClusterCylinderProbability (ghostOpenGraph V ω).reachableSetoid
          (some ∘ v) ξ none (boundaryColor q i hi) := by
  simpa [Set.mem_ofPred_eq, ghostColoringProbability_cylinder q hq V i hi] using
    pottsProb_event_eq_ghostMixture q hq V β i hi {σ | ∀ a, σ (v a) = ξ a}

end

section

attribute [local instance] FK.configurationMeasurableSpace
variable {A : Type*} [Fintype A]

/-! Exact literal Potts cylinders as expectations of marked connection partitions. -/

omit [Fintype A] in
private theorem restored_observedWiredPartition (n : ℕ) (hn : 0 < n)
    (v : A → ℤ × ℤ) (hv : ∀ a, v a ∈ box n)
    (ω : LiteralBond (box n) → Bool) (η : OuterShellEdge n → Bool) :
    observedWiredPartition (Option.map v) n
      (openExtension (box (n + 1)) (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η))) =
    (ghostOpenGraph (box n) ω).reachableSetoid.comap
      (markedMap (fun a => some ⟨v a, hv a⟩) none) := by
  apply Setoid.ext
  intro a b
  change (finiteWiredConnectionGraph (rcInfiniteOpenGraph
    (openExtension (box (n + 1)) (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η))))
      (n + 1)).reachableSetoid (boxGhostProjection (n + 1) (Option.map v a))
      (boxGhostProjection (n + 1) (Option.map v b)) ↔ _
  rw [← wiredObservationGraph_eq, boxObservation_openExtension_self,
    restored_wiredObservation_reachableSetoid]
  change (ghostOpenGraph (box n) ω).reachableSetoid
    (collapseOuterGhost n (boxGhostProjection (n + 1) (Option.map v a)))
    (collapseOuterGhost n (boxGhostProjection (n + 1) (Option.map v b))) ↔ _
  rw [collapseOuterGhost_projection, collapseOuterGhost_projection]
  have hp (a : Option A) : boxGhostProjection n (Option.map v a) =
      markedMap (fun a => some ⟨v a, hv a⟩) none a := by
    cases a with
    | none => rfl
    | some a => simp [boxGhostProjection, hv, markedMap]
  grind

theorem potts_ghost_cylinder_eq_partitionExpectation
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (n : ℕ) (hn : 0 < n) (v : A → ℤ × ℤ) (hv : ∀ a, v a ∈ box n) (ξ : A → Set.Icc 1 q) :
    (∑ σ : SpinConfiguration q (box n),
      if ∀ a, σ ⟨v a, hv a⟩ = ξ a then pottsProb q (box n) β i σ else 0) =
    partitionExpectation (conditionedOuterBoxProbabilityMeasure (fkParameters q hq β hβ) n).toMeasure
      (observedWiredPartition (Option.map v) n)
      (fun R => pinnedClusterCylinderProbability R some ξ none (boundaryColor q i hi)) := by
  let vf : A → ↥(box n : Set (ℤ × ℤ)) := fun a => ⟨v a, hv a⟩
  refine Eq.trans ?_ ((pottsProb_ghost_cylinder q hq (box n) β i hi vf ξ).trans ?_)
  · apply Finset.sum_congr
    · rfl
    · grind
  symm
  change partitionExpectation (((conditionedOuterLaw (fkParameters q hq β hβ) n).map
    (openExtension (box (n + 1)))).toMeasure) (observedWiredPartition (Option.map v) n) _ = _
  rw [partitionExpectation_map _ _ measurable_from_top _ _ (by
    intro a b
    have he : {ω | observedWiredPartition (Option.map v) n ω a b} =
        wiredDataEvent (n + 1) {(Option.map v a, Option.map v b)} := by
      ext ω; simp [wiredDataEvent]; rfl
    rw [he]
    exact (wiredDataEvent_isClopen _ _).isOpen.measurableSet),
    conditionedOuterLaw_partitionExpectation q hq β hβ n hn _
    (fun ω => (ghostOpenGraph (box n) ω).reachableSetoid.comap (markedMap (some ∘ vf) none)) _
    (restored_observedWiredPartition n hn v hv)]
  apply Finset.sum_congr
  · ext ω; simp
  · intro ω _
    exact congrArg (fun c : ℝ => ghostRCProbability q (box n) β ω * c)
      (pinnedClusterCylinderProbability_factor (ghostOpenGraph (box n) ω).reachableSetoid
        (some ∘ vf) ξ none (boundaryColor q i hi)).symm

end

end PottsDiscontinuity.Potts

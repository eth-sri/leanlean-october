module

public import PottsDiscontinuity.FK.BoxComparison
public import PottsDiscontinuity.Potts.SpinKernels

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Potts

open Classical MeasureTheory Filter Topology

section

variable {X I : Type*} [MeasurableSpace X]

/-! Positive connection moments determine every finite connection pattern. -/

/-- A finite pattern of required and forbidden relations. -/
def booleanEventPattern (E : I → Set X) (T C : Finset I) : Set X :=
  {x | (∀ i ∈ T, x ∈ E i) ∧ ∀ i ∈ C, x ∉ E i}

theorem booleanEventPattern_measurable (E : I → Set X) (hE : ∀ i, MeasurableSet (E i))
    (T C : Finset I) : MeasurableSet (booleanEventPattern E T C) := by
  have hT : {x | ∀ i ∈ T, x ∈ E i} = ⋂ i ∈ T, E i := by ext x; simp
  have hC : {x | ∀ i ∈ C, x ∉ E i} = ⋂ i ∈ C, (E i)ᶜ := by ext x; simp
  change MeasurableSet ({x | ∀ i ∈ T, x ∈ E i} ∩ {x | ∀ i ∈ C, x ∉ E i})
  rw [hT, hC]
  exact (T.measurableSet_biInter (fun i _ => hE i)).inter
    (C.measurableSet_biInter (fun i _ => (hE i).compl))

omit [MeasurableSpace X] in
theorem booleanEventPattern_insert (E : I → Set X) (T C : Finset I) (i : I) :
    booleanEventPattern E T (insert i C) =
      booleanEventPattern E T C \ booleanEventPattern E (insert i T) C := by
  ext x
  simp [booleanEventPattern, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
    Set.mem_sdiff]
  tauto

/-- No uniqueness hypothesis is needed to recover the distribution of a finite
connection partition: all its positive moments suffice. -/
theorem boolean_pattern_probability_tendsto
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (E : ℕ → I → Set X) (Einf : I → Set X)
    (hE : ∀ n i, MeasurableSet (E n i)) (hEinf : ∀ i, MeasurableSet (Einf i))
    (hmom : ∀ T : Finset I,
      Tendsto (fun n => (μs n).toMeasure.real {x | ∀ i ∈ T, x ∈ E n i}) atTop
        (𝓝 (μ.toMeasure.real {x | ∀ i ∈ T, x ∈ Einf i})))
    (T C : Finset I) :
    Tendsto (fun n => (μs n).toMeasure.real (booleanEventPattern (E n) T C)) atTop
      (𝓝 (μ.toMeasure.real (booleanEventPattern Einf T C))) := by
  induction C using Finset.induction_on generalizing T with
  | empty => simpa [booleanEventPattern, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      and_true] using hmom T
  | @insert i C hi ih =>
      have hsub (E' : I → Set X) : booleanEventPattern E' (insert i T) C ⊆ booleanEventPattern E' T C := by
        intro x hx
        exact ⟨fun j hj => hx.1 j (Finset.mem_insert_of_mem hj), hx.2⟩
      have hn (n : ℕ) : (μs n).toMeasure.real (booleanEventPattern (E n) T (insert i C)) =
          (μs n).toMeasure.real (booleanEventPattern (E n) T C) -
            (μs n).toMeasure.real (booleanEventPattern (E n) (insert i T) C) := by
        rw [booleanEventPattern_insert, measureReal_sdiff
          (hsub (E n)) (booleanEventPattern_measurable (E n) (hE n) _ _)]
      have hi' : μ.toMeasure.real (booleanEventPattern Einf T (insert i C)) =
          μ.toMeasure.real (booleanEventPattern Einf T C) -
            μ.toMeasure.real (booleanEventPattern Einf (insert i T) C) := by
        rw [booleanEventPattern_insert, measureReal_sdiff
          (hsub Einf) (booleanEventPattern_measurable Einf hEinf _ _)]
      simp_rw [hn, hi']
      exact (ih T).sub (ih (insert i T))

end

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

local instance boolBridgeEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
attribute [local instance] FK.configurationMeasurableSpace

/-- The exact finite FK event probability on the Boolean carrier. -/
theorem fk_measureReal_eq_bool_sum (θ : FK.Parameters) (ξ : FK.BoundaryCondition V)
    (S : Set (FK.Configuration G)) :
    (FK.measure G θ ξ S).toReal =
      ∑ ω : G.edgeSet → Bool,
        if FK.boolConfigurationEquiv G ω ∈ S then
          FK.configurationProbability G θ ξ (FK.boolConfigurationEquiv G ω) else 0 := by
  rw [FK.measure_toReal_eq_indicator_sum, ← (FK.boolConfigurationEquiv G).sum_comp]
  simp [Set.indicator]

/-- Real event probabilities are finite sums of the original PMF masses. -/
theorem finite_pmf_measureReal_sum {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (p : PMF E) (S : Set E) :
    p.toMeasure.real S = ∑ e : E, if e ∈ S then (p e).toReal else 0 := by
  rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    aesop
  · intro e _
    by_cases he : e ∈ S <;> simp [Set.indicator, he, p.apply_ne_top]

end

section

variable {A X : Type*}

/-! Finite connection partitions and expectations of their colouring kernels. -/

/-- Equivalence relations on a finite observation set form a finite type. -/
instance finiteObservedSetoid [Finite A] : Finite (Setoid A) := by
  let f : Setoid A → (A × A → Bool) := fun R z => decide (R z.1 z.2)
  apply Finite.of_injective f
  intro R S h
  apply Setoid.ext
  intro a b
  have hh := congrArg (fun c : Bool => c = true) (congrFun h (a, b))
  simpa [f, decide_eq_true_eq] using hh.to_iff

local instance observedSetoidFintype [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _

/-- The literal expectation of any function of a finite connection partition. -/
def partitionExpectation [Finite A] [MeasurableSpace X] (μ : Measure X)
    (r : X → Setoid A) (K : Setoid A → ℝ) : ℝ :=
  ∑ R : Setoid A, μ.real {x | r x = R} * K R

theorem partition_eq_event [Fintype A] (r : X → Setoid A) (R : Setoid A) :
    {x | r x = R} = booleanEventPattern (fun z : A × A => {x | r x z.1 z.2})
      (Finset.univ.filter (fun z : A × A => R z.1 z.2))
      (Finset.univ.filter (fun z : A × A => ¬ R z.1 z.2)) := by
  ext x
  constructor
  · intro h
    subst h
    simp [booleanEventPattern]
  · rintro ⟨hp, hn⟩
    apply Setoid.ext
    intro a b
    by_cases h : R a b
    · exact ⟨fun _ => h, fun _ => hp (a, b) (by simp [h])⟩
    · exact ⟨fun hr => (hn (a, b) (by simp [h]) hr).elim, fun hr => (h hr).elim⟩

/-- Convergence of all positive relation moments gives the entire partition law. -/
theorem partition_probability_tendsto [Fintype A] [MeasurableSpace X]
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (r : ℕ → X → Setoid A) (rinf : X → Setoid A)
    (hr : ∀ n a b, MeasurableSet {x | r n x a b})
    (hri : ∀ a b, MeasurableSet {x | rinf x a b})
    (hmom : ∀ F : Finset (A × A), Tendsto
      (fun n => (μs n).toMeasure.real {x | ∀ z ∈ F, r n x z.1 z.2}) atTop
      (𝓝 (μ.toMeasure.real {x | ∀ z ∈ F, rinf x z.1 z.2}))) (R : Setoid A) :
    Tendsto (fun n => (μs n).toMeasure.real {x | r n x = R}) atTop
      (𝓝 (μ.toMeasure.real {x | rinf x = R})) := by
  simp_rw [partition_eq_event]
  exact boolean_pattern_probability_tendsto μs μ (fun n (z : A × A) => {x | r n x z.1 z.2})
    (fun z => {x | rinf x z.1 z.2}) (fun n z => hr n z.1 z.2)
    (fun z => hri z.1 z.2) hmom _ _

theorem partitionExpectation_tendsto [Fintype A] [MeasurableSpace X]
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (r : ℕ → X → Setoid A) (rinf : X → Setoid A) (K : Setoid A → ℝ)
    (h : ∀ R : Setoid A, Tendsto (fun n => (μs n).toMeasure.real {x | r n x = R}) atTop
      (𝓝 (μ.toMeasure.real {x | rinf x = R}))) :
    Tendsto (fun n => partitionExpectation (μs n).toMeasure (r n) K) atTop
      (𝓝 (partitionExpectation μ.toMeasure rinf K)) := tendsto_finsetSum _ (fun R _ => (h R).mul_const (K R))

/-- On a finite sample space, partition expectation is the ordinary weighted sum. -/
theorem partitionExpectation_pmf [Finite A] [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (p : PMF X) (r : X → Setoid A) (K : Setoid A → ℝ) :
    partitionExpectation p.toMeasure r K = ∑ x : X, (p x).toReal * K (r x) := by
  unfold partitionExpectation
  simp_rw [finite_pmf_measureReal_sum, Finset.sum_mul]
  simp [Finset.sum_comm]

theorem partition_event_measurable [Fintype A] [MeasurableSpace X]
    (r : X → Setoid A) (hr : ∀ a b, MeasurableSet {x | r x a b}) (R : Setoid A) :
    MeasurableSet {x | r x = R} := by
  rw [partition_eq_event]
  exact booleanEventPattern_measurable _ (fun (z : A × A) => hr z.1 z.2) _ _

/-- Partition expectation commutes with the actual pushforward law. -/
theorem partitionExpectation_map {Y : Type*} [Fintype A] [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (f : X → Y) (hf : Measurable f) (r : Y → Setoid A) (K : Setoid A → ℝ)
    (hr : ∀ a b, MeasurableSet {y | r y a b}) :
    partitionExpectation (p.map f).toMeasure r K = partitionExpectation p.toMeasure (r ∘ f) K := by
  unfold partitionExpectation
  apply Finset.sum_congr rfl
  intro R _
  simp [Measure.real, PMF.toMeasure_map_apply _ _ _ hf (partition_event_measurable r hr R)]

end

section

variable {A X : Type*} [Finite A] [MeasurableSpace X]

/-! Expectations of the affine connection indicators in the spin identities. -/

local instance algebraSetoidFintype : Fintype (Setoid A) := Fintype.ofFinite _

theorem sum_partition_mass (μ : Measure X) [IsProbabilityMeasure μ] (r : X → Setoid A)
    (hr : ∀ R, MeasurableSet {x | r x = R}) :
    ∑ R : Setoid A, μ.real {x | r x = R} = 1 := by
  have hs := sum_measureReal_preimage_singleton (μ := μ) Finset.univ
    (fun R _ => hr R)
  aesop

theorem sum_partition_mass_indicator (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → Setoid A) (hr : ∀ R, MeasurableSet {x | r x = R}) (P : Setoid A → Prop) :
    (∑ R : Setoid A, if P R then μ.real {x | r x = R} else 0) = μ.real {x | P (r x)} := by
  rw [← Finset.sum_filter]
  have hs := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ.filter P)
    (fun R _ => hr R)
  aesop

/-- Average a corrected spin kernel over its exact finite connection partition. -/
theorem partitionExpectation_affine_indicator (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → Setoid A) (hr : ∀ R, MeasurableSet {x | r x = R})
    (P : Setoid A → Prop) (a b : ℝ) :
    partitionExpectation μ r (fun R => a + b * (if P R then 1 else 0)) =
      a + b * μ.real {x | P (r x)} := by
  unfold partitionExpectation
  have ht (R : Setoid A) : μ.real {x | r x = R} * (a + b * (if P R then 1 else 0)) =
      a * μ.real {x | r x = R} + b * (if P R then μ.real {x | r x = R} else 0) := by
    grind
  simp_rw [ht]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_partition_mass μ r hr, sum_partition_mass_indicator μ r hr P]
  ring

end

/-!
# Compactness from convergence of spin cylinder probabilities

On the compact spin configuration space, convergence of every finite cylinder
probability determines the weak limit of a sequence of probability measures.
This is a reusable compactness bridge for the Potts box laws; it does not assert
the convergence of those laws' cylinder probabilities.
-/

abbrev SpinSpace (q : ℕ) := ℤ × ℤ → Set.Icc 1 q

/-- The spin configurations agreeing with `ξ` on the finite set `A`. -/
def spinCylinder (q : ℕ) (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) : Set (SpinSpace q) :=
  {σ | ∀ x ∈ A, σ x = ξ x}

/-- A finite spin cylinder is clopen in the product topology. -/
theorem spinCylinder_isClopen (q : ℕ) (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) :
    IsClopen (spinCylinder q A ξ) := by
  induction A using Finset.induction_on with
  | empty =>
      simpa [spinCylinder] using isClopen_univ
  | @insert x A hx ih =>
      have hset : spinCylinder q (insert x A) ξ =
          {σ | σ x = ξ x} ∩ spinCylinder q A ξ := by
        ext σ
        simp [spinCylinder]
      rw [hset]
      exact ((isClopen_discrete ({ξ x})).preimage
        (continuous_apply x)).inter ih

abbrev SpinCylinderIndex (q : ℕ) := Finset (ℤ × ℤ) × SpinSpace q

/-- The finite-cylinder probability coordinates of a spin-space probability measure. -/
def spinCylinderCoordinates (q : ℕ) (μ : ProbabilityMeasure (SpinSpace q)) :
    SpinCylinderIndex q → NNReal :=
  fun i => μ (spinCylinder q i.1 i.2)

theorem continuous_spinCylinderCoordinates (q : ℕ) :
    Continuous (spinCylinderCoordinates q) := by
  refine continuous_pi fun i => ?_
  rw [continuous_iff_continuousAt]
  intro μ
  exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id
    (spinCylinder_isClopen q i.1 i.2)

theorem spinCylinderCoordinates_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (spinCylinderCoordinates q) := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  apply PottsDiscontinuity.ext_of_cylinders (μ : Measure (SpinSpace q))
    ν (fun _ => ⟨1, by omega, by omega⟩)
  intro A ξ
  have hc : μ (spinCylinder q A ξ) = ν (spinCylinder q A ξ) := congrFun h (A, ξ)
  grind [spinCylinder, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- If every finite spin cylinder has a limiting probability, the whole sequence
converges weakly to the unique probability measure with those cylinder values.

This theorem supplies only the compactness and uniqueness step. Its cylinder
convergence hypothesis must be established separately for the Potts box laws.
-/
theorem probabilityMeasures_tendsto_of_spinCylinder_tendsto (q : ℕ) (hq : 2 ≤ q)
    (μs : ℕ → ProbabilityMeasure (SpinSpace q))
    (cyl : SpinCylinderIndex q → NNReal)
    (hcyl : ∀ A ξ,
      Tendsto (fun n => μs n (spinCylinder q A ξ)) atTop (𝓝 (cyl (A, ξ)))) :
    ∃! μ : ProbabilityMeasure (SpinSpace q),
      Tendsto μs atTop (𝓝 μ) ∧
        ∀ A ξ, μ (spinCylinder q A ξ) = cyl (A, ξ) := by
  obtain ⟨μ, φ, hφ, hsub⟩ := CompactSpace.tendsto_subseq μs
  have hμcyl (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) :
      μ (spinCylinder q A ξ) = cyl (A, ξ) := 
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hsub
      (spinCylinder_isClopen q A ξ)) ((hcyl A ξ).comp hφ.tendsto_atTop)
  let κ := spinCylinderCoordinates q
  have hcoords : Tendsto (fun n => κ (μs n)) atTop (𝓝 (κ μ)) := by
    apply tendsto_pi_nhds.2
    intro i
    rcases i with ⟨A, ξ⟩
    change Tendsto (fun n => μs n (spinCylinder q A ξ)) atTop
      (𝓝 (μ (spinCylinder q A ξ)))
    simp [*]
  have hweak :=
    ((continuous_spinCylinderCoordinates q).isClosedEmbedding (spinCylinderCoordinates_injective q hq)).tendsto_nhds_iff.mpr hcoords
  refine ⟨μ, ⟨hweak, hμcyl⟩, ?_⟩
  intro ν hν
  exact tendsto_nhds_unique hν.1 hweak

section

/-! Actual Potts box laws on a common spin configuration space. -/
local instance finiteSpinMeasurable (q : ℕ) (V : Finset (ℤ × ℤ)) :
    MeasurableSpace (SpinConfiguration q V) := ⊤
local instance finiteSpinDiscrete (q : ℕ) (V : Finset (ℤ × ℤ)) :
    DiscreteMeasurableSpace (SpinConfiguration q V) := ⟨fun _ => trivial⟩

theorem sum_pottsProb (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ)) (β : ℝ) (i : Fin (q + 1)) :
    ∑ σ : SpinConfiguration q V, pottsProb q V β i σ = 1 := by
  rw [← sum_literalJointProbability q hq V β i]
  apply Finset.sum_congr rfl
  intro σ _
  exact (literalJointProbability_spin_marginal q hq V β i σ).symm

theorem pottsProb_nonneg (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (hβ : 0 < β) (i : Fin (q + 1)) (σ : SpinConfiguration q V) : 0 ≤ pottsProb q V β i σ := by
  unfold pottsProb
  positivity

/-- The normalized frozen finite Potts probability mass function. -/
def pottsFiniteLaw (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (hβ : 0 < β) (i : Fin (q + 1)) : PMF (SpinConfiguration q V) :=
  PMF.ofFintype (fun σ => ENNReal.ofReal (pottsProb q V β i σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => pottsProb_nonneg q hq V β hβ i σ),
      sum_pottsProb q hq, ENNReal.ofReal_one])

@[simp] theorem pottsFiniteLaw_apply (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (hβ : 0 < β) (i : Fin (q + 1)) (σ : SpinConfiguration q V) :
    pottsFiniteLaw q hq V β hβ i σ = ENNReal.ofReal (pottsProb q V β i σ) := rfl

/-- Extend the finite spin state by colour one outside the sampled box.
Every cylinder eventually lies inside the box, so the extension preserves its finite law. -/
def spinExtension (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ))
    (σ : SpinConfiguration q V) : SpinSpace q :=
  fun x => if hx : x ∈ V then σ ⟨x, hx⟩ else ⟨1, le_rfl, by omega⟩

@[simp] theorem spinExtension_at (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ))
    (σ : SpinConfiguration q V) (x : ↥(V : Set (ℤ × ℤ))) :
    spinExtension q hq V σ x.val = σ x := by simp [spinExtension]

def pottsBoxProbabilityMeasure (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (n : ℕ) : ProbabilityMeasure (SpinSpace q) :=
  ⟨((pottsFiniteLaw q hq (box n) β hβ i).map (spinExtension q hq (box n))).toMeasure,
    PMF.toMeasure.isProbabilityMeasure _⟩

/-- Exact agreement with the frozen finite cylinder sum once its support is inside. -/
theorem pottsBoxProbabilityMeasure_cylinder (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (n : ℕ) (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q)
    (hA : A ⊆ box n) :
    (pottsBoxProbabilityMeasure q hq β hβ i n).toMeasure.real (spinCylinder q A ξ) =
      ∑ σ : SpinConfiguration q (box n),
        if ∀ x ∈ A, ∃ h : x ∈ box n, σ ⟨x, h⟩ = ξ x then pottsProb q (box n) β i σ else 0 := by
  change (((pottsFiniteLaw q hq (box n) β hβ i).map (spinExtension q hq (box n))).toMeasure _).toReal = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top (spinCylinder_isClopen q A ξ).isOpen.measurableSet,
    ← Measure.real, finite_pmf_measureReal_sum]
  apply Finset.sum_congr
  · rfl
  · intro σ _
    rw [pottsFiniteLaw_apply, ENNReal.toReal_ofReal (pottsProb_nonneg q hq (box n) β hβ i σ)]
    have he : spinExtension q hq (box n) σ ∈ spinCylinder q A ξ ↔
        ∀ x ∈ A, ∃ h : x ∈ box n, σ ⟨x, h⟩ = ξ x := by
      constructor
      · intro h x hx
        exact ⟨hA hx, by simpa [← spinExtension_at q hq (box n) σ ⟨x, hA hx⟩] using h x hx⟩
      · intro h x hx
        obtain ⟨hx', hs⟩ := h x hx
        simpa [spinExtension_at q hq (box n) σ ⟨x, hx'⟩] using hs
    grind

/-- Weak convergence of the actual Potts box laws implies exactly the frozen
infinite-volume predicate, for the full sequence of boxes. -/
theorem isPottsInfiniteVolumeLimit_of_box_tendsto (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (μ : ProbabilityMeasure (SpinSpace q))
    (hμ : Tendsto (pottsBoxProbabilityMeasure q hq β hβ i) atTop (𝓝 μ)) :
    IsPottsInfiniteVolumeLimit q β i μ.toMeasure := by
  refine ⟨μ.prop, ?_⟩
  intro A ξ
  apply (NNReal.continuous_coe.continuousAt.tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ (spinCylinder_isClopen q A ξ))).congr'
  filter_upwards [(eventually_all_finset A).mpr (fun x _ => FK.eventually_mem_box x)] with n hn
  apply pottsBoxProbabilityMeasure_cylinder <;> assumption

end

/-! The frozen cylinder-limit predicate determines weak convergence of the box laws. -/

theorem box_tendsto_of_isPottsInfiniteVolumeLimit (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (μ : ProbabilityMeasure (SpinSpace q))
    (hμ : IsPottsInfiniteVolumeLimit q β i μ.toMeasure) :
    Tendsto (pottsBoxProbabilityMeasure q hq β hβ i) atTop (𝓝 μ) := by
  have hemb := (continuous_spinCylinderCoordinates q).isClosedEmbedding
    (spinCylinderCoordinates_injective q hq)
  apply hemb.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  rintro ⟨A, ξ⟩
  apply NNReal.tendsto_coe.mp
  have ht := hμ.2 A ξ
  have hreal := ht.congr' (by
    filter_upwards [(eventually_all_finset A).mpr (fun x _ => FK.eventually_mem_box x)] with n hn
    exact (pottsBoxProbabilityMeasure_cylinder q hq β hβ i n A ξ hn).symm)
  assumption

/-! Assemble actual frozen Potts limits from proved real cylinder limits. -/

theorem potts_limit_of_cylinder_limits (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (i : Fin (q + 1)) (L : Finset (ℤ × ℤ) → SpinSpace q → ℝ)
    (hL : ∀ A ξ, Tendsto (fun n => (pottsBoxProbabilityMeasure q hq β hβ i n).toMeasure.real
      (spinCylinder q A ξ)) atTop (𝓝 (L A ξ))) :
    ∃ μ : ProbabilityMeasure (SpinSpace q), IsPottsInfiniteVolumeLimit q β i μ.toMeasure ∧
      ∀ A ξ, μ.toMeasure.real (spinCylinder q A ξ) = L A ξ := by
  have hnonneg (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) :=
    ge_of_tendsto (hL A ξ) (Filter.Eventually.of_forall (fun _ => measureReal_nonneg))
  let cyl : SpinCylinderIndex q → NNReal := fun z => ⟨L z.1 z.2, hnonneg z.1 z.2⟩
  have hc (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) :
      Tendsto (fun n => pottsBoxProbabilityMeasure q hq β hβ i n (spinCylinder q A ξ))
        atTop (𝓝 (cyl (A, ξ))) := by
    apply NNReal.tendsto_coe.mp
    exact hL ..
  obtain ⟨μ, ⟨hweak, hcoords⟩, _⟩ :=
    probabilityMeasures_tendsto_of_spinCylinder_tendsto q hq (pottsBoxProbabilityMeasure q hq β hβ i) cyl hc
  refine ⟨μ, isPottsInfiniteVolumeLimit_of_box_tendsto q hq β hβ i μ hweak, ?_⟩
  intro A ξ
  have h := congrArg (fun x : NNReal => (x : ℝ)) (hcoords A ξ)
  assumption

section

variable {A : Type*} [Fintype A]

/-! Finite observations of the actual Potts box measures. -/

/-- A prescribed spin pattern on a finite family of observed vertices. -/
def spinObservationEvent (q : ℕ) (v : A → ℤ × ℤ) (ξ : A → Set.Icc 1 q) : Set (SpinSpace q) :=
  {σ | ∀ a, σ (v a) = ξ a}

theorem spinObservationEvent_isClopen (q : ℕ) (v : A → ℤ × ℤ) (ξ : A → Set.Icc 1 q) :
    IsClopen (spinObservationEvent q v ξ) := (isClopen_discrete {η : A → Set.Icc 1 q | ∀ a, η a = ξ a}).preimage
    (continuous_pi (fun a => continuous_apply (v a)))

local instance spinObservationFiniteMeasurable (q : ℕ) (n : ℕ) : MeasurableSpace (SpinConfiguration q (box n)) := ⊤
local instance spinObservationFiniteDiscrete (q : ℕ) (n : ℕ) : DiscreteMeasurableSpace (SpinConfiguration q (box n)) :=
  ⟨fun _ => trivial⟩

/-- The finite observation formula is independent of which finite enumeration
of the vertex carrier is used by a finite coupling theorem. -/
theorem pottsBoxProbabilityMeasure_observed
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (i : Fin (q + 1)) (n : ℕ)
    [Fintype ↥(box n : Set (ℤ × ℤ))] [DecidableEq ↥(box n : Set (ℤ × ℤ))]
    (v : A → ℤ × ℤ) (hv : ∀ a, v a ∈ box n) (ξ : A → Set.Icc 1 q) :
    (pottsBoxProbabilityMeasure q hq β hβ i n).toMeasure.real (spinObservationEvent q v ξ) =
      ∑ σ : SpinConfiguration q (box n),
        if ∀ a, σ ⟨v a, hv a⟩ = ξ a then pottsProb q (box n) β i σ else 0 := by
  change (((pottsFiniteLaw q hq (box n) β hβ i).map (spinExtension q hq (box n))).toMeasure _).toReal = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top (spinObservationEvent_isClopen q v ξ).isOpen.measurableSet,
    ← Measure.real, finite_pmf_measureReal_sum]
  apply Finset.sum_congr
  · rfl
  · intro σ _
    rw [pottsFiniteLaw_apply, ENNReal.toReal_ofReal (pottsProb_nonneg q hq (box n) β hβ i σ)]
    have he : spinExtension q hq (box n) σ ∈ spinObservationEvent q v ξ ↔
        ∀ a, σ ⟨v a, hv a⟩ = ξ a := by
      change (∀ a, spinExtension q hq (box n) σ (v a) = ξ a) ↔ _
      simp [spinExtension, hv, dite_true]
    grind

theorem spinObservationEvent_subtype (q : ℕ) (B : Finset (ℤ × ℤ)) (ξ : SpinSpace q) :
    spinObservationEvent q (fun a : ↥B => a.val) (fun a => ξ a.val) = spinCylinder q B ξ := by
  ext σ
  simp [spinObservationEvent, spinCylinder]

end

end PottsDiscontinuity.Potts

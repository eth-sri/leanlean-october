module

public import PottsDiscontinuity.FK.BoxComparison

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Potts

open Classical

section

variable {V C : Type*}

/-!
# Counting cluster colourings

Colourings are functions constant on the classes of an explicit equivalence
relation. Isolated vertices are included. Pinning the class of a distinguished
vertex removes exactly one independent colour choice.
-/

/-- Vertex colourings constant on every class of `R`. -/
abbrev ClusterColoring (R : Setoid V) (C : Type*) :=
  {σ : V → C // R ≤ Setoid.ker σ}

/-- Assigning one colour to each class is equivalent to a compatible colouring. -/
def clusterColoringEquiv (R : Setoid V) : ClusterColoring R C ≃ (Quotient R → C) :=
  Setoid.liftEquiv R

theorem card_clusterColoring [Finite V] (R : Setoid V) :
    Nat.card (ClusterColoring R C) = Nat.card C ^ Nat.card (Quotient R) := by
  rw [Nat.card_congr (clusterColoringEquiv R), Nat.card_fun]

/-- Colourings with the entire class of `g` fixed to `i`. -/
abbrev PinnedClusterColoring (R : Setoid V) (g : V) (i : C) :=
  {σ : ClusterColoring R C // σ.val g = i}

/-- Pinning a vertex is exactly pinning its quotient class. -/
def pinnedClusterColoringEquiv (R : Setoid V) (g : V) (i : C) :
    PinnedClusterColoring R g i ≃ {f : Quotient R → C // f (Quotient.mk R g) = i} :=
  (clusterColoringEquiv R).subtypeEquiv (fun _ => Iff.rfl)

theorem card_pinned_functions [Finite V] [Finite C] (g : V) (i : C) :
    Nat.card {f : V → C // f g = i} = Nat.card C ^ (Nat.card V - 1) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite C
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Fintype.card_filter_piFinset_const_eq_of_mem Finset.univ g (Finset.mem_univ i)

theorem card_pinnedClusterColoring [Finite V] [Finite C]
    (R : Setoid V) (g : V) (i : C) :
    Nat.card (PinnedClusterColoring R g i) =
      Nat.card C ^ (Nat.card (Quotient R) - 1) := by
  rw [Nat.card_congr (pinnedClusterColoringEquiv R g i), card_pinned_functions]

/-- The exact probability of a vertex colouring under independent uniform class colours. -/
def clusterColoringProbability [Finite V] [Finite C] (R : Setoid V) (σ : V → C) : ℝ :=
  if R ≤ Setoid.ker σ then (Nat.card C ^ Nat.card (Quotient R))⁻¹ else 0

end

section

variable {A B V C : Type*}

/-!
# Cylinder probabilities of independent component colourings

The probability of a prescribed finite spin pattern depends only on the
connection partition of its observed vertices. Pinning a distinguished class
is handled by adjoining one marked observation, without any uniqueness
assumption on components represented by that class.
-/

/-- Functions extending a consistent pattern are freely chosen away from the
range of the observation map. -/
def functionExtensionsEquiv (f : A → B) (ξ : A → C) (hξ : ξ.FactorsThrough f) :
    {F : B → C // ∀ a, F (f a) = ξ a} ≃ ({b : B // b ∉ Set.range f} → C) := by
  refine (Equiv.subtypeEquivRight (fun F => ?_)).trans
    (Equiv.subtypePreimage (fun b => b ∈ Set.range f) (ξ ∘ Set.rangeSplitting f))
  constructor
  · intro h
    funext b
    exact (congrArg F (Set.apply_rangeSplitting f b).symm).trans (h _)
  · intro h a
    exact (congrFun h (Set.rangeFactorization f a)).trans (hξ (Set.apply_rangeSplitting f (Set.rangeFactorization f a)))

theorem card_function_extensions [Finite B] (f : A → B) (ξ : A → C)
    (hξ : ξ.FactorsThrough f) :
    Nat.card {F : B → C // ∀ a, F (f a) = ξ a} =
      Nat.card C ^ (Nat.card B - Nat.card (Set.range f)) := by
  rw [Nat.card_congr (functionExtensionsEquiv f ξ hξ), Nat.card_fun]
  congr 1
  let : Fintype B := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

/-- The number of component classes met by the observations. -/
def observedClassCount (R : Setoid V) (v : A → V) : ℕ :=
  Nat.card (Quotient (R.comap v))

theorem observedClassCount_eq_range (R : Setoid V) (v : A → V) :
    observedClassCount R v = Nat.card (Set.range (Quotient.mk R ∘ v)) :=
  Nat.card_congr (Setoid.comapQuotientEquiv v R)

theorem observedClassCount_le [Finite V] (R : Setoid V) (v : A → V) :
    observedClassCount R v ≤ Nat.card (Quotient R) := by
  rw [observedClassCount_eq_range]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- A consistent observed pattern extends to one colour choice on each
unobserved component. -/
theorem card_clusterColoring_cylinder_of_compatible [Finite V]
    (R : Setoid V) (v : A → V) (ξ : A → C) (hξ : R.comap v ≤ Setoid.ker ξ) :
    Nat.card {σ : ClusterColoring R C // ∀ a, σ.val (v a) = ξ a} =
      Nat.card C ^ (Nat.card (Quotient R) - observedClassCount R v) := by
  let f := Quotient.mk R ∘ v
  have hf : ξ.FactorsThrough f := by
    intro a b h
    have hr := Quotient.exact h
    exact hξ hr
  rw [Nat.card_congr ((clusterColoringEquiv R).subtypeEquiv
    (p := fun σ => ∀ a, σ.val (v a) = ξ a)
    (q := fun F => ∀ a, F (f a) = ξ a) (fun _ => Iff.rfl)), card_function_extensions f ξ hf, observedClassCount_eq_range]

/-- Exact extension count, including inconsistent patterns. -/
theorem card_clusterColoring_cylinder [Finite V]
    (R : Setoid V) (v : A → V) (ξ : A → C) :
    Nat.card {σ : ClusterColoring R C // ∀ a, σ.val (v a) = ξ a} =
      if R.comap v ≤ Setoid.ker ξ then
        Nat.card C ^ (Nat.card (Quotient R) - observedClassCount R v) else 0 := by
  by_cases hξ : R.comap v ≤ Setoid.ker ξ
  · rw [ite_eq_left hξ, card_clusterColoring_cylinder_of_compatible R v ξ hξ]
  · rw [ite_eq_right hξ]
    let : IsEmpty {σ : ClusterColoring R C // ∀ a, σ.val (v a) = ξ a} :=
      ⟨fun σ => hξ (fun a b hab =>
        (σ.property a).symm.trans ((σ.val.property hab).trans (σ.property b)))⟩
    exact Nat.card_of_isEmpty

theorem card_compatible_cylinder [Finite V]
    (R : Setoid V) (v : A → V) (ξ : A → C) :
    Nat.card {σ : V → C // R ≤ Setoid.ker σ ∧ ∀ a, σ (v a) = ξ a} =
      if R.comap v ≤ Setoid.ker ξ then
        Nat.card C ^ (Nat.card (Quotient R) - observedClassCount R v) else 0 := by
  rw [← card_clusterColoring_cylinder]
  exact (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun σ : V → C => R ≤ Setoid.ker σ) (fun σ => ∀ a, σ (v a) = ξ a))).symm

/-- The finite-pattern kernel determined solely by the observed connection
partition and its prescribed colours. -/
def clusterCylinderProbability (R : Setoid V) (v : A → V) (ξ : A → C) : ℝ :=
  if R.comap v ≤ Setoid.ker ξ then
    (Nat.card C ^ observedClassCount R v)⁻¹ else 0

/-- Exact free cylinder probability under independent uniform component colours. -/
theorem clusterColoringProbability_cylinder [Fintype V] [Fintype C] [Nonempty C]
    (R : Setoid V) (v : A → V) (ξ : A → C) :
    (∑ σ : V → C, if ∀ a, σ (v a) = ξ a then clusterColoringProbability R σ else 0) =
      clusterCylinderProbability R v ξ := by
  have ht (σ : V → C) :
      (if ∀ a, σ (v a) = ξ a then clusterColoringProbability R σ else 0) =
      if R ≤ Setoid.ker σ ∧ ∀ a, σ (v a) = ξ a then
        ((Nat.card C : ℝ) ^ Nat.card (Quotient R))⁻¹ else 0 := by
    grind [clusterColoringProbability]
  simp [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_compatible_cylinder, clusterCylinderProbability]
  by_cases hξ : R.comap v ≤ Setoid.ker ξ
  · simp only [hξ, ↓reduceIte, Nat.cast_pow]
    rw [pow_sub₀ _ (by simp) (observedClassCount_le R v), mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ (by simp)), one_mul]
  · simp [hξ, ↓reduceIte, Nat.cast_zero, zero_mul]

/-- Add one distinguished observation or one distinguished prescribed colour. -/
def markedMap (f : A → B) (b : B) (a : Option A) : B := a.elim b f

theorem markedMap_agreement_iff (v : A → V) (g : V) (ξ : A → C) (i : C) (σ : V → C) :
    (∀ a, σ (markedMap v g a) = markedMap ξ i a) ↔
      σ g = i ∧ ∀ a, σ (v a) = ξ a := by
  simp [Option.forall, markedMap, Option.elim_none, Option.elim_some]

theorem observedClassCount_marked_pos [Finite V] (R : Setoid V) (v : A → V) (g : V) :
    0 < observedClassCount R (markedMap v g) := by
  rw [observedClassCount_eq_range]
  exact Nat.card_pos

/-- Pinning and observing are a single pattern on the marked observation set. -/
def pinnedCylinderEquiv (R : Setoid V) (v : A → V) (ξ : A → C) (g : V) (i : C) :
    {σ : PinnedClusterColoring R g i // ∀ a, σ.val.val (v a) = ξ a} ≃
      {σ : ClusterColoring R C // ∀ a, σ.val (markedMap v g a) = markedMap ξ i a} where
  toFun σ := ⟨σ.val.val, (markedMap_agreement_iff v g ξ i σ.val.val.val).mpr
    ⟨σ.val.property, σ.property⟩⟩
  invFun σ := ⟨⟨σ.val, ((markedMap_agreement_iff v g ξ i σ.val.val).mp σ.property).1⟩,
    ((markedMap_agreement_iff v g ξ i σ.val.val).mp σ.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact count of pinned component colourings realizing an observed pattern. -/
theorem card_pinnedClusterColoring_cylinder [Finite V]
    (R : Setoid V) (v : A → V) (ξ : A → C) (g : V) (i : C) :
    Nat.card {σ : PinnedClusterColoring R g i // ∀ a, σ.val.val (v a) = ξ a} =
      if R.comap (markedMap v g) ≤ Setoid.ker (markedMap ξ i) then
        Nat.card C ^ (Nat.card (Quotient R) - observedClassCount R (markedMap v g)) else 0 := by
  rw [Nat.card_congr (pinnedCylinderEquiv R v ξ g i), card_clusterColoring_cylinder]

/-- The pinned cylinder kernel counts only observed classes other than the
distinguished class, and enforces the colour prescribed on that class. -/
def pinnedClusterCylinderProbability (R : Setoid V) (v : A → V) (ξ : A → C)
    (g : V) (i : C) : ℝ :=
  if R.comap (markedMap v g) ≤ Setoid.ker (markedMap ξ i) then
    (Nat.card C ^ (observedClassCount R (markedMap v g) - 1))⁻¹ else 0

end

section

variable {A V C : Type*}

/-! Edwards–Sokal cylinder kernels as functions of finite observed partitions. -/

/-- The free colouring kernel depends only on the observed partition. -/
theorem clusterCylinderProbability_factor (R : Setoid V) (v : A → V) (ξ : A → C) :
    clusterCylinderProbability R v ξ = clusterCylinderProbability (R.comap v) id ξ := rfl

/-- The pinned colouring kernel depends only on the observed marked partition. -/
theorem pinnedClusterCylinderProbability_factor (R : Setoid V) (v : A → V) (ξ : A → C)
    (g : V) (i : C) :
    pinnedClusterCylinderProbability R v ξ g i =
      pinnedClusterCylinderProbability (R.comap (markedMap v g)) some ξ none i := by
  have h : (R.comap (markedMap v g)).comap (markedMap some none) = R.comap (markedMap v g) := by
    apply Setoid.ext
    intro a b
    cases a <;> cases b <;> rfl
  simp [pinnedClusterCylinderProbability, observedClassCount, h]

end

/-!
# Edwards–Sokal parameters

The bond probability is `1 - exp (-β)`. This also verifies the corrected
parameter identity in consequence 1 of Theorem 3.19: the source prints `p_c = 1 - e^{β_c}`,
whereas the coupling `p = 1 - e^{-β}` gives `p_c = 1 - e^{-β_c}`, which holds for the explicit
values `β_c = log (1 + √q)` and `p_c = √q / (1 + √q)`.
-/

/-- The bond probability corresponding to inverse temperature `β`. -/
def bondProbability (β : ℝ) : ℝ := 1 - Real.exp (-β)

theorem bondProbability_pos {β : ℝ} (hβ : 0 < β) : 0 < bondProbability β := sub_pos.mpr (Real.exp_lt_one_iff.2 (neg_neg_of_pos hβ))

theorem bondProbability_lt_one (β : ℝ) : bondProbability β < 1 := sub_lt_self 1 (Real.exp_pos (-β))

@[simp] theorem one_sub_bondProbability (β : ℝ) :
    1 - bondProbability β = Real.exp (-β) := by
  unfold bondProbability
  ring

/-- The independent FK parameter carrier at the actual Potts parameters. -/
def fkParameters (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) : FK.Parameters where
  val := q
  property := by exact_mod_cast (show 1 ≤ q by omega)
  edgeProbability := ⟨bondProbability β, bondProbability_pos hβ, bondProbability_lt_one β⟩

/-- The explicit critical parameters satisfy the corrected identity `p_c = 1 - e^{-β_c}`
(the source prints `p_c = 1 - e^{β_c}` in consequence 1 of Theorem 3.19). -/
theorem bondProbability_pottsCriticalBeta (q : ℕ) (hq : 2 ≤ q) :
    bondProbability (pottsCriticalBeta q) =
      rcCriticalParameter ⟨q, by
        change (1 : ℝ) ≤ q
        exact_mod_cast (show 1 ≤ q by omega)⟩ := by
  have hpos : 0 < 1 + Real.sqrt q := by positivity
  simp [bondProbability, pottsCriticalBeta, rcCriticalParameter,
    Real.exp_neg, Real.exp_log hpos]
  field_simp
  ring

section

variable {E S : Type*} [Fintype E]

/-!
# Finite Edwards–Sokal weight expansion

This finite algebra applies to any list of spin agreement constraints. An open
bond enforces its constraint; a closed bond has weight `exp (-β)`. The two
marginal computations below are proved by finite sums, without a coupling
assumption. The graph and literal boundary identifications are separate steps.
-/

/-- A single Edwards–Sokal bond factor. -/
def bondFactor (β : ℝ) (P : Prop) (b : Bool) : ℝ :=
  if b then (if P then bondProbability β else 0) else Real.exp (-β)

/-- The joint unnormalized weight of spins and bonds. -/
def constraintJointWeight (β : ℝ) (sat : S → E → Prop) (σ : S) (ω : E → Bool) : ℝ :=
  ∏ e, bondFactor β (sat σ e) (ω e)

/-- The Gibbs weight for the supplied agreement constraints. -/
def constraintGibbsWeight (β : ℝ) (sat : S → E → Prop) (σ : S) : ℝ :=
  Real.exp (β * ∑ e, if sat σ e then 1 else 0)

/-- The Bernoulli part of the bond weight, before the cluster-colouring count. -/
def bernoulliBondWeight (β : ℝ) (ω : E → Bool) : ℝ :=
  ∏ e, if ω e then bondProbability β else Real.exp (-β)

theorem sum_bondFactor (β : ℝ) (P : Prop) :
    ∑ b : Bool, bondFactor β P b =
      Real.exp (-β) * Real.exp (β * if P then 1 else 0) := by
  by_cases h : P
  · simp [Fintype.sum_bool, bondFactor, Bool.false_eq_true, ↓reduceIte, h, mul_one, bondProbability, ← Real.exp_add]
  · simp [bondFactor, h]

theorem sum_constraintJointWeight_bonds (β : ℝ) (sat : S → E → Prop) (σ : S) :
    ∑ ω : E → Bool, constraintJointWeight β sat σ ω =
      Real.exp (-β) ^ Fintype.card E * constraintGibbsWeight β sat σ := by
  unfold constraintJointWeight
  rw [← Fintype.prod_sum]
  simp_rw [sum_bondFactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, ← Finset.mul_sum]
  rfl

theorem constraintJointWeight_eq (β : ℝ) (sat : S → E → Prop)
    (σ : S) (ω : E → Bool) :
    constraintJointWeight β sat σ ω = bernoulliBondWeight β ω *
      (if ∀ e, ω e = true → sat σ e then 1 else 0) := by
  have h (e : E) : bondFactor β (sat σ e) (ω e) =
      (if ω e then bondProbability β else Real.exp (-β)) *
        (if ω e = true → sat σ e then 1 else 0) := by
    cases ω e <;> by_cases hs : sat σ e <;> simp [bondFactor, hs]
  simp only [constraintJointWeight, h, Finset.prod_mul_distrib,
    Fintype.prod_boole, bernoulliBondWeight]

theorem bernoulliBondWeight_eq (β : ℝ) (ω : E → Bool) :
    bernoulliBondWeight β ω = bondProbability β ^ Nat.card {e // ω e = true} *
      (1 - bondProbability β) ^ Nat.card {e // ω e = false} := by
  simp [bernoulliBondWeight, Finset.prod_ite, Finset.prod_const,
    Nat.card_eq_fintype_card, Fintype.card_subtype, one_sub_bondProbability,
    Bool.not_eq_true]

variable [Fintype S]

/-- The bond marginal counts exactly the spin configurations compatible with
its open constraints. For graph constraints this count is a power of `q`. -/
theorem sum_constraintJointWeight_spins (β : ℝ) (sat : S → E → Prop) (ω : E → Bool) :
    ∑ σ : S, constraintJointWeight β sat σ ω =
      bernoulliBondWeight β ω * Nat.card {σ : S // ∀ e, ω e = true → sat σ e} := by
  simp only [constraintJointWeight_eq, ← Finset.mul_sum, Finset.sum_boole,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The partition function of the joint spin-bond weight. -/
def constraintJointPartition (β : ℝ) (sat : S → E → Prop) : ℝ :=
  ∑ σ : S, ∑ ω : E → Bool, constraintJointWeight β sat σ ω

theorem constraintJointPartition_eq (β : ℝ) (sat : S → E → Prop) :
    constraintJointPartition β sat = Real.exp (-β) ^ Fintype.card E *
      ∑ σ : S, constraintGibbsWeight β sat σ := by
  simp [constraintJointPartition, sum_constraintJointWeight_bonds, Finset.mul_sum]

theorem constraintJointPartition_pos [Nonempty S] (β : ℝ) (sat : S → E → Prop) :
    0 < constraintJointPartition β sat := by
  rw [constraintJointPartition_eq]
  apply mul_pos (pow_pos (Real.exp_pos _) _)
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The normalized joint spin-bond probability mass. -/
def constraintJointProbability (β : ℝ) (sat : S → E → Prop)
    (σ : S) (ω : E → Bool) : ℝ :=
  constraintJointWeight β sat σ ω / constraintJointPartition β sat

theorem sum_constraintJointProbability [Nonempty S] (β : ℝ) (sat : S → E → Prop) :
    ∑ σ : S, ∑ ω : E → Bool, constraintJointProbability β sat σ ω = 1 := by
  simp [constraintJointProbability, ← Finset.sum_div]
  exact div_self (constraintJointPartition_pos β sat).ne'

/-- Exact Gibbs spin marginal of the finite joint law. -/
theorem constraintJointProbability_spin_marginal [Nonempty S]
    (β : ℝ) (sat : S → E → Prop) (σ : S) :
    ∑ ω : E → Bool, constraintJointProbability β sat σ ω =
      constraintGibbsWeight β sat σ / ∑ τ : S, constraintGibbsWeight β sat τ := by
  simp [constraintJointProbability, ← Finset.sum_div,
    sum_constraintJointWeight_bonds, constraintJointPartition_eq]
  apply mul_div_mul_left <;> simp

end

section

/-!
# Joint spin-bond law for the literal Potts boundary term

The bond index consists of the induced lattice edges and exactly one additional
bond for each boundary vertex. For a positive boundary colour these additional
bonds join the vertex to a ghost of that colour. For boundary colour zero they
are forced closed and can be discarded. No multiplicity of exterior neighbours
appears in this definition, including at corners or in the singleton box.
-/

/-- The frozen finite spin configuration carrier. -/
abbrev SpinConfiguration (q : ℕ) (V : Finset (ℤ × ℤ)) :=
  ↥(V : Set (ℤ × ℤ)) → Set.Icc 1 q

/-- One ghost bond is indexed by one boundary vertex. -/
abbrev BoundaryVertex (V : Finset (ℤ × ℤ)) :=
  {x : ↥(V : Set (ℤ × ℤ)) // x.val ∈ vertexBoundary V}

/-- Interior bonds and one ghost bond per boundary vertex. -/
abbrev LiteralBond (V : Finset (ℤ × ℤ)) :=
  (squareLattice.induce V).edgeSet ⊕ BoundaryVertex V

local instance literalBondDecidableEq (V : Finset (ℤ × ℤ)) : DecidableEq (LiteralBond V) :=
  fun _ _ => Classical.propDecidable _

local instance boundaryVertexFintype (V : Finset (ℤ × ℤ)) : Fintype (BoundaryVertex V) :=
  Fintype.ofFinite _

/-- The agreement enforced by an open interior or ghost bond. -/
abbrev literalAgreement (q : ℕ) (V : Finset (ℤ × ℤ)) (i : Fin (q + 1))
    (σ : SpinConfiguration q V) : LiteralBond V → Prop
  | Sum.inl e => ∀ x ∈ e.val, ∀ y ∈ e.val, σ x = σ y
  | Sum.inr x => (σ x.val : ℕ) = i

theorem sum_literalAgreement (q : ℕ) (V : Finset (ℤ × ℤ)) (i : Fin (q + 1))
    (σ : SpinConfiguration q V) :
    (∑ e : LiteralBond V, if literalAgreement q V i σ e then 1 else 0) =
      -pottsHamiltonian q V i σ := by
  rw [Fintype.sum_sum_type]
  have hb :
      (∑ x : BoundaryVertex V, if (σ x.val : ℕ) = i then (1 : ℝ) else 0) =
      ∑ x : ↥(V : Set (ℤ × ℤ)),
        if x.val ∈ vertexBoundary V ∧ (σ x : ℕ) = i then 1 else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun x : ↥(V : Set (ℤ × ℤ)) =>
      x.val ∈ vertexBoundary V)) (by simp) (fun x => if (σ x : ℕ) = i then 1 else 0),
      Finset.sum_filter]
    grind
  dsimp [literalAgreement]
  unfold pottsHamiltonian
  conv_rhs => rw [neg_sub, sub_neg_eq_add, add_comm]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply Finset.sum_congr
    · ext; simp
    intro e _
    congr 1
  · convert hb using 1
    congr 1
    funext x
    simp

theorem constraintGibbsWeight_literalAgreement (q : ℕ) (V : Finset (ℤ × ℤ))
    (β : ℝ) (i : Fin (q + 1)) (σ : SpinConfiguration q V) :
    constraintGibbsWeight β (literalAgreement q V i) σ =
      Real.exp (-β * pottsHamiltonian q V i σ) := by
  rw [constraintGibbsWeight, sum_literalAgreement]
  ring

/-- The actual joint spin-bond probability mass for the frozen Hamiltonian. -/
abbrev literalJointProbability (q : ℕ) (V : Finset (ℤ × ℤ)) (β : ℝ) (i : Fin (q + 1))
    (σ : SpinConfiguration q V) (ω : LiteralBond V → Bool) : ℝ :=
  constraintJointProbability β (literalAgreement q V i) σ ω

/-- Summing the bonds recovers the exact frozen Potts probability, including
its literal soft boundary term. -/
theorem literalJointProbability_spin_marginal (q : ℕ) (hq : 2 ≤ q)
    (V : Finset (ℤ × ℤ)) (β : ℝ) (i : Fin (q + 1)) (σ : SpinConfiguration q V) :
    ∑ ω : LiteralBond V → Bool, literalJointProbability q V β i σ ω =
      pottsProb q V β i σ := by
  let : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  simp [literalJointProbability]
  have h := constraintJointProbability_spin_marginal β (literalAgreement q V i) σ
  simp only [constraintGibbsWeight_literalAgreement] at h
  assumption

theorem sum_literalJointProbability (q : ℕ) (hq : 2 ≤ q)
    (V : Finset (ℤ × ℤ)) (β : ℝ) (i : Fin (q + 1)) :
    ∑ σ : SpinConfiguration q V, ∑ ω : LiteralBond V → Bool,
      literalJointProbability q V β i σ ω = 1 := by
  let : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  exact sum_constraintJointProbability ..

end

section

variable {V C : Type*}

/-!
# Finite free Edwards–Sokal coupling

Open bonds enforce agreement of their endpoint colours. This is precisely
constancy on the actual connected components, including isolated vertices.
Counting these colourings identifies the bond marginal with the finite free
random-cluster law at `p = 1 - exp (-β)` and integer cluster weight `q`.
-/

/-- The two endpoints of an edge have the same colour. -/
def edgeAgreement (G : SimpleGraph V) (σ : V → C) (e : G.edgeSet) : Prop :=
  ∀ x ∈ e.val, ∀ y ∈ e.val, σ x = σ y

/-- Open-edge agreement is exactly constancy on connected components. -/
theorem open_edgeAgreement_iff (G : SimpleGraph V) (A : FK.Configuration G) (σ : V → C) :
    (∀ e ∈ A, edgeAgreement G σ e) ↔
      (FK.openGraph G A).reachableSetoid ≤ Setoid.ker σ := by
  constructor
  · intro h
    apply FK.reachableSetoid_le_of_adj
    intro x y hxy
    rcases (FK.openGraph_adj G A x y).mp hxy with ⟨e, he, hexy⟩
    exact h e he x
      (by solve_by_elim) y
      (by simp [hexy])
  · intro h e he x hx y hy
    by_cases hxy : x = y
    · exact congrArg σ hxy
    · exact h ((FK.openGraph_adj G A x y).mpr
            ⟨e, he, (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩⟩).reachable

variable [Finite V] (G : SimpleGraph V)

local instance graphVertexFintype : Fintype V := Fintype.ofFinite _
local instance graphEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance graphEdgeDecidableEq : DecidableEq G.edgeSet :=
  fun _ _ => Classical.propDecidable _

theorem bool_edgeAgreement_iff (σ : V → C) (ω : G.edgeSet → Bool) :
    (∀ e, ω e = true → edgeAgreement G σ e) ↔
      (FK.openGraph G (FK.boolConfigurationEquiv G ω)).reachableSetoid ≤ Setoid.ker σ := by
  simpa [FK.mem_boolConfigurationEquiv] using
    open_edgeAgreement_iff G (FK.boolConfigurationEquiv G ω) σ

/-- There is one independent colour choice per actual open component. -/
theorem card_edgeAgreement (ω : G.edgeSet → Bool) :
    Nat.card {σ : V → C // ∀ e, ω e = true → edgeAgreement G σ e} =
      Nat.card C ^ FK.componentCount G (FK.BoundaryCondition.free ∅)
        (FK.boolConfigurationEquiv G ω) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun σ => bool_edgeAgreement_iff G σ ω)), card_clusterColoring, FK.componentCount, FK.componentSetoid_free]

@[simp] theorem card_pottsColors (q : ℕ) : Nat.card (Set.Icc 1 q) = q := by
  rw [Nat.card_eq_fintype_card, Fintype.card_Icc, Nat.card_Icc]
  omega

/-- The free random-cluster weight is the Bernoulli bond weight times the
number of compatible Potts colourings. -/
theorem fk_weight_eq_bernoulli (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (ω : G.edgeSet → Bool) :
    FK.weight G (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅)
        (FK.boolConfigurationEquiv G ω) =
      bernoulliBondWeight β ω * q ^
        FK.componentCount G (FK.BoundaryCondition.free ∅) (FK.boolConfigurationEquiv G ω) := by
  rw [bernoulliBondWeight_eq, FK.weight, FK.card_boolConfigurationEquiv,
    FK.closed_card_boolConfigurationEquiv, FK.card_boolConfigurationEquiv]
  rfl

/-- Summing the spin variable gives exactly the free random-cluster weight. -/
theorem sum_graphJointWeight_spins (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (ω : G.edgeSet → Bool) :
    ∑ σ : V → Set.Icc 1 q, constraintJointWeight β (edgeAgreement G) σ ω =
      FK.weight G (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅)
        (FK.boolConfigurationEquiv G ω) := by
  rw [sum_constraintJointWeight_spins, card_edgeAgreement, card_pottsColors,
    fk_weight_eq_bernoulli, Nat.cast_pow]

/-- The joint spin-bond partition function is exactly the FK partition function. -/
theorem graphJointPartition_eq_fk (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) :
    constraintJointPartition β (edgeAgreement G (C := Set.Icc 1 q)) =
      FK.partitionFunction G (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅) := by
  unfold constraintJointPartition
  rw [Finset.sum_comm]
  simp_rw [sum_graphJointWeight_spins G q hq β hβ]
  exact (FK.boolConfigurationEquiv G).sum_comp _

/-- The joint weight factors into the FK weight and the probability of the
given colouring under independent uniform colours on open components. -/
theorem graphJointWeight_eq_fk_mul_coloring
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (σ : V → Set.Icc 1 q) (ω : G.edgeSet → Bool) :
    constraintJointWeight β (edgeAgreement G) σ ω =
      FK.weight G (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅)
        (FK.boolConfigurationEquiv G ω) *
      clusterColoringProbability
        (FK.openGraph G (FK.boolConfigurationEquiv G ω)).reachableSetoid σ := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [constraintJointWeight_eq, fk_weight_eq_bernoulli, clusterColoringProbability]
  simp only [bool_edgeAgreement_iff, card_pottsColors, FK.componentCount,
    FK.componentSetoid_free]
  split_ifs <;> simp only [mul_one, mul_zero, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0)]

/-- Finite Edwards–Sokal disintegration: conditionally on the bonds, each
actual connected component receives one independent uniform colour. -/
theorem graphJointProbability_eq_fk_mul_coloring
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (σ : V → Set.Icc 1 q) (ω : G.edgeSet → Bool) :
    constraintJointProbability β (edgeAgreement G) σ ω =
      FK.configurationProbability G (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅)
        (FK.boolConfigurationEquiv G ω) *
      clusterColoringProbability
        (FK.openGraph G (FK.boolConfigurationEquiv G ω)).reachableSetoid σ := by
  rw [constraintJointProbability, graphJointWeight_eq_fk_mul_coloring G q hq β hβ,
    graphJointPartition_eq_fk G q hq β hβ, FK.configurationProbability]
  ring

/-- The finite free Gibbs spin law is the mixture of uniform component
colourings against the actual finite free FK law. -/
theorem graphGibbsProbability_eq_clusterMixture
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (σ : V → Set.Icc 1 q) :
    constraintGibbsWeight β (edgeAgreement G) σ /
        ∑ τ : V → Set.Icc 1 q, constraintGibbsWeight β (edgeAgreement G) τ =
      ∑ ω : G.edgeSet → Bool,
        FK.configurationProbability G (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅)
          (FK.boolConfigurationEquiv G ω) *
        clusterColoringProbability
          (FK.openGraph G (FK.boolConfigurationEquiv G ω)).reachableSetoid σ := by
  let : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  rw [← constraintJointProbability_spin_marginal]
  simp_all [graphJointProbability_eq_fk_mul_coloring]

/-- Every finite spin event, in particular every spin cylinder, is given by
the corresponding mixture of component-colouring probabilities. -/
theorem graphGibbsProbability_event_eq_clusterMixture
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (s : Set (V → Set.Icc 1 q)) :
    (∑ σ : V → Set.Icc 1 q,
      if σ ∈ s then constraintGibbsWeight β (edgeAgreement G) σ /
        (∑ τ : V → Set.Icc 1 q, constraintGibbsWeight β (edgeAgreement G) τ) else 0) =
      ∑ ω : G.edgeSet → Bool,
        FK.configurationProbability G (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅)
          (FK.boolConfigurationEquiv G ω) *
        ∑ σ : V → Set.Icc 1 q,
          if σ ∈ s then clusterColoringProbability
            (FK.openGraph G (FK.boolConfigurationEquiv G ω)).reachableSetoid σ else 0 := by
  simp_rw [graphGibbsProbability_eq_clusterMixture G q hq β hβ]
  calc
    _ = ∑ σ : V → Set.Icc 1 q, ∑ ω : G.edgeSet → Bool,
        FK.configurationProbability G (fkParameters q hq β hβ) (FK.BoundaryCondition.free ∅)
          (FK.boolConfigurationEquiv G ω) *
        (if σ ∈ s then clusterColoringProbability
          (FK.openGraph G (FK.boolConfigurationEquiv G ω)).reachableSetoid σ else 0) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp
    _ = _ := by rw [Finset.sum_comm]; simp [Finset.mul_sum]

end

/-! One-point pinned and two-point free colouring kernels, with the corrected factors. -/

private theorem setoid_top_of_two_classes {A : Type*} (R : Setoid A) (x y : A)
    (hcover : ∀ a, a = x ∨ a = y) (hxy : R x y) : R = ⊤ := by
  apply top_unique
  intro a b _
  rcases hcover a with rfl | rfl <;> rcases hcover b with rfl | rfl
  · exact R.refl _
  · exact hxy
  · exact R.symm hxy
  · exact R.refl _

private theorem setoid_bot_of_two_classes {A : Type*} (R : Setoid A) (x y : A)
    (hcover : ∀ a, a = x ∨ a = y) (hxy : ¬ R x y) : R = ⊥ := by
  apply bot_unique
  intro a b hab
  rcases hcover a with rfl | rfl <;> rcases hcover b with rfl | rfl
  · rfl
  · solve_by_elim
  · solve_by_elim
  · rfl

private theorem card_quotient_top {A : Type*} [Nonempty A] : Nat.card (Quotient (⊤ : Setoid A)) = 1 := by
  let : Subsingleton (Quotient (⊤ : Setoid A)) := Quotient.subsingleton_iff.mpr rfl
  let : Nonempty (Quotient (⊤ : Setoid A)) := ⟨Quotient.mk _ (Classical.choice inferInstance)⟩
  exact Nat.card_unique

/-- Two observed spins have one uniform colour if connected, and two independent
uniform colours otherwise. -/
theorem free_two_point_kernel (q : ℕ) (c : Set.Icc 1 q) (R : Setoid Bool) :
    clusterCylinderProbability R id (fun _ : Bool => c) =
      if R false true then (q : ℝ)⁻¹ else (q ^ 2)⁻¹ := by
  unfold clusterCylinderProbability
  rw [ite_eq_left (by intro _ _ _; rfl), card_pottsColors]
  have hcount : observedClassCount R id = Nat.card (Quotient R) := rfl
  rw [hcount]
  by_cases h : R false true
  · rw [ite_eq_left h, setoid_top_of_two_classes R false true (by simp) h, card_quotient_top, pow_one]
  · rw [ite_eq_right h, setoid_bot_of_two_classes R false true (by simp) h,
      Nat.card_congr Setoid.quotientBotEquiv]
    simp

/-- An observed spin equals the pinned colour certainly in the ghost class,
and with uniform probability otherwise. -/
theorem wired_one_point_kernel (q : ℕ) (c : Set.Icc 1 q) (R : Setoid (Option PUnit)) :
    pinnedClusterCylinderProbability R some (fun _ : PUnit => c) none c =
      if R (some PUnit.unit) none then 1 else (q : ℝ)⁻¹ := by
  unfold pinnedClusterCylinderProbability
  rw [ite_eq_left (by
    intro a b _
    cases a <;> cases b <;> rfl), card_pottsColors]
  have hid : markedMap some none = (id : Option PUnit → Option PUnit) := by
    funext a; cases a <;> rfl
  have hcount : observedClassCount R (markedMap some none) = Nat.card (Quotient R) := by
    rw [hid]
    rfl
  rw [hcount]
  have hcover : ∀ a : Option PUnit, a = some PUnit.unit ∨ a = none := by
    intro a; cases a with
    | none => simp
    | some a => simp
  by_cases h : R (some PUnit.unit) none
  · rw [ite_eq_left h, setoid_top_of_two_classes R _ _ hcover h, card_quotient_top]
    norm_num
  · rw [ite_eq_right h, setoid_bot_of_two_classes R _ _ hcover h,
      Nat.card_congr Setoid.quotientBotEquiv]
    norm_num

end PottsDiscontinuity.Potts

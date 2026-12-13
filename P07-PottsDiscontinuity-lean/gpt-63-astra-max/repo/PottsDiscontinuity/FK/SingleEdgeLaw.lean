module

public import PottsDiscontinuity.FK.FrozenBridge

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q.
Only the general finite-graph declaration used by the box comparison is extracted. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Generalized to independent interior edge probability and cluster weight at least one. -/

namespace PottsDiscontinuity.FK

open scoped Classical

section

variable {V : Type*} {G : SimpleGraph V}

theorem componentSetoid_le_wired_union_of_edge_endpoints
    (ξ : BoundaryCondition V) (D : Set V) (A : Configuration G)
    (hA : ∀ ⦃e : G.edgeSet⦄, e ∈ A → ∀ ⦃u : V⦄, u ∈ e.1 → u ∈ D) :
    componentSetoid G ξ A ≤ (BoundaryCondition.wired (ξ.boundary ∪ D)).partition := by
  apply componentSetoid_le
  · apply reachableSetoid_le_of_adj (openGraph G A)
      (BoundaryCondition.wired (ξ.boundary ∪ D)).partition
    intro x y hxy
    rw [openGraph_adj] at hxy
    rcases hxy with ⟨e, heA, hexy⟩
    apply (BoundaryCondition.wired_rel (ξ.boundary ∪ D) x y).2
    right
    constructor
    · exact Set.mem_union_right _ (hA heA (by solve_by_elim))
    · exact Set.mem_union_right _ (hA heA (by simp [hexy]))
  · intro x y hxy
    apply (BoundaryCondition.wired_rel (ξ.boundary ∪ D) x y).2
    rcases ξ.supported hxy with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · grind

/-!
# Opening an edge between distinct wired components

The new quotient is explicitly identified with the old component quotient with
one class removed. Thus opening a genuine edge between different components
merges exactly two classes, counting all original isolated vertices as before.
-/

 noncomputable def collapseComponent (s : Setoid V) (u v : V)
    (hne : ¬ s.r u v) (x : V) : {q : Quotient s // q ≠ Quotient.mk s v} := 
  if h : Quotient.mk s x = Quotient.mk s v then
    ⟨Quotient.mk s u, fun h => hne (Quotient.exact h)⟩ else ⟨Quotient.mk s x, h⟩

 theorem collapseComponent_respects (s : Setoid V) (u v : V)
    (hne : ¬ s.r u v) {x y : V} (hxy : s.r x y) :
    collapseComponent s u v hne x = collapseComponent s u v hne y := by
  simp [collapseComponent, Quotient.sound hxy]

 theorem collapseComponent_surjective (s : Setoid V) (u v : V)
    (hne : ¬ s.r u v) : Function.Surjective (collapseComponent s u v hne) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  refine ⟨x, ?_⟩
  simp [collapseComponent, hq]

/-- The quotient after adding an edge between distinct components is the old
quotient with the second endpoint's class removed. This is a real equivalence. -/
def componentQuotientInsertEquiv [DecidableEq G.edgeSet]
    (ξ : BoundaryCondition V) (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (hne : ¬ (componentSetoid G ξ A).r u v) :
    Quotient (componentSetoid G ξ (insert ⟨s(u,v), G.mem_edgeSet.mpr huv⟩ A)) ≃
      {q : Quotient (componentSetoid G ξ A) //
        q ≠ Quotient.mk (componentSetoid G ξ A) v} := by
  let s := componentSetoid G ξ A
  let t := componentSetoid G ξ (insert ⟨s(u,v), G.mem_edgeSet.mpr huv⟩ A)
  let f := collapseComponent s u v hne
  have hst : s ≤ t := componentSetoid_mono ξ (Finset.subset_insert _ _)
  have htuv : t.r u v := by
    apply actualConnected_component
    apply actualConnected_of_adj
    rw [openGraph_adj]
    exact ⟨⟨s(u,v), G.mem_edgeSet.mpr huv⟩, Finset.mem_insert_self _ _, rfl⟩
  have huvf : f u = f v := by
    apply Subtype.ext
    simp [f, collapseComponent, show Quotient.mk s u ≠ Quotient.mk s v from
      fun h => hne (Quotient.exact h)]
  have hle : t ≤ Setoid.ker f := by
    apply componentSetoid_le
    · apply reachableSetoid_le_of_adj
      intro x y hxy
      rw [openGraph_adj] at hxy
      rcases hxy with ⟨e, he, hexy⟩
      rcases Finset.mem_insert.mp he with he | he
      · subst e
        rcases Sym2.eq_iff.mp hexy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact huvf
        · exact huvf.symm
      · apply collapseComponent_respects
        apply actualConnected_component
        apply actualConnected_of_adj
        rw [openGraph_adj]
        exact ⟨e,he,hexy⟩
    · intro x y hxy
      exact collapseComponent_respects s u v hne (boundary_component G ξ A hxy)
  have hge : Setoid.ker f ≤ t := by
    intro x y hxy
    have he := congrArg Subtype.val hxy
    by_cases hx : Quotient.mk s x = Quotient.mk s v <;>
      by_cases hy : Quotient.mk s y = Quotient.mk s v
    · exact hst (Quotient.exact (hx.trans hy.symm))
    · exact t.trans (hst (Quotient.exact hx)) (t.trans (t.symm htuv) (hst (by
          apply Quotient.exact
          simpa [f, collapseComponent, hx, hy] using he)))
    · exact t.trans (hst (by
          apply Quotient.exact
          simpa [f, collapseComponent, hx, hy] using he)) (t.trans htuv (hst (Quotient.exact hy.symm)))
    · apply hst
      apply Quotient.exact
      simpa [f, collapseComponent, hx, hy] using he
  exact (Quotient.congrRight (Setoid.ext_iff.mp (le_antisymm hle hge))).trans
    (Setoid.quotientKerEquivOfSurjective f (collapseComponent_surjective s u v hne))

/-- Opening an edge between different wired components decreases their number
by exactly one. The edge need not be separately assumed absent: distinctness
already implies that fact. -/
theorem componentCount_insert_of_not_related [Finite V] [DecidableEq G.edgeSet]
    (ξ : BoundaryCondition V) (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (hne : ¬ (componentSetoid G ξ A).r u v) :
    componentCount G ξ (insert ⟨s(u,v), G.mem_edgeSet.mpr huv⟩ A) + 1 =
      componentCount G ξ A := by
  let s := componentSetoid G ξ A
  let : Fintype (Quotient s) := Fintype.ofFinite _
  have hpos : 0 < Nat.card (Quotient s) := by
    let : Nonempty (Quotient s) := ⟨Quotient.mk s u⟩
    exact Nat.card_pos
  change Nat.card (Quotient _) + 1 = Nat.card (Quotient s)
  rw [Nat.card_congr (componentQuotientInsertEquiv ξ A huv hne), Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  grind [Fintype.card_unique, Nat.card_eq_fintype_card]

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V} [DecidableEq G.edgeSet]

/-!
# Supermodularity of the actual wired component count

Opening one edge merges two components precisely when its endpoints are not
already identified. More open edges can only make those endpoints more likely
to be identified. The corresponding diminishing component loss is summed along
finite edge additions to obtain the FK lattice condition's counting input.
-/

theorem componentCount_insert_increment_mono (ξ : BoundaryCondition V)
    (A B : Configuration G) (hAB : A ⊆ B) (e : G.edgeSet) :
    componentCount G ξ (insert e A) + componentCount G ξ B ≤
      componentCount G ξ (insert e B) + componentCount G ξ A := by
  obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
  have huv : G.Adj u v := G.mem_edgeSet.mp (by grind)
  have he' : e = ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ := Subtype.ext he.symm
  subst e
  by_cases hA : (componentSetoid G ξ A).r u v
  · rw [componentCount_insert_eq_of_related ξ A huv hA,
      componentCount_insert_eq_of_related ξ B huv (componentSetoid_mono ξ hAB hA)]
    omega
  · have ha := componentCount_insert_of_not_related ξ A huv hA
    by_cases hB : (componentSetoid G ξ B).r u v
    · rw [componentCount_insert_eq_of_related ξ B huv hB]
      omega
    · have hb := componentCount_insert_of_not_related ξ B huv hB
      omega

/-- The loss from adding any common finite set of edges decreases when the
initial open configuration is larger. No subtraction conventions are needed. -/
theorem componentCount_union_increment_mono (ξ : BoundaryCondition V)
    (A B : Configuration G) (hAB : A ⊆ B) (C : Configuration G) :
    componentCount G ξ (A ∪ C) + componentCount G ξ B ≤
      componentCount G ξ (B ∪ C) + componentCount G ξ A := by
  induction C using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert e C he ih =>
    have hi := componentCount_insert_increment_mono ξ (A ∪ C) (B ∪ C) (Finset.union_subset_union_left hAB) e
    simp [Finset.union_insert] at *
    omega

/-- The exact wired component count is supermodular on the finite edge lattice. -/
theorem componentCount_supermodular (ξ : BoundaryCondition V) (A B : Configuration G) :
    componentCount G ξ A + componentCount G ξ B ≤
      componentCount G ξ (A ∩ B) + componentCount G ξ (A ∪ B) := by
  have h := componentCount_union_increment_mono ξ (A ∩ B) B Finset.inter_subset_right A
  have hi : A ∩ B ∪ A = A := Finset.union_eq_right.mpr Finset.inter_subset_left
  grind

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-!
# Comparison under coarser boundary wiring

The cross lattice condition is proved from the same actual component-merging
calculation for two boundary partitions. Mathlib's complete Holley theorem then
compares the normalized finite FK laws on every increasing nonnegative function.
-/

local instance boundaryComparisonEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance boundaryComparisonEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

omit [Finite V] in
theorem componentSetoid_mono_edges_boundary (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (A B : Configuration G) (hAB : A ⊆ B) :
    componentSetoid G ξ A ≤ componentSetoid G η B := by
  apply componentSetoid_le
  · intro x y h
    exact actualConnected_component G η B (actualConnected_mono hAB h)
  · exact le_trans hξη le_sup_right

theorem componentCount_insert_increment_mono_boundary (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (A B : Configuration G) (hAB : A ⊆ B)
    (e : G.edgeSet) :
    componentCount G ξ (insert e A) + componentCount G η B ≤
      componentCount G η (insert e B) + componentCount G ξ A := by
  obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
  have huv : G.Adj u v := G.mem_edgeSet.mp (by grind)
  have he' : e = ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ := Subtype.ext he.symm
  subst e
  by_cases hA : (componentSetoid G ξ A).r u v
  · rw [componentCount_insert_eq_of_related ξ A huv hA,
      componentCount_insert_eq_of_related η B huv
        (componentSetoid_mono_edges_boundary ξ η hξη A B hAB hA)]
    omega
  · have ha := componentCount_insert_of_not_related ξ A huv hA
    by_cases hB : (componentSetoid G η B).r u v
    · rw [componentCount_insert_eq_of_related η B huv hB]
      omega
    · have hb := componentCount_insert_of_not_related η B huv hB
      omega

theorem componentCount_union_increment_mono_boundary (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (A B : Configuration G) (hAB : A ⊆ B)
    (C : Configuration G) :
    componentCount G ξ (A ∪ C) + componentCount G η B ≤
      componentCount G η (B ∪ C) + componentCount G ξ A := by
  induction C using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert e C he ih =>
    have hi := componentCount_insert_increment_mono_boundary ξ η hξη (A ∪ C) (B ∪ C)
      (Finset.union_subset_union_left hAB) e
    simp [Finset.union_insert] at *
    omega

theorem componentCount_cross_supermodular (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (A B : Configuration G) :
    componentCount G ξ A + componentCount G η B ≤
      componentCount G ξ (A ∩ B) + componentCount G η (A ∪ B) := by
  have h := componentCount_union_increment_mono_boundary ξ η hξη (A ∩ B) B
    Finset.inter_subset_right A
  have hi : A ∩ B ∪ A = A := Finset.union_eq_right.mpr Finset.inter_subset_left
  grind

theorem weight_cross_lattice_condition (q : Parameters) (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (A B : Configuration G) :
    weight G q ξ A * weight G q η B ≤
      weight G q ξ (A ∩ B) * weight G q η (A ∪ B) := by
  have hc (C : Configuration G) : C.card ≤ Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ C
  have hclosed : (Nat.card G.edgeSet - A.card) + (Nat.card G.edgeSet - B.card) =
      (Nat.card G.edgeSet - (A ∩ B).card) +
        (Nat.card G.edgeSet - (A ∪ B).card) := by
    grind
  have hproduct (C D : Configuration G) :
      weight G q ξ C * weight G q η D =
        (edgeParameter q ^ (C.card+D.card) *
          (1-edgeParameter q) ^ ((Nat.card G.edgeSet-C.card)+(Nat.card G.edgeSet-D.card))) *
            q.val ^ (componentCount G ξ C + componentCount G η D) := by
    simp [weight, pow_add]
    ring
  rw [hproduct, hproduct, ← Finset.card_inter_add_card_union, hclosed]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ q.property (componentCount_cross_supermodular ξ η hξη A B))
    (mul_nonneg (pow_nonneg (edgeParameter_pos q).le _)
      (pow_nonneg (one_sub_edgeParameter_pos q).le _))

theorem configurationProbability_cross_lattice_condition (q : Parameters)
    (ξ η : BoundaryCondition V) (hξη : ξ.partition ≤ η.partition) (A B : Configuration G) :
    configurationProbability G q ξ A * configurationProbability G q η B ≤
      configurationProbability G q ξ (A ∩ B) * configurationProbability G q η (A ∪ B) := by
  simp [configurationProbability, div_mul_div_comm]
  exact (div_le_div_iff_of_pos_right
    (mul_pos (partitionFunction_pos G q ξ) (partitionFunction_pos G q η))).mpr
      (weight_cross_lattice_condition q ξ η hξη A B)

/-- Coarser wiring increases every increasing nonnegative observable under the
actual normalized finite FK laws, at the same parameters. -/
theorem configurationProbability_boundary_comparison (q : Parameters)
    (ξ η : BoundaryCondition V) (hξη : ξ.partition ≤ η.partition)
    (f : Configuration G → ℝ) (hf0 : ∀ A, 0 ≤ f A) (hf : Monotone f) :
    ∑ A, f A * configurationProbability G q ξ A ≤
      ∑ A, f A * configurationProbability G q η A := _root_.holley (μ := f) (f := configurationProbability G q ξ)
    (g := configurationProbability G q η) hf0
    (fun A => (configurationProbability_pos G q ξ A).le)
    (fun A => (configurationProbability_pos G q η A).le) hf
    (by rw [sum_configurationProbability, sum_configurationProbability])
    (configurationProbability_cross_lattice_condition q ξ η hξη)

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-!
# Positive association of the actual finite FK law

The component count is the original wired quotient count, including isolated
vertices. Its proved supermodularity gives the lattice condition for the exact
FK weights. The complete mathlib four-functions/FKG theorem then yields
positive association, without introducing any probabilistic assumption.
-/

local instance positiveAssociationEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance positiveAssociationEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

theorem weight_lattice_condition (q : Parameters) (ξ : BoundaryCondition V)
    (A B : Configuration G) :
    weight G q ξ A * weight G q ξ B ≤
      weight G q ξ (A ∩ B) * weight G q ξ (A ∪ B) := by
  have hc (C : Configuration G) : C.card ≤ Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ C
  have hclosed : (Nat.card G.edgeSet - A.card) + (Nat.card G.edgeSet - B.card) =
      (Nat.card G.edgeSet - (A ∩ B).card) +
        (Nat.card G.edgeSet - (A ∪ B).card) := by
    grind
  have hproduct (C D : Configuration G) :
      weight G q ξ C * weight G q ξ D =
        (edgeParameter q ^ (C.card+D.card) *
          (1-edgeParameter q) ^ ((Nat.card G.edgeSet-C.card)+(Nat.card G.edgeSet-D.card))) *
            q.val ^ (componentCount G ξ C + componentCount G ξ D) := by
    simp [weight, pow_add]
    ring
  rw [hproduct, hproduct, ← Finset.card_inter_add_card_union, hclosed]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ q.property (componentCount_supermodular ξ A B))
    (mul_nonneg (pow_nonneg (edgeParameter_pos q).le _)
      (pow_nonneg (one_sub_edgeParameter_pos q).le _))

theorem configurationProbability_lattice_condition (q : Parameters)
    (ξ : BoundaryCondition V) (A B : Configuration G) :
    configurationProbability G q ξ A * configurationProbability G q ξ B ≤
      configurationProbability G q ξ (A ∩ B) *
        configurationProbability G q ξ (A ∪ B) := by
  simp [configurationProbability, div_mul_div_comm]
  exact (div_le_div_iff_of_pos_right
    (mul_pos (partitionFunction_pos G q ξ) (partitionFunction_pos G q ξ))).mpr
      (weight_lattice_condition q ξ A B)

/-- Increasing nonnegative functions are positively correlated under the exact
normalized configuration probabilities of equation (1.2). -/
theorem configurationProbability_positive_association (q : Parameters)
    (ξ : BoundaryCondition V) (f g : Configuration G → ℝ)
    (hf0 : ∀ A, 0 ≤ f A) (hg0 : ∀ A, 0 ≤ g A)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ A, configurationProbability G q ξ A * f A) *
      (∑ A, configurationProbability G q ξ A * g A) ≤
        ∑ A, configurationProbability G q ξ A * (f A * g A) := by
  simpa [sum_configurationProbability, one_mul] using _root_.fkg (μ := configurationProbability G q ξ)
    (f := f) (g := g) (fun A => (configurationProbability_pos G q ξ A).le)
    hf0 hg0 hf hg (configurationProbability_lattice_condition q ξ)

end

theorem law_eq_of_boundary_partition_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (q : Parameters) (ξ η : BoundaryCondition V)
    (hξη : ξ.partition = η.partition) : law G q ξ = law G q η := by
  have hcount (A : Configuration G) :
      componentCount G ξ A = componentCount G η A := by
    simp [componentCount, componentSetoid]
    rw [hξη]
  have hw (A : Configuration G) : weight G q ξ A = weight G q η A := by
    simp [weight, hcount]
  have hpartition : partitionFunction G q ξ = partitionFunction G q η := by
    grind [partitionFunction, FiniteProbability.partition]
  ext A
  simp [law_apply, configurationProbability, hw, hpartition]

section

variable {V : Type*} [Finite V] {G : SimpleGraph V} [DecidableEq G.edgeSet]

/-!
# The exact law of an edge within a wired component

Fix all edges except one original graph edge, whose endpoints are already in
the same wired component. The two remaining configurations have FK weight
odds `p / (1 - p)`. Their normalized probabilities therefore give open
conditional probability `p`. Boundary identification alone suffices for this
calculation, as required by the wired-edge convention on page 5 of the paper.

The conditional formula below is the ratio of actual singleton probabilities
on the two-element event `{A, insert e A}`. Its denominator is strictly positive.
It is not a claim that an arbitrary edge has open conditional probability `p`.
-/

/-- An absent edge inside an existing wired component changes only the two
Bernoulli factors in the FK weight. -/
theorem weight_insert_balance_of_related (q : Parameters) (ξ : BoundaryCondition V)
    (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (he : ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∉ A)
    (hrelated : (componentSetoid G ξ A).r u v) :
    (1 - edgeParameter q) * weight G q ξ (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ A) =
      edgeParameter q * weight G q ξ A := by
  have hcard : A.card + 1 ≤ Nat.card G.edgeSet := by
    let := Fintype.ofFinite G.edgeSet
    rw [Nat.card_eq_fintype_card, ← Finset.card_insert_of_notMem he]
    exact Finset.card_le_univ _
  have hexponent : Nat.card G.edgeSet - A.card =
      (Nat.card G.edgeSet - (A.card + 1)) + 1 := by omega
  rw [weight, weight, Finset.card_insert_of_notMem he,
    componentCount_insert_eq_of_related ξ A huv hrelated, hexponent, pow_succ, pow_succ]
  ring

theorem configurationProbability_insert_balance_of_related (q : Parameters)
    (ξ : BoundaryCondition V) (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (he : ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∉ A)
    (hrelated : (componentSetoid G ξ A).r u v) :
    (1 - edgeParameter q) *
        configurationProbability G q ξ (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ A) =
      edgeParameter q * configurationProbability G q ξ A := by
  unfold configurationProbability
  simp [← mul_div_assoc, weight_insert_balance_of_related q ξ A huv he hrelated]

/-- The open probability conditional on the two possible states of this edge,
with every other original edge fixed by `A`, equals the edge parameter. -/
theorem configurationProbability_pair_ratio_of_related (q : Parameters)
    (ξ : BoundaryCondition V) (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (he : ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∉ A)
    (hrelated : (componentSetoid G ξ A).r u v) :
    configurationProbability G q ξ (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ A) /
      (configurationProbability G q ξ A +
        configurationProbability G q ξ (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ A)) =
      edgeParameter q := by
  apply (div_eq_iff (add_pos (configurationProbability_pos G q ξ A)
    (configurationProbability_pos G q ξ _)).ne').mpr
  have h := configurationProbability_insert_balance_of_related q ξ A huv he hrelated
  linarith

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-!
# FKG and wiring comparison for actual increasing events

The finite sums are identified with the real-valued probabilities of the
existing full power-set FK measure. In particular the correlation inequality
and wiring comparison below are statements about that measure itself.
-/

local instance increasingEventsEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _

theorem measure_toReal_eq_indicator_sum (q : Parameters) (ξ : BoundaryCondition V)
    (s : Set (Configuration G)) :
    (measure G q ξ s).toReal =
      ∑ A, configurationProbability G q ξ A * s.indicator (fun _ => 1) A := by
  rw [measure_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro A hA
    by_cases h : A ∈ s
    · simp [Set.indicator, h, law_apply,
        ENNReal.toReal_ofReal (configurationProbability_pos G q ξ A).le]
    · simp [h]
  · intro A hA
    by_cases h : A ∈ s
    · simpa [h] using (law G q ξ).apply_ne_top A
    · simp [h]

omit [Finite V] in
private theorem event_indicator_nonneg (s : Set (Configuration G)) :
    ∀ A, 0 ≤ s.indicator (fun _ => (1 : ℝ)) A := by
  grind [Set.indicator]

omit [Finite V] in
private theorem event_indicator_monotone (s : Set (Configuration G)) (hs : IsUpperSet s) :
    Monotone (s.indicator (fun _ => (1 : ℝ))) := by
  intro A B hAB
  by_cases hA : A ∈ s
  · have hB := hs hAB hA
    simp_all
  · simp [Set.indicator_of_notMem hA]
    exact event_indicator_nonneg ..

/-- Any two increasing events are positively correlated under the actual FK measure. -/
theorem measure_positive_association (q : Parameters) (ξ : BoundaryCondition V)
    (s t : Set (Configuration G)) (hs : IsUpperSet s) (ht : IsUpperSet t) :
    (measure G q ξ s).toReal * (measure G q ξ t).toReal ≤
      (measure G q ξ (s ∩ t)).toReal := by
  have h := configurationProbability_positive_association q ξ
    (s.indicator fun _ => 1) (t.indicator fun _ => 1)
    (event_indicator_nonneg s) (event_indicator_nonneg t)
    (event_indicator_monotone s hs) (event_indicator_monotone t ht)
  have hi (A : Configuration G) :
      s.indicator (fun _ => (1 : ℝ)) A * t.indicator (fun _ => 1) A =
        (s ∩ t).indicator (fun _ => 1) A := by
    grind [Set.indicator]
  simp_rw [hi] at h
  simpa [measure_toReal_eq_indicator_sum] using h

/-- Increasing event probabilities increase when boundary identifications are added. -/
theorem measure_boundary_comparison (q : Parameters) (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (s : Set (Configuration G)) (hs : IsUpperSet s) :
    (measure G q ξ s).toReal ≤ (measure G q η s).toReal := by
  simpa [measure_toReal_eq_indicator_sum, mul_comm] using
    configurationProbability_boundary_comparison q ξ η hξη
      (s.indicator fun _ => 1) (event_indicator_nonneg s) (event_indicator_monotone s hs)

end

section

variable {V : Type*} [Finite V] {G : SimpleGraph V} [DecidableEq G.edgeSet]

/-!
# Exact one-edge FK conditional probabilities

With every other edge fixed, the open probability is p if the endpoints are
already connected after wiring and p/(p+(1-p)q) otherwise. These are ratios
of the actual positive singleton probabilities on the two-configuration event.
They are increasing with the other open edges, and obey uniform finite-energy
bounds. No association or multi-edge stochastic domination is asserted here.
-/

/-- The extra factor q records the single component lost upon opening. -/
theorem weight_insert_balance_of_not_related (q : Parameters) (ξ : BoundaryCondition V)
    (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (he : ⟨s(u,v), G.mem_edgeSet.mpr huv⟩ ∉ A)
    (hne : ¬ (componentSetoid G ξ A).r u v) :
    (1-edgeParameter q) * q.val * weight G q ξ (insert ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ A) =
      edgeParameter q * weight G q ξ A := by
  have hc : A.card + 1 ≤ Nat.card G.edgeSet := by
    let : Fintype G.edgeSet := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_insert_of_notMem he]
    exact Finset.card_le_univ _
  have hec : Nat.card G.edgeSet - A.card = Nat.card G.edgeSet - (A.card+1) + 1 := by omega
  rw [weight, weight, Finset.card_insert_of_notMem he, ← componentCount_insert_of_not_related ξ A huv hne, hec,
    pow_succ, pow_succ, pow_succ]
  ring

/-- The denominator in the distinct-component conditional probability is positive. -/
theorem edge_conditional_denominator_pos (q : Parameters) :
    0 < edgeParameter q + (1 - edgeParameter q) * q.val :=
  add_pos (edgeParameter_pos q)
    (mul_pos (one_sub_edgeParameter_pos q) (clusterWeight_pos q))

/-- The exact open probability for two distinct endpoint components. -/
theorem configurationProbability_pair_ratio_of_not_related (q : Parameters)
    (ξ : BoundaryCondition V) (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (he : ⟨s(u,v), G.mem_edgeSet.mpr huv⟩ ∉ A)
    (hne : ¬ (componentSetoid G ξ A).r u v) :
    configurationProbability G q ξ (insert ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ A) /
      (configurationProbability G q ξ A +
        configurationProbability G q ξ (insert ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ A)) =
      edgeParameter q / (edgeParameter q + (1 - edgeParameter q) * q.val) := by
  have h : (1 - edgeParameter q) * q.val *
      configurationProbability G q ξ (insert ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ A) =
      edgeParameter q * configurationProbability G q ξ A := by
    unfold configurationProbability
    simp [← mul_div_assoc, weight_insert_balance_of_not_related q ξ A huv he hne]
  apply (div_eq_iff (add_pos (configurationProbability_pos G q ξ A)
    (configurationProbability_pos G q ξ _)).ne').mpr
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (edge_conditional_denominator_pos q).ne').mpr
  linarith

/-- The two possible conditional values are ordered for the full source range q>=1. -/
theorem lower_edge_conditional_le_parameter (q : Parameters) :
    edgeParameter q / (edgeParameter q + (1 - edgeParameter q) * q.val) ≤ edgeParameter q := by
  apply (div_le_iff₀ (edge_conditional_denominator_pos q)).mpr
  have hq := mul_le_mul_of_nonneg_left q.property (one_sub_edgeParameter_pos q).le
  have hp := edgeParameter_pos q
  nlinarith

/-- Uniform nontrivial lower and upper bounds on the actual two-state conditional. -/
theorem configurationProbability_pair_ratio_bounds (q : Parameters)
    (ξ : BoundaryCondition V) (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (he : ⟨s(u,v), G.mem_edgeSet.mpr huv⟩ ∉ A) :
    edgeParameter q / (edgeParameter q + (1 - edgeParameter q) * q.val) ≤
      configurationProbability G q ξ (insert ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ A) /
        (configurationProbability G q ξ A +
          configurationProbability G q ξ (insert ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ A)) ∧
    configurationProbability G q ξ (insert ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ A) /
        (configurationProbability G q ξ A +
          configurationProbability G q ξ (insert ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ A)) ≤
      edgeParameter q := by
  by_cases h : (componentSetoid G ξ A).r u v
  · rw [configurationProbability_pair_ratio_of_related q ξ A huv he h]
    exact ⟨lower_edge_conditional_le_parameter q, le_rfl⟩
  · rw [configurationProbability_pair_ratio_of_not_related q ξ A huv he h]
    exact ⟨le_rfl, lower_edge_conditional_le_parameter q⟩

end

section

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def boundaryConditionIso (e : G ≃g H) (ξ : BoundaryCondition V) : BoundaryCondition W where
 boundary := e '' ξ.boundary
 partition := Setoid.comap e.symm ξ.partition
 supported := by
  intro x y h
  rcases ξ.supported h with hEq | ⟨hx,hy⟩
  · exact Or.inl (by simpa using congrArg e hEq)
  · exact Or.inr ⟨⟨e.symm x,hx,e.apply_symm_apply x⟩,⟨e.symm y,hy,e.apply_symm_apply y⟩⟩
def configurationIsoEdgeEquiv (e : G ≃g H) : G.edgeSet ≃ H.edgeSet := SimpleGraph.Iso.mapEdgeSet e
def configurationIso (e : G ≃g H) : Configuration G ≃ Configuration H := (configurationIsoEdgeEquiv e).finsetCongr

@[simp] theorem card_configurationIso (e : G ≃g H) (A : Configuration G) :
    (configurationIso e A).card = A.card := Finset.card_map _

theorem openEdges_configurationIso (e : G ≃g H) (A : Configuration G) :
 openEdges H (configurationIso e A) = Sym2.map e '' openEdges G A := by
 ext z
 constructor
 · rintro ⟨b, hb, rfl⟩
   obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp hb
   refine ⟨a.val, ⟨a, ha, rfl⟩, ?_⟩
   exact congrArg Subtype.val hab
 · rintro ⟨z₀, ⟨a, ha, hval⟩, hmap⟩
   subst z₀
   refine ⟨configurationIsoEdgeEquiv e a, ?_, ?_⟩
   · exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
   · assumption
/-- The open graphs are isomorphic under the vertex relabeling. -/
def openGraphIso (e : G ≃g H) (A : Configuration G) :
    openGraph G A ≃g openGraph H (configurationIso e A) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    rw [openGraph_adj, openGraph_adj, openEdges_configurationIso]
    simp [Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzEq⟩
      have hz' : z = s(u, v) := by
        apply Sym2.map.injective e.injective
        simpa using hzEq
      simpa [hz'] using hz
    · intro h
      exact ⟨s(u, v), h, by simp⟩

theorem actualConnected_configurationIso (e : G ≃g H) (A : Configuration G) (x y : V) :
    ActualConnected H (configurationIso e A) (e x) (e y) ↔ ActualConnected G A x y := SimpleGraph.Iso.reachable_iff (φ := openGraphIso e A)

theorem componentSetoid_configurationIso (e : G ≃g H) (ξ : BoundaryCondition V)
    (A : Configuration G) (x y : V) :
    (componentSetoid H (boundaryConditionIso e ξ) (configurationIso e A)).r (e x) (e y) ↔
      (componentSetoid G ξ A).r x y := by
  rw [componentSetoid_rel_iff, componentSetoid_rel_iff]
  have hmap : ∀ {a b : V},
      Relation.EqvGen (fun a b => ActualConnected G A a b ∨ ξ.partition.r a b) a b →
      Relation.EqvGen (fun a b =>
        ActualConnected H (configurationIso e A) a b ∨
          (boundaryConditionIso e ξ).partition.r a b) (e a) (e b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
        rcases hab with hac | hab
        · exact Relation.EqvGen.rel _ _ (Or.inl
            ((actualConnected_configurationIso e A a b).mpr hac))
        · exact Relation.EqvGen.rel _ _ (Or.inr (by change ξ.partition.r (e.symm (e a)) (e.symm (e b)); simpa))
    | refl a => exact Relation.EqvGen.refl _
    | symm a b hab ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c hab hbc ih₁ ih₂ => apply Relation.EqvGen.trans <;> assumption
  have hback : ∀ {a b : W},
      Relation.EqvGen (fun a b =>
        ActualConnected H (configurationIso e A) a b ∨
          (boundaryConditionIso e ξ).partition.r a b) a b →
      Relation.EqvGen (fun a b => ActualConnected G A a b ∨ ξ.partition.r a b)
        (e.symm a) (e.symm b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
        rcases hab with hac | hab
        · have hreach :=
            (actualConnected_configurationIso e A (e.symm a) (e.symm b)).mp
              (by simpa)
          solve_by_elim
        · exact Relation.EqvGen.rel _ _ (Or.inr hab)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b hab ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c hab hbc ih₁ ih₂ => apply Relation.EqvGen.trans <;> assumption
  constructor
  · intro h
    simpa using hback h
  · intro h
    exact hmap h

/-- The quotient by wired/open connectivity is carried bijectively; singleton
classes of isolated vertices are included because the quotient carrier is V/W. -/
def componentQuotientIso (e : G ≃g H) (ξ : BoundaryCondition V) (A : Configuration G) :
    Quotient (componentSetoid G ξ A) ≃
      Quotient (componentSetoid H (boundaryConditionIso e ξ) (configurationIso e A)) where
  toFun := Quotient.map e (by
    intro x y h
    exact (componentSetoid_configurationIso e ξ A x y).mpr h)
  invFun := Quotient.map e.symm (by
    intro x y h
    exact (componentSetoid_configurationIso e ξ A (e.symm x) (e.symm y)).mp (by simpa using h))
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      simp
  right_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      simp

section Finite
variable [Finite V] [Finite W]

local instance isomorphismTargetEdgeFintype : Fintype H.edgeSet := Fintype.ofFinite _

theorem componentCount_configurationIso (e : G ≃g H) (ξ : BoundaryCondition V)
    (A : Configuration G) :
    componentCount H (boundaryConditionIso e ξ) (configurationIso e A) =
      componentCount G ξ A := Nat.card_congr (componentQuotientIso e ξ A).symm

theorem weight_configurationIso (q : Parameters) (e : G ≃g H)
    (ξ : BoundaryCondition V) (A : Configuration G) :
    weight H q (boundaryConditionIso e ξ) (configurationIso e A) = weight G q ξ A := by
  rw [weight, weight, card_configurationIso, componentCount_configurationIso,
    Nat.card_congr (configurationIsoEdgeEquiv e).symm]

theorem partitionFunction_configurationIso (q : Parameters) (e : G ≃g H)
    (ξ : BoundaryCondition V) :
    partitionFunction H q (boundaryConditionIso e ξ) = partitionFunction G q ξ := by
  unfold partitionFunction FiniteProbability.partition
  rw [← (configurationIso e).sum_comp]
  simp_rw [weight_configurationIso]

theorem configurationProbability_configurationIso (q : Parameters) (e : G ≃g H)
    (ξ : BoundaryCondition V) (A : Configuration G) :
    configurationProbability H q (boundaryConditionIso e ξ) (configurationIso e A) =
      configurationProbability G q ξ A := by
  simp [configurationProbability, weight_configurationIso, partitionFunction_configurationIso]

theorem law_configurationIso_map (q : Parameters) (e : G ≃g H)
    (ξ : BoundaryCondition V) :
    (law G q ξ).map (configurationIso e) = law H q (boundaryConditionIso e ξ) := by
  ext A
  obtain ⟨A, rfl⟩ := (configurationIso e).surjective A
  rw [FiniteProbability.map_equiv_apply, Equiv.symm_apply_apply, law_apply, law_apply,
    configurationProbability_configurationIso]
end Finite

end

end PottsDiscontinuity.FK

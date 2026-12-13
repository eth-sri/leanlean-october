module

public import PottsDiscontinuity.Frozen.Defs

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/

namespace PottsDiscontinuity.FK.FiniteProbability

open scoped Classical

section

variable {α : Type*} [Fintype α]

/-!
# Normalizing strictly positive weights on a finite configuration space

This module supplies the elementary normalization used in equation (1.2) of the
source paper. Its hypotheses will be discharged for the concrete FK weights in the
model module; it does not assume any percolation estimate.
-/

/-- The finite sum of configuration weights. -/
def partition (w : α → ℝ) : ℝ := ∑ a, w a

theorem partition_pos [Nonempty α] (w : α → ℝ) (hw : ∀ a, 0 < w a) :
    0 < partition w := Finset.sum_pos (fun a _ => hw a) Finset.univ_nonempty

/-- The normalized weight of a strictly positive finite family. -/
def probability [Nonempty α] (w : α → ℝ)
    (_hw : ∀ a, 0 < w a) (a : α) : ℝ :=
  w a / partition w

theorem probability_pos [Nonempty α] (w : α → ℝ) (hw : ∀ a, 0 < w a) (a : α) :
    0 < probability w hw a :=
  div_pos (hw a) (partition_pos w hw)

theorem sum_probability [Nonempty α] (w : α → ℝ) (hw : ∀ a, 0 < w a) :
    ∑ a, probability w hw a = 1 := by
  unfold probability
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partition_pos w hw))

theorem sum_ofReal_probability [Nonempty α] (w : α → ℝ) (hw : ∀ a, 0 < w a) :
    ∑ a, ENNReal.ofReal (probability w hw a) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (probability_pos w hw a).le), sum_probability, ENNReal.ofReal_one]

/-- The probability mass function with the prescribed positive weights. -/
def pmf [Nonempty α] (w : α → ℝ) (hw : ∀ a, 0 < w a) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (probability w hw a))
    (sum_ofReal_probability w hw)

theorem pmf_apply [Nonempty α] (w : α → ℝ) (hw : ∀ a, 0 < w a) (a : α) :
    pmf w hw a = ENNReal.ofReal (w a / partition w) := rfl

theorem pmf_pos [Nonempty α] (w : α → ℝ) (hw : ∀ a, 0 < w a) (a : α) :
    0 < pmf w hw a := by
  rw [pmf_apply, ENNReal.ofReal_pos]
  exact div_pos (hw a) (partition_pos w hw)

end

section

variable {α β : Type*}

/-!
# Products and changes of carrier for finite normalized weights

The product PMF is constructed by independently sampling the two given PMFs
using mathlib's `bind` and `map`. Its point masses and both marginals are proved
below. No spatial FK independence assertion is assumed here.
-/

/-- Sample the two factors separately and retain both outcomes. -/
def productPMF (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind (fun a => q.map (Prod.mk a))

lemma map_mk_apply (q : PMF β) (a : α) (x : α × β) :
    q.map (Prod.mk a) x = if x.1 = a then q x.2 else 0 := by
  aesop

lemma productPMF_apply (p : PMF α) (q : PMF β) (x : α × β) :
    productPMF p q x = p x.1 * q x.2 := by
  rw [productPMF, PMF.bind_apply]
  simp_rw [map_mk_apply]
  simp

lemma productPMF_map_fst (p : PMF α) (q : PMF β) :
    (productPMF p q).map Prod.fst = p := by
  simp [productPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change p.bind (fun a => q.map (Function.const β a)) = p
  simp

lemma map_equiv_apply (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  simp [PMF.map_apply, ← e.symm_apply_eq, tsum_ite_eq']

section Finite

variable [Fintype α] [Fintype β]

lemma partition_product (w : α → ℝ) (v : β → ℝ) :
    partition (fun x : α × β => w x.1 * v x.2) = partition w * partition v := by
  unfold partition
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

lemma partition_equiv (e : α ≃ β) (v : β → ℝ) :
    partition (fun a => v (e a)) = partition v :=
  e.sum_comp v

variable [Nonempty α] [Nonempty β]

lemma probability_product (w : α → ℝ) (v : β → ℝ)
    (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b) (x : α × β) :
    probability (fun x : α × β => w x.1 * v x.2)
        (fun x => mul_pos (hw x.1) (hv x.2)) x =
      probability w hw x.1 * probability v hv x.2 := by
  unfold probability
  rw [partition_product, div_mul_div_comm]

lemma pmf_product (w : α → ℝ) (v : β → ℝ)
    (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b) :
    pmf (fun x : α × β => w x.1 * v x.2) (fun x => mul_pos (hw x.1) (hv x.2)) =
      productPMF (pmf w hw) (pmf v hv) := by
  ext x
  rw [productPMF_apply]
  change ENNReal.ofReal (probability (fun x : α × β => w x.1 * v x.2)
      (fun x => mul_pos (hw x.1) (hv x.2)) x) =
    ENNReal.ofReal (probability w hw x.1) * ENNReal.ofReal (probability v hv x.2)
  simp [probability_product w v hw hv x, ENNReal.ofReal_mul (probability_pos w hw x.1).le]

/-- Push a law given by pulled-back weights onto the original finite carrier. -/
lemma pmf_map_equiv (e : α ≃ β) (v : β → ℝ) (hv : ∀ b, 0 < v b) :
    (pmf (fun a => v (e a)) (fun a => hv (e a))).map e = pmf v hv := by
  ext b
  rw [map_equiv_apply, pmf_apply, pmf_apply, e.apply_symm_apply, partition_equiv]

/-- Reindex any positive weight family after proving the exact weight identity. -/
lemma pmf_map_equiv_of_weight_eq (e : α ≃ β) (w : α → ℝ) (v : β → ℝ)
    (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b)
    (h : ∀ a, w a = v (e a)) : (pmf w hw).map e = pmf v hv := by
  have hweights := funext h
  subst w
  exact pmf_map_equiv ..

end Finite

end

end PottsDiscontinuity.FK.FiniteProbability

namespace PottsDiscontinuity.FK

open Classical

section

variable {V : Type*}

/-!
# Finite FK graphs, actual paths, and boundary identifications

The components in equation (1.2) of the source paper are classes of **all**
vertices under the equivalence relation generated by open paths and the boundary
partition. Thus isolated vertices are counted. Boundary identifications are used
only for these classes; `ActualConnected` uses only actual open graph edges.
-/

/-- A configuration chooses a finite subset of the graph's unordered edges. -/
abbrev Configuration (G : SimpleGraph V) := Finset G.edgeSet

/-- The selected edges, viewed as unordered pairs of vertices. -/
def openEdges (G : SimpleGraph V) (A : Configuration G) : Set (Sym2 V) :=
  Subtype.val '' (↑A : Set G.edgeSet)

theorem openEdges_subset (G : SimpleGraph V) (A : Configuration G) :
    openEdges G A ⊆ G.edgeSet := by
  rintro _ ⟨e, _, rfl⟩
  exact e.property

/-- The graph of the actual open edges, on the entire original vertex type. -/
def openGraph (G : SimpleGraph V) (A : Configuration G) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (openEdges G A)

theorem openGraph_adj (G : SimpleGraph V) (A : Configuration G) (u v : V) :
    (openGraph G A).Adj u v ↔ s(u, v) ∈ openEdges G A := ⟨And.left, fun h => ⟨h, (G.mem_edgeSet.mp (openEdges_subset G A h)).ne⟩⟩

theorem openGraph_le (G : SimpleGraph V) (A : Configuration G) :
    openGraph G A ≤ G := by
  intro u v huv
  exact G.mem_edgeSet.mp (openEdges_subset G A ((openGraph_adj G A u v).mp huv))

theorem openGraph_edgeSet (G : SimpleGraph V) (A : Configuration G) :
    (openGraph G A).edgeSet = openEdges G A := by
  rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact And.left
  · intro h
    exact ⟨h, G.not_isDiag_of_mem_edgeSet (openEdges_subset G A h)⟩

@[simp] theorem openGraph_empty (G : SimpleGraph V) : openGraph G ∅ = ⊥ := by
  simp [openGraph, openEdges, Finset.coe_empty, Set.image_empty,
    SimpleGraph.fromEdgeSet_empty]

/-- Connectivity by actual open edges. Boundary identifications add no paths. -/
def ActualConnected (G : SimpleGraph V) (A : Configuration G) (u v : V) : Prop :=
  (openGraph G A).Reachable u v

@[simp] theorem actualConnected_empty (G : SimpleGraph V) (u v : V) :
    ActualConnected G ∅ u v ↔ u = v := by
  rw [ActualConnected, openGraph_empty, SimpleGraph.reachable_bot]

theorem actualConnected_of_adj (G : SimpleGraph V) (A : Configuration G) {u v : V}
    (h : (openGraph G A).Adj u v) : ActualConnected G A u v := h.reachable

/-- A partition of designated boundary vertices, extended by singleton interior blocks. -/
structure BoundaryCondition (V : Type*) where
  boundary : Set V
  partition : Setoid V
  supported : ∀ {u v : V}, partition.r u v → u = v ∨ u ∈ boundary ∧ v ∈ boundary

namespace BoundaryCondition

/-- Free boundary conditions identify no distinct vertices. -/
def free (B : Set V) : BoundaryCondition V where
  boundary := B
  partition := ⊥
  supported := Or.inl

@[simp] theorem free_rel (B : Set V) (u v : V) :
    (free B).partition.r u v ↔ u = v := Iff.rfl

/-- Wire all vertices of `W` together; every vertex outside `W` remains a singleton. -/
def wired (W : Set V) : BoundaryCondition V where
  boundary := W
  partition :=
    { r := fun u v => u = v ∨ u ∈ W ∧ v ∈ W
      iseqv :=
        { refl := fun _ => Or.inl rfl
          symm := by
            rintro u v (h | ⟨hu, hv⟩)
            · exact Or.inl h.symm
            · exact Or.inr ⟨hv, hu⟩
          trans := by
            rintro u v w (rfl | ⟨hu, hv⟩) hvw
            · exact hvw
            · rcases hvw with rfl | ⟨_, hw⟩
              · exact Or.inr ⟨hu, hv⟩
              · exact Or.inr ⟨hu, hw⟩ } }
  supported := fun h => h

@[simp] theorem wired_rel (W : Set V) (u v : V) :
    (wired W).partition.r u v ↔ u = v ∨ u ∈ W ∧ v ∈ W := Iff.rfl

end BoundaryCondition

/-- Components after wiring: the least equivalence relation containing actual
open connectivity and all identifications in the boundary partition. -/
def componentSetoid (G : SimpleGraph V) (ξ : BoundaryCondition V)
    (A : Configuration G) : Setoid V :=
  (openGraph G A).reachableSetoid ⊔ ξ.partition

theorem actualConnected_component (G : SimpleGraph V) (ξ : BoundaryCondition V)
    (A : Configuration G) {u v : V} (h : ActualConnected G A u v) :
    (componentSetoid G ξ A).r u v :=
  (le_sup_left : (openGraph G A).reachableSetoid ≤ componentSetoid G ξ A) h

theorem boundary_component (G : SimpleGraph V) (ξ : BoundaryCondition V)
    (A : Configuration G) {u v : V} (h : ξ.partition.r u v) :
    (componentSetoid G ξ A).r u v :=
  (le_sup_right : ξ.partition ≤ componentSetoid G ξ A) h

theorem componentSetoid_le (G : SimpleGraph V) (ξ : BoundaryCondition V)
    (A : Configuration G) (s : Setoid V)
    (hopen : ∀ {u v}, ActualConnected G A u v → s.r u v)
    (hboundary : ξ.partition ≤ s) : componentSetoid G ξ A ≤ s :=
  sup_le (fun _ _ => hopen) hboundary

theorem componentSetoid_rel_iff (G : SimpleGraph V) (ξ : BoundaryCondition V)
    (A : Configuration G) (u v : V) :
    (componentSetoid G ξ A).r u v ↔
      Relation.EqvGen (fun x y => ActualConnected G A x y ∨ ξ.partition.r x y) u v := by
  rw [componentSetoid, Setoid.sup_eq_eqvGen]
  rfl

@[simp] theorem componentSetoid_free (G : SimpleGraph V) (B : Set V)
    (A : Configuration G) :
    componentSetoid G (BoundaryCondition.free B) A = (openGraph G A).reachableSetoid :=
  sup_bot_eq _

@[simp] theorem componentSetoid_empty (G : SimpleGraph V) (ξ : BoundaryCondition V) :
    componentSetoid G ξ ∅ = ξ.partition := by
  have hbot : (⊥ : SimpleGraph V).reachableSetoid = ⊥ := by
    ext u v
    exact SimpleGraph.reachable_bot
  rw [componentSetoid, openGraph_empty, hbot, bot_sup_eq]

/-- The number `k_ξ(A)` in equation (1.2). The finite vertex carrier includes
isolated vertices. Finiteness prevents `Nat.card`'s infinite-type convention. -/
def componentCount [Finite V] (G : SimpleGraph V)
    (ξ : BoundaryCondition V) (A : Configuration G) : ℕ :=
  Nat.card (Quotient (componentSetoid G ξ A))

end

section

variable {V : Type*} {G : SimpleGraph V}

/-!
# Opening edges and boundary wiring

Opening additional edges can merge components but cannot split them. An edge
whose endpoints are already identified does not change the component relation
or the FK component count. In particular this applies to every edge with both
endpoints in one boundary block, as in the wired-edge convention on page 5.

These statements concern the component count. Actual paths still use only the
selected original graph edges, and can change when such an edge is inserted.
-/

theorem openGraph_mono {A B : Configuration G} (hAB : A ⊆ B) :
    openGraph G A ≤ openGraph G B := by
  intro u v h
  rw [openGraph_adj] at h ⊢
  rcases h with ⟨e, he, heuv⟩
  exact ⟨e, hAB he, heuv⟩

theorem actualConnected_mono {A B : Configuration G} (hAB : A ⊆ B) {u v : V}
    (h : ActualConnected G A u v) : ActualConnected G B u v :=
  h.mono (openGraph_mono hAB)

theorem componentSetoid_mono (ξ : BoundaryCondition V) {A B : Configuration G}
    (hAB : A ⊆ B) : componentSetoid G ξ A ≤ componentSetoid G ξ B := by
  apply componentSetoid_le
  · intro u v h
    exact actualConnected_component G ξ B (actualConnected_mono hAB h)
  · intro u v h
    apply boundary_component <;> assumption

/-- Adding open edges cannot increase the number of wired components. -/
theorem componentCount_antitone [Finite V] (ξ : BoundaryCondition V)
    {A B : Configuration G} (hAB : A ⊆ B) :
    componentCount G ξ B ≤ componentCount G ξ A := 
  Nat.card_le_card_of_surjective (Setoid.map_of_le (componentSetoid_mono ξ hAB)) (by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    exact ⟨Quotient.mk _ v, rfl⟩)

/-- A vertex equivalence containing every graph edge contains every open walk. -/
theorem reachableSetoid_le_of_adj (H : SimpleGraph V) (s : Setoid V)
    (hadj : ∀ {u v}, H.Adj u v → s.r u v) : H.reachableSetoid ≤ s := by
  intro u v h
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact s.refl _
  | cons h _ ih => exact s.trans (hadj h) ih

section Insertion

variable [DecidableEq G.edgeSet]

/-- Inserting an edge within an existing wired component changes no component. -/
theorem componentSetoid_insert_eq_of_related (ξ : BoundaryCondition V)
    (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (hrelated : (componentSetoid G ξ A).r u v) :
    componentSetoid G ξ (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ A) =
      componentSetoid G ξ A := by
  apply le_antisymm
  · apply componentSetoid_le
    · apply reachableSetoid_le_of_adj
      intro x y hxy
      rw [openGraph_adj] at hxy
      rcases hxy with ⟨e, he, hexy⟩
      rcases Finset.mem_insert.mp he with he | he
      · subst e
        rcases Sym2.eq_iff.mp hexy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hrelated
        · solve_by_elim
      · apply actualConnected_component G ξ A
        apply actualConnected_of_adj
        rw [openGraph_adj]
        solve_by_elim
    · intro x y hxy
      apply boundary_component <;> assumption
  · apply componentSetoid_mono <;> simp

theorem componentCount_insert_eq_of_related [Finite V] (ξ : BoundaryCondition V)
    (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (hrelated : (componentSetoid G ξ A).r u v) :
    componentCount G ξ (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ A) =
      componentCount G ξ A := by
  rw [componentCount, componentCount, componentSetoid_insert_eq_of_related ξ A huv hrelated]

/-- Boundary identification alone suffices for insertion invariance. -/
theorem componentSetoid_insert_eq_of_boundary (ξ : BoundaryCondition V)
    (A : Configuration G) {u v : V} (huv : G.Adj u v)
    (hboundary : ξ.partition.r u v) :
    componentSetoid G ξ (insert ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ A) =
      componentSetoid G ξ A :=
  componentSetoid_insert_eq_of_related ξ A huv (boundary_component G ξ A hboundary)

end Insertion

end

section

variable {V : Type*}

/-!
# Counting components after wiring a vertex boundary

The quotient definition of finite FK components agrees with the description
that counts every component disjoint from the boundary separately and all
components meeting the boundary as one. This proof is original to this port.
-/

abbrev boundaryAvoidingComponents (H : SimpleGraph V) (W : Set V) :=
  {c : H.ConnectedComponent // ∀ x, H.connectedComponentMk x = c → x ∉ W}

def componentBoundaryLabel (H : SimpleGraph V) (W : Set V)
    (c : H.ConnectedComponent) : Option (boundaryAvoidingComponents H W) := 
  if h : ∀ y, H.connectedComponentMk y = c → y ∉ W
    then some ⟨c, h⟩ else none

def wiredComponentLabel (H : SimpleGraph V) (W : Set V) (x : V) :
    Option (boundaryAvoidingComponents H W) :=
  componentBoundaryLabel H W (H.connectedComponentMk x)

private theorem wiredComponentLabel_eq_of_connected (H : SimpleGraph V) (W : Set V)
    {x y : V} (hxy : H.Reachable x y) :
    wiredComponentLabel H W x = wiredComponentLabel H W y := 
  congrArg (componentBoundaryLabel H W) (SimpleGraph.ConnectedComponent.sound hxy)

private theorem wiredComponentLabel_eq_none (H : SimpleGraph V) (W : Set V)
    {x : V} (hx : x ∈ W) : wiredComponentLabel H W x = none := by
  rw [wiredComponentLabel, componentBoundaryLabel, dite_eq_right (by
    grind)]

private theorem wiredComponentSetoid_eq_ker (H : SimpleGraph V) (W : Set V) :
    H.reachableSetoid ⊔ (BoundaryCondition.wired W).partition =
      Setoid.ker (wiredComponentLabel H W) := by
  apply le_antisymm
  · apply sup_le
    · intro x y hxy
      exact wiredComponentLabel_eq_of_connected H W hxy
    · intro x y hxy
      rcases (BoundaryCondition.wired_rel W x y).mp hxy with rfl | ⟨hx, hy⟩
      · rfl
      · exact (wiredComponentLabel_eq_none H W hx).trans
          (wiredComponentLabel_eq_none H W hy).symm
  · intro x y hxy
    change _ = _ at hxy
    by_cases hx : ∀ z, H.connectedComponentMk z = H.connectedComponentMk x → z ∉ W
    · by_cases hy : ∀ z, H.connectedComponentMk z = H.connectedComponentMk y → z ∉ W
      · simp only [wiredComponentLabel, componentBoundaryLabel, dite_eq_left hx,
          dite_eq_left hy, Option.some.injEq] at hxy
        exact (le_sup_left : H.reachableSetoid ≤
          H.reachableSetoid ⊔ (BoundaryCondition.wired W).partition)
            (SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val hxy))
      · simp only [wiredComponentLabel, componentBoundaryLabel, dite_eq_left hx,
          dite_eq_right hy, Option.some_ne_none] at hxy
    · by_cases hy : ∀ z, H.connectedComponentMk z = H.connectedComponentMk y → z ∉ W
      · simp only [wiredComponentLabel, componentBoundaryLabel, dite_eq_right hx,
          dite_eq_left hy] at hxy
        cases hxy
      · push Not at hx hy
        obtain ⟨a, ha, haW⟩ := hx
        obtain ⟨b, hb, hbW⟩ := hy
        let s := H.reachableSetoid ⊔ (BoundaryCondition.wired W).partition
        exact s.trans ((le_sup_left : H.reachableSetoid ≤ s)
          (SimpleGraph.ConnectedComponent.exact ha.symm)) (s.trans ((le_sup_right : (BoundaryCondition.wired W).partition ≤ s)
          ((BoundaryCondition.wired_rel W a b).mpr (Or.inr ⟨haW, hbW⟩))) ((le_sup_left : H.reachableSetoid ≤ s)
          (SimpleGraph.ConnectedComponent.exact hb)))

private theorem wiredComponentLabel_surjective (H : SimpleGraph V) (W : Set V)
    (hW : W.Nonempty) : Function.Surjective (wiredComponentLabel H W) := by
  intro c
  cases c with
  | none =>
      obtain ⟨x, hx⟩ := hW
      exact ⟨x, wiredComponentLabel_eq_none H W hx⟩
  | some c =>
      obtain ⟨x, hx⟩ := Quot.mk_surjective c.val
      have hc : ∀ y, H.connectedComponentMk y = H.connectedComponentMk x → y ∉ W := by
        intro y hy
        exact c.property y (hy.trans hx)
      refine ⟨x, ?_⟩
      simp only [wiredComponentLabel, componentBoundaryLabel, dite_eq_left hc]
      congr 1
      exact Subtype.ext hx

/-- Wiring a nonempty boundary leaves one boundary component and every original
component disjoint from that boundary. -/
theorem card_wiredComponentQuotient_of_nonempty [Finite V]
    (H : SimpleGraph V) (W : Set V) (hW : W.Nonempty) :
    Nat.card (Quotient (H.reachableSetoid ⊔ (BoundaryCondition.wired W).partition)) =
      Nat.card {c : H.ConnectedComponent //
        ∀ x, H.connectedComponentMk x = c → x ∉ W} + 1 := by
  rw [wiredComponentSetoid_eq_ker]
  let : Fintype (boundaryAvoidingComponents H W) := Fintype.ofFinite _
  rw [Nat.card_congr
    (Setoid.quotientKerEquivOfSurjective (wiredComponentLabel H W)
      (wiredComponentLabel_surjective H W hW)), Nat.card_eq_fintype_card, Fintype.card_option,
    Nat.card_eq_fintype_card]

/-- The ported wired component count equals the frozen description: components
avoiding the boundary plus one exactly when a component meets the boundary. -/
theorem componentCount_wired_eq_boundary_avoiding [Finite V]
    (G : SimpleGraph V) (W : Set V) (A : Configuration G) :
    componentCount G (BoundaryCondition.wired W) A =
      Nat.card {c : (openGraph G A).ConnectedComponent //
        ∀ x, (openGraph G A).connectedComponentMk x = c → x ∉ W} +
      if ∃ c : (openGraph G A).ConnectedComponent,
          ∃ x, (openGraph G A).connectedComponentMk x = c ∧ x ∈ W then 1 else 0 := by
  have hex : (∃ c : (openGraph G A).ConnectedComponent,
      ∃ x, (openGraph G A).connectedComponentMk x = c ∧ x ∈ W) ↔ W.Nonempty := by
    aesop
  rw [hex]
  by_cases hW : W.Nonempty
  · rw [ite_eq_left hW]
    apply card_wiredComponentQuotient_of_nonempty <;> assumption
  · have hWe := Set.not_nonempty_iff_eq_empty.mp hW
    subst W
    have hp : (BoundaryCondition.wired (∅ : Set V)).partition = ⊥ := by
      aesop
    simp [componentCount, componentSetoid, hp, sup_bot_eq,
      Set.mem_empty_iff_false, not_false_eq_true, implies_true, Nat.card_subtype_true,
      Set.not_nonempty_empty, ite_false, add_zero]
    rfl

end

/-! Independent finite random-cluster parameters. The cluster weight is at least
one, with no upper bound, and the edge probability lies strictly between zero
and one. Endpoint edge probabilities are handled separately. -/

/-- Independent cluster weight and interior edge probability. -/
structure Parameters where
  val : ℝ
  property : 1 ≤ val
  edgeProbability : Set.Ioo (0 : ℝ) 1

/-- The edge probability stored independently of the cluster weight. -/
def edgeParameter (q : Parameters) : ℝ := q.edgeProbability.val

lemma clusterWeight_pos (q : Parameters) : 0 < q.val :=
  lt_of_lt_of_le zero_lt_one q.property

lemma edgeParameter_pos (q : Parameters) : 0 < edgeParameter q :=
  q.edgeProbability.property.1

lemma edgeParameter_lt_one (q : Parameters) : edgeParameter q < 1 :=
  q.edgeProbability.property.2

lemma one_sub_edgeParameter_pos (q : Parameters) : 0 < 1 - edgeParameter q :=
  sub_pos.mpr (edgeParameter_lt_one q)

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-!
# The finite random-cluster probability law

Equation (1.2) of the source paper, including every isolated vertex in the
boundary-wired component count. The open configuration contains only original
edges of `G`; the boundary partition modifies the weight, not actual paths.
-/

local instance edgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

/-- The numerator in the finite FK law (1.2). -/
def weight (q : Parameters) (ξ : BoundaryCondition V) (A : Configuration G) : ℝ :=
  edgeParameter q ^ A.card *
    (1 - edgeParameter q) ^ (Nat.card G.edgeSet - A.card) *
    q.val ^ componentCount G ξ A

theorem weight_pos (q : Parameters) (ξ : BoundaryCondition V) (A : Configuration G) :
    0 < weight G q ξ A :=
  mul_pos
    (mul_pos (pow_pos (edgeParameter_pos q) _) (pow_pos (one_sub_edgeParameter_pos q) _))
    (pow_pos (clusterWeight_pos q) _)

/-- The finite partition function from equation (1.2). -/
def partitionFunction (q : Parameters) (ξ : BoundaryCondition V) : ℝ :=
  FiniteProbability.partition (weight G q ξ)

theorem partitionFunction_pos (q : Parameters) (ξ : BoundaryCondition V) :
    0 < partitionFunction G q ξ :=
  FiniteProbability.partition_pos (weight G q ξ) (weight_pos G q ξ)

/-- The real probability of a single edge configuration in the finite FK law. -/
def configurationProbability (q : Parameters) (ξ : BoundaryCondition V)
    (A : Configuration G) : ℝ :=
  weight G q ξ A / partitionFunction G q ξ

theorem configurationProbability_pos (q : Parameters) (ξ : BoundaryCondition V)
    (A : Configuration G) : 0 < configurationProbability G q ξ A :=
  div_pos (weight_pos G q ξ A) (partitionFunction_pos G q ξ)

theorem sum_configurationProbability (q : Parameters) (ξ : BoundaryCondition V) :
    ∑ A : Configuration G, configurationProbability G q ξ A = 1 :=
  FiniteProbability.sum_probability (weight G q ξ) (weight_pos G q ξ)

/-- The finite FK law as a genuine probability mass function. -/
def law (q : Parameters) (ξ : BoundaryCondition V) : PMF (Configuration G) :=
  FiniteProbability.pmf (weight G q ξ) (weight_pos G q ξ)

theorem law_apply (q : Parameters) (ξ : BoundaryCondition V) (A : Configuration G) :
    law G q ξ A = ENNReal.ofReal (configurationProbability G q ξ A) := rfl

theorem law_pos (q : Parameters) (ξ : BoundaryCondition V) (A : Configuration G) :
    0 < law G q ξ A :=
  FiniteProbability.pmf_pos (weight G q ξ) (weight_pos G q ξ) A

/-- Every subset of the finite configuration space is measurable. -/
abbrev configurationMeasurableSpace : MeasurableSpace (Configuration G) := ⊤

attribute [local instance] configurationMeasurableSpace

local instance modelConfigurationDiscreteMeasurable : DiscreteMeasurableSpace (Configuration G) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The measure on the full power-set sigma algebra of finite configurations. -/
def measure (q : Parameters) (ξ : BoundaryCondition V) :
    MeasureTheory.Measure (Configuration G) :=
  (law G q ξ).toMeasure

instance measure_isProbabilityMeasure (q : Parameters) (ξ : BoundaryCondition V) :
    MeasureTheory.IsProbabilityMeasure (measure G q ξ) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- An arbitrary finite FK event has exactly the sum of its configuration masses. -/
theorem measure_apply (q : Parameters) (ξ : BoundaryCondition V)
    (s : Set (Configuration G)) :
    measure G q ξ s = ∑ A, s.indicator (law G q ξ) A :=
  PMF.toMeasure_apply_fintype _ _

end

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)
attribute [local instance] configurationMeasurableSpace

/-!
# Finite FK events and actual open connectivity

Every configuration has positive mass. Consequently a finite event has zero
probability exactly when it is empty. Connectivity here always uses actual open
graph edges, even if the boundary partition wires the endpoints together.
-/

theorem law_support (q : Parameters) (ξ : BoundaryCondition V) :
    (law G q ξ).support = Set.univ := by
  ext A
  simp [PMF.mem_support_iff, Set.mem_univ, iff_true]
  exact (law_pos G q ξ A).ne'

theorem measure_eq_zero_iff (q : Parameters) (ξ : BoundaryCondition V)
    (s : Set (Configuration G)) : measure G q ξ s = 0 ↔ s = ∅ := by
  rw [measure, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSpace.measurableSet_top,
    law_support]
  simp

theorem measure_pos_iff (q : Parameters) (ξ : BoundaryCondition V)
    (s : Set (Configuration G)) : 0 < measure G q ξ s ↔ s.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, measure_eq_zero_iff, Set.nonempty_iff_ne_empty]

/-- The actual open path event between two original vertices. -/
def connectivityEvent (u v : V) : Set (Configuration G) :=
  {A | ActualConnected G A u v}

end

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-!
# Boolean configurations and finite open-edge sets

These equivalences preserve the actual open graph and both edge counts. They
connect the frozen Boolean carrier to the finite-set carrier of the FK core.
-/

local instance configurationBridgeEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _

/-- A Boolean configuration is identified with its set of open edges. -/
def boolConfigurationEquiv : (G.edgeSet → Bool) ≃ Configuration G := by
  exact
    { toFun := fun ω => Finset.univ.filter (fun e => ω e = true)
      invFun := fun A e => decide (e ∈ A)
      left_inv := by
        intro ω
        funext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases ω e <;> rfl
      right_inv := by
        intro A
        ext e
        simp }

@[simp] theorem mem_boolConfigurationEquiv (ω : G.edgeSet → Bool) (e : G.edgeSet) :
    e ∈ boolConfigurationEquiv G ω ↔ ω e = true := by
  simp [boolConfigurationEquiv]

@[simp] theorem card_boolConfigurationEquiv (ω : G.edgeSet → Bool) :
    (boolConfigurationEquiv G ω).card = Nat.card {e // ω e = true} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem closed_card_boolConfigurationEquiv (ω : G.edgeSet → Bool) :
    Nat.card {e // ω e = false} =
      Nat.card G.edgeSet - (boolConfigurationEquiv G ω).card := by
  rw [card_boolConfigurationEquiv]
  simp only [Bool.eq_false_iff, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

theorem openEdges_boolConfigurationEquiv (ω : G.edgeSet → Bool) :
    openEdges G (boolConfigurationEquiv G ω) =
      {e | ∃ h : e ∈ G.edgeSet, ω ⟨e, h⟩ = true} := by
  ext e
  constructor
  · rintro ⟨f, hf, rfl⟩
    simp_all
  · rintro ⟨h, hω⟩
    exact ⟨⟨e, h⟩, (mem_boolConfigurationEquiv G ω ⟨e, h⟩).mpr hω, rfl⟩

theorem openGraph_boolConfigurationEquiv (ω : G.edgeSet → Bool) :
    openGraph G (boolConfigurationEquiv G ω) =
      SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, ω ⟨e, h⟩ = true} := by
  rw [openGraph, openEdges_boolConfigurationEquiv]

/-- The two configuration carriers give exactly the same frozen open graph. -/
theorem rcOpenGraph_eq (S : Finset (ℤ × ℤ))
    (ω : (PottsDiscontinuity.squareLattice.induce
      S).edgeSet → Bool) :
    openGraph _ (boolConfigurationEquiv _ ω) = rcOpenGraph S ω :=
  openGraph_boolConfigurationEquiv _ ω

/-- Free wiring counts precisely the frozen connected components, including
isolated vertices. -/
theorem componentCount_free_eq_rcFreeClusterCount (S : Finset (ℤ × ℤ))
    (B : Set (S : Set (ℤ × ℤ)))
    (ω : (PottsDiscontinuity.squareLattice.induce
      S).edgeSet → Bool) :
    componentCount _ (BoundaryCondition.free B) (boolConfigurationEquiv _ ω) =
      rcFreeClusterCount S ω := by
  rw [componentCount, componentSetoid_free, rcOpenGraph_eq]
  rfl

end

/-!
# Exact finite-volume bridge to the frozen random-cluster probabilities

The graph is the frozen induced graph. Both boundary conditions use its entire
vertex carrier, so isolated vertices and boundary components are retained.
-/

/-- The admissible closed-interval edge parameter of an interior FK model. -/
def Parameters.toP (θ : Parameters) : Set.Icc (0 : ℝ) 1 :=
  ⟨edgeParameter θ, (edgeParameter_pos θ).le, (edgeParameter_lt_one θ).le⟩

/-- The positive cluster parameter of an FK model with cluster weight at least one. -/
def Parameters.toQ (θ : Parameters) : Set.Ioi (0 : ℝ) :=
  ⟨θ.val, clusterWeight_pos θ⟩

/-- The frozen vertex boundary, as a subset of the finite vertex carrier. -/
def frozenVertexBoundary (S : Finset (ℤ × ℤ)) : Set (S : Set (ℤ × ℤ)) :=
  {x | x.val ∈ vertexBoundary S}

/-- Free or wired boundary conditions, with exactly the frozen boundary vertices. -/
def frozenBoundaryCondition (S : Finset (ℤ × ℤ)) (i : Fin 2) :
    BoundaryCondition (S : Set (ℤ × ℤ)) :=
  if i = 0 then BoundaryCondition.free (frozenVertexBoundary S)
  else BoundaryCondition.wired (frozenVertexBoundary S)

theorem componentCount_wired_eq_rcWiredClusterCount (S : Finset (ℤ × ℤ))
    (ω : (PottsDiscontinuity.squareLattice.induce
      S).edgeSet → Bool) :
    componentCount _ (BoundaryCondition.wired (frozenVertexBoundary S))
      (boolConfigurationEquiv _ ω) = rcWiredClusterCount S ω := by
  rw [componentCount_wired_eq_boundary_avoiding, rcOpenGraph_eq]
  unfold rcWiredClusterCount
  congr 1
  exact @ite_cond_congr ℕ _ _ _ _ 1 0 rfl

theorem componentCount_frozenBoundaryCondition (S : Finset (ℤ × ℤ)) (i : Fin 2)
    (ω : (PottsDiscontinuity.squareLattice.induce
      S).edgeSet → Bool) :
    componentCount _ (frozenBoundaryCondition S i) (boolConfigurationEquiv _ ω) =
      if i = 0 then rcFreeClusterCount S ω else rcWiredClusterCount S ω := by
  unfold frozenBoundaryCondition
  split
  · exact componentCount_free_eq_rcFreeClusterCount ..
  · exact componentCount_wired_eq_rcWiredClusterCount ..

/-- The ported weight is exactly the frozen weight on the corresponding configuration. -/
theorem weight_eq_rcWeight (θ : Parameters) (S : Finset (ℤ × ℤ)) (i : Fin 2)
    (ω : (PottsDiscontinuity.squareLattice.induce
      S).edgeSet → Bool) :
    weight _ θ (frozenBoundaryCondition S i) (boolConfigurationEquiv _ ω) =
      rcWeight S (edgeParameter θ) θ.val i ω := by
  unfold weight rcWeight
  rw [componentCount_frozenBoundaryCondition,
    ← closed_card_boolConfigurationEquiv, card_boolConfigurationEquiv]

/-- The two finite partition functions are equal, without any normalization factor. -/
theorem partitionFunction_eq_rcPartition (θ : Parameters) (S : Finset (ℤ × ℤ))
    (i : Fin 2) :
    partitionFunction (PottsDiscontinuity.squareLattice.induce
      S) θ (frozenBoundaryCondition S i) =
      ∑ ω, rcWeight S (edgeParameter θ) θ.val i ω := by
  unfold partitionFunction FiniteProbability.partition
  symm
  refine Finset.sum_bij (fun ω _ => boolConfigurationEquiv _ ω) ?_ ?_ ?_ ?_
  · grind
  · simp
  · intro A _
    refine ⟨(boolConfigurationEquiv _).symm A, ?_,
      (boolConfigurationEquiv _).apply_symm_apply A⟩
    simp
  · intro ω _
    exact (weight_eq_rcWeight θ S i ω).symm

/-- Exact normalized probability bridge for arbitrary finite induced domains. -/
theorem configurationProbability_eq_rcProb (θ : Parameters) (S : Finset (ℤ × ℤ))
    (i : Fin 2)
    (ω : (PottsDiscontinuity.squareLattice.induce
      S).edgeSet → Bool) :
    configurationProbability _ θ (frozenBoundaryCondition S i)
      (boolConfigurationEquiv _ ω) = rcProb S θ.toP θ.toQ i ω := by
  unfold configurationProbability rcProb
  rw [weight_eq_rcWeight, partitionFunction_eq_rcPartition]
  rfl

end PottsDiscontinuity.FK

module

public import PottsDiscontinuity.Potts.GhostBoxEdgeSplit

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Potts

open Classical

section

/-!
# The literal boundary model as a pinned ghost colouring

The vertex `none` is the ghost. Interior edges are the open induced lattice
edges; there is exactly one possible edge from each boundary vertex to `none`.
The ghost component has its prescribed colour, so the number of compatible
spin configurations is `q ^ (k - 1)`, including when the ghost is isolated.
-/

local instance ghostLiteralBondDecidableEq (V : Finset (ℤ × ℤ)) : DecidableEq (LiteralBond V) :=
  fun _ _ => Classical.propDecidable _

local instance ghostBoundaryVertexFintype (V : Finset (ℤ × ℤ)) : Fintype (BoundaryVertex V) :=
  Fintype.ofFinite _

/-- The actual open graph, with one extra vertex for the boundary colour. -/
def ghostOpenGraph (V : Finset (ℤ × ℤ)) (ω : LiteralBond V → Bool) :
    SimpleGraph (Option ↥(V : Set (ℤ × ℤ))) where
  Adj
    | none, none => False
    | some x, some y =>
        (FK.openGraph (squareLattice.induce V)
          (FK.boolConfigurationEquiv _ (fun e => ω (.inl e)))).Adj x y
    | some x, none => ∃ hx : x.val ∈ vertexBoundary V, ω (.inr ⟨x, hx⟩) = true
    | none, some x => ∃ hx : x.val ∈ vertexBoundary V, ω (.inr ⟨x, hx⟩) = true
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    constructor
    intro x h
    cases x
    · exact h
    · exact SimpleGraph.irrefl _ h

/-- The positive boundary index as an allowed Potts colour. -/
def boundaryColor (q : ℕ) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) : Set.Icc 1 q :=
  ⟨i, hi, by omega⟩

/-- Extend spins by fixing the ghost colour. -/
def ghostExtension {q : ℕ} {V : Finset (ℤ × ℤ)} (c : Set.Icc 1 q)
    (σ : SpinConfiguration q V) : Option ↥(V : Set (ℤ × ℤ)) → Set.Icc 1 q
  | none => c
  | some x => σ x

theorem literalAgreement_iff_ghost (q : ℕ) (V : Finset (ℤ × ℤ))
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (σ : SpinConfiguration q V) (ω : LiteralBond V → Bool) :
    (∀ e, ω e = true → literalAgreement q V i σ e) ↔
      (ghostOpenGraph V ω).reachableSetoid ≤
        Setoid.ker (ghostExtension (boundaryColor q i hi) σ) := by
  constructor
  · intro h
    apply FK.reachableSetoid_le_of_adj
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact hxy.elim
      | some y =>
        obtain ⟨hy, he⟩ := hxy
        apply Subtype.ext
        exact (h (.inr ⟨y, hy⟩) he).symm
    | some x =>
      cases y with
      | none =>
        obtain ⟨hx, he⟩ := hxy
        apply Subtype.ext
        exact h (.inr ⟨x, hx⟩) he
      | some y =>
        exact ((bool_edgeAgreement_iff (squareLattice.induce V)
          σ (fun e => ω (.inl e))).mp (fun e => h (.inl e))) (show (FK.openGraph (squareLattice.induce V)
          (FK.boolConfigurationEquiv _ (fun e => ω (.inl e)))).Adj x y from hxy).reachable
  · intro h
    have hI : (FK.openGraph (squareLattice.induce V)
        (FK.boolConfigurationEquiv _ (fun e => ω (.inl e)))).reachableSetoid ≤
          Setoid.ker σ := by
      apply FK.reachableSetoid_le_of_adj
      intro x y hxy
      exact h (show (ghostOpenGraph V ω).Adj (some x) (some y) from hxy).reachable
    intro e he
    cases e with
    | inl e => exact (bool_edgeAgreement_iff _ σ (fun e => ω (.inl e))).mpr hI e he
    | inr x =>
      have ha : (ghostOpenGraph V ω).Adj (some x.val) none := ⟨x.property, he⟩
      exact congrArg Subtype.val (h ha.reachable)

/-- Compatible literal spins are exactly ghost-pinned component colourings. -/
def literalColoringEquiv (q : ℕ) (V : Finset (ℤ × ℤ))
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (ω : LiteralBond V → Bool) :
    {σ : SpinConfiguration q V // ∀ e, ω e = true → literalAgreement q V i σ e} ≃
      PinnedClusterColoring (ghostOpenGraph V ω).reachableSetoid none (boundaryColor q i hi) where
  toFun σ := ⟨⟨ghostExtension (boundaryColor q i hi) σ.val,
    (literalAgreement_iff_ghost q V i hi σ.val ω).mp σ.property⟩, rfl⟩
  invFun τ := ⟨fun x => τ.val.val (some x), by
    apply (literalAgreement_iff_ghost q V i hi _ ω).mpr
    have he : ghostExtension (boundaryColor q i hi) (fun x => τ.val.val (some x)) =
        τ.val.val := by
      funext x
      cases x with
      | none => exact τ.property.symm
      | some x => rfl
    rw [he]
    exact τ.val.property⟩
  left_inv σ := rfl
  right_inv τ := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    cases x with
    | none => exact τ.property.symm
    | some x => rfl

/-- The ghost class is the only class whose colour is fixed. -/
theorem card_literalAgreement (q : ℕ) (V : Finset (ℤ × ℤ))
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (ω : LiteralBond V → Bool) :
    Nat.card {σ : SpinConfiguration q V // ∀ e, ω e = true → literalAgreement q V i σ e} =
      q ^ (Nat.card (Quotient (ghostOpenGraph V ω).reachableSetoid) - 1) := by
  rw [Nat.card_congr (literalColoringEquiv q V i hi ω), card_pinnedClusterColoring,
    card_pottsColors]

/-- Number of open components, counting the ghost component. -/
def ghostComponentCount (V : Finset (ℤ × ℤ)) (ω : LiteralBond V → Bool) : ℕ :=
  Nat.card (Quotient (ghostOpenGraph V ω).reachableSetoid)

theorem ghostComponentCount_pos (V : Finset (ℤ × ℤ)) (ω : LiteralBond V → Bool) :
    0 < ghostComponentCount V ω := Nat.card_pos

/-- Random-cluster weight with the ghost component's common factor removed. -/
def ghostRCWeight (q : ℕ) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (ω : LiteralBond V → Bool) : ℝ :=
  bernoulliBondWeight β ω * q ^ (ghostComponentCount V ω - 1)

def ghostRCPartition (q : ℕ) (V : Finset (ℤ × ℤ)) (β : ℝ) : ℝ :=
  ∑ ω : LiteralBond V → Bool, ghostRCWeight q V β ω

/-- The ghost random-cluster probability, independent of the pinned colour. -/
def ghostRCProbability (q : ℕ) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (ω : LiteralBond V → Bool) : ℝ :=
  ghostRCWeight q V β ω / ghostRCPartition q V β

/-- Multiplication by the constant `q` restores the usual RC weight `q^k`. -/
theorem ghostRCWeight_mul_q (q : ℕ) (V : Finset (ℤ × ℤ)) (β : ℝ)
    (ω : LiteralBond V → Bool) :
    ghostRCWeight q V β ω * q =
      bernoulliBondWeight β ω * q ^ ghostComponentCount V ω := by
  rw [ghostRCWeight, mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (ghostComponentCount_pos V ω)]

theorem sum_literalJointWeight_spins (q : ℕ) (V : Finset (ℤ × ℤ))
    (β : ℝ) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (ω : LiteralBond V → Bool) :
    ∑ σ : SpinConfiguration q V, constraintJointWeight β (literalAgreement q V i) σ ω =
      ghostRCWeight q V β ω := by
  rw [sum_constraintJointWeight_spins, card_literalAgreement q V i hi, Nat.cast_pow]
  rfl

theorem literalJointPartition_eq_ghost (q : ℕ) (V : Finset (ℤ × ℤ))
    (β : ℝ) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) :
    constraintJointPartition β (literalAgreement q V i) = ghostRCPartition q V β := by
  unfold constraintJointPartition ghostRCPartition
  rw [Finset.sum_comm]
  simp [sum_literalJointWeight_spins q V β i hi]

theorem ghostRCPartition_pos (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ)) (β : ℝ) :
    0 < ghostRCPartition q V β := by
  let : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  rw [← literalJointPartition_eq_ghost q V β ⟨1, by omega⟩ le_rfl]
  exact constraintJointPartition_pos ..

theorem ghostRCProbability_nonneg (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ))
    (β : ℝ) (hβ : 0 < β) (ω : LiteralBond V → Bool) :
    0 ≤ ghostRCProbability q V β ω := by
  apply div_nonneg _ (ghostRCPartition_pos q hq V β).le
  apply mul_nonneg _ (by positivity)
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact (bondProbability_pos hβ).le
  · positivity

theorem sum_ghostRCProbability (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ)) (β : ℝ) :
    ∑ ω : LiteralBond V → Bool, ghostRCProbability q V β ω = 1 := by
  simp [ghostRCProbability, ← Finset.sum_div]
  exact div_self (ghostRCPartition_pos q hq V β).ne'

/-- A probability mass function for the actual ghost random-cluster law. -/
def ghostRCLaw (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ)) (β : ℝ) (hβ : 0 < β) :
    PMF (LiteralBond V → Bool) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (ghostRCProbability q V β ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => ghostRCProbability_nonneg q hq V β hβ ω),
      sum_ghostRCProbability q hq, ENNReal.ofReal_one])

@[simp] theorem ghostRCLaw_apply (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ))
    (β : ℝ) (hβ : 0 < β) (ω : LiteralBond V → Bool) :
    ghostRCLaw q hq V β hβ ω = ENNReal.ofReal (ghostRCProbability q V β ω) := rfl

/-- Uniform colour mass on all components except the pinned ghost component. -/
def ghostColoringProbability (q : ℕ) (V : Finset (ℤ × ℤ))
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (ω : LiteralBond V → Bool)
    (σ : SpinConfiguration q V) : ℝ :=
  if (ghostOpenGraph V ω).reachableSetoid ≤
      Setoid.ker (ghostExtension (boundaryColor q i hi) σ)
  then (q ^ (ghostComponentCount V ω - 1))⁻¹ else 0

/-- Exact ghost Edwards–Sokal disintegration for the literal boundary law. -/
theorem literalJointProbability_eq_ghost_mul_coloring (q : ℕ) (hq : 2 ≤ q)
    (V : Finset (ℤ × ℤ)) (β : ℝ) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (σ : SpinConfiguration q V) (ω : LiteralBond V → Bool) :
    literalJointProbability q V β i σ ω =
      ghostRCProbability q V β ω * ghostColoringProbability q V i hi ω σ := by
  rw [literalJointProbability, constraintJointProbability, constraintJointWeight_eq,
    literalJointPartition_eq_ghost q V β i hi, ghostRCProbability, ghostRCWeight,
    ghostColoringProbability]
  simp only [literalAgreement_iff_ghost q V i hi]
  split_ifs
  · field_simp
  · simp

/-- The frozen Potts probability is the ghost RC mixture of pinned cluster colours. -/
theorem pottsProb_eq_ghostMixture (q : ℕ) (hq : 2 ≤ q) (V : Finset (ℤ × ℤ))
    (β : ℝ) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) (σ : SpinConfiguration q V) :
    pottsProb q V β i σ =
      ∑ ω : LiteralBond V → Bool,
        ghostRCProbability q V β ω * ghostColoringProbability q V i hi ω σ := by
  rw [← literalJointProbability_spin_marginal q hq V β i σ]
  simp_all [literalJointProbability_eq_ghost_mul_coloring]

/-- Every spin event, including each prescribed finite cylinder, has the ghost
cluster-colouring mixture formula for the exact frozen Hamiltonian. -/
theorem pottsProb_event_eq_ghostMixture (q : ℕ) (hq : 2 ≤ q)
    (V : Finset (ℤ × ℤ)) (β : ℝ) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (s : Set (SpinConfiguration q V)) :
    (∑ σ : SpinConfiguration q V, if σ ∈ s then pottsProb q V β i σ else 0) =
      ∑ ω : LiteralBond V → Bool, ghostRCProbability q V β ω *
        ∑ σ : SpinConfiguration q V,
          if σ ∈ s then ghostColoringProbability q V i hi ω σ else 0 := by
  simp_rw [pottsProb_eq_ghostMixture q hq V β i hi]
  calc
    _ = ∑ σ : SpinConfiguration q V, ∑ ω : LiteralBond V → Bool,
        ghostRCProbability q V β ω *
          (if σ ∈ s then ghostColoringProbability q V i hi ω σ else 0) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp
    _ = _ := by rw [Finset.sum_comm]; simp [Finset.mul_sum]

end

/-! Contraction of the wired outer shell, including its exact component partition. -/

def outerBoxWiring (n : ℕ) : FK.BoundaryCondition ↥(box (n + 1) : Set (ℤ × ℤ)) :=
  FK.BoundaryCondition.wired {x | x.val ∈ vertexBoundary (box (n + 1))}

/-- Restore a literal configuration and arbitrary shell bonds, with all four cuts closed. -/
def restoreGhostBonds (n : ℕ) (hn : 0 < n) (ω : LiteralBond (box n) → Bool)
    (η : OuterShellEdge n → Bool) : OuterBoxEdge n → Bool :=
  fun e => ((outerBoxEdgeEquiv n hn).symm e).elim ω
    (fun b => b.elim (fun _ => false) η)

theorem restoreGhostBonds_piece (n : ℕ) (hn : 0 < n) (ω : LiteralBond (box n) → Bool)
    (η : OuterShellEdge n → Bool) (b : OuterEdgePiece n) :
    restoreGhostBonds n hn ω η (outerEdgeFromPiece n b) =
      b.elim ω (fun c => c.elim (fun _ => false) η) := by
  change ((outerBoxEdgeEquiv n hn).symm ((outerBoxEdgeEquiv n hn) b)).elim ω
    (fun c => c.elim (fun _ => false) η) = _
  simp

theorem collapseOuterBox_surjective (n : ℕ) : Function.Surjective (collapseOuterBox n) := by
  intro x
  cases x with
  | some x => exact ⟨⟨x.val, box_subset_box_succ n x.property⟩, collapseOuterBox_inner n x⟩
  | none =>
      have hm : ((n : ℤ) + 1, 0) ∈ box (n + 1) := by rw [mem_box_iff]; omega
      have hnot : ((n : ℤ) + 1, 0) ∉ box n := by simp [mem_box_iff]
      exact ⟨⟨(n + 1, 0), hm⟩, by simp [collapseOuterBox, hnot]⟩

theorem collapseOuterBox_ker (n : ℕ) :
    Setoid.ker (collapseOuterBox n) = (outerBoxWiring n).partition := by
  ext u v
  change collapseOuterBox n u = collapseOuterBox n v ↔
    u = v ∨ u.val ∈ vertexBoundary (box (n + 1)) ∧ v.val ∈ vertexBoundary (box (n + 1))
  rw [← outer_shell_iff_boundary n u.val u.property,
    ← outer_shell_iff_boundary n v.val v.property]
  by_cases hu : u.val ∈ box n
  · by_cases hv : v.val ∈ box n
    · constructor
      · intro h
        have hs : (some ⟨u.val, hu⟩ : Option ↥(box n)) = some ⟨v.val, hv⟩ := by
          simpa [collapseOuterBox, dite_eq_left hu, dite_eq_left hv] using h
        simp_all
      · grind
    · constructor
      · intro h
        cases (by
          simpa only [collapseOuterBox, dite_eq_left hu, dite_eq_right hv] using h)
      · grind
  · by_cases hv : v.val ∈ box n
    · constructor
      · intro h
        cases (by
          simpa only [collapseOuterBox, dite_eq_right hu, dite_eq_left hv] using h)
      · grind
    · simp [*, collapseOuterBox, dite_eq_right]

@[simp] theorem collapseOuterBox_embedding (n : ℕ) (x : ↥(box n : Set (ℤ × ℤ))) :
    collapseOuterBox n (innerBoxGraphEmbedding n x) = some x := collapseOuterBox_inner n x

theorem openGraph_bool_adj_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (u v : V) :
    (FK.openGraph G (FK.boolConfigurationEquiv G ω)).Adj u v ↔
      ∃ h : G.Adj u v, ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = true := by
  simp [FK.openGraph_adj, FK.openEdges_boolConfigurationEquiv]

private theorem restored_edge_maps_reachable (n : ℕ) (hn : 0 < n)
    (ω : LiteralBond (box n) → Bool) (η : OuterShellEdge n → Bool)
    (e : OuterBoxEdge n) (he : restoreGhostBonds n hn ω η e = true)
    (u v : ↥(box (n + 1) : Set (ℤ × ℤ))) (huv : s(u, v) = e.val) :
    (ghostOpenGraph (box n) ω).Reachable (collapseOuterBox n u) (collapseOuterBox n v) := by
  obtain ⟨b, rfl⟩ := outerEdgeFromPiece_surjective n hn e
  rw [restoreGhostBonds_piece] at he
  cases b with
  | inl b =>
      cases b with
      | inl e =>
          rcases e with ⟨e, heG⟩
          induction e using Sym2.inductionOn with
          | _ a b =>
              have hadj : (ghostOpenGraph (box n) ω).Adj (some a) (some b) :=
                (openGraph_bool_adj_iff _ _ a b).mpr ⟨(squareLattice.induce _).mem_edgeSet.mp heG, he⟩
              change s(u, v) = s(innerBoxGraphEmbedding n a, innerBoxGraphEmbedding n b) at huv
              rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa only [collapseOuterBox_embedding] using hadj.reachable
              · simpa only [collapseOuterBox_embedding] using hadj.symm.reachable
      | inr x =>
          have hadj : (ghostOpenGraph (box n) ω).Adj (some x.val) none := ⟨x.property, he⟩
          rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hadj.reachable
          · simpa using hadj.symm.reachable
  | inr b =>
      cases b with
      | inl b => exact Bool.noConfusion he
      | inr e =>
          have hu' : collapseOuterBox n u = none := by simp [collapseOuterBox,
            e.property u (huv ▸ Sym2.mem_mk_left u v)]
          have hv' : collapseOuterBox n v = none := by simp [collapseOuterBox,
            e.property v (huv ▸ Sym2.mem_mk_right u v)]
          simp_all

/-- The outer wired partition is exactly the pullback of the literal ghost
connection partition. Shell bonds have no effect on this partition. -/
theorem outer_componentSetoid_eq_ghost_comap (n : ℕ) (hn : 0 < n)
    (ω : LiteralBond (box n) → Bool) (η : OuterShellEdge n → Bool) :
    FK.componentSetoid _ (outerBoxWiring n) (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η)) =
      (ghostOpenGraph (box n) ω).reachableSetoid.comap (collapseOuterBox n) := by
  let G := squareLattice.induce (box (n + 1))
  let C := FK.boolConfigurationEquiv G (restoreGhostBonds n hn ω η)
  let R := FK.componentSetoid G (outerBoxWiring n) C
  let f := collapseOuterBox n
  have hker : Setoid.ker f ≤ R := by
    rw [collapseOuterBox_ker]
    exact le_sup_right
  apply le_antisymm
  · apply sup_le
    · apply FK.reachableSetoid_le_of_adj
      intro u v h
      obtain ⟨huv, hh⟩ := (openGraph_bool_adj_iff G (restoreGhostBonds n hn ω η) u v).mp h
      exact restored_edge_maps_reachable n hn ω η ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ hh u v rfl
    · rw [← collapseOuterBox_ker]
      intro u v h
      change f u = f v at h
      change (ghostOpenGraph (box n) ω).reachableSetoid (f u) (f v)
      simp_all
  · have hmap : (ghostOpenGraph (box n) ω).reachableSetoid ≤ R.map f := by
      apply FK.reachableSetoid_le_of_adj
      intro u v h
      have hgen {a b : ↥(box (n + 1))} (hab : R a b) :
          (R.map f) (f a) (f b) :=
        Relation.EqvGen.rel _ _ ⟨a, b, hab, rfl, rfl⟩
      have hcross (x : ↥(box n))
          (hx : x.val ∈ vertexBoundary (box n)) (hh : ω (.inr ⟨x, hx⟩) = true) :
          (R.map f) (some x) none := by
        let a : ↥(box (n + 1)) := ⟨x.val, box_subset_box_succ n x.property⟩
        let b : ↥(box (n + 1)) :=
          ⟨ghostOutwardNeighbor n ⟨x, hx⟩, ghostOutwardNeighbor_mem_outer n ⟨x, hx⟩⟩
        have hb : restoreGhostBonds n hn ω η (ghostOutwardEdge n ⟨x, hx⟩) = true := by
          rw [show ghostOutwardEdge n ⟨x, hx⟩ = outerEdgeFromPiece n (.inl (.inr ⟨x, hx⟩)) from rfl,
            restoreGhostBonds_piece]
          exact hh
        simpa [f, a, b, collapseOuterBox_inner, collapseOuterBox_outward] using hgen
          (FK.actualConnected_component G (outerBoxWiring n) C
            ((openGraph_bool_adj_iff G _ a b).mpr ⟨ghostOutwardNeighbor_adj n ⟨x, hx⟩, hb⟩).reachable)
      cases u with
      | none =>
          cases v with
          | none => exact h.elim
          | some x => obtain ⟨hx, hh⟩ := h; exact (hcross x hx hh).symm
      | some x =>
          cases v with
          | none => obtain ⟨hx, hh⟩ := h; exact hcross x hx hh
          | some y =>
              obtain ⟨hxy, hh⟩ := (openGraph_bool_adj_iff _ (fun e => ω (.inl e)) x y).mp h
              let a := innerBoxGraphEmbedding n x
              let b := innerBoxGraphEmbedding n y
              have hb : restoreGhostBonds n hn ω η
                  (innerBoxEdgeEmbedding n ⟨s(x, y), (squareLattice.induce _).mem_edgeSet.mpr hxy⟩) = true := by
                rw [show innerBoxEdgeEmbedding n ⟨s(x, y), _⟩ =
                  outerEdgeFromPiece n (.inl (.inl ⟨s(x, y), _⟩)) from rfl, restoreGhostBonds_piece]
                exact hh
              simpa only [f, a, b, collapseOuterBox_embedding] using hgen
                (FK.actualConnected_component G (outerBoxWiring n) C
                  ((openGraph_bool_adj_iff G _ a b).mpr ⟨hxy, hb⟩).reachable)
    intro u v h
    exact (Setoid.ext_iff.mp (Setoid.comap_map_of_ker_le f R hker) u v).mp (hmap h)

theorem outer_componentCount_eq_ghost (n : ℕ) (hn : 0 < n)
    (ω : LiteralBond (box n) → Bool) (η : OuterShellEdge n → Bool) :
    FK.componentCount _ (outerBoxWiring n)
        (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η)) =
      ghostComponentCount (box n) ω := by
  rw [FK.componentCount, outer_componentSetoid_eq_ghost_comap, Setoid.comap_eq]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _
    (Quotient.mk_surjective.comp (collapseOuterBox_surjective n)))

section

/-! Exact ghost law as a marginal of the conditioned outer wired FK law. -/

local instance lawBoundaryFintype (n : ℕ) : Fintype (BoundaryVertex (box n)) := Fintype.ofFinite _
local instance lawShellFintype (n : ℕ) : Fintype (OuterShellEdge n) := Fintype.ofFinite _
local instance lawOuterEdgeFintype (n : ℕ) : Fintype (OuterBoxEdge n) := Fintype.ofFinite _
local instance lawExtraFunctionsFintype (n : ℕ) :
    Fintype ((Bool × Bool → Bool) × (OuterShellEdge n → Bool)) := instFintypeProd _ _

def readLiteralBonds (n : ℕ) (Ω : OuterBoxEdge n → Bool) : LiteralBond (box n) → Bool :=
  fun b => Ω (literalBondOuterEdge n b)

def restoreOuterBonds (n : ℕ) (hn : 0 < n) (ω : LiteralBond (box n) → Bool)
    (κ : Bool × Bool → Bool) (η : OuterShellEdge n → Bool) : OuterBoxEdge n → Bool :=
  fun e => ((outerBoxEdgeEquiv n hn).symm e).elim ω (fun b => b.elim κ η)

theorem restoreOuterBonds_piece (n : ℕ) (hn : 0 < n) (ω : LiteralBond (box n) → Bool)
    (κ : Bool × Bool → Bool) (η : OuterShellEdge n → Bool) (b : OuterEdgePiece n) :
    restoreOuterBonds n hn ω κ η (outerEdgeFromPiece n b) = b.elim ω (fun c => c.elim κ η) := by
  change ((outerBoxEdgeEquiv n hn).symm ((outerBoxEdgeEquiv n hn) b)).elim ω
    (fun c => c.elim κ η) = _
  simp

def outerBondEquiv (n : ℕ) (hn : 0 < n) : (OuterBoxEdge n → Bool) ≃
    (LiteralBond (box n) → Bool) × ((Bool × Bool → Bool) × (OuterShellEdge n → Bool)) where
  toFun Ω := (readLiteralBonds n Ω, (fun b => Ω (cornerCutEdge n b), fun e => Ω e.val))
  invFun z := restoreOuterBonds n hn z.1 z.2.1 z.2.2
  left_inv Ω := by
    funext e
    obtain ⟨b, rfl⟩ := outerEdgeFromPiece_surjective n hn e
    dsimp
    rw [restoreOuterBonds_piece]
    cases b with
    | inl b => rfl
    | inr b => cases b <;> rfl
  right_inv z := by
    rcases z with ⟨ω, κ, η⟩
    apply Prod.ext
    · funext b
      exact restoreOuterBonds_piece n hn ω κ η (.inl b)
    · apply Prod.ext
      · funext b
        exact restoreOuterBonds_piece n hn ω κ η (.inr (.inl b))
      · funext e
        exact restoreOuterBonds_piece n hn ω κ η (.inr (.inr e))

def outerCornerClosed (n : ℕ) (Ω : OuterBoxEdge n → Bool) : Prop :=
  ∀ b : Bool × Bool, Ω (cornerCutEdge n b) = false

theorem outerCornerClosed_restore_iff (n : ℕ) (hn : 0 < n)
    (ω : LiteralBond (box n) → Bool) (κ : Bool × Bool → Bool) (η : OuterShellEdge n → Bool) :
    outerCornerClosed n (restoreOuterBonds n hn ω κ η) ↔ κ = fun _ => false := by
  change (∀ b, restoreOuterBonds n hn ω κ η (outerEdgeFromPiece n (.inr (.inl b))) = false) ↔ _
  simp [restoreOuterBonds_piece, Sum.elim_inr, Sum.elim_inl, funext_iff.symm]

theorem readLiteralBonds_restore (n : ℕ) (hn : 0 < n)
    (ω : LiteralBond (box n) → Bool) (η : OuterShellEdge n → Bool) :
    readLiteralBonds n (restoreGhostBonds n hn ω η) = ω := by
  funext b
  exact restoreGhostBonds_piece n hn ω η (.inl b)

theorem sum_outerCornerClosed (n : ℕ) (hn : 0 < n) (f : (OuterBoxEdge n → Bool) → ℝ) :
    (∑ Ω, if outerCornerClosed n Ω then f Ω else 0) =
      ∑ ω : LiteralBond (box n) → Bool, ∑ η : OuterShellEdge n → Bool,
        f (restoreGhostBonds n hn ω η) := by
  rw [← (outerBondEquiv n hn).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Fintype.sum_prod_type]
  change (∑ κ, ∑ η, if outerCornerClosed n (restoreOuterBonds n hn ω κ η)
    then f (restoreOuterBonds n hn ω κ η) else 0) = _
  simp_rw [outerCornerClosed_restore_iff]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem bernoulliBondWeight_restoreGhost (β : ℝ) (n : ℕ) (hn : 0 < n)
    (ω : LiteralBond (box n) → Bool) (η : OuterShellEdge n → Bool) :
    bernoulliBondWeight β (restoreGhostBonds n hn ω η) =
      bernoulliBondWeight β ω * Real.exp (-β) ^ 4 * bernoulliBondWeight β η := by
  unfold bernoulliBondWeight
  rw [← (outerBoxEdgeEquiv n hn).prod_comp]
  change (∏ b : OuterEdgePiece n, if restoreGhostBonds n hn ω η (outerEdgeFromPiece n b)
    then bondProbability β else Real.exp (-β)) = _
  simp_rw [restoreGhostBonds_piece]
  rw [Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp [Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false,
    Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  grind

theorem sum_bernoulliBondWeight {E : Type*} [Fintype E] (β : ℝ) :
    ∑ ω : E → Bool, bernoulliBondWeight β ω = 1 := by
  unfold bernoulliBondWeight
  calc
    _ = ∏ _e : E, ∑ b : Bool, if b then bondProbability β else Real.exp (-β) := (Fintype.prod_sum (fun (_ : E) (b : Bool) =>
        if b then bondProbability β else Real.exp (-β))).symm
    _ = 1 := by simp [bondProbability]

theorem outer_weight_restoreGhost (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (n : ℕ) (hn : 0 < n) (ω : LiteralBond (box n) → Bool) (η : OuterShellEdge n → Bool) :
    FK.weight _ (fkParameters q hq β hβ) (outerBoxWiring n)
        (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η)) =
      (q * Real.exp (-β) ^ 4) * ghostRCWeight q (box n) β ω * bernoulliBondWeight β η := by
  have hbern : FK.weight _ (fkParameters q hq β hβ) (outerBoxWiring n)
      (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η)) =
        bernoulliBondWeight β (restoreGhostBonds n hn ω η) * q ^
          FK.componentCount _ (outerBoxWiring n)
            (FK.boolConfigurationEquiv _ (restoreGhostBonds n hn ω η)) := by
    rw [bernoulliBondWeight_eq, FK.weight, FK.card_boolConfigurationEquiv,
      FK.closed_card_boolConfigurationEquiv, FK.card_boolConfigurationEquiv]
    rfl
  rw [hbern, outer_componentCount_eq_ghost, bernoulliBondWeight_restoreGhost]
  have hg : ghostRCWeight q (box n) β ω * q =
      bernoulliBondWeight β ω * q ^ ghostComponentCount (box n) ω := by
    calc
      _ = _ := ghostRCWeight_mul_q q (box n) β ω
      _ = _ := rfl
  grind

/-- Integrating the free shell bonds gives the exact unnormalised ghost law. -/
theorem sum_outerCornerClosed_weight_test (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (n : ℕ) (hn : 0 < n) (f : (LiteralBond (box n) → Bool) → ℝ) :
    (∑ Ω, if outerCornerClosed n Ω then
      FK.weight _ (fkParameters q hq β hβ) (outerBoxWiring n)
        (FK.boolConfigurationEquiv _ Ω) * f (readLiteralBonds n Ω) else 0) =
      (q * Real.exp (-β) ^ 4) * ∑ ω, ghostRCWeight q (box n) β ω * f ω := by
  rw [sum_outerCornerClosed n hn]
  simp_rw [outer_weight_restoreGhost, readLiteralBonds_restore]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  calc
    _ = ∑ η : OuterShellEdge n → Bool,
        ((q * Real.exp (-β) ^ 4) * (ghostRCWeight q (box n) β ω * f ω)) *
          bernoulliBondWeight β η := by
      apply Finset.sum_congr rfl
      intro η _
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      have hs : ∑ η : OuterShellEdge n → Bool, bernoulliBondWeight β η = 1 := by
        calc
          _ = _ := Finset.sum_congr (by ext η; simp) (fun _ _ => rfl)
          _ = 1 := sum_bernoulliBondWeight β
      simp_all

/-- The literal ghost expectation is the outer wired weight conditioned on the
four corner edges being closed. This identity includes the ghost bonds themselves. -/
theorem ghost_expectation_eq_conditioned_outer_weight
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 0 < n)
    (f : (LiteralBond (box n) → Bool) → ℝ) :
    (∑ Ω, if outerCornerClosed n Ω then
      FK.weight _ (fkParameters q hq β hβ) (outerBoxWiring n)
        (FK.boolConfigurationEquiv _ Ω) * f (readLiteralBonds n Ω) else 0) /
    (∑ Ω, if outerCornerClosed n Ω then
      FK.weight _ (fkParameters q hq β hβ) (outerBoxWiring n)
        (FK.boolConfigurationEquiv _ Ω) else 0) =
      ∑ ω, ghostRCProbability q (box n) β ω * f ω := by
  have hd := sum_outerCornerClosed_weight_test q hq β hβ n hn (fun _ => 1)
  simp [mul_one] at hd
  rw [sum_outerCornerClosed_weight_test q hq β hβ n hn f, hd,
    mul_div_mul_left _ _ (mul_ne_zero (by positivity) (pow_ne_zero _ (Real.exp_ne_zero _)))]
  unfold ghostRCProbability ghostRCPartition
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  apply congrArg₂
  · rfl
  · exact Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl)

theorem outerCornerClosed_iff_mem (n : ℕ) (Ω : OuterBoxEdge n → Bool) :
    outerCornerClosed n Ω ↔ FK.boolConfigurationEquiv _ Ω ∈ cornerClosureEvent n := by
  change _ ↔
    Disjoint (cornerCutEdges n) (FK.boolConfigurationEquiv _ Ω)
  rw [Finset.disjoint_left]
  constructor
  · intro h e he heω
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
    simp_all [h b]
  · intro h b
    have hn : Ω (cornerCutEdge n b) ≠ true := by
      intro ht
      exact h (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
        ((FK.mem_boolConfigurationEquiv _ Ω _).mpr ht)
    grind

private theorem conditional_ratio_div {E : Type*} [Fintype E]
    (w f : E → ℝ) (B : E → Prop) (Z : ℝ) (hZ : Z ≠ 0) :
    (∑ e, if B e then w e / Z * f e else 0) /
      (∑ e, if B e then w e / Z else 0) =
    (∑ e, if B e then w e * f e else 0) /
      (∑ e, if B e then w e else 0) := by
  have hnum : (∑ e, if B e then w e / Z * f e else 0) =
      (∑ e, if B e then w e * f e else 0) / Z := by
    rw [Finset.sum_div]
    grind
  have hden : (∑ e, if B e then w e / Z else 0) =
      (∑ e, if B e then w e else 0) / Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    grind
  grind

/-- Exact conditional expectation under the normalized, frozen wired RC law.
For observables depending only on internal bonds this is the requested edge marginal. -/
theorem ghost_expectation_eq_conditioned_wired_box
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 0 < n)
    (f : (LiteralBond (box n) → Bool) → ℝ) :
    (∑ Ω, if outerCornerClosed n Ω then
      rcProb (box (n + 1)) (fkParameters q hq β hβ).toP
        (fkParameters q hq β hβ).toQ 1 Ω * f (readLiteralBonds n Ω) else 0) /
    (∑ Ω, if outerCornerClosed n Ω then
      rcProb (box (n + 1)) (fkParameters q hq β hβ).toP
        (fkParameters q hq β hβ).toQ 1 Ω else 0) =
      ∑ ω, ghostRCProbability q (box n) β ω * f ω := by
  have hp (Ω : OuterBoxEdge n → Bool) :
      rcProb (box (n + 1)) (fkParameters q hq β hβ).toP
        (fkParameters q hq β hβ).toQ 1 Ω =
      FK.weight _ (fkParameters q hq β hβ) (outerBoxWiring n)
        (FK.boolConfigurationEquiv _ Ω) /
      FK.partitionFunction (squareLattice.induce (box (n + 1)))
        (fkParameters q hq β hβ) (outerBoxWiring n) := by
    rw [← FK.configurationProbability_eq_rcProb]
    rfl
  simp_rw [hp]
  rw [conditional_ratio_div _ _ _ _ (FK.partitionFunction_pos (squareLattice.induce (box (n + 1)))
    (fkParameters q hq β hβ) (outerBoxWiring n)).ne']
  apply ghost_expectation_eq_conditioned_outer_weight <;> assumption

end

end PottsDiscontinuity.Potts

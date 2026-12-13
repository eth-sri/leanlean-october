module

public import Mathlib.Data.ZMod.Basic
public import PottsDiscontinuity.Duality.FiniteGraphBoundaryParity
public import PottsDiscontinuity.Duality.RectangleDualConfiguration

/-! Direct discrete proof of the planar Euler formula on a finite lattice rectangle
by single-edge induction and `ZMod 2` cycle/cut duality. -/

@[expose] public section

namespace PottsDiscontinuity.FK

open PottsDiscontinuity.FK.Medial
open scoped BigOperators Classical

noncomputable section

def rectangleCarrierOfConfiguration (a : LatticeVertex) (w h : ℕ)
    (A : Configuration (rectangleGraph a w h)) :
    Finset (rectanglePrimalEdgeCarrier a w h) := A

/-! ### General single-edge component count toggle -/

private lemma componentCount_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ξ : BoundaryCondition V) (A : Configuration G)
    (e : G.edgeSet) {u v : V} (huv : e.1 = s(u, v)) :
    componentCount G ξ (insert e A) + (if (componentSetoid G ξ A).r u v then 0 else 1) =
      componentCount G ξ A := by
  let rA := componentSetoid G ξ A
  let rB := componentSetoid G ξ (insert e A)
  have hle : rA ≤ rB := componentSetoid_le G ξ A rB
    (fun h => actualConnected_component G ξ (insert e A) (h.mono (by
      intro x y hxy; rw [openGraph_adj, openEdges] at hxy ⊢
      rcases hxy with ⟨g, hg, hgx⟩; exact ⟨g, Finset.mem_insert_of_mem hg, hgx⟩)))
    (fun _ _ h => boundary_component G ξ (insert e A) h)
  have huvB : rB.r u v := actualConnected_component G ξ (insert e A) (actualConnected_of_adj _ _ (by
    rw [openGraph_adj, openEdges]; exact ⟨e, Finset.mem_insert_self e A, huv⟩))
  let R : Setoid V :=
    { r := fun x y => rA.r x y ∨ (rA.r x u ∧ rA.r y v) ∨ (rA.r x v ∧ rA.r y u)
      iseqv :=
        { refl := fun x => Or.inl (rA.refl x)
          symm := fun {x y} h => by
            rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (rA.symm h)
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
          trans := fun {x y z} hxy hyz => by
            rcases hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl (rA.trans h1 h3)
            · exact Or.inr (Or.inl ⟨rA.trans h1 h3, h4⟩)
            · exact Or.inr (Or.inr ⟨rA.trans h1 h3, h4⟩)
            · exact Or.inr (Or.inl ⟨h1, rA.trans (rA.symm h3) h2⟩)
            · exact Or.inr (Or.inl ⟨h1, h4⟩)
            · exact Or.inl (rA.trans h1 (rA.symm h4))
            · exact Or.inr (Or.inr ⟨h1, rA.trans (rA.symm h3) h2⟩)
            · exact Or.inl (rA.trans h1 (rA.symm h4))
            · exact Or.inr (Or.inr ⟨h1, h4⟩) } }
  have hrB_eq : rB = R := by
    apply le_antisymm
    · refine componentSetoid_le G ξ (insert e A) R ?_ (fun x y h => Or.inl (boundary_component G ξ A h))
      intro x y hxy
      obtain ⟨p⟩ := hxy
      induction p with
      | nil => exact R.refl _
      | @cons a' b' c' hab _ ih =>
        refine R.trans ?_ ih
        rw [openGraph_adj, openEdges] at hab
        rcases hab with ⟨g, hg, hgv⟩
        rcases Finset.mem_insert.mp hg with rfl | hgA
        · rcases Sym2.eq_iff.mp (huv.symm.trans hgv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rA.refl _, rA.refl _⟩)
          · exact Or.inr (Or.inr ⟨rA.refl _, rA.refl _⟩)
        · exact Or.inl (actualConnected_component G ξ A (actualConnected_of_adj _ _ (by
            rw [openGraph_adj, openEdges]; exact ⟨g, hgA, hgv⟩)))
    · intro x y h
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hle h
      · exact rB.trans (hle h1) (rB.trans huvB (rB.symm (hle h2)))
      · exact rB.trans (hle h1) (rB.trans (rB.symm huvB) (rB.symm (hle h2)))
  by_cases h : rA.r u v
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), add_zero]
    have heq : rB = rA := by
      rw [hrB_eq]; ext x y; constructor
      · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h1
        · exact rA.trans h1 (rA.trans h (rA.symm h2))
        · exact rA.trans h1 (rA.trans (rA.symm h) (rA.symm h2))
      · exact Or.inl
    unfold componentCount; rw [show componentSetoid G ξ (insert e A) = rB from rfl, heq]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    let qu : Quotient rA := Quotient.mk rA u
    let qv : Quotient rA := Quotient.mk rA v
    have hquv : qu ≠ qv := fun heq => h (Quotient.exact heq)
    let f : Quotient rB ≃ {q : Quotient rA // q ≠ qv} :=
      { toFun := Quotient.lift
          (fun x => if hx : Quotient.mk rA x = qv then ⟨qu, hquv⟩ else ⟨Quotient.mk rA x, hx⟩)
          (fun x y hxy => by
            rw [hrB_eq] at hxy
            rcases hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hq : Quotient.mk rA x = Quotient.mk rA y := Quotient.sound h1
              simp only [hq]
            · have hx : Quotient.mk rA x = qu := Quotient.sound h1
              have hy : Quotient.mk rA y = qv := Quotient.sound h2
              simp [hx, hy, hquv]
            · have hx : Quotient.mk rA x = qv := Quotient.sound h1
              have hy : Quotient.mk rA y = qu := Quotient.sound h2
              simp [hx, hy, hquv])
        invFun := fun q => Quotient.liftOn q.1 (Quotient.mk rB) (fun _ _ hxy => Quotient.sound (hle hxy))
        left_inv := fun q => Quotient.inductionOn q fun x => by
          simp only [Quotient.lift_mk]
          split_ifs with hx
          · exact Quotient.sound (rB.trans huvB (rB.symm (hle (Quotient.exact hx))))
          · rfl
        right_inv := fun ⟨q, hq⟩ => Quotient.inductionOn q (fun x hx => by
          simp only [Quotient.liftOn_mk]; simp [hx]) hq }
    unfold componentCount
    change Nat.card (Quotient rB) + 1 = Nat.card (Quotient rA)
    rw [Nat.card_congr f, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcard : Fintype.card {q : Quotient rA // q ≠ qv} =
        Fintype.card (Quotient rA) - Fintype.card {q : Quotient rA // q = qv} :=
      Fintype.card_subtype_compl (fun q : Quotient rA => q = qv)
    have hsing : Fintype.card {q : Quotient rA // q = qv} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card (Quotient rA) := Fintype.card_pos_iff.mpr ⟨qv⟩
    omega

/-! ### Base case `A = ∅` -/

private lemma dual_adj_iff_primal_euler {a : LatticeVertex} {w h : ℕ}
    (A : Finset (rectanglePrimalEdgeCarrier a w h)) (u v : RectangleDualVertex a w h) :
    (openGraph (rectangleDualGraph a w h) (rectangleDualConfiguration a w h A)).Adj u v ↔
      ∃ d : LatticeBond, d.toSym2 = s(u.1, v.1) ∧
        ∃ hb : (primalBondOfDual d).source ∈ latticeRectangle a w h ∧
               (primalBondOfDual d).target ∈ latticeRectangle a w h,
          rectanglePrimalBondToEdge a w h ⟨primalBondOfDual d, hb⟩ ∉ A := by
  rw [openGraph_adj, openEdges]
  constructor
  · rintro ⟨g, hg, hgv⟩
    obtain ⟨e, rfl⟩ := (rectangleDualGraphEdgeEquiv a w h).surjective g
    have heA : e.primalEdge ∉ A := (mem_rectangleDualConfiguration a w h A e).mp hg
    have hb : (primalBondOfDual e.crossingBond).source ∈ latticeRectangle a w h ∧
        (primalBondOfDual e.crossingBond).target ∈ latticeRectangle a w h := by
      rw [rectangleDualEdge_crossedPrimalBond]
      exact rectanglePrimalEdgeBond_endpoints_mem_public a w h e.primalEdge
    refine ⟨e.crossingBond, ?_, hb, ?_⟩
    · have := congrArg (Sym2.map (fun z : RectangleDualVertex a w h => z.1)) hgv
      simpa [rectangleDualGraphEdgeEquiv, rectangleDualCarrierPair, LatticeBond.toSym2] using this
    · have h1 : (⟨primalBondOfDual e.crossingBond, hb⟩ : RectanglePrimalBond a w h) =
          rectanglePrimalEdgeBondEquiv a w h e.primalEdge := by
        apply Subtype.ext; exact rectangleDualEdge_crossedPrimalBond a w h e
      rw [h1, show rectanglePrimalBondToEdge a w h (rectanglePrimalEdgeBondEquiv a w h e.primalEdge) =
          e.primalEdge from (rectanglePrimalEdgeBondEquiv a w h).left_inv e.primalEdge]
      exact heA
  · rintro ⟨d, hd, hb, hnotA⟩
    let pe : rectanglePrimalEdgeCarrier a w h := rectanglePrimalBondToEdge a w h ⟨primalBondOfDual d, hb⟩
    let de : RectangleDualEdgeCarrier a w h := rectanglePrimalDualEdgeEquiv a w h pe
    have hpe : rectanglePrimalEdgeBond a w h pe = primalBondOfDual d :=
      congrArg Subtype.val ((rectanglePrimalEdgeBondEquiv a w h).right_inv ⟨primalBondOfDual d, hb⟩)
    have hcross : de.crossingBond = d := by
      change dualBondOfPrimal (rectanglePrimalEdgeBond a w h pe) = d
      rw [hpe, dualBondOfPrimal_primalBondOfDual]
    refine ⟨rectangleDualGraphEdgeEquiv a w h de, (mem_rectangleDualConfiguration a w h A de).mpr hnotA, ?_⟩
    apply Sym2.map.injective Subtype.val_injective
    simpa [rectangleDualGraphEdgeEquiv, rectangleDualCarrierPair, LatticeBond.toSym2, hcross] using hd

private lemma dual_empty_componentCount (a : LatticeVertex) (w h : ℕ) :
    componentCount (rectangleDualGraph a w h) (rectangleDualBoundaryCondition a w h)
      (rectangleDualConfiguration a w h (∅ : Finset (rectanglePrimalEdgeCarrier a w h))) = 1 := by
  let base : RectangleDualVertex a w h := ⟨(a.1 - 1, a.2 - 1), by
    rw [rectangleDualExpanded, mem_latticeRectangle]; dsimp; omega⟩
  have hbase : base.1 ∈ rectangleDualBoundary a w h := by
    simp [base, rectangleDualBoundary, rectangleDualInterior, rectangleDualExpanded, mem_latticeRectangle]; omega
  let r := componentSetoid (rectangleDualGraph a w h) (rectangleDualBoundaryCondition a w h)
    (rectangleDualConfiguration a w h (∅ : Finset (rectanglePrimalEdgeCarrier a w h)))
  have hall : ∀ f : RectangleDualVertex a w h, r.r f base := by
    intro f
    by_cases hbd : f.1 ∈ rectangleDualBoundary a w h
    · exact boundary_component _ _ _ (Or.inr ⟨hbd, hbase⟩)
    · have hint : f.1 ∈ rectangleDualInterior a w h := by
        by_contra hi; exact hbd (Finset.mem_filter.mpr ⟨f.2, hi⟩)
      have hc := (Finset.mem_filter.mp hint).2
      have hstep : ∀ k : ℕ, ∀ x : ℤ, a.1 ≤ x → x < a.1 + (w : ℤ) → (k : ℤ) ≤ (h : ℤ) →
          ∀ hf : (x, a.2 - 1 + (k : ℤ)) ∈ rectangleDualExpanded a w h,
            r.r ⟨(x, a.2 - 1 + (k : ℤ)), hf⟩ base := by
        intro k
        induction k with
        | zero =>
          intro x hx1 hx2 _ hf
          refine boundary_component _ _ _ (Or.inr ⟨?_, hbase⟩)
          refine Finset.mem_filter.mpr ⟨hf, ?_⟩
          simp only [rectangleDualInterior, Finset.mem_filter, Nat.cast_zero, add_zero]
          omega
        | succ k ih =>
          intro x hx1 hx2 hk hf
          have hf' : (x, a.2 - 1 + (k : ℤ)) ∈ rectangleDualExpanded a w h := by
            rw [rectangleDualExpanded, mem_latticeRectangle]; dsimp; omega
          refine r.trans ?_ (ih x hx1 hx2 (by omega) hf')
          apply actualConnected_component
          apply actualConnected_of_adj
          rw [dual_adj_iff_primal_euler]
          refine ⟨⟨(x, a.2 - 1 + (k : ℤ)), .vertical⟩, ?_, ?_, by simp⟩
          · simp only [LatticeBond.toSym2, LatticeBond.source, LatticeBond.target, Sym2.eq_swap]
            congr 1; ext <;> push_cast <;> omega
          · simp only [primalBondOfDual, LatticeBond.source, LatticeBond.target, mem_latticeRectangle]
            omega
      have hf_eq : f = ⟨(f.1.1, a.2 - 1 + (((f.1.2 - (a.2 - 1)).toNat : ℕ) : ℤ)), by
          convert f.2 using 1; exact Prod.ext rfl (by dsimp; omega)⟩ :=
        Subtype.ext (Prod.ext rfl (by dsimp; omega))
      rw [hf_eq]
      exact hstep (f.1.2 - (a.2 - 1)).toNat f.1.1 hc.1 hc.2.1 (by omega) _
  have : Unique (Quotient r) :=
    { default := Quotient.mk r base
      uniq := fun q => Quotient.inductionOn q fun f => Quotient.sound (hall f) }
  exact Nat.card_unique

/-! ### `ZMod 2` cycle / cut duality on a rectangle -/

private lemma card_filter_four_euler {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    {x₁ x₂ x₃ x₄ : α} (h1 : x₁ ∉ ({x₂, x₃, x₄} : Finset α))
    (h2 : x₂ ∉ ({x₃, x₄} : Finset α)) (h3 : x₃ ≠ x₄) :
    (({x₁, x₂, x₃, x₄} : Finset α).filter P).card =
      (if P x₁ then 1 else 0) + (if P x₂ then 1 else 0) +
      (if P x₃ then 1 else 0) + (if P x₄ then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert (Finset.notMem_singleton.mpr h3), Finset.sum_singleton]; omega

private lemma dual_disconnect_implies_primal_conn {a : LatticeVertex} {w h : ℕ}
    (A : Configuration (rectangleGraph a w h)) (e : rectanglePrimalEdgeCarrier a w h) (_he : e ∉ A)
    {u v : RectangleVertex a w h} (huv : e.1 = s(u, v))
    (hdis : ¬ (componentSetoid (rectangleDualGraph a w h) (rectangleDualBoundaryCondition a w h)
      (rectangleDualConfiguration a w h (insert e A))).r
      (rectangleDualEdgeSource a w h (rectanglePrimalDualEdgeEquiv a w h e))
      (rectangleDualEdgeTarget a w h (rectanglePrimalDualEdgeEquiv a w h e))) :
    ActualConnected (rectangleGraph a w h) A u v := by
  let D := rectangleDualConfiguration a w h (insert e A)
  let rD := componentSetoid (rectangleDualGraph a w h) (rectangleDualBoundaryCondition a w h) D
  let de := rectanglePrimalDualEdgeEquiv a w h e
  let f₁ := rectangleDualEdgeSource a w h de
  let f₂ := rectangleDualEdgeTarget a w h de
  let base : RectangleDualVertex a w h := ⟨(a.1 - 1, a.2 - 1), by
    rw [rectangleDualExpanded, mem_latticeRectangle]; dsimp; omega⟩
  have hbase : base.1 ∈ rectangleDualBoundary a w h := by
    simp [base, rectangleDualBoundary, rectangleDualInterior, rectangleDualExpanded, mem_latticeRectangle]; omega
  have hf_ex : ∃ f₀ f_other, ({f₀, f_other} : Finset _) = {f₁, f₂} ∧ ¬ rD.r f₀ base ∧ ¬ rD.r f₀ f_other := by
    by_cases h1 : rD.r f₁ base
    · refine ⟨f₂, f₁, Finset.pair_comm _ _, ?_, fun h => hdis (rD.symm h)⟩
      intro h2; exact hdis (rD.trans h1 (rD.symm h2))
    · exact ⟨f₁, f₂, rfl, h1, hdis⟩
  obtain ⟨f₀, f_other, hpair, hf0_base, hf0_other⟩ := hf_ex
  let S : LatticeVertex → Bool := fun z =>
    decide (∃ hz : z ∈ rectangleDualExpanded a w h, rD.r f₀ ⟨z, hz⟩)
  have hS_out : ∀ z, z ∉ rectangleDualInterior a w h → S z = false := by
    intro z hz
    simp only [S, decide_eq_false_iff_not]
    rintro ⟨hze, hrz⟩
    have hzb : z ∈ rectangleDualBoundary a w h := Finset.mem_filter.mpr ⟨hze, hz⟩
    exact hf0_base (rD.trans hrz (boundary_component _ _ _ (Or.inr ⟨hzb, hbase⟩)))
  have hS_diff : S f₁.1 ≠ S f₂.1 := by
    have h0 : S f₀.1 = true := by simp only [S, decide_eq_true_eq]; exact ⟨f₀.2, rD.refl _⟩
    have ho : S f_other.1 = false := by
      simp only [S, decide_eq_false_iff_not]
      rintro ⟨hz, hr⟩; exact hf0_other (by convert hr)
    have hmem : f₀ = f₁ ∧ f_other = f₂ ∨ f₀ = f₂ ∧ f_other = f₁ := by
      have h1 : f₀ ∈ ({f₁, f₂} : Finset _) := by rw [← hpair]; simp
      have h2 : f_other ∈ ({f₁, f₂} : Finset _) := by rw [← hpair]; simp
      have hne : f₀ ≠ f_other := fun h => hf0_other (h ▸ rD.refl _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h0, ho]
  let K : SimpleGraph (RectangleVertex a w h) :=
    { Adj := fun x y => ∃ b' : LatticeBond, b'.toSym2 = s(x.1, y.1) ∧
        S (b'.faceBase false) ≠ S (b'.faceBase true)
      symm := ⟨fun _ _ ⟨b', hb', hne⟩ => ⟨b', hb'.trans Sym2.eq_swap, hne⟩⟩
      loopless := ⟨fun x ⟨b', hb', _⟩ => by
        rcases Sym2.eq_iff.mp hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact b'.source_ne_target (h1.trans h2.symm)⟩ }
  have hK_coord : ∀ x y : RectangleVertex a w h, K.Adj x y ↔
      (y.1 = (x.1.1 + 1, x.1.2) ∧ S (x.1.1, x.1.2 - 1) ≠ S (x.1.1, x.1.2)) ∨
      (y.1 = (x.1.1 - 1, x.1.2) ∧ S (x.1.1 - 1, x.1.2 - 1) ≠ S (x.1.1 - 1, x.1.2)) ∨
      (y.1 = (x.1.1, x.1.2 + 1) ∧ S (x.1.1 - 1, x.1.2) ≠ S (x.1.1, x.1.2)) ∨
      (y.1 = (x.1.1, x.1.2 - 1) ∧ S (x.1.1 - 1, x.1.2 - 1) ≠ S (x.1.1, x.1.2 - 1)) := by
    intro x y; constructor
    · rintro ⟨⟨⟨px, py⟩, ax⟩, hb', hne⟩
      cases ax <;> simp only [LatticeBond.toSym2, LatticeBond.source, LatticeBond.target,
        LatticeBond.faceBase, Sym2.eq_iff] at hb' hne
      · rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [← h1, ← h2]; exact ⟨rfl, hne⟩
        · right; left; rw [← h1, ← h2]
          refine ⟨by ext <;> simp, ?_⟩
          simpa [show px + 1 - 1 = px by omega] using hne
      · rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; right; left; rw [← h1, ← h2]; exact ⟨rfl, hne⟩
        · right; right; right; rw [← h1, ← h2]
          refine ⟨by ext <;> simp, ?_⟩
          simpa [show py + 1 - 1 = py by omega] using hne
    · rintro (⟨hy, hne⟩ | ⟨hy, hne⟩ | ⟨hy, hne⟩ | ⟨hy, hne⟩)
      · exact ⟨⟨x.1, .horizontal⟩, by rw [hy]; rfl, hne⟩
      · exact ⟨⟨(x.1.1 - 1, x.1.2), .horizontal⟩,
          by rw [hy]; simp [LatticeBond.toSym2, LatticeBond.source, LatticeBond.target, Sym2.eq_swap], hne⟩
      · exact ⟨⟨x.1, .vertical⟩, by rw [hy]; rfl, hne⟩
      · exact ⟨⟨(x.1.1, x.1.2 - 1), .vertical⟩,
          by rw [hy]; simp [LatticeBond.toSym2, LatticeBond.source, LatticeBond.target, Sym2.eq_swap], hne⟩
  have hK_even : ∀ x : RectangleVertex a w h, Even (K.degree x) := by
    intro x
    let N : Finset LatticeVertex :=
      {(x.1.1 + 1, x.1.2), (x.1.1 - 1, x.1.2), (x.1.1, x.1.2 + 1), (x.1.1, x.1.2 - 1)}
    have hcard : K.degree x = (N.filter fun p => ∃ hp : p ∈ latticeRectangle a w h, K.Adj x ⟨p, hp⟩).card := by
      rw [SimpleGraph.degree]
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        simp only [SimpleGraph.mem_neighborFinset] at hy
        simp only [Finset.mem_filter, N, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, y.2, hy⟩
        rcases (hK_coord x y).mp hy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro p hp
        simp only [Finset.mem_filter] at hp
        rcases hp.2 with ⟨hp', hadj⟩
        exact ⟨⟨p, hp'⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
    have hd1 : (x.1.1 + 1, x.1.2) ∉ ({(x.1.1 - 1, x.1.2), (x.1.1, x.1.2 + 1), (x.1.1, x.1.2 - 1)} : Finset LatticeVertex) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have hd2 : (x.1.1 - 1, x.1.2) ∉ ({(x.1.1, x.1.2 + 1), (x.1.1, x.1.2 - 1)} : Finset LatticeVertex) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have hd3 : (x.1.1, x.1.2 + 1) ≠ (x.1.1, x.1.2 - 1) := by
      simp only [ne_eq, Prod.mk.injEq]; omega
    rw [hcard, show N = {(x.1.1 + 1, x.1.2), (x.1.1 - 1, x.1.2), (x.1.1, x.1.2 + 1), (x.1.1, x.1.2 - 1)} from rfl,
      card_filter_four_euler _ hd1 hd2 hd3]
    have hx := (mem_latticeRectangle a x.1 w h).mp x.2
    have hP1 : (∃ hp : (x.1.1 + 1, x.1.2) ∈ latticeRectangle a w h, K.Adj x ⟨_, hp⟩) ↔
        S (x.1.1, x.1.2 - 1) ≠ S (x.1.1, x.1.2) := by
      constructor
      · rintro ⟨_, hadj⟩
        rcases (hK_coord x _).mp hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        all_goals simp only [Prod.mk.injEq] at h; omega
      · intro hne
        have hlt : x.1.1 < a.1 + (w : ℤ) := by
          by_contra hge
          have ho1 : (x.1.1, x.1.2 - 1) ∉ rectangleDualInterior a w h := by
            simp only [rectangleDualInterior, Finset.mem_filter]; omega
          have ho2 : (x.1.1, x.1.2) ∉ rectangleDualInterior a w h := by
            simp only [rectangleDualInterior, Finset.mem_filter]; omega
          exact hne (by rw [hS_out _ ho1, hS_out _ ho2])
        have hp : (x.1.1 + 1, x.1.2) ∈ latticeRectangle a w h := by rw [mem_latticeRectangle]; dsimp; omega
        exact ⟨hp, (hK_coord x ⟨_, hp⟩).mpr (Or.inl ⟨rfl, hne⟩)⟩
    have hP2 : (∃ hp : (x.1.1 - 1, x.1.2) ∈ latticeRectangle a w h, K.Adj x ⟨_, hp⟩) ↔
        S (x.1.1 - 1, x.1.2 - 1) ≠ S (x.1.1 - 1, x.1.2) := by
      constructor
      · rintro ⟨_, hadj⟩
        rcases (hK_coord x _).mp hadj with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp only [Prod.mk.injEq] at h; omega
        · exact h
        all_goals simp only [Prod.mk.injEq] at h; omega
      · intro hne
        have hgt : a.1 < x.1.1 := by
          by_contra hle
          have ho1 : (x.1.1 - 1, x.1.2 - 1) ∉ rectangleDualInterior a w h := by
            simp only [rectangleDualInterior, Finset.mem_filter]; omega
          have ho2 : (x.1.1 - 1, x.1.2) ∉ rectangleDualInterior a w h := by
            simp only [rectangleDualInterior, Finset.mem_filter]; omega
          exact hne (by rw [hS_out _ ho1, hS_out _ ho2])
        have hp : (x.1.1 - 1, x.1.2) ∈ latticeRectangle a w h := by rw [mem_latticeRectangle]; dsimp; omega
        exact ⟨hp, (hK_coord x ⟨_, hp⟩).mpr (Or.inr (Or.inl ⟨rfl, hne⟩))⟩
    have hP3 : (∃ hp : (x.1.1, x.1.2 + 1) ∈ latticeRectangle a w h, K.Adj x ⟨_, hp⟩) ↔
        S (x.1.1 - 1, x.1.2) ≠ S (x.1.1, x.1.2) := by
      constructor
      · rintro ⟨_, hadj⟩
        rcases (hK_coord x _).mp hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · simp only [Prod.mk.injEq] at h; omega
        · simp only [Prod.mk.injEq] at h; omega
        · exact h
        · simp only [Prod.mk.injEq] at h; omega
      · intro hne
        have hlt : x.1.2 < a.2 + (h : ℤ) := by
          by_contra hge
          have ho1 : (x.1.1 - 1, x.1.2) ∉ rectangleDualInterior a w h := by
            simp only [rectangleDualInterior, Finset.mem_filter]; omega
          have ho2 : (x.1.1, x.1.2) ∉ rectangleDualInterior a w h := by
            simp only [rectangleDualInterior, Finset.mem_filter]; omega
          exact hne (by rw [hS_out _ ho1, hS_out _ ho2])
        have hp : (x.1.1, x.1.2 + 1) ∈ latticeRectangle a w h := by rw [mem_latticeRectangle]; dsimp; omega
        exact ⟨hp, (hK_coord x ⟨_, hp⟩).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hne⟩)))⟩
    have hP4 : (∃ hp : (x.1.1, x.1.2 - 1) ∈ latticeRectangle a w h, K.Adj x ⟨_, hp⟩) ↔
        S (x.1.1 - 1, x.1.2 - 1) ≠ S (x.1.1, x.1.2 - 1) := by
      constructor
      · rintro ⟨_, hadj⟩
        rcases (hK_coord x _).mp hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · simp only [Prod.mk.injEq] at h; omega
        · simp only [Prod.mk.injEq] at h; omega
        · simp only [Prod.mk.injEq] at h; omega
        · exact h
      · intro hne
        have hgt : a.2 < x.1.2 := by
          by_contra hle
          have ho1 : (x.1.1 - 1, x.1.2 - 1) ∉ rectangleDualInterior a w h := by
            simp only [rectangleDualInterior, Finset.mem_filter]; omega
          have ho2 : (x.1.1, x.1.2 - 1) ∉ rectangleDualInterior a w h := by
            simp only [rectangleDualInterior, Finset.mem_filter]; omega
          exact hne (by rw [hS_out _ ho1, hS_out _ ho2])
        have hp : (x.1.1, x.1.2 - 1) ∈ latticeRectangle a w h := by rw [mem_latticeRectangle]; dsimp; omega
        exact ⟨hp, (hK_coord x ⟨_, hp⟩).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hne⟩)))⟩
    simp only [hP1, hP2, hP3, hP4]
    have h4bool : ∀ b₁ b₂ b₃ b₄ : Bool,
        Even ((if b₄ ≠ b₁ then 1 else 0) + (if b₃ ≠ b₂ then 1 else 0) +
              (if b₂ ≠ b₁ then 1 else 0) + (if b₃ ≠ b₄ then 1 else 0)) := by
      intro b₁ b₂ b₃ b₄; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
    exact h4bool _ _ _ _
  have hKuv : K.Adj u v := by
    refine ⟨rectanglePrimalEdgeBond a w h e, ?_, ?_⟩
    · rw [rectanglePrimalEdgeBond_toSym2_public, huv]; rfl
    · change S ((rectanglePrimalEdgeBond a w h de.primalEdge).faceBase false) ≠
        S ((rectanglePrimalEdgeBond a w h de.primalEdge).faceBase true)
      rw [← rectangleDualEdgeSource_faceBase a w h de, ← rectangleDualEdgeTarget_faceBase a w h de]
      exact hS_diff
  let K' : SimpleGraph (RectangleVertex a w h) :=
    { Adj := fun x y => K.Adj x y ∧ s(x, y) ≠ s(u, v)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => K.loopless.irrefl _ h1⟩ }
  have hK'_sub : K' ≤ openGraph (rectangleGraph a w h) A := by
    intro x y ⟨⟨b', hb', hne⟩, hne_uv⟩
    have hb_mem : b'.source ∈ latticeRectangle a w h ∧ b'.target ∈ latticeRectangle a w h := by
      rcases Sym2.eq_iff.mp hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ x.2, h2 ▸ y.2⟩
      · exact ⟨h1 ▸ y.2, h2 ▸ x.2⟩
    let pe : rectanglePrimalEdgeCarrier a w h := rectanglePrimalBondToEdge a w h ⟨b', hb_mem⟩
    have hpe_eq : pe.1 = s(x, y) := by
      apply Sym2.map.injective Subtype.val_injective
      simpa [pe, rectanglePrimalBondToEdge, LatticeBond.toSym2] using hb'
    have hpe_in : pe ∈ insert e A := by
      by_contra hnot
      let de' := rectanglePrimalDualEdgeEquiv a w h pe
      have hde'_D : rectangleDualGraphEdgeEquiv a w h de' ∈ D :=
        (mem_rectangleDualConfiguration a w h (insert e A) de').mpr hnot
      have hadjD : (openGraph (rectangleDualGraph a w h) D).Adj
          (rectangleDualEdgeSource a w h de') (rectangleDualEdgeTarget a w h de') := by
        rw [openGraph_adj, openEdges]
        exact ⟨rectangleDualGraphEdgeEquiv a w h de', hde'_D, rfl⟩
      have hcomp : rD.r (rectangleDualEdgeSource a w h de') (rectangleDualEdgeTarget a w h de') :=
        actualConnected_component _ _ _ (actualConnected_of_adj _ _ hadjD)
      have hpb : rectanglePrimalEdgeBond a w h pe = b' :=
        congrArg Subtype.val ((rectanglePrimalEdgeBondEquiv a w h).right_inv ⟨b', hb_mem⟩)
      have hs1 : (rectangleDualEdgeSource a w h de').1 = b'.faceBase false := by
        rw [rectangleDualEdgeSource_faceBase]; change (rectanglePrimalEdgeBond a w h pe).faceBase false = _; rw [hpb]
      have ht1 : (rectangleDualEdgeTarget a w h de').1 = b'.faceBase true := by
        rw [rectangleDualEdgeTarget_faceBase]; change (rectanglePrimalEdgeBond a w h pe).faceBase true = _; rw [hpb]
      apply hne
      simp only [S, ← hs1, ← ht1]
      congr 1; apply propext
      constructor
      · rintro ⟨_, hr⟩; exact ⟨(rectangleDualEdgeTarget a w h de').2, rD.trans hr hcomp⟩
      · rintro ⟨_, hr⟩; exact ⟨(rectangleDualEdgeSource a w h de').2, rD.trans hr (rD.symm hcomp)⟩
    have hpe_A : pe ∈ A := (Finset.mem_insert.mp hpe_in).resolve_left (fun h => hne_uv (by rw [← hpe_eq, h, huv]))
    rw [openGraph_adj, openEdges]
    exact ⟨pe, hpe_A, hpe_eq⟩
  have huv_ne : u ≠ v := K.ne_of_adj hKuv
  have hdeg_u : K'.degree u + 1 = K.degree u := by
    have hnbr : K'.neighborFinset u = (K.neighborFinset u).erase v := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, K']
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun hy => h2 (by rw [hy]), h1⟩
      · rintro ⟨hy, h1⟩; refine ⟨h1, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hy rfl
        · exact huv_ne rfl
    rw [SimpleGraph.degree, SimpleGraph.degree, hnbr,
      Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset K u v).mpr hKuv)]
  have hdeg_other : ∀ x, x ≠ u → x ≠ v → K'.degree x = K.degree x := by
    intro x hxu hxv
    have hnbr : K'.neighborFinset x = K.neighborFinset x := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, K', and_iff_left_iff_imp]
      intro _ h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hxu rfl
      · exact hxv rfl
    rw [SimpleGraph.degree, SimpleGraph.degree, hnbr]
  have hodd_u : Odd (∑ x ∈ ({u} : Finset _), K'.degree x) := by
    rw [Finset.sum_singleton]
    obtain ⟨m, hm⟩ := hK_even u
    have hpos : 0 < K.degree u := by omega
    refine ⟨m - 1, by omega⟩
  have heven_out : ∀ x, x ∉ ({u} : Finset _) ∪ {v} → Even (K'.degree x) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [hdeg_other x hx.1 hx.2]; exact hK_even x
  obtain ⟨u', hu', v', hv', hreach⟩ := exists_reachable_between_of_odd_degree_sum K' {u} {v}
    (Finset.disjoint_singleton.mpr huv_ne) heven_out hodd_u
  simp only [Finset.mem_singleton] at hu' hv'
  subst u'; subst v'
  exact hreach.mono hK'_sub

private def walkBondParity {a : LatticeVertex} {w h : ℕ} {A : Configuration (rectangleGraph a w h)} :
    ∀ {x y : RectangleVertex a w h}, (openGraph (rectangleGraph a w h) A).Walk x y → LatticeBond → ZMod 2
  | _, _, .nil, _ => 0
  | x, _, .cons (v := y) _ q, b => (if b.toSym2 = s(x.1, y.1) then 1 else 0) + walkBondParity q b

private lemma walkBondParity_zero_of_not_mem {a : LatticeVertex} {w h : ℕ}
    {A : Configuration (rectangleGraph a w h)} {x y : RectangleVertex a w h}
    (p : (openGraph (rectangleGraph a w h) A).Walk x y) (b : LatticeBond)
    (hnot : ∀ e' ∈ A, rectanglePrimalEdgeBond a w h e' ≠ b) :
    walkBondParity p b = 0 := by
  induction p with
  | nil => rfl
  | @cons x y z hxy q ih =>
    simp only [walkBondParity, ih, add_zero]
    rw [ite_eq_right_iff]; intro hsym
    rw [openGraph_adj, openEdges] at hxy
    rcases hxy with ⟨e', he'A, he's⟩
    apply absurd _ (hnot e' he'A)
    apply LatticeBond.toSym2_injective
    rw [rectanglePrimalEdgeBond_toSym2_public]
    simpa [he's] using hsym.symm

private lemma bond_div (b : LatticeBond) (z : LatticeVertex) :
    (if ⟨z, .horizontal⟩ = b then (1 : ZMod 2) else 0) +
    (if ⟨(z.1 - 1, z.2), .horizontal⟩ = b then (1 : ZMod 2) else 0) +
    (if ⟨z, .vertical⟩ = b then (1 : ZMod 2) else 0) +
    (if ⟨(z.1, z.2 - 1), .vertical⟩ = b then (1 : ZMod 2) else 0) =
    (if z = b.source then 1 else 0) + (if z = b.target then 1 else 0) := by
  rcases b with ⟨⟨bx, by_⟩, ax⟩; rcases z with ⟨zx, zy⟩
  cases ax <;> simp only [LatticeBond.mk.injEq, Prod.mk.injEq, LatticeBond.source, LatticeBond.target,
    reduceCtorEq, and_false, and_true, ↓reduceIte, add_zero, zero_add]
  · by_cases hy : zy = by_
    · by_cases hx1 : zx = bx
      · simp [hx1, hy]
      · by_cases hx2 : zx = bx + 1
        · simp [hx2, hy]
        · have h1 : ¬(zx = bx ∧ zy = by_) := by omega
          have h2 : ¬(zx - 1 = bx ∧ zy = by_) := by omega
          have h3 : ¬(zx = bx + 1 ∧ zy = by_) := by omega
          simp [h1, h2, h3]
    · simp [hy]
  · by_cases hx : zx = bx
    · by_cases hy1 : zy = by_
      · simp [hx, hy1]
      · by_cases hy2 : zy = by_ + 1
        · simp [hx, hy2]
        · have h1 : ¬(zx = bx ∧ zy = by_) := by omega
          have h2 : ¬(zx = bx ∧ zy - 1 = by_) := by omega
          have h3 : ¬(zx = bx ∧ zy = by_ + 1) := by omega
          simp [h1, h2, h3]
    · simp [hx]

private lemma walkBondParity_div {a : LatticeVertex} {w h : ℕ}
    {A : Configuration (rectangleGraph a w h)} {x y : RectangleVertex a w h}
    (p : (openGraph (rectangleGraph a w h) A).Walk x y) (z : LatticeVertex) :
    walkBondParity p ⟨z, .horizontal⟩ + walkBondParity p ⟨(z.1 - 1, z.2), .horizontal⟩ +
    walkBondParity p ⟨z, .vertical⟩ + walkBondParity p ⟨(z.1, z.2 - 1), .vertical⟩ =
    (if z = x.1 then 1 else 0) + (if z = y.1 then 1 else 0) := by
  induction p with
  | nil => simp [walkBondParity, CharTwo.add_self_eq_zero]
  | @cons x y' z' hxy q ih =>
    have hadj : squareLattice.Adj x.1 y'.1 :=
      (rectangleGraph_adj_iff a w h x y').mp (openGraph_le _ _ hxy)
    obtain ⟨b, hb⟩ := LatticeBond.exists_of_adj hadj
    have heq_b : ∀ b' : LatticeBond, (b'.toSym2 = s(x.1, y'.1)) ↔ b' = b := fun b' =>
      ⟨fun h => LatticeBond.toSym2_injective (h.trans hb.symm), fun h => h ▸ hb⟩
    have hstep := bond_div b z
    have hends : (if z = b.source then (1 : ZMod 2) else 0) + (if z = b.target then 1 else 0) =
        (if z = x.1 then 1 else 0) + (if z = y'.1 then 1 else 0) := by
      rcases Sym2.eq_iff.mp hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    simp only [walkBondParity, heq_b]
    calc _ = ((if ⟨z, .horizontal⟩ = b then (1 : ZMod 2) else 0) +
              (if ⟨(z.1 - 1, z.2), .horizontal⟩ = b then 1 else 0) +
              (if ⟨z, .vertical⟩ = b then 1 else 0) +
              (if ⟨(z.1, z.2 - 1), .vertical⟩ = b then 1 else 0)) +
             (walkBondParity q ⟨z, .horizontal⟩ + walkBondParity q ⟨(z.1 - 1, z.2), .horizontal⟩ +
              walkBondParity q ⟨z, .vertical⟩ + walkBondParity q ⟨(z.1, z.2 - 1), .vertical⟩) := by ring
      _ = ((if z = x.1 then 1 else 0) + (if z = y'.1 then 1 else 0)) +
          ((if z = y'.1 then 1 else 0) + (if z = z'.1 then 1 else 0)) := by rw [hstep, hends, ih]
      _ = (if z = x.1 then 1 else 0) + (if z = z'.1 then 1 else 0) := by
          have hself : (if z = y'.1 then (1 : ZMod 2) else 0) + (if z = y'.1 then 1 else 0) = 0 :=
            CharTwo.add_self_eq_zero _
          linear_combination hself

private lemma sum_Icc_telescope_zmod2 (f : ℤ → ZMod 2) (l r : ℤ) (hlr : l ≤ r) :
    ∑ k ∈ Finset.Icc l r, (f k + f (k - 1)) = f r + f (l - 1) := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.Icc l (l + (n : ℤ)), (f k + f (k - 1)) = f (l + n) + f (l - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc l (l + ((n + 1 : ℕ) : ℤ)) =
          insert (l + ((n + 1 : ℕ) : ℤ)) (Finset.Icc l (l + (n : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : l + ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc l (l + (n : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnm, ih, show l + ((n + 1 : ℕ) : ℤ) - 1 = l + (n : ℤ) by push_cast; ring]
      have hself : f (l + (n : ℤ)) + f (l + (n : ℤ)) = 0 := CharTwo.add_self_eq_zero _
      linear_combination hself
  have hr : r = l + ((r - l).toNat : ℤ) := by omega
  rw [hr]; exact h (r - l).toNat

private lemma primal_conn_implies_dual_disconnect {a : LatticeVertex} {w h : ℕ}
    (A : Configuration (rectangleGraph a w h)) (e : rectanglePrimalEdgeCarrier a w h) (he : e ∉ A)
    {u v : RectangleVertex a w h} (huv : e.1 = s(u, v))
    (hconn : ActualConnected (rectangleGraph a w h) A u v) :
    ¬ (componentSetoid (rectangleDualGraph a w h) (rectangleDualBoundaryCondition a w h)
      (rectangleDualConfiguration a w h (insert e A))).r
      (rectangleDualEdgeSource a w h (rectanglePrimalDualEdgeEquiv a w h e))
      (rectangleDualEdgeTarget a w h (rectanglePrimalDualEdgeEquiv a w h e)) := by
  obtain ⟨p⟩ := hconn
  let b := rectanglePrimalEdgeBond a w h e
  let cyc : LatticeBond → ZMod 2 := fun b' => walkBondParity p b' + (if b' = b then 1 else 0)
  have hcyc_zero : ∀ b' : LatticeBond,
      (∀ e' ∈ insert e A, rectanglePrimalEdgeBond a w h e' ≠ b') → cyc b' = 0 := by
    intro b' hnot
    have h1 := walkBondParity_zero_of_not_mem p b' (fun e' he' => hnot e' (Finset.mem_insert_of_mem he'))
    have h2 : b' ≠ b := (hnot e (Finset.mem_insert_self e A)).symm
    simp [cyc, h1, h2]
  have hcyc_out : ∀ b' : LatticeBond,
      (b'.source ∉ latticeRectangle a w h ∨ b'.target ∉ latticeRectangle a w h) → cyc b' = 0 := by
    intro b' hout
    refine hcyc_zero b' fun e' _ heq => ?_
    have hm := rectanglePrimalEdgeBond_endpoints_mem_public a w h e'
    rw [heq] at hm; rcases hout with h1 | h2 <;> [exact h1 hm.1; exact h2 hm.2]
  have hcyc_b : cyc b = 1 := by
    have h1 := walkBondParity_zero_of_not_mem p b fun e' he'A heq => by
      have : e' = e := (rectanglePrimalEdgeBondEquiv a w h).injective (Subtype.ext heq)
      exact he (this ▸ he'A)
    simp [cyc, h1]
  have hcyc_div : ∀ z : LatticeVertex,
      cyc ⟨z, .horizontal⟩ + cyc ⟨(z.1 - 1, z.2), .horizontal⟩ +
      cyc ⟨z, .vertical⟩ + cyc ⟨(z.1, z.2 - 1), .vertical⟩ = 0 := by
    intro z
    have h1 := walkBondParity_div p z
    have h2 := bond_div b z
    have hb_sym : b.toSym2 = s(u.1, v.1) := by
      rw [show b = rectanglePrimalEdgeBond a w h e from rfl, rectanglePrimalEdgeBond_toSym2_public, huv]; rfl
    have hends : (if z = b.source then (1 : ZMod 2) else 0) + (if z = b.target then 1 else 0) =
        (if z = u.1 then 1 else 0) + (if z = v.1 then 1 else 0) := by
      rcases Sym2.eq_iff.mp hb_sym with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1', h2']
      · rw [h1', h2', add_comm]
    simp only [cyc]
    have hsum : (walkBondParity p ⟨z, .horizontal⟩ + walkBondParity p ⟨(z.1 - 1, z.2), .horizontal⟩ +
        walkBondParity p ⟨z, .vertical⟩ + walkBondParity p ⟨(z.1, z.2 - 1), .vertical⟩) +
        ((if ⟨z, .horizontal⟩ = b then (1 : ZMod 2) else 0) +
         (if ⟨(z.1 - 1, z.2), .horizontal⟩ = b then 1 else 0) +
         (if ⟨z, .vertical⟩ = b then 1 else 0) +
         (if ⟨(z.1, z.2 - 1), .vertical⟩ = b then 1 else 0)) = 0 := by
      rw [h1, h2, hends, CharTwo.add_self_eq_zero]
    linear_combination hsum
  let inside : LatticeVertex → ZMod 2 := fun f =>
    ∑ y' ∈ Finset.Ioc f.2 (a.2 + (h : ℤ)), cyc ⟨(f.1, y'), .horizontal⟩
  have hinside_edge : ∀ b' : LatticeBond,
      inside (b'.faceBase false) + inside (b'.faceBase true) = cyc b' := by
    rintro ⟨⟨x, y⟩, ax⟩
    cases ax
    · simp only [LatticeBond.faceBase, inside]
      by_cases hy : y ≤ a.2 + (h : ℤ)
      · have hIoc : Finset.Ioc (y - 1) (a.2 + (h : ℤ)) = insert y (Finset.Ioc y (a.2 + (h : ℤ))) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp)]
        have hself : (∑ y' ∈ Finset.Ioc y (a.2 + (h : ℤ)), cyc ⟨(x, y'), .horizontal⟩) +
            (∑ y' ∈ Finset.Ioc y (a.2 + (h : ℤ)), cyc ⟨(x, y'), .horizontal⟩) = 0 :=
          CharTwo.add_self_eq_zero _
        linear_combination hself
      · have he1 : Finset.Ioc (y - 1) (a.2 + (h : ℤ)) = ∅ := Finset.Ioc_eq_empty (by omega)
        have he2 : Finset.Ioc y (a.2 + (h : ℤ)) = ∅ := Finset.Ioc_eq_empty (by omega)
        have hz : cyc ⟨(x, y), .horizontal⟩ = 0 := hcyc_out _ (Or.inl (by simp [LatticeBond.source, mem_latticeRectangle]; omega))
        simp [he1, he2, hz]
    · simp only [LatticeBond.faceBase, inside]
      by_cases hy : y + 1 ≤ a.2 + (h : ℤ)
      · have hIeq : Finset.Ioc y (a.2 + (h : ℤ)) = Finset.Icc (y + 1) (a.2 + (h : ℤ)) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        have hsum0 : ∑ y' ∈ Finset.Icc (y + 1) (a.2 + (h : ℤ)),
            (cyc ⟨(x, y'), .horizontal⟩ + cyc ⟨(x - 1, y'), .horizontal⟩ +
             cyc ⟨(x, y'), .vertical⟩ + cyc ⟨(x, y' - 1), .vertical⟩) = 0 := by
          simp [hcyc_div]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum0
        have htele : ∑ y' ∈ Finset.Icc (y + 1) (a.2 + (h : ℤ)),
            (cyc ⟨(x, y'), .vertical⟩ + cyc ⟨(x, y' - 1), .vertical⟩) =
            cyc ⟨(x, a.2 + (h : ℤ)), .vertical⟩ + cyc ⟨(x, y), .vertical⟩ := by
          simpa using sum_Icc_telescope_zmod2 (fun k => cyc ⟨(x, k), .vertical⟩) (y + 1) (a.2 + (h : ℤ)) hy
        rw [Finset.sum_add_distrib] at htele
        have htop0 : cyc ⟨(x, a.2 + (h : ℤ)), .vertical⟩ = 0 :=
          hcyc_out _ (Or.inr (by simp [LatticeBond.target, mem_latticeRectangle]))
        rw [hIeq]
        have hadd := congrArg (· + cyc ⟨(x, y), .vertical⟩) hsum0
        have hself : cyc ⟨(x, y), .vertical⟩ + cyc ⟨(x, y), .vertical⟩ = 0 := CharTwo.add_self_eq_zero _
        have hsum0' : (∑ y' ∈ Finset.Icc (y + 1) (a.2 + (h : ℤ)), cyc ⟨(x, y'), .horizontal⟩) +
            (∑ y' ∈ Finset.Icc (y + 1) (a.2 + (h : ℤ)), cyc ⟨(x - 1, y'), .horizontal⟩) +
            cyc ⟨(x, y), .vertical⟩ = 0 := by
          rw [htop0, zero_add] at htele
          linear_combination hsum0 - htele
        linear_combination hsum0' - hself
      · have he1 : Finset.Ioc y (a.2 + (h : ℤ)) = ∅ := Finset.Ioc_eq_empty (by omega)
        have hz : cyc ⟨(x, y), .vertical⟩ = 0 :=
          hcyc_out _ (Or.inr (by simp [LatticeBond.target, mem_latticeRectangle]; omega))
        simp [he1, hz]
  have hinside_bd : ∀ f ∈ rectangleDualBoundary a w h, inside f = 0 := by
    intro f hf
    have hfE := (mem_latticeRectangle _ _ _ _).mp (Finset.mem_filter.mp hf).1
    have hfNotI := (Finset.mem_filter.mp hf).2
    simp only [rectangleDualInterior, Finset.mem_filter, (Finset.mem_filter.mp hf).1, true_and] at hfNotI
    by_cases hyt : a.2 + (h : ℤ) ≤ f.2
    · simp [inside, Finset.Ioc_eq_empty (by omega : ¬ f.2 < a.2 + (h : ℤ))]
    · by_cases hx : f.1 < a.1 ∨ a.1 + (w : ℤ) ≤ f.1
      · simp only [inside]
        refine Finset.sum_eq_zero fun y' _ => hcyc_out _ ?_
        rcases hx with h1 | h2
        · left; simp [LatticeBond.source, mem_latticeRectangle]; omega
        · right; simp [LatticeBond.target, mem_latticeRectangle]; omega
      · have hyb : f.2 = a.2 - 1 := by omega
        have hxb : a.1 ≤ f.1 ∧ f.1 < a.1 + (w : ℤ) := by omega
        have hsum0 : ∑ x' ∈ Finset.Icc a.1 f.1, ∑ y' ∈ Finset.Icc a.2 (a.2 + (h : ℤ)),
            (cyc ⟨(x', y'), .horizontal⟩ + cyc ⟨(x' - 1, y'), .horizontal⟩ +
             cyc ⟨(x', y'), .vertical⟩ + cyc ⟨(x', y' - 1), .vertical⟩) = 0 := by
          simp [hcyc_div]
        have hV0 : ∀ x' ∈ Finset.Icc a.1 f.1,
            ∑ y' ∈ Finset.Icc a.2 (a.2 + (h : ℤ)),
              (cyc ⟨(x', y'), .vertical⟩ + cyc ⟨(x', y' - 1), .vertical⟩) = 0 := by
          intro x' _
          rw [sum_Icc_telescope_zmod2 (fun k => cyc ⟨(x', k), .vertical⟩) a.2 (a.2 + (h : ℤ)) (by omega)]
          have ht : cyc ⟨(x', a.2 + (h : ℤ)), .vertical⟩ = 0 :=
            hcyc_out _ (Or.inr (by simp [LatticeBond.target, mem_latticeRectangle]))
          have hb : cyc ⟨(x', a.2 - 1), .vertical⟩ = 0 :=
            hcyc_out _ (Or.inl (by simp [LatticeBond.source, mem_latticeRectangle]))
          rw [ht, hb, add_zero]
        have hH : ∀ y' ∈ Finset.Icc a.2 (a.2 + (h : ℤ)),
            ∑ x' ∈ Finset.Icc a.1 f.1,
              (cyc ⟨(x', y'), .horizontal⟩ + cyc ⟨(x' - 1, y'), .horizontal⟩) =
              cyc ⟨(f.1, y'), .horizontal⟩ := by
          intro y' _
          rw [sum_Icc_telescope_zmod2 (fun k => cyc ⟨(k, y'), .horizontal⟩) a.1 f.1 hxb.1]
          have hl : cyc ⟨(a.1 - 1, y'), .horizontal⟩ = 0 :=
            hcyc_out _ (Or.inl (by simp [LatticeBond.source, mem_latticeRectangle]))
          rw [hl, add_zero]
        have hbox : ∑ y' ∈ Finset.Icc a.2 (a.2 + (h : ℤ)), cyc ⟨(f.1, y'), .horizontal⟩ = 0 := by
          calc _ = ∑ y' ∈ Finset.Icc a.2 (a.2 + (h : ℤ)),
                     ∑ x' ∈ Finset.Icc a.1 f.1,
                       (cyc ⟨(x', y'), .horizontal⟩ + cyc ⟨(x' - 1, y'), .horizontal⟩) :=
                   (Finset.sum_congr rfl hH).symm
            _ = ∑ x' ∈ Finset.Icc a.1 f.1,
                  ∑ y' ∈ Finset.Icc a.2 (a.2 + (h : ℤ)),
                    (cyc ⟨(x', y'), .horizontal⟩ + cyc ⟨(x' - 1, y'), .horizontal⟩) := Finset.sum_comm
            _ = ∑ x' ∈ Finset.Icc a.1 f.1,
                  (∑ y' ∈ Finset.Icc a.2 (a.2 + (h : ℤ)),
                    (cyc ⟨(x', y'), .horizontal⟩ + cyc ⟨(x' - 1, y'), .horizontal⟩) +
                   ∑ y' ∈ Finset.Icc a.2 (a.2 + (h : ℤ)),
                    (cyc ⟨(x', y'), .vertical⟩ + cyc ⟨(x', y' - 1), .vertical⟩)) :=
                  Finset.sum_congr rfl fun x' hx' => by rw [hV0 x' hx', add_zero]
            _ = 0 := by
                  simpa only [← Finset.sum_add_distrib, add_assoc] using hsum0
        have hIeq : Finset.Ioc f.2 (a.2 + (h : ℤ)) = Finset.Icc a.2 (a.2 + (h : ℤ)) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        simpa only [inside, hIeq] using hbox
  let R : Setoid (RectangleDualVertex a w h) := Setoid.ker (fun f => inside f.1)
  have hle : componentSetoid (rectangleDualGraph a w h) (rectangleDualBoundaryCondition a w h)
      (rectangleDualConfiguration a w h (insert e A)) ≤ R := by
    refine componentSetoid_le _ _ _ R ?_ ?_
    · intro x y hxy
      obtain ⟨q⟩ := hxy
      induction q with
      | nil => exact rfl
      | @cons x y' z' hxy' _ ih =>
        refine Eq.trans ?_ ih
        rw [dual_adj_iff_primal_euler (insert e (A : Finset (rectanglePrimalEdgeCarrier a w h)))] at hxy'
        rcases hxy' with ⟨d, hd, hb, hnot⟩
        have hcz : cyc (primalBondOfDual d) = 0 := by
          refine hcyc_zero _ fun e' he' heq => hnot ?_
          have : rectanglePrimalBondToEdge a w h ⟨primalBondOfDual d, hb⟩ = e' := by
            have h1 : (⟨primalBondOfDual d, hb⟩ : RectanglePrimalBond a w h) =
                rectanglePrimalEdgeBondEquiv a w h e' := Subtype.ext heq.symm
            rw [h1]; exact (rectanglePrimalEdgeBondEquiv a w h).left_inv e'
          rwa [this]
        have hstep := hinside_edge (primalBondOfDual d)
        rw [hcz] at hstep
        have hd_ends : s(d.source, d.target) = s((primalBondOfDual d).faceBase false,
            (primalBondOfDual d).faceBase true) := by
          rw [← dualBondOfPrimal_source, ← dualBondOfPrimal_target, dualBondOfPrimal_primalBondOfDual]
        have hsym : s(x.1, y'.1) = s((primalBondOfDual d).faceBase false,
            (primalBondOfDual d).faceBase true) := hd.symm.trans hd_ends
        have heq_in : inside ((primalBondOfDual d).faceBase false) =
            inside ((primalBondOfDual d).faceBase true) := by
          have := congrArg (· + inside ((primalBondOfDual d).faceBase true)) hstep
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only; rw [h1, h2]; exact heq_in
        · dsimp only; rw [h1, h2]; exact heq_in.symm
    · rintro x y (rfl | ⟨hx, hy⟩)
      · rfl
      · change inside x.1 = inside y.1; rw [hinside_bd _ hx, hinside_bd _ hy]
  intro hr
  have heq : inside (rectangleDualEdgeSource a w h (rectanglePrimalDualEdgeEquiv a w h e)).1 =
      inside (rectangleDualEdgeTarget a w h (rectanglePrimalDualEdgeEquiv a w h e)).1 := hle hr
  rw [rectangleDualEdgeSource_faceBase, rectangleDualEdgeTarget_faceBase] at heq
  have hsum := hinside_edge b
  change inside (b.faceBase false) = inside (b.faceBase true) at heq
  rw [heq, CharTwo.add_self_eq_zero] at hsum
  rw [hcyc_b] at hsum
  exact zero_ne_one hsum

/-! ### Main Euler theorem by induction on `A` -/

theorem rectangleEuler_additive_card_config (a : LatticeVertex) (w h : ℕ)
    (A : Configuration (rectangleGraph a w h)) :
    componentCount (rectangleDualGraph a w h)
        (rectangleDualBoundaryCondition a w h)
        (rectangleDualConfiguration a w h (rectangleCarrierOfConfiguration a w h A)) +
        (w + 1) * (h + 1) =
      A.card + componentCount (rectangleGraph a w h)
        (BoundaryCondition.free (∅ : Set (RectangleVertex a w h))) A + 1 := by
  have hmain : ∀ B : Finset (rectanglePrimalEdgeCarrier a w h),
      componentCount (rectangleDualGraph a w h) (rectangleDualBoundaryCondition a w h)
        (rectangleDualConfiguration a w h B) + (w + 1) * (h + 1) =
      B.card + componentCount (rectangleGraph a w h) (BoundaryCondition.free ∅) B + 1 := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      rw [dual_empty_componentCount, Finset.card_empty, zero_add, componentCount_free_empty,
        Nat.card_eq_fintype_card, card_rectangleVertex]
      ring
    | @insert e B he ih =>
      let b := rectanglePrimalEdgeBond a w h e
      have hbm := rectanglePrimalEdgeBond_endpoints_mem_public a w h e
      let u : RectangleVertex a w h := ⟨b.source, hbm.1⟩
      let v : RectangleVertex a w h := ⟨b.target, hbm.2⟩
      have huv : e.1 = s(u, v) := by
        apply Sym2.map.injective Subtype.val_injective
        simpa [u, v, b, LatticeBond.toSym2] using (rectanglePrimalEdgeBond_toSym2_public a w h e).symm
      let de := rectanglePrimalDualEdgeEquiv a w h e
      let ge := rectangleDualGraphEdgeEquiv a w h de
      have hge_eq : ge.1 = s(rectangleDualEdgeSource a w h de, rectangleDualEdgeTarget a w h de) := rfl
      have hD_ins : rectangleDualConfiguration a w h B =
          insert ge (rectangleDualConfiguration a w h (insert e B)) := by
        ext g
        obtain ⟨d, rfl⟩ := (rectangleDualGraphEdgeEquiv a w h).surjective g
        rw [mem_rectangleDualConfiguration, Finset.mem_insert, mem_rectangleDualConfiguration,
          Finset.mem_insert, (rectangleDualGraphEdgeEquiv a w h).injective.eq_iff]
        constructor
        · intro hnot; by_cases hde : d = de
          · exact Or.inl hde
          · exact Or.inr (by rintro (heq | hB); exact hde ((rectanglePrimalDualEdgeEquiv a w h).symm.injective heq); exact hnot hB)
        · rintro (rfl | hnot)
          · exact he
          · exact fun h => hnot (Or.inr h)
      have hP := componentCount_insert (rectangleGraph a w h) (BoundaryCondition.free ∅) B e huv
      have hD := componentCount_insert (rectangleDualGraph a w h)
        (rectangleDualBoundaryCondition a w h) (rectangleDualConfiguration a w h (insert e B)) ge hge_eq
      rw [← hD_ins] at hD
      rw [Finset.card_insert_of_notMem he]
      by_cases hconn : ActualConnected (rectangleGraph a w h) B u v
      · have hdis := primal_conn_implies_dual_disconnect B e he huv hconn
        have hP' : (componentSetoid (rectangleGraph a w h) (BoundaryCondition.free ∅) B).r u v := by
          rw [componentSetoid_free]; exact hconn
        rw [ite_eq_left_iff.mpr (fun hn => absurd hP' hn)] at hP
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hdis)] at hD
        omega
      · have hDconn : (componentSetoid (rectangleDualGraph a w h)
            (rectangleDualBoundaryCondition a w h)
            (rectangleDualConfiguration a w h (insert e B))).r
            (rectangleDualEdgeSource a w h de) (rectangleDualEdgeTarget a w h de) := by
          by_contra hdis
          exact hconn (dual_disconnect_implies_primal_conn B e he huv hdis)
        have hP' : ¬ (componentSetoid (rectangleGraph a w h) (BoundaryCondition.free ∅) B).r u v := by
          rw [componentSetoid_free]; exact hconn
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hP')] at hP
        rw [ite_eq_left_iff.mpr (fun hn => absurd hDconn hn)] at hD
        omega
  exact hmain A

end
end PottsDiscontinuity.FK

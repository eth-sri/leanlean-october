module

public import PottsDiscontinuity.Duality.FiniteGraphBoundaryParity
public import PottsDiscontinuity.Duality.RectangleDualConfiguration
public import PottsDiscontinuity.Duality.RectangleEvents

/-! Direct discrete parity proof that the absence of a primal horizontal crossing
forces a complementary dual bottom-to-top crossing. -/

@[expose] public section

namespace PottsDiscontinuity.FK

open PottsDiscontinuity.FK.Medial
open scoped BigOperators Classical

noncomputable section

private lemma mem_dualExpanded_iff {a : LatticeVertex} {w h : ℕ} {z : LatticeVertex} :
    z ∈ rectangleDualExpanded a w h ↔
      a.1 - 1 ≤ z.1 ∧ z.1 ≤ a.1 + (w : ℤ) ∧ a.2 - 1 ≤ z.2 ∧ z.2 ≤ a.2 + (h : ℤ) := by
  rw [rectangleDualExpanded, mem_latticeRectangle]; constructor <;> intro hz <;> omega

def rectangleDualBottomPortVertex (a : LatticeVertex) (w h : ℕ) (i : ℕ) :
    RectangleDualVertex a w h :=
  ⟨(a.1 + ((min i w : ℕ) : ℤ), a.2 - 1), by
    have hmin : min i w ≤ w := Nat.min_le_right i w
    rw [mem_dualExpanded_iff]; dsimp; omega⟩

def rectangleDualTopPortVertex (a : LatticeVertex) (w h : ℕ) (i : ℕ) :
    RectangleDualVertex a w h :=
  ⟨(a.1 + ((min i w : ℕ) : ℤ), a.2 + (h : ℤ)), by
    have hmin : min i w ≤ w := Nat.min_le_right i w
    rw [mem_dualExpanded_iff]; dsimp; omega⟩

def rectangleDualBottomPorts (a : LatticeVertex) (w h : ℕ) :
    Finset (RectangleDualVertex a w h) :=
  (Finset.range w).image (rectangleDualBottomPortVertex a w h)

def rectangleDualTopPorts (a : LatticeVertex) (w h : ℕ) :
    Finset (RectangleDualVertex a w h) :=
  (Finset.range w).image (rectangleDualTopPortVertex a w h)

private lemma dual_adj_iff_primal {a : LatticeVertex} {w h : ℕ}
    (A : Configuration (rectangleGraph a w h)) (u v : RectangleDualVertex a w h) :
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

private def cutGraph (a : LatticeVertex) (w h : ℕ) (σ : LatticeVertex → Bool) :
    SimpleGraph (RectangleDualVertex a w h) where
  Adj u v := ∃ d : LatticeBond, d.toSym2 = s(u.1, v.1) ∧
    (primalBondOfDual d).source ∈ latticeRectangle a w h ∧
    (primalBondOfDual d).target ∈ latticeRectangle a w h ∧
    σ (primalBondOfDual d).source ≠ σ (primalBondOfDual d).target
  symm := ⟨fun _ _ ⟨d, hd, h1, h2, h3⟩ => ⟨d, hd.trans Sym2.eq_swap, h1, h2, h3⟩⟩
  loopless := ⟨fun u ⟨d, hd, _⟩ => by
    rcases Sym2.eq_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact d.source_ne_target (h1.trans h2.symm)
    · exact d.source_ne_target (h1.trans h2.symm)⟩

private lemma cutGraph_adj_coord {a : LatticeVertex} {w h : ℕ} {σ : LatticeVertex → Bool}
    (u v : RectangleDualVertex a w h) :
    (cutGraph a w h σ).Adj u v ↔
      (v.1 = (u.1.1, u.1.2 - 1) ∧ a.1 ≤ u.1.1 ∧ u.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 ≤ a.2 + (h : ℤ) ∧
        σ (u.1.1, u.1.2) ≠ σ (u.1.1 + 1, u.1.2)) ∨
      (v.1 = (u.1.1, u.1.2 + 1) ∧ a.1 ≤ u.1.1 ∧ u.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 + 1 ∧ u.1.2 + 1 ≤ a.2 + (h : ℤ) ∧
        σ (u.1.1, u.1.2 + 1) ≠ σ (u.1.1 + 1, u.1.2 + 1)) ∨
      (v.1 = (u.1.1 - 1, u.1.2) ∧ a.1 ≤ u.1.1 ∧ u.1.1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 < a.2 + (h : ℤ) ∧
        σ (u.1.1, u.1.2) ≠ σ (u.1.1, u.1.2 + 1)) ∨
      (v.1 = (u.1.1 + 1, u.1.2) ∧ a.1 ≤ u.1.1 + 1 ∧ u.1.1 + 1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 < a.2 + (h : ℤ) ∧
        σ (u.1.1 + 1, u.1.2) ≠ σ (u.1.1 + 1, u.1.2 + 1)) := by
  constructor
  · rintro ⟨⟨⟨x, y⟩, ax⟩, hd, hs, ht, hne⟩
    cases ax <;> simp only [LatticeBond.toSym2, LatticeBond.source, LatticeBond.target,
      primalBondOfDual, mem_latticeRectangle, Sym2.eq_iff] at hd hs ht hne
    · rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; right; rw [← h2, ← h1]; exact ⟨rfl, by omega, by omega, by omega, by omega, hne⟩
      · right; right; left; rw [← h2, ← h1]
        refine ⟨by ext <;> simp, by omega, by omega, by omega, by omega, ?_⟩
        simpa [show x + 1 - 1 = x by omega] using hne
    · rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; rw [← h2, ← h1]; exact ⟨rfl, by omega, by omega, by omega, by omega, hne⟩
      · left; rw [← h2, ← h1]
        refine ⟨by ext <;> simp, by omega, by omega, by omega, by omega, ?_⟩
        simpa [show y + 1 - 1 = y by omega] using hne
  · rintro (⟨hv, h1, h2, h3, h4, hne⟩ | ⟨hv, h1, h2, h3, h4, hne⟩ |
            ⟨hv, h1, h2, h3, h4, hne⟩ | ⟨hv, h1, h2, h3, h4, hne⟩)
    · refine ⟨⟨(u.1.1, u.1.2 - 1), .vertical⟩, ?_, ?_, ?_, ?_⟩
      · rw [hv]; simp [LatticeBond.toSym2, LatticeBond.source, LatticeBond.target, Sym2.eq_swap]
      · simp [primalBondOfDual, LatticeBond.source, mem_latticeRectangle]; omega
      · simp [primalBondOfDual, LatticeBond.target, mem_latticeRectangle]; omega
      · simpa [primalBondOfDual, LatticeBond.source, LatticeBond.target] using hne
    · refine ⟨⟨(u.1.1, u.1.2), .vertical⟩, ?_, ?_, ?_, ?_⟩
      · rw [hv]; rfl
      · simp [primalBondOfDual, LatticeBond.source, mem_latticeRectangle]; omega
      · simp [primalBondOfDual, LatticeBond.target, mem_latticeRectangle]; omega
      · simpa [primalBondOfDual, LatticeBond.source, LatticeBond.target] using hne
    · refine ⟨⟨(u.1.1 - 1, u.1.2), .horizontal⟩, ?_, ?_, ?_, ?_⟩
      · rw [hv]; simp [LatticeBond.toSym2, LatticeBond.source, LatticeBond.target, Sym2.eq_swap]
      · simp [primalBondOfDual, LatticeBond.source, mem_latticeRectangle]; omega
      · simp [primalBondOfDual, LatticeBond.target, mem_latticeRectangle]; omega
      · simpa [primalBondOfDual, LatticeBond.source, LatticeBond.target] using hne
    · refine ⟨⟨(u.1.1, u.1.2), .horizontal⟩, ?_, ?_, ?_, ?_⟩
      · rw [hv]; rfl
      · simp [primalBondOfDual, LatticeBond.source, mem_latticeRectangle]; omega
      · simp [primalBondOfDual, LatticeBond.target, mem_latticeRectangle]; omega
      · simpa [primalBondOfDual, LatticeBond.source, LatticeBond.target] using hne

private lemma card_filter_four {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    {x₁ x₂ x₃ x₄ : α} (h1 : x₁ ∉ ({x₂, x₃, x₄} : Finset α))
    (h2 : x₂ ∉ ({x₃, x₄} : Finset α)) (h3 : x₃ ≠ x₄) :
    (({x₁, x₂, x₃, x₄} : Finset α).filter P).card =
      (if P x₁ then 1 else 0) + (if P x₂ then 1 else 0) +
      (if P x₃ then 1 else 0) + (if P x₄ then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert (Finset.notMem_singleton.mpr h3), Finset.sum_singleton]; omega

private lemma degree_eq_card_four {a : LatticeVertex} {w h : ℕ} {σ : LatticeVertex → Bool}
    (u : RectangleDualVertex a w h) :
    (cutGraph a w h σ).degree u =
      (if a.1 ≤ u.1.1 ∧ u.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 ≤ a.2 + (h : ℤ) ∧
          σ (u.1.1, u.1.2) ≠ σ (u.1.1 + 1, u.1.2) then 1 else 0) +
      (if a.1 ≤ u.1.1 ∧ u.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 + 1 ∧ u.1.2 + 1 ≤ a.2 + (h : ℤ) ∧
          σ (u.1.1, u.1.2 + 1) ≠ σ (u.1.1 + 1, u.1.2 + 1) then 1 else 0) +
      (if a.1 ≤ u.1.1 ∧ u.1.1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 < a.2 + (h : ℤ) ∧
          σ (u.1.1, u.1.2) ≠ σ (u.1.1, u.1.2 + 1) then 1 else 0) +
      (if a.1 ≤ u.1.1 + 1 ∧ u.1.1 + 1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 < a.2 + (h : ℤ) ∧
          σ (u.1.1 + 1, u.1.2) ≠ σ (u.1.1 + 1, u.1.2 + 1) then 1 else 0) := by
  let S : Finset LatticeVertex :=
    {(u.1.1, u.1.2 - 1), (u.1.1, u.1.2 + 1), (u.1.1 - 1, u.1.2), (u.1.1 + 1, u.1.2)}
  have hcard : (cutGraph a w h σ).degree u =
      (S.filter fun p => ∃ hp : p ∈ rectangleDualExpanded a w h,
        (cutGraph a w h σ).Adj u ⟨p, hp⟩).card := by
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [SimpleGraph.mem_neighborFinset] at hv
      simp only [Finset.mem_filter, S, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, v.2, hv⟩
      rcases (cutGraph_adj_coord u v).mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rcases hp.2 with ⟨hp', hadj⟩
      exact ⟨⟨p, hp'⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  rw [hcard]
  have hd1 : (u.1.1, u.1.2 - 1) ∉ ({(u.1.1, u.1.2 + 1), (u.1.1 - 1, u.1.2), (u.1.1 + 1, u.1.2)} : Finset LatticeVertex) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hd2 : (u.1.1, u.1.2 + 1) ∉ ({(u.1.1 - 1, u.1.2), (u.1.1 + 1, u.1.2)} : Finset LatticeVertex) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hd3 : (u.1.1 - 1, u.1.2) ≠ (u.1.1 + 1, u.1.2) := by
    simp only [ne_eq, Prod.mk.injEq]; omega
  rw [show S = {(u.1.1, u.1.2 - 1), (u.1.1, u.1.2 + 1), (u.1.1 - 1, u.1.2), (u.1.1 + 1, u.1.2)} from rfl,
      card_filter_four _ hd1 hd2 hd3]
  have hP1 : (∃ hp : (u.1.1, u.1.2 - 1) ∈ rectangleDualExpanded a w h,
      (cutGraph a w h σ).Adj u ⟨(u.1.1, u.1.2 - 1), hp⟩) ↔
      a.1 ≤ u.1.1 ∧ u.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 ≤ a.2 + (h : ℤ) ∧
      σ (u.1.1, u.1.2) ≠ σ (u.1.1 + 1, u.1.2) := by
    constructor
    · rintro ⟨_, hadj⟩
      rcases (cutGraph_adj_coord u _).mp hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      all_goals simp only [Prod.mk.injEq] at h; omega
    · intro hh
      have hp : (u.1.1, u.1.2 - 1) ∈ rectangleDualExpanded a w h := by
        rw [mem_dualExpanded_iff]; dsimp; omega
      exact ⟨hp, (cutGraph_adj_coord u ⟨_, hp⟩).mpr (Or.inl ⟨rfl, hh⟩)⟩
  have hP2 : (∃ hp : (u.1.1, u.1.2 + 1) ∈ rectangleDualExpanded a w h,
      (cutGraph a w h σ).Adj u ⟨(u.1.1, u.1.2 + 1), hp⟩) ↔
      a.1 ≤ u.1.1 ∧ u.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 + 1 ∧ u.1.2 + 1 ≤ a.2 + (h : ℤ) ∧
      σ (u.1.1, u.1.2 + 1) ≠ σ (u.1.1 + 1, u.1.2 + 1) := by
    constructor
    · rintro ⟨_, hadj⟩
      rcases (cutGraph_adj_coord u _).mp hadj with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [Prod.mk.injEq] at h; omega
      · exact h
      all_goals simp only [Prod.mk.injEq] at h; omega
    · intro hh
      have hp : (u.1.1, u.1.2 + 1) ∈ rectangleDualExpanded a w h := by
        rw [mem_dualExpanded_iff]; dsimp; omega
      exact ⟨hp, (cutGraph_adj_coord u ⟨_, hp⟩).mpr (Or.inr (Or.inl ⟨rfl, hh⟩))⟩
  have hP3 : (∃ hp : (u.1.1 - 1, u.1.2) ∈ rectangleDualExpanded a w h,
      (cutGraph a w h σ).Adj u ⟨(u.1.1 - 1, u.1.2), hp⟩) ↔
      a.1 ≤ u.1.1 ∧ u.1.1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 < a.2 + (h : ℤ) ∧
      σ (u.1.1, u.1.2) ≠ σ (u.1.1, u.1.2 + 1) := by
    constructor
    · rintro ⟨_, hadj⟩
      rcases (cutGraph_adj_coord u _).mp hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · exact h
      · simp only [Prod.mk.injEq] at h; omega
    · intro hh
      have hp : (u.1.1 - 1, u.1.2) ∈ rectangleDualExpanded a w h := by
        rw [mem_dualExpanded_iff]; dsimp; omega
      exact ⟨hp, (cutGraph_adj_coord u ⟨_, hp⟩).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hh⟩)))⟩
  have hP4 : (∃ hp : (u.1.1 + 1, u.1.2) ∈ rectangleDualExpanded a w h,
      (cutGraph a w h σ).Adj u ⟨(u.1.1 + 1, u.1.2), hp⟩) ↔
      a.1 ≤ u.1.1 + 1 ∧ u.1.1 + 1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ u.1.2 ∧ u.1.2 < a.2 + (h : ℤ) ∧
      σ (u.1.1 + 1, u.1.2) ≠ σ (u.1.1 + 1, u.1.2 + 1) := by
    constructor
    · rintro ⟨_, hadj⟩
      rcases (cutGraph_adj_coord u _).mp hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · exact h
    · intro hh
      have hp : (u.1.1 + 1, u.1.2) ∈ rectangleDualExpanded a w h := by
        rw [mem_dualExpanded_iff]; dsimp; omega
      exact ⟨hp, (cutGraph_adj_coord u ⟨_, hp⟩).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hh⟩)))⟩
  simp only [hP1, hP2, hP3, hP4]

theorem rectangleDualBottomTop_of_no_primal_horizontal_crossing
    (a : LatticeVertex) (w h : ℕ)
    (A : Configuration (rectangleGraph a w h))
    (hnoCross : A ∉ rectangleHorizontalCrossingEvent a w h) :
    ∃ b ∈ rectangleDualBottomPorts a w h,
      ∃ t ∈ rectangleDualTopPorts a w h,
        ActualConnected (rectangleDualGraph a w h)
          (rectangleDualConfiguration a w h A) b t := by
  let σ : LatticeVertex → Bool := fun p =>
    if hp : p ∈ latticeRectangle a w h then
      decide (∃ u : RectangleVertex a w h, u.1.1 = a.1 ∧ ActualConnected (rectangleGraph a w h) A u ⟨p, hp⟩)
    else false
  have hL : ∀ y, a.2 ≤ y → y ≤ a.2 + (h : ℤ) → σ (a.1, y) = true := by
    intro y hy1 hy2
    have hm : (a.1, y) ∈ latticeRectangle a w h := by rw [mem_latticeRectangle]; dsimp; omega
    simp only [σ, hm, ↓reduceDIte, decide_eq_true_eq]
    exact ⟨⟨(a.1, y), hm⟩, rfl, SimpleGraph.Reachable.refl _⟩
  have hR : ∀ y, a.2 ≤ y → y ≤ a.2 + (h : ℤ) → σ (a.1 + (w : ℤ), y) = false := by
    intro y hy1 hy2
    have hm : (a.1 + (w : ℤ), y) ∈ latticeRectangle a w h := by rw [mem_latticeRectangle]; dsimp; omega
    simp only [σ, hm, ↓reduceDIte, decide_eq_false_iff_not]
    rintro ⟨u, hu, hconn⟩
    exact hnoCross ⟨u, ⟨(a.1 + (w : ℤ), y), hm⟩,
      Finset.mem_filter.mpr ⟨u.2, hu⟩, Finset.mem_filter.mpr ⟨hm, rfl⟩, hconn⟩
  have hsub : cutGraph a w h σ ≤ openGraph (rectangleDualGraph a w h) (rectangleDualConfiguration a w h A) := by
    intro u v ⟨d, hd, hs, ht, hne⟩
    rw [dual_adj_iff_primal]
    refine ⟨d, hd, ⟨hs, ht⟩, fun hmem => hne ?_⟩
    have hadj : (openGraph (rectangleGraph a w h) A).Adj
        ⟨(primalBondOfDual d).source, hs⟩ ⟨(primalBondOfDual d).target, ht⟩ := by
      rw [openGraph_adj, openEdges]
      exact ⟨rectanglePrimalBondToEdge a w h ⟨primalBondOfDual d, ⟨hs, ht⟩⟩, hmem, rfl⟩
    simp only [σ, hs, ht, ↓reduceDIte]
    congr 1; apply propext
    exact ⟨fun ⟨u₀, hu₀, hc⟩ => ⟨u₀, hu₀, hc.trans hadj.reachable⟩,
      fun ⟨u₀, hu₀, hc⟩ => ⟨u₀, hu₀, hc.trans hadj.symm.reachable⟩⟩
  have hdisj : Disjoint (rectangleDualBottomPorts a w h) (rectangleDualTopPorts a w h) := by
    rw [Finset.disjoint_left]
    intro v hb ht
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨j, _, heq⟩
    have := congrArg (fun z : RectangleDualVertex a w h => z.1.2) heq
    simp only [rectangleDualBottomPortVertex, rectangleDualTopPortVertex] at this; omega
  have heven : ∀ v, v ∉ rectangleDualBottomPorts a w h ∪ rectangleDualTopPorts a w h →
      Even ((cutGraph a w h σ).degree v) := by
    intro v hv
    rw [Finset.mem_union, not_or] at hv
    have hcoord := mem_dualExpanded_iff.mp v.2
    rw [degree_eq_card_four]
    by_cases hxl : v.1.1 = a.1 - 1
    · have h4 : ¬ (a.1 ≤ v.1.1 + 1 ∧ v.1.1 + 1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 < a.2 + (h : ℤ) ∧
          σ (v.1.1 + 1, v.1.2) ≠ σ (v.1.1 + 1, v.1.2 + 1)) := by
        rintro ⟨_, _, hy1, hy2, hne⟩
        rw [show v.1.1 + 1 = a.1 by omega, hL _ hy1 (by omega), hL _ (by omega) (by omega)] at hne
        exact hne rfl
      have h1 : ¬ (a.1 ≤ v.1.1 ∧ v.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 ≤ a.2 + (h : ℤ) ∧
          σ (v.1.1, v.1.2) ≠ σ (v.1.1 + 1, v.1.2)) := by omega
      have h2 : ¬ (a.1 ≤ v.1.1 ∧ v.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 + 1 ∧ v.1.2 + 1 ≤ a.2 + (h : ℤ) ∧
          σ (v.1.1, v.1.2 + 1) ≠ σ (v.1.1 + 1, v.1.2 + 1)) := by omega
      have h3 : ¬ (a.1 ≤ v.1.1 ∧ v.1.1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 < a.2 + (h : ℤ) ∧
          σ (v.1.1, v.1.2) ≠ σ (v.1.1, v.1.2 + 1)) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, Even.zero]
    · by_cases hxr : v.1.1 = a.1 + (w : ℤ)
      · have h3 : ¬ (a.1 ≤ v.1.1 ∧ v.1.1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 < a.2 + (h : ℤ) ∧
            σ (v.1.1, v.1.2) ≠ σ (v.1.1, v.1.2 + 1)) := by
          rintro ⟨_, _, hy1, hy2, hne⟩
          rw [hxr, hR _ hy1 (by omega), hR _ (by omega) (by omega)] at hne
          exact hne rfl
        have h1 : ¬ (a.1 ≤ v.1.1 ∧ v.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 ≤ a.2 + (h : ℤ) ∧
            σ (v.1.1, v.1.2) ≠ σ (v.1.1 + 1, v.1.2)) := by omega
        have h2 : ¬ (a.1 ≤ v.1.1 ∧ v.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 + 1 ∧ v.1.2 + 1 ≤ a.2 + (h : ℤ) ∧
            σ (v.1.1, v.1.2 + 1) ≠ σ (v.1.1 + 1, v.1.2 + 1)) := by omega
        have h4 : ¬ (a.1 ≤ v.1.1 + 1 ∧ v.1.1 + 1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 < a.2 + (h : ℤ) ∧
            σ (v.1.1 + 1, v.1.2) ≠ σ (v.1.1 + 1, v.1.2 + 1)) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, Even.zero]
      · have hxb : a.1 ≤ v.1.1 ∧ v.1.1 < a.1 + (w : ℤ) := by omega
        have hyb : v.1.2 ≠ a.2 - 1 := by
          intro hy
          apply hv.1
          refine Finset.mem_image.mpr ⟨(v.1.1 - a.1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
          apply Subtype.ext; apply Prod.ext
          · simp [rectangleDualBottomPortVertex, Nat.min_eq_left (by omega : (v.1.1 - a.1).toNat ≤ w)]; omega
          · exact hy.symm
        have hyt : v.1.2 ≠ a.2 + (h : ℤ) := by
          intro hy
          apply hv.2
          refine Finset.mem_image.mpr ⟨(v.1.1 - a.1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
          apply Subtype.ext; apply Prod.ext
          · simp [rectangleDualTopPortVertex, Nat.min_eq_left (by omega : (v.1.1 - a.1).toNat ≤ w)]; omega
          · exact hy.symm
        have hy : a.2 ≤ v.1.2 ∧ v.1.2 < a.2 + (h : ℤ) := by omega
        have h4bool : ∀ b₁ b₂ b₃ b₄ : Bool,
            Even ((if b₁ ≠ b₂ then 1 else 0) + (if b₄ ≠ b₃ then 1 else 0) +
                  (if b₁ ≠ b₄ then 1 else 0) + (if b₂ ≠ b₃ then 1 else 0)) := by
          intro b₁ b₂ b₃ b₄; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
        have hb1 : (a.1 ≤ v.1.1 ∧ v.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 ≤ a.2 + (h : ℤ) ∧
            σ (v.1.1, v.1.2) ≠ σ (v.1.1 + 1, v.1.2)) ↔ σ (v.1.1, v.1.2) ≠ σ (v.1.1 + 1, v.1.2) := by
          exact ⟨fun t => t.2.2.2.2, fun t => ⟨hxb.1, hxb.2, hy.1, by omega, t⟩⟩
        have hb2 : (a.1 ≤ v.1.1 ∧ v.1.1 < a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 + 1 ∧ v.1.2 + 1 ≤ a.2 + (h : ℤ) ∧
            σ (v.1.1, v.1.2 + 1) ≠ σ (v.1.1 + 1, v.1.2 + 1)) ↔ σ (v.1.1, v.1.2 + 1) ≠ σ (v.1.1 + 1, v.1.2 + 1) := by
          exact ⟨fun t => t.2.2.2.2, fun t => ⟨hxb.1, hxb.2, by omega, by omega, t⟩⟩
        have hb3 : (a.1 ≤ v.1.1 ∧ v.1.1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 < a.2 + (h : ℤ) ∧
            σ (v.1.1, v.1.2) ≠ σ (v.1.1, v.1.2 + 1)) ↔ σ (v.1.1, v.1.2) ≠ σ (v.1.1, v.1.2 + 1) := by
          exact ⟨fun t => t.2.2.2.2, fun t => ⟨hxb.1, by omega, hy.1, hy.2, t⟩⟩
        have hb4 : (a.1 ≤ v.1.1 + 1 ∧ v.1.1 + 1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ v.1.2 ∧ v.1.2 < a.2 + (h : ℤ) ∧
            σ (v.1.1 + 1, v.1.2) ≠ σ (v.1.1 + 1, v.1.2 + 1)) ↔ σ (v.1.1 + 1, v.1.2) ≠ σ (v.1.1 + 1, v.1.2 + 1) := by
          exact ⟨fun t => t.2.2.2.2, fun t => ⟨by omega, by omega, hy.1, hy.2, t⟩⟩
        simp only [hb1, hb2, hb3, hb4]
        exact h4bool _ _ _ _
  have hodd : Odd (∑ v ∈ rectangleDualBottomPorts a w h, (cutGraph a w h σ).degree v) := by
    have hinj : Set.InjOn (rectangleDualBottomPortVertex a w h) (Finset.range w) := by
      intro i hi j hj heq
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have := congrArg (fun z : RectangleDualVertex a w h => z.1.1) heq
      simp only [rectangleDualBottomPortVertex, Nat.min_eq_left hi.le, Nat.min_eq_left hj.le] at this
      omega
    rw [rectangleDualBottomPorts, Finset.sum_image hinj]
    have hdeg : ∀ i ∈ Finset.range w, (cutGraph a w h σ).degree (rectangleDualBottomPortVertex a w h i) =
        if σ (a.1 + (i : ℤ), a.2) ≠ σ (a.1 + ((i + 1 : ℕ) : ℤ), a.2) then 1 else 0 := by
      intro i hi; simp only [Finset.mem_range] at hi
      rw [degree_eq_card_four]
      have hx : (rectangleDualBottomPortVertex a w h i).1 = (a.1 + (i : ℤ), a.2 - 1) := by
        simp [rectangleDualBottomPortVertex, Nat.min_eq_left hi.le]
      rw [hx]
      have h1 : ¬ (a.1 ≤ a.1 + (i : ℤ) ∧ a.1 + (i : ℤ) < a.1 + (w : ℤ) ∧ a.2 ≤ a.2 - 1 ∧ a.2 - 1 ≤ a.2 + (h : ℤ) ∧
          σ (a.1 + (i : ℤ), a.2 - 1) ≠ σ (a.1 + (i : ℤ) + 1, a.2 - 1)) := by omega
      have h3 : ¬ (a.1 ≤ a.1 + (i : ℤ) ∧ a.1 + (i : ℤ) ≤ a.1 + (w : ℤ) ∧ a.2 ≤ a.2 - 1 ∧ a.2 - 1 < a.2 + (h : ℤ) ∧
          σ (a.1 + (i : ℤ), a.2 - 1) ≠ σ (a.1 + (i : ℤ), a.2 - 1 + 1)) := by omega
      have h4 : ¬ (a.1 ≤ a.1 + (i : ℤ) + 1 ∧ a.1 + (i : ℤ) + 1 ≤ a.1 + (w : ℤ) ∧ a.2 ≤ a.2 - 1 ∧ a.2 - 1 < a.2 + (h : ℤ) ∧
          σ (a.1 + (i : ℤ) + 1, a.2 - 1) ≠ σ (a.1 + (i : ℤ) + 1, a.2 - 1 + 1)) := by omega
      have h2 : (a.1 ≤ a.1 + (i : ℤ) ∧ a.1 + (i : ℤ) < a.1 + (w : ℤ) ∧ a.2 ≤ a.2 - 1 + 1 ∧ a.2 - 1 + 1 ≤ a.2 + (h : ℤ) ∧
          σ (a.1 + (i : ℤ), a.2 - 1 + 1) ≠ σ (a.1 + (i : ℤ) + 1, a.2 - 1 + 1)) ↔
          σ (a.1 + (i : ℤ), a.2) ≠ σ (a.1 + ((i + 1 : ℕ) : ℤ), a.2) := by
        have hy0 : a.2 - 1 + 1 = a.2 := by omega
        have hx0 : a.1 + (i : ℤ) + 1 = a.1 + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hy0, hx0]
        exact ⟨fun t => t.2.2.2.2, fun t => ⟨by omega, by omega, by omega, by omega, t⟩⟩
      simp only [h1, h2, h3, h4, ↓reduceIte, zero_add, add_zero]
    rw [Finset.sum_congr rfl hdeg]
    let f : ℕ → Bool := fun i => σ (a.1 + (i : ℤ), a.2)
    have htele : ∀ k, (∑ i ∈ Finset.range k, (if f i ≠ f (i + 1) then 1 else 0)) % 2 =
        if f 0 ≠ f k then 1 else 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih]
        cases f 0 <;> cases f k <;> cases f (k + 1) <;> decide
    have hne0w : f 0 ≠ f w := by
      simp only [f, Nat.cast_zero, add_zero, hL a.2 le_rfl (by omega), hR a.2 le_rfl (by omega)]
      decide
    rw [Nat.odd_iff, htele w, ite_eq_left_iff.mpr (fun h => absurd hne0w h)]
  obtain ⟨b, hb, t, ht, hreach⟩ :=
    exists_reachable_between_of_odd_degree_sum (cutGraph a w h σ)
      (rectangleDualBottomPorts a w h) (rectangleDualTopPorts a w h) hdisj heven hodd
  exact ⟨b, hb, t, ht, hreach.mono hsub⟩

end
end PottsDiscontinuity.FK

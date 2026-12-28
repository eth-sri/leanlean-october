module

public import Chazelle.Auto
public import Chazelle.Core.OracleBridge

/-!
# Lemma 3.6 (WP-H), part 7: the graph of the preprocessing

The preprocessing builds a two-page book map (`OracleBook.BookData`) on the spine of the arcs of
the normal form (spine position `p < A` is the arc `seq[p]`; positions `A ≤ p < N` are padding),
with
* inner chords from the first arc of each region to its other arcs (`StarOK`, complete:
  `StarComplete`);
* outer chords between arcs meeting at a point of the chain (`ZipOK`, complete: `ZipComplete`).

This file proves that such data is a valid book (hence planar, `OracleBook.BookData.planar`), and
that its graph satisfies the hypotheses of the node-level cluster argument
(`OracleQ.cluster_query_nodes`): the nodes of a region are connected inside the region, and
regions facing each other across the chain have adjacent nodes.  The main result,
`book_query_firstHit`, is the correctness of the query of Lemma 3.6 for this graph.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc regionsIn)
open Chazelle.Visibility (rayPt)
open OracleBook

namespace OracleQ

/-! ## The graph of a book -/

variable {B : BookData} {v u : ℕ} {reg : ℕ → Set Point}

/-- A dart of the book goes from `u` to `v`. -/
def BookAdj (B : BookData) (u v : ℕ) : Prop :=
  ∃ d, d < 2 * B.E ∧ View.tail B.N (B.view d) = u ∧ View.head B.N (B.view d) = v

/-- **The graph of the book map** on its spine vertices. -/
def bookGraph (B : BookData) : SimpleGraph (Fin B.N) where
  Adj u v := u ≠ v ∧ (BookAdj B u v ∨ BookAdj B v u)
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    exact ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Spine-adjacent positions (the pair `u < v` is a spine edge). -/
def SpineAdj (N u v : ℕ) : Prop := v = u + 1 ∨ (u = 0 ∧ v + 1 = N)

attribute [grind =] SpineAdj

theorem bookAdj_view {v : View} (hv : B.ViewOK v) :
    BookAdj B (View.tail B.N v) (View.head B.N v) := by
  obtain ⟨d⟩ := BookData.exists_view hv
  grind [BookAdj]

theorem bookAdj_spineAdj (huv : u < v) (hv : v < B.N)
    (h : SpineAdj B.N u v) : BookAdj B u v ∨ BookAdj B v u := by
  rcases h with rfl | ⟨rfl, hN⟩
  · left
    have := bookAdj_view (B := B) (v := .spF u) (by grind [BookData.ViewOK])
    simp only [View.tail, View.head] at this
    rwa [Nat.mod_eq_of_lt hv] at this
  · right
    have := bookAdj_view (B := B) (v := .spF v) (by grind [BookData.ViewOK])
    simp only [View.tail, View.head] at this
    rwa [show v + 1 = B.N by omega, Nat.mod_self] at this

theorem bookGraph_adj_of_mem {c : ℕ × ℕ} (hc : c ∈ B.I ∨ c ∈ B.O)
    (h12 : c.1 < c.2) (h2 : c.2 < B.N) :
    (bookGraph B).Adj ⟨c.1, by omega⟩ ⟨c.2, h2⟩ := by
  refine ⟨by grind, Or.inl ?_⟩
  rcases hc with hc | hc
  · exact bookAdj_view (v := .inP c) hc
  · exact bookAdj_view (v := .outP c) hc

theorem bookGraph_adj_of_spine (huv : u < v) (hv : v < B.N)
    (h : SpineAdj B.N u v) : (bookGraph B).Adj ⟨u, by omega⟩ ⟨v, hv⟩ :=
  ⟨by grind, auto bookAdj_spineAdj⟩

/-- A reflexive-transitive closure of a symmetric relation is symmetric. -/
theorem rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => grind
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (auto hr)).trans ih

/-! ## The book data of a normal form -/

variable (C : Chain) (Q : Polygon) (N : NF)

/-- **Completeness of the inner page**: every arc is joined to the first arc of its region (by a
star chord or a spine edge). -/
def StarComplete (B : BookData) : Prop :=
  ∀ p, p < N.arcs.length → ∃ m, m < N.arcs.length ∧ N.rgi m = N.rgi p ∧
    (∀ q, q < N.arcs.length → N.rgi q = N.rgi p → m ≤ q) ∧
    (m = p ∨ (m, p) ∈ B.I ∨ SpineAdj B.N m p)

/-- **Completeness of the outer page**: arcs meeting at a point of the chain are joined (by a
zipper chord or a spine edge). -/
def ZipComplete (B : BookData) : Prop :=
  ∀ p q, p < q → q < N.arcs.length → ZipRel C Q N p q → (p, q) ∈ B.O ∨ SpineAdj B.N p q

/-- **The requirements on the book data built by the preprocessing.** -/
structure GraphOK (B : BookData) : Prop where
  three_le : 3 ≤ B.N
  arcs_le : N.arcs.length ≤ B.N
  I_nodup : B.I.Nodup
  O_nodup : B.O.Nodup
  I_ok : ∀ c ∈ B.I, ChordOK B.N c
  O_ok : ∀ c ∈ B.O, ChordOK B.N c
  I_star : ∀ c ∈ B.I, StarOK N c
  O_zip : ∀ c ∈ B.O, ZipOK C Q N c
  I_complete : StarComplete N B
  O_complete : ZipComplete C Q N B

variable {C Q N}

/-- **The book data of the preprocessing is valid**, hence planar. -/
theorem valid_of_graphOK (hP : C.P.Simple) (hN : C.model.IsNF Q N)
    (hne : (N.F C.model Q).Nonempty) (hB : GraphOK C Q N B) : B.Valid :=
  ⟨hB.three_le, hB.I_nodup, hB.O_nodup, hB.I_ok, hB.O_ok,
    stars_nonCross hN (auto Or.inl) hne hB.I_star, zips_nonCross C hP hN hne hB.O_zip⟩

/-- The region of a node: the region of its arc, or `∅` for padding. -/
noncomputable def rgNode (reg : ℕ → Set Point) (N : NF) (B : BookData) (v : Fin B.N) :
    Set Point :=
  if v.1 < N.arcs.length then reg (N.rgi v.1) else ∅

/-- **The nodes of a region are connected inside the region.** -/
theorem conn_of_graphOK (hN : C.model.IsNF Q N)
    (hR : RegionCorr C.model Q N reg) (hA : ArcsOK C.model Q N reg)
 (hB : GraphOK C Q N B) (a b : Fin B.N)
    (hab : rgNode reg N B a = rgNode reg N B b) :
    Relation.ReflTransGen (fun u v => (bookGraph B).Adj u v ∧ rgNode reg N B u = rgNode reg N B a ∧
      rgNode reg N B v = rgNode reg N B a) a b := by
  set A := N.arcs.length
  have hnemp : ∀ p, p < A → reg (N.rgi p) ≠ ∅ := by
    intro p hp h
    have hU : reg (N.rgi p) ∈ C.model.regions (N.F C.model Q) :=
      hR.1 _ (hA.1 _ (NFLoc.seq_lt hN hp)).1
    have hne' := Chazelle.Chain.regionsIn_nonempty hU
    rw [h] at hne'
    exact Set.not_nonempty_empty hne'
  by_cases ha : a.1 < A <;> by_cases hb : b.1 < A
  · -- both arcs: through the first arc of the region
    have hr : N.rgi a.1 = N.rgi b.1 := by
      exact hR.2.1 _ _ (hA.1 _ (NFLoc.seq_lt hN ha)).1 (hA.1 _ (NFLoc.seq_lt hN hb)).1 (by unfold rgNode at hab; grind)
    obtain ⟨m, hm, hmr, hmin⟩ := hB.I_complete a.1 ha
    obtain ⟨m'⟩ := hB.I_complete b.1 hb
    have hmN : m < B.N := lt_of_lt_of_le hm hB.arcs_le
    let mv : Fin B.N := ⟨m, hmN⟩
    have hrg : ∀ v : Fin B.N, v.1 < A → N.rgi v.1 = N.rgi a.1 →
        rgNode reg N B v = rgNode reg N B a := by
      grind [rgNode]
    have hmv := hrg mv hm hmr
    -- a node of the region is joined to `mv` by one edge (or equals it)
    have link : ∀ v : Fin B.N, v.1 < A → N.rgi v.1 = N.rgi a.1 →
        (m = v.1 ∨ (m, v.1) ∈ B.I ∨ SpineAdj B.N m v.1) → m ≤ v.1 →
        mv = v ∨ ((bookGraph B).Adj mv v ∧ rgNode reg N B mv = rgNode reg N B a ∧
          rgNode reg N B v = rgNode reg N B a) := by
      intro v hv hvr hl hle
      rcases hl with h | h | h
      · grind
      · right
        refine ⟨?_, hmv, hrg v hv hvr⟩
        exact bookGraph_adj_of_mem (Or.inl h) (hB.I_star _ h).1 v.2
      · right
        have h3 := hB.three_le
        exact ⟨auto bookGraph_adj_of_spine _ v.2, hmv, hrg v hv hvr⟩
    have hsym : ∀ u v, (bookGraph B).Adj u v ∧ rgNode reg N B u = rgNode reg N B a ∧
        rgNode reg N B v = rgNode reg N B a → (bookGraph B).Adj v u ∧
        rgNode reg N B v = rgNode reg N B a ∧ rgNode reg N B u = rgNode reg N B a :=
      fun u v ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩
    have p1 : Relation.ReflTransGen (fun u v => (bookGraph B).Adj u v ∧ rgNode reg N B u = rgNode reg N B a ∧
        rgNode reg N B v = rgNode reg N B a) a mv := by
      grind
    grind
  · grind [rgNode]
  · grind [rgNode]
  · -- both padding: along the spine
    have hpad : ∀ v : Fin B.N, ¬ v.1 < A → rgNode reg N B v = rgNode reg N B a := by
      grind [rgNode]
    have step : ∀ k, ∀ u : Fin B.N, ¬ u.1 < A → ∀ v : Fin B.N, v.1 = u.1 + k →
        Relation.ReflTransGen (fun u v => (bookGraph B).Adj u v ∧
          rgNode reg N B u = rgNode reg N B a ∧ rgNode reg N B v = rgNode reg N B a) u v := by
      intro k
      induction k with
      | zero => grind
      | succ k ih =>
        intro u hu v hv
        have hwN : u.1 + k < B.N := by omega
        let w : Fin B.N := ⟨u.1 + k, hwN⟩
        refine (ih u hu w rfl).tail ⟨?_, by grind,
          by grind⟩
        have hv' : v.1 = w.1 + 1 := by omega
        exact (auto bookGraph_adj_of_spine (B := B) (u := w.1) (v := v.1) _ v.2 (Or.inl hv'))
    rcases le_total a.1 b.1 with hle | hle
    · exact auto step (b.1 - a.1) a ha b
    · exact rtg_symm (fun u v ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩) (auto step (a.1 - b.1) b hb a)

/-- **Regions facing each other across the chain have adjacent nodes.** -/
theorem cross_of_graphOK (hP : C.P.Simple) (hN : C.model.IsNF Q N)
    (hR : RegionCorr C.model Q N reg) (hA : ArcsOK C.model Q N reg)
 (hB : GraphOK C Q N B) (U V : Set Point)
    (hU : U ∈ C.model.regions (N.F C.model Q))
    (hV : V ∈ C.model.regions (N.F C.model Q)) (hUV : U ≠ V)
    (hcr : CrossAdj C U V) :
    ∃ a b, rgNode reg N B a = U ∧ rgNode reg N B b = V ∧ (bookGraph B).Adj a b := by
  obtain ⟨p, q, hp, hq, hpU, hqV, hz⟩ := cross_zip C hP hN hR hA hU hV hUV hcr
  have hpN : p < B.N := lt_of_lt_of_le hp hB.arcs_le
  have hqN : q < B.N := lt_of_lt_of_le hq hB.arcs_le
  refine ⟨⟨p, hpN⟩, ⟨q, hqN⟩, by grind [rgNode],
    by grind [rgNode], ?_⟩
  rcases lt_or_gt_of_ne (show p ≠ q by grind) with hlt | hlt
  · rcases auto hB.O_complete p q with h | h
    · exact bookGraph_adj_of_mem (Or.inr h) hlt hqN
    grind [bookGraph_adj_of_spine]
  · have : (bookGraph B).Adj ⟨q, hqN⟩ ⟨p, hpN⟩ := by
      rcases hB.O_complete q p hlt hp hz.symm with h | h
      · exact bookGraph_adj_of_mem (Or.inr h) hlt hpN
      grind [bookGraph_adj_of_spine]
    exact this.symm

/-! ## The map in memory -/

/-! ## From the arcs to the scanned edges -/

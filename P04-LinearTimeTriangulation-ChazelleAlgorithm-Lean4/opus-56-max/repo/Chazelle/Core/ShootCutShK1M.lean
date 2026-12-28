module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShK0

/-!
# WP-G, part 49: the hit of a kind-1 piece as a walk position

The Lemma 3.6 query answers a kind-1 piece (a grade chain `[x₀, x₀ + w]` of `Q`, traversed by the
walk edges `p₀ … p₀ + w - 1` upward, `dir = 1`, or downward) with the edge `e'` of `Q` carrying the
first hit `X`, at the height of the vertex `h` of `Q`.  `k1Out` turns this into a walk position
of `X` (`k1_hit`): inside the block, the walk edge of `e'` (or the next walk vertex when `X` is the
far end of the edge); outside the block, `X` is an end of the chain (a simple polygon meets a
non-incident edge only at shared vertices), the walk vertex `p₀` or `p₀ + w`.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Geometry (lerp lerp_fst lerp_snd)
open Chazelle.Visibility (xAt xAt_lerp)

namespace ShootCut

variable {a b X : Point} {p h e p₀ x0 w dir e' : ℕ}

/-- **The walk position of the hit** of a kind-1 piece. -/
def k1Out (p₀ x0 w dir e' h : ℕ) : WPos :=
  if x0 ≤ e' ∧ e' < x0 + w then
    (if dir = 1 then (if h = e' + 1 then ⟨p₀ + (e' - x0) + 1, 0⟩ else ⟨p₀ + (e' - x0), h + 1⟩)
     else (if h = e' then ⟨p₀ + (w - 1 - (e' - x0)) + 1, 0⟩
       else ⟨p₀ + (w - 1 - (e' - x0)), h + 1⟩))
  else if dir = 1 then (if h = x0 then ⟨p₀, 0⟩ else ⟨p₀ + w, 0⟩)
  else (if h = x0 then ⟨p₀ + w, 0⟩ else ⟨p₀, 0⟩)

/-- A point of a non-horizontal segment is determined by its height. -/
theorem seg_pt (hab : a.2 ≠ b.2) (hX : X ∈ Chazelle.segment a b) :
    X = lerp a b ((X.2 - a.2) / (b.2 - a.2)) ∧ 0 ≤ (X.2 - a.2) / (b.2 - a.2) ∧
      (X.2 - a.2) / (b.2 - a.2) ≤ 1 := by
  grind [segment]

/-- **A point of a walk edge at the height of a vertex of `Q`** is the position with that height
code; its parameter is below `1` unless it is the end of the edge. -/
theorem walk_pos_at {M : Model} {Q : Polygon}
    (hne : (M.wa p).2 ≠ (M.wb p).2) (hX : X ∈ Chazelle.segment (M.wa p) (M.wb p))
    (hXh : X.2 = (Q.vtx h).2) (hb : X.2 ≠ (M.wb p).2) :
    M.pos Q ⟨p, h + 1⟩ = X ∧ 0 ≤ M.param Q ⟨p, h + 1⟩ ∧ M.param Q ⟨p, h + 1⟩ < 1 := by
  obtain ⟨hXe, h0, h1⟩ := seg_pt hne hX
  have hpar : M.param Q ⟨p, h + 1⟩ = (X.2 - (M.wa p).2) / ((M.wb p).2 - (M.wa p).2) := by
    grind [Model.param]
  have hd : (M.wb p).2 - (M.wa p).2 ≠ 0 := by grind
  refine ⟨?_, by grind, ?_⟩
  · grind [Model.pos]
  · rw [hpar]
    refine lt_of_le_of_ne h1 fun h => hb ?_
    grind

/-- The abscissa of a point of an edge of `Q` at a given height. -/
theorem edge_x {Q : Polygon} (hne : (Q.vtx e).2 ≠ (Q.vtx ((e + 1) % Q.n)).2)
    (hX : X ∈ Q.edge e) (hXh : X.2 = (Q.vtx h).2) : X.1 = ((SymPt.onEdge e h).eval Q).1 := by
  obtain ⟨hXe, -⟩ := seg_pt hne hX
  show X.1 = Q.edgeX e (Q.vtx h).2
  grind [xAt, Polygon.edgeX]

/-- A point of a segment between two points of a box of radius `r` is in it. -/
theorem seg_abs_le {r : ℝ} (ha : |a.1| ≤ r) (hb : |b.1| ≤ r)
    (hX : X ∈ Chazelle.segment a b) : |X.1| ≤ r := by
  obtain ⟨t, h0, h1, rfl⟩ := hX
  simp only
  rw [show a.1 + t * (b.1 - a.1) = (1 - t) * a.1 + t * b.1 by ring, abs_le]
  have := abs_le.1 ha
  have := abs_le.1 hb
  constructor <;> nlinarith

variable {C : Chain} {Q : Polygon}

/-- **The walk position of the hit of a kind-1 piece.** -/
theorem k1_hit (hD : Q.DistinctHeights) (hS : Q.Simple)
    (hblk : BlockWalk C.model.W Q p₀ x0 w dir) (hw1 : 1 ≤ w) (hxw : x0 + w < Q.n)
    (hp6 : 6 ≤ p₀) (hp : p₀ + w ≤ 2 * C.m + 6) (hdir : dir = 1 ∨ dir = 0)
    (hXS : X ∈ C.model.arcSet p₀ ((p₀ + w : ℕ))) (hXe : X ∈ Q.edge e')
    (he' : e' < Q.n) (hh : h < Q.n) (hXh : X.2 = (Q.vtx h).2) :
    (k1Out p₀ x0 w dir e' h).edge < 2 * C.m + 7 ∧
      C.model.ProperPos Q Q.n (k1Out p₀ x0 w dir e' h) ∧
      C.model.pos Q (k1Out p₀ x0 w dir e' h) = X ∧
      X.1 = ((SymPt.onEdge e' h).eval Q).1 ∧ |X.1| < C.radius := by
  set_M_3
  have hn2 : 2 ≤ Q.n := by omega
  -- the walk edge of `X`
  obtain ⟨d, hd, hXd⟩ := (arcSet_nat hw1 (by omega) X).1 hXS
  -- abscissa and box
  have hx :=
    edge_x (SweepPrim.edge_heights_ne hD hn2 he') hXe hXh
  have hmemv : ∀ q, 6 ≤ q → q ≤ 2 * C.m + 6 → |(M.W.vtx q).1| ≤ C.P.coordBound := fun q h1 h2 => by
    obtain_i_2
    rwd [SweepPrim.walk_vtx_tour]
    exact (C.abs_le_coordBound_of_mem_set (C.vertex_mem_set (C.sideIdx_le _ _))).1
  have hbox : |X.1| < C.radius := lt_of_le_of_lt (auto seg_abs_le _
    _ hXd) C.coordBound_lt_radius
  have hpos0 : ∀ q, M.pos Q ⟨q, 0⟩ = M.W.vtx q := (pos_box_vtx C Q)
  have wv : ∀ q, q + 1 < M.W.n → M.wb q = M.W.vtx (q + 1) := fun q hq => by
    unfold Model.wb; rw [Nat.mod_eq_of_lt hq]
  have edge_eq : ∀ k, k + 1 < Q.n → Q.edge k = Chazelle.segment (Q.vtx k) (Q.vtx (k + 1)) :=
    fun k hk => by unfold Polygon.edge; rw [Nat.mod_eq_of_lt hk]
  have hvinj : ∀ i j, i < Q.n → j < Q.n → (Q.vtx i).2 = (Q.vtx j).2 → i = j := fun i j hi hj he => by
    by_contra hne; exact auto hD i j
  have atEnd : ∀ {a b : Point}, a.2 ≠ b.2 → X ∈ Chazelle.segment a b → X.2 = b.2 → X = b :=
    fun {a b} hne hX hy => by
      obtain ⟨hXe, -⟩ := seg_pt hne hX
      grind
  have hw' : ∀ i j, i < Q.n → j < Q.n → Q.vtx i = Q.vtx j → i = j := by grind
  have hpp : ∀ q, M.ProperPos Q Q.n ⟨q, 0⟩ := fun q => proper_vtx _ _ _ _
  suffices key : ∃ q : WPos, k1Out p₀ x0 w dir e' h = q ∧ q.edge < 2 * C.m + 7 ∧
      M.ProperPos Q Q.n q ∧ M.pos Q q = X by
    obtain ⟨q⟩ := key
    grind
  unfold k1Out
  by_cases hin : x0 ≤ e' ∧ e' < x0 + w
  · rw [ite_eq_left hin]
    obtain ⟨j, hj⟩ : ∃ j, e' = x0 + j := ⟨e' - x0, by omega⟩
    have hj' : e' - x0 = j := by omega
    rw [hj']
    have hjw : j < w := by omega
    have hXe' : X ∈ Chazelle.segment (Q.vtx e') (Q.vtx (e' + 1)) := by
      grind
    rcases hdir with rfl | rfl
    · rw [ite_eq_left rfl]
      have hb : M.W.vtx (p₀ + j + 1) = Q.vtx (e' + 1) := by
        have := auto hblk (j + 1); grind
      have hwa : M.wa (p₀ + j) = Q.vtx e' := (show M.W.vtx (p₀ + j) = Q.vtx e' by
          have := auto hblk j; grind)
      have hwb : M.wb (p₀ + j) = Q.vtx (e' + 1) := by grind
      by_cases hhe : h = e' + 1
      all_goals grind [Core.Model.ProperPos, walk_pos_at]
    · rw_ite_eq_right_2
      set p := p₀ + (w - 1 - j)
      have hb : M.W.vtx (p + 1) = Q.vtx e' := by
        have := auto hblk (w - 1 - j + 1)
        rw [ite_eq_right (by norm_num : ¬ (0 = 1))] at this
        rw [show p + 1 = p₀ + (w - 1 - j + 1) by omega, this, hj]; congr 1; omega
      have hwa : M.wa p = Q.vtx (e' + 1) := (show M.W.vtx p = Q.vtx (e' + 1) by
          have := auto hblk (w - 1 - j); rw [ite_eq_right (by norm_num : ¬ (0 = 1))] at this
          rw [this, hj]; congr 1; omega)
      have hwb : M.wb p = Q.vtx e' := by grind
      have hXr : X ∈ Chazelle.segment (Q.vtx (e' + 1)) (Q.vtx e') := by
        rw [Chazelle.Geometry.segment_comm]; omega
      by_cases hhe : h = e'
      all_goals grind [Core.Model.ProperPos, walk_pos_at]
  -- outside the block: `X` is an end of the chain
  rw [ite_eq_right hin]
  obtain ⟨k, hk1, hk2, hXk⟩ : ∃ k, x0 ≤ k ∧ k < x0 + w ∧ X ∈ Q.edge k := by
    rcases hdir with rfl | rfl
    · refine ⟨x0 + d, by omega, by omega, ?_⟩
      rwd [edge_eq]
      have ha := auto hblk d; rw [ite_eq_left rfl] at ha
      have hb := auto hblk (d + 1); grind
    · refine ⟨x0 + w - d - 1, by omega, by omega, ?_⟩
      rwd [edge_eq]
      have ha := auto hblk d; rw [ite_eq_right (by norm_num : ¬ (0 = 1))] at ha
      have hb := auto hblk (d + 1); rw [ite_eq_right (by norm_num : ¬ (0 = 1))] at hb
      rw [ha, show p₀ + d + 1 = p₀ + (d + 1) by ring, hb, Chazelle.Geometry.segment_comm] at hXd
      rwa [show x0 + w - (d + 1) = x0 + w - d - 1 by omega,
        show x0 + w - d = x0 + w - d - 1 + 1 by omega] at hXd
  have e1 := auto Chazelle.Jordan.simple_endpoint_of_mem_two hS _ he' _
    hXk hXe
  have e2 := auto Chazelle.Jordan.simple_endpoint_of_mem_two hS he' _
    (Ne.symm (by omega)) hXe hXk
  rwd [Nat.mod_eq_of_lt] at e1
  obtain ⟨v, hv1⟩ : ∃ v, x0 ≤ v ∧ v ≤ x0 + w ∧ X = Q.vtx v := by
    rcases e1 with e | e
    all_goals grind
  have hhv : h = v := by grind
  have hvend : v = x0 ∨ v = x0 + w := by
    by_contra hc
    push Not at hc
    rcases e2 with e | e
    · grind
    · rcases Nat.lt_or_ge (e' + 1) Q.n with hl | hl
      · rw [Nat.mod_eq_of_lt hl] at e
        grind
      · rw [show e' + 1 = Q.n by omega, Nat.mod_self] at e
        grind
  have hv0 : M.W.vtx p₀ = Q.vtx (if dir = 1 then x0 else x0 + w) := by
    have := auto hblk 0; omega
  have hvw : M.W.vtx (p₀ + w) = Q.vtx (if dir = 1 then x0 + w else x0) := by
    rw [hblk w le_rfl]
    split_ifs <;> simp
  rcases hdir with rfl | rfl
  · rw [ite_eq_left rfl]
    rw [ite_eq_left rfl] at hv0 hvw
    by_cases hx0 : h = x0
    all_goals grind
  · rw_ite_eq_right_2
    rw [ite_eq_right (by norm_num : ¬ (0 = 1))] at hv0 hvw
    by_cases hx0 : h = x0
    all_goals grind

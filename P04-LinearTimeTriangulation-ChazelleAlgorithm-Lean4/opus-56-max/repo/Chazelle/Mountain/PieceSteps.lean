module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Mountain.PieceCells

/-!
# The climbing steps inside a piece

Let `l` be a piece of the subdivision of the simple polygon `P` by `allDiagonals P`, and
`Q = subPoly P l`.  This file proves the elementary *climbing steps* used to walk up the
boundary of `Q` from its lowest vertex (`Chazelle.Mountain.PiecesMain`).

The walk keeps a trapezoid `D` of the visibility map of `P` one of whose cells lies in the
interior of `Q`, and whose side edge on that side is a fixed edge `e` of `P` (the future base of
the mountain):

* `StateL P l e c`: `D.i = e`, the left cell of `D` is interior to `Q`, and `c` is a vertex of the
  closed bottom side of `D` or the top vertex of `D`;
* `StateR P l e c`: `D.j = e`, the right cell of `D` is interior to `Q`, and `c` is the bottom
  vertex of `D` or a vertex of the closed top side of `D`.

**Steps** (`StateL.step`, `StateR.step`): if the vertex `c` at position `k` of `Q` is in one of
these states and does not lie on `e`, then some neighbour `w` of `c` in `Q` is strictly
`ylexLT`-above `c` and is again in the same state.  The steps are:

* from a vertex of the bottom side to the next vertex to the right on the bottom side
  (`TrapData.bot_right_nbr`), or from the bottom vertex to the top vertex through the inserted
  diagonal or the side edge (`TrapData.bot_top_nbr`);
* from a vertex of the top side to the next vertex to the right (`TrapData.top_right_nbr`);
* across a chord on the top side to the next trapezoid above (`TrapData.gap_left`,
  `TrapData.gap_right`).

In each case the segment followed is a piece segment in the closure of the interior cell, hence
a boundary segment of `Q`, hence an edge of `Q` at `c` (`IsPiece.nbr_of_boundary`).
-/

namespace Chazelle.Mountain

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan Chazelle.Visibility
open Chazelle.EarClip (n_subPoly vtx_subPoly_getD)
open Chazelle.Existence (vtx_mem_boundary)
open Chazelle.Geometry (lerp lerp_fst lerp_snd lerp_zero lerp_one point_ext lerp_mem_segment
  continuous_lerp)

variable {e k c : ℕ} {x : ℝ} {l : List ℕ}

variable {P : Polygon}

/-- A point of an edge different from both endpoints lies on the open edge. -/
theorem openEdgePt_of_mem_edge_ne {p : Point} (h : p ∈ P.edge e) (h1 : p ≠ P.vtx e)
    (h2 : p ≠ P.vtx ((e + 1) % P.n)) : OpenEdgePt P e p := by
  obtain ⟨t, ht0, ht1, rfl⟩ := h
  refine ⟨t, by grind, rfl⟩
  all_goals grind

namespace TrapData

section
variable (D : TrapData P)

/-- The closed bottom side lies in the closed trapezoid. -/
theorem mem_closedTrap_bot
    (h1 : P.edgeX D.i D.y₁ ≤ x) (h2 : x ≤ P.edgeX D.j D.y₁) :
    ((x, D.y₁)) ∈ closedTrap P D.i D.j D.y₁ D.y₂ :=
  ⟨le_rfl, (D.isTrap.bot_lt.trans D.isTrap.lt_top).le, h1, h2⟩

/-- The closed top side lies in the closed trapezoid. -/
theorem mem_closedTrap_top
    (h1 : P.edgeX D.i D.y₂ ≤ x) (h2 : x ≤ P.edgeX D.j D.y₂) :
    ((x, D.y₂)) ∈ closedTrap P D.i D.j D.y₁ D.y₂ :=
  ⟨(D.isTrap.bot_lt.trans D.isTrap.lt_top).le, le_rfl, h1, h2⟩

/-- The segment from the bottom vertex to the top vertex is a piece segment. -/
theorem isPieceEdge_bot_top : IsPieceEdge P D.bot D.top := by
  by_cases h : D.NonAdj
  · exact Or.inr (Or.inr (Or.inr (Or.inl (D.diag_mem_trapDiagonals h))))
  · unfold NonAdj at h
    grind [IsPieceEdge]

end

/-- **From the bottom vertex to the top vertex.**  If the bottom vertex of `D` is the vertex at
position `k` of the piece and one cell of `D` is interior to the piece, then the top vertex is
a neighbour of position `k` in the piece. -/
theorem bot_top_nbr (hP : P.Simple) (hl : IsPiece P l) (D : TrapData P)
    (hk : k < l.length) (hc : l.getD k 0 = D.bot)
    (hS : D.cellL ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary ∨
      D.cellR ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary) :
    P.vtx D.top = (P.subPoly l).vtx (prevIdx (P.subPoly l) k) ∨
      P.vtx D.top = (P.subPoly l).vtx ((k + 1) % l.length) := by
  have hpe := D.isPieceEdge_bot_top
  apply hl.nbr_of_boundary hP hk (D.top_lt hP) (by grind)
  filter_upwards_Ioo_mem_nhdsGT_3
  rw [hc]
  have hcl : lerp (P.vtx D.bot) (P.vtx D.top) s ∈ closure D.cellL ∧
      lerp (P.vtx D.bot) (P.vtx D.top) s ∈ closure D.cellR := by
    rw [show lerp (P.vtx D.bot) (P.vtx D.top) s = lerp (P.vtx D.top) (P.vtx D.bot) (1 - s) by
        grind]
    by_cases h : D.NonAdj
    · exact auto D.mem_closure_cells_of_region hP (auto D.isTrap.diag_lerp_mem_trapSet hP D.free h.1 h.2)
    · exact ⟨D.mem_closure_cellL hP (auto D.isTrap.diag_lerp_mem_closedTrap hP D.free) (by grind),
        D.mem_closure_cellR hP (auto D.isTrap.diag_lerp_mem_closedTrap hP D.free) (by grind)⟩
  rcases hS with hS | hS
  · exact hl.mem_boundary_of_closure hS (D.bot_lt hP) (D.top_lt hP) hpe (lerp_mem_segment _ _ hs.1.le hs.2.le) hcl.1
  · exact hl.mem_boundary_of_closure hS (D.bot_lt hP) (D.top_lt hP) hpe (lerp_mem_segment _ _ hs.1.le hs.2.le) hcl.2

set_option hygiene false

local macro "have_hpe" : tactic => `(tactic| (
    have hpe : IsPieceEdge P c w := by
      grind [allDiagonals, IsPieceEdge]
    refine ⟨w, hmS.1, hmS.2, ?_⟩
    have hpe' : IsPieceEdge P (l.getD k 0) w := by grind
    apply hl.nbr_of_boundary hP hk hmS.1.1 hpe'))

local macro "change_k" : tactic => `(tactic| (
    change ∀ k ∈ P.sideVtxSet D.i D.j D.y₂, (P.vtx D.top).1 ≤ (P.vtx k).1 at htmin))

local macro "obtain_D" : tactic => `(tactic| (
    obtain ⟨D', hy, ha'⟩ := exists_trapData_above hP hab
      (fun x h1 h2 => hl.interior_subset (hint x h1 h2)) (by grind)))

section
variable (hP : P.Simple) (hl : IsPiece P l) (D : TrapData P)
include hP hl

/-- **Along the bottom side.**  If a vertex `c` of the closed bottom side of `D`, other than the
bottom vertex, is the vertex at position `k` of the piece and the left cell is interior to the
piece, then the next vertex `w` to the right on the bottom side is a neighbour of position `k`. -/
theorem bot_right_nbr
    (hk : k < l.length) (hc : l.getD k 0 = c) (hcS : c ∈ P.sideVtxSet D.i D.j D.y₁)
    (hcb : c ≠ D.bot) (hS : D.cellL ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary) :
    ∃ w, w ∈ P.sideVtxSet D.i D.j D.y₁ ∧ (P.vtx c).1 < (P.vtx w).1 ∧
      (P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) k) ∨
        P.vtx w = (P.subPoly l).vtx ((k + 1) % l.length)) := by
  obtain_hbmem
  have hkb : (P.vtx c).1 < (P.vtx D.bot).1 := by
    refine lt_of_le_of_ne (hbmax c hcS) fun h => hcb ?_
    exact simple_vtx_inj hP hcS.1 hbmem.1 (point_ext h (hcS.2.1.trans hbmem.2.1.symm))
  set S := {j | j ∈ P.sideVtxSet D.i D.j D.y₁ ∧ (P.vtx c).1 < (P.vtx j).1} with hSdef
  have hSfin : S.Finite := auto (sideVtxSet_finite P D.i D.j D.y₁).subset
  have hSne : S.Nonempty := ⟨D.bot, hbmem, hkb⟩
  obtain ⟨hmS, hmmin⟩ := leftmostVtx_spec P hSfin hSne
  set w := leftmostVtx P S with hwdef
  have hres := gap_adjacent_or_chord hP (Or.inl rfl) (D.region_subset_interior hP)
    hcS.1 hmS.1.1 hcS.2.1 hmS.1.2.1 hmS.2
    (fun x hx1 hx2 => D.isTrap.near_bot (by linarith [hcS.2.2.1]) (by linarith [hmS.1.2.2.2]))
    (by grind [Polygon.sideVtxSet])
  have_hpe
  filter_upwards_Ioo_mem_nhdsGT_3
  rw [hc]
  have hseg := lerp_mem_segment (P.vtx c) (P.vtx w) hs.1.le hs.2.le
  have hcy := hcS.2.1
  have hwy := hmS.1.2.1
  have hwb := hbmax w hmS.1
  have hp : lerp (P.vtx c) (P.vtx w) s =
      (((P.vtx c).1 + s * ((P.vtx w).1 - (P.vtx c).1), D.y₁) : Point) := by
    grind
  have_h12
  have hx1 : (P.vtx c).1 ≤ (P.vtx c).1 + s * ((P.vtx w).1 - (P.vtx c).1) := by
    nlinarith [hs.1, hmS.2]
  have hx2 : (P.vtx c).1 + s * ((P.vtx w).1 - (P.vtx c).1) < (P.vtx w).1 := by
    nlinarith [hs.2, hmS.2]
  have hcl : lerp (P.vtx c) (P.vtx w) s ∈ closure D.cellL := by
    rw [hp]
    refine D.mem_closure_cellL hP (D.mem_closedTrap_bot (by linarith [hcS.2.2.1])
      (by linarith [hmS.1.2.2.2])) fun _ => ?_
    rw [D.det_bot_top hP]
    nlinarith
  exact auto hl.mem_boundary_of_closure hS hcS.1 hmS.1.1

/-- **Along the top side.**  If a vertex `c` of the closed top side of `D` is the vertex at
position `k` of the piece, some vertex of the top side lies to its right, and the right cell is
interior to the piece, then the next vertex `w` to the right on the top side is a neighbour of
position `k`. -/
theorem top_right_nbr
    (hk : k < l.length) (hc : l.getD k 0 = c) (hcS : c ∈ P.sideVtxSet D.i D.j D.y₂)
    (hex : ∃ j ∈ P.sideVtxSet D.i D.j D.y₂, (P.vtx c).1 < (P.vtx j).1)
    (hS : D.cellR ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary) :
    ∃ w, w ∈ P.sideVtxSet D.i D.j D.y₂ ∧ (P.vtx c).1 < (P.vtx w).1 ∧
      (P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) k) ∨
        P.vtx w = (P.subPoly l).vtx ((k + 1) % l.length)) := by
  obtain ⟨htmem, htmin⟩ := D.isTrap.topVtx_spec hP D.free
  change_k
  set S := {j | j ∈ P.sideVtxSet D.i D.j D.y₂ ∧ (P.vtx c).1 < (P.vtx j).1} with hSdef
  have hSfin : S.Finite := auto (sideVtxSet_finite P D.i D.j D.y₂).subset
  have hSne : S.Nonempty := by
    obtain ⟨j, hj, hjc⟩ := hex; exact ⟨j, hj, hjc⟩
  obtain ⟨hmS, hmmin⟩ := leftmostVtx_spec P hSfin hSne
  set w := leftmostVtx P S with hwdef
  have hres := gap_adjacent_or_chord hP (Or.inr rfl) (D.region_subset_interior hP)
    hcS.1 hmS.1.1 hcS.2.1 hmS.1.2.1 hmS.2
    (fun x hx1 hx2 => D.isTrap.near_top (by linarith [hcS.2.2.1]) (by linarith [hmS.1.2.2.2]))
    (by grind [Polygon.sideVtxSet])
  have_hpe
  filter_upwards_Ioo_mem_nhdsGT_3
  rw [hc]
  have hseg := lerp_mem_segment (P.vtx c) (P.vtx w) hs.1.le hs.2.le
  have hcy := hcS.2.1
  have hwy := hmS.1.2.1
  have hct := htmin c hcS
  have hp : lerp (P.vtx c) (P.vtx w) s =
      (((P.vtx c).1 + s * ((P.vtx w).1 - (P.vtx c).1), D.y₂) : Point) := by
    grind
  have_h12
  have hx1 : (P.vtx c).1 < (P.vtx c).1 + s * ((P.vtx w).1 - (P.vtx c).1) := by
    nlinarith [hs.1, hmS.2]
  have hx2 : (P.vtx c).1 + s * ((P.vtx w).1 - (P.vtx c).1) ≤ (P.vtx w).1 := by
    nlinarith [hs.2, hmS.2]
  have hcl : lerp (P.vtx c) (P.vtx w) s ∈ closure D.cellR := by
    rw [hp]
    refine D.mem_closure_cellR hP (D.mem_closedTrap_top (by linarith [hcS.2.2.1])
      (by linarith [hmS.1.2.2.2])) fun _ => ?_
    rw [D.det_bot_top hP]
    nlinarith
  exact auto hl.mem_boundary_of_closure hS hcS.1 hmS.1.1

/-- **Across the top side, left case.**  If the left cell of `D` is interior to the piece, the
left side edge of `D` is `e`, and the top vertex does not lie on `e`, then the open top side to
the left of the top vertex is a chord through the interior of the piece, and the trapezoid `D'`
above it has left side edge `e`, left cell interior to the piece, and the top vertex of `D` on
its closed bottom side. -/
theorem gap_left
    (he : e < P.n) (heq : D.i = e)
    (hS : D.cellL ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary)
    (hnot : P.vtx D.top ∉ P.edge e) :
    ∃ D' : TrapData P, D'.i = e ∧
      D'.cellL ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary ∧
      D.top ∈ P.sideVtxSet D'.i D'.j D'.y₁ := by
  obtain ⟨htmem, htmin⟩ := D.isTrap.topVtx_spec hP D.free
  change D.top ∈ P.sideVtxSet D.i D.j D.y₂ at htmem
  change_k
  have_h12
  set y₂ := D.y₂ with hy₂
  set a := P.edgeX e y₂ with ha
  set b := (P.vtx D.top).1 with hb
  have hty := htmem.2.1
  have hab : a < b := by
    refine lt_of_le_of_ne (by rw [ha, ← heq]; exact htmem.2.2.1) fun h => hnot ?_
    rw [← heq]
    exact D.isTrap.mem_edgeL (by grind) (by grind)
      (by grind)
  have hbj : b ≤ P.edgeX D.j y₂ := htmem.2.2.2
  have hE : OpenEdgePt P e (a, y₂) := by
    have hnv : ∀ k, k < P.n → ((a, y₂) : Point) ≠ P.vtx k := by
      grind [Polygon.sideVtxSet]
    exact openEdgePt_of_mem_edge_ne (by
        rw [← heq]
        exact D.isTrap.mem_edgeL h12.le le_rfl (by grind)) (hnv e he) (hnv _ (succIdx_lt P he))
  have hgap := fun x hx1 (hx2 : x < b) =>
    D.gap_top hP (by grind) hbj (by grind [Polygon.sideVtxSet]) he (heq ▸ D.isTrap.nhL) (Or.inl hE) hx1 hx2
  have hint : ∀ x, a < x → x < b →
      ((x, y₂) : Point) ∈ (P.subPoly l).filled \ (P.subPoly l).boundary := by
    intro x hx1 hx2
    refine IsPiece.mem_int_of_closure hS (by
        refine D.mem_closure_cellL hP (D.mem_closedTrap_top (by grind)
          (by linarith)) fun _ => ?_
        rw [D.det_bot_top hP]
        nlinarith) fun hb' => ?_
    rcases hl.mem_boundary_cases hb' with h | ⟨d⟩
    all_goals grind
  obtain_D
  have htS : D.top ∈ P.sideVtxSet D'.i D'.j D'.y₁ :=
    ⟨htmem.1, by grind⟩
  refine ⟨D', auto D'.i_eq_of_openEdgePt hP (a := a) _ _ he (heq ▸ D.isTrap.nhL), ?_, htS⟩
  obtain ⟨-, hbmax⟩ := D'.isTrap.botVtx_spec hP D'.free
  have htb := hbmax D.top htS
  have hxi := hint ((a + b) / 2) (by linarith) (by linarith)
  rw [← hy] at hxi
  exact auto D'.cellL_subset_of_bot hP hl _ _
    (by grind [bot]) hxi

/-- **Across the top side, right case.**  If the right cell of `D` is interior to the piece, the
right side edge of `D` is `e`, and `c` is the rightmost vertex of the closed top side and does not
lie on `e`, then the open top side to the right of `c` is a chord through the interior of the
piece, and the trapezoid `D'` above it has right side edge `e`, right cell interior to the piece,
and bottom vertex `c`. -/
theorem gap_right
    (he : e < P.n) (heq : D.j = e)
    (hS : D.cellR ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary)
    (hcS : c ∈ P.sideVtxSet D.i D.j D.y₂)
    (hmax : ∀ k ∈ P.sideVtxSet D.i D.j D.y₂, (P.vtx k).1 ≤ (P.vtx c).1)
    (hnot : P.vtx c ∉ P.edge e) :
    ∃ D' : TrapData P, D'.j = e ∧
      D'.cellR ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary ∧ D'.bot = c := by
  obtain ⟨htmem, htmin⟩ := D.isTrap.topVtx_spec hP D.free
  change_k
  have_h12
  set y₂ := D.y₂ with hy₂
  set a := (P.vtx c).1 with ha
  set b := P.edgeX e y₂ with hb
  have hcy := hcS.2.1
  have hab : a < b := by
    refine lt_of_le_of_ne (by rw [hb, ← heq]; exact hcS.2.2.2) fun h => hnot ?_
    rw [← heq]
    exact D.isTrap.mem_edgeR (by grind) (by grind)
      (by grind)
  have hai : P.edgeX D.i y₂ ≤ a := hcS.2.2.1
  have hnov : ∀ k, k < P.n → (P.vtx k).2 = y₂ → a < (P.vtx k).1 → (P.vtx k).1 < b → False := by
    grind [Polygon.sideVtxSet]
  have hbv : ∀ k, k < P.n → ((b, y₂) : Point) ≠ P.vtx k := by
    grind [Polygon.sideVtxSet]
  have hE : OpenEdgePt P e (b, y₂) := openEdgePt_of_mem_edge_ne (by
        rw [← heq]
        exact D.isTrap.mem_edgeR h12.le le_rfl (by grind)) (hbv e he) (hbv _ (succIdx_lt P he))
  have hgap := fun x hx1 (hx2 : x < b) =>
    D.gap_top hP hai (by grind) hnov he (heq ▸ D.isTrap.nhR) (Or.inr hE) hx1 hx2
  have hct := htmin c hcS
  have hint : ∀ x, a < x → x < b →
      ((x, y₂) : Point) ∈ (P.subPoly l).filled \ (P.subPoly l).boundary := by
    intro x hx1 hx2
    refine IsPiece.mem_int_of_closure hS (by
        refine D.mem_closure_cellR hP (D.mem_closedTrap_top (by linarith)
          (by grind)) fun _ => ?_
        rw [D.det_bot_top hP]
        nlinarith) fun hb' => ?_
    rcases hl.mem_boundary_cases hb' with h | ⟨d⟩
    all_goals grind
  obtain_D
  have hj' :=
    auto D'.j_eq_of_openEdgePt hP (b := b) _ _ he (heq ▸ D.isTrap.nhR)
  have hcS' : c ∈ P.sideVtxSet D'.i D'.j D'.y₁ :=
    ⟨hcS.1, by grind⟩
  obtain ⟨hbm, hbmax⟩ := D'.isTrap.botVtx_spec hP D'.free
  change D'.bot ∈ P.sideVtxSet D'.i D'.j D'.y₁ at hbm
  change ∀ k ∈ P.sideVtxSet D'.i D'.j D'.y₁, (P.vtx k).1 ≤ (P.vtx D'.bot).1 at hbmax
  have hbot : D'.bot = c := by
    have hby : (P.vtx D'.bot).2 = y₂ := by rw [hbm.2.1, hy]
    have hba : (P.vtx D'.bot).1 = a := by
      by_contra hne
      rcases (show (P.vtx D'.bot).1 ≤ b by
          have := hbm.2.2.2; grind).lt_or_eq with h | h
      · exact auto hnov _ hbm.1
      · exact hbv _ hbm.1 (point_ext h.symm hby.symm)
    exact auto simple_vtx_inj hP hbm.1 hcS.1
  refine ⟨D', hj', ?_, hbot⟩
  have hxi := hint ((a + b) / 2) (by linarith) (by linarith)
  rw [← hy] at hxi
  exact auto D'.cellR_subset_of_bot hP hl _ _
    _ hxi

end

end TrapData

/-! ### The walk states -/

/-- **Left state** of the walk at vertex `c` with base edge `e`: some trapezoid has left side
edge `e`, its left cell interior to the piece, and `c` on its closed bottom side or as its top
vertex. -/
def StateL (P : Polygon) (l : List ℕ) (e c : ℕ) : Prop :=
  ∃ D : TrapData P, D.i = e ∧ D.cellL ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary ∧
    (c ∈ P.sideVtxSet D.i D.j D.y₁ ∨ c = D.top)

/-- **Right state** of the walk at vertex `c` with base edge `e`: some trapezoid has right side
edge `e`, its right cell interior to the piece, and `c` as its bottom vertex or on its closed top
side. -/
def StateR (P : Polygon) (l : List ℕ) (e c : ℕ) : Prop :=
  ∃ D : TrapData P, D.j = e ∧ D.cellR ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary ∧
    (c = D.bot ∨ c ∈ P.sideVtxSet D.i D.j D.y₂)

section
variable (hP : P.Simple) (hl : IsPiece P l)
include hP hl

/-- The left step from a vertex of the closed bottom side. -/
theorem stateL_step_bot (D : TrapData P)
 (heq : D.i = e) (hS : D.cellL ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary)
 (hk : k < l.length) (hc : l.getD k 0 = c)
    (hcS : c ∈ P.sideVtxSet D.i D.j D.y₁) :
    ∃ w, w < P.n ∧ StateL P l e w ∧ ylexLT (P.vtx c) (P.vtx w) ∧
      (P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) k) ∨
        P.vtx w = (P.subPoly l).vtx ((k + 1) % l.length)) := by
  by_cases hcb : c = D.bot
  · refine ⟨D.top, D.top_lt hP, ⟨D, heq, hS, Or.inr rfl⟩, ?_,
      D.bot_top_nbr hP hl hk (hc.trans hcb) (Or.inl hS)⟩
    apply ylexLT_of_snd_lt
    rw [hcS.2.1, D.top_snd hP]
    exact D.isTrap.bot_lt.trans D.isTrap.lt_top
  grind [Polygon.sideVtxSet, TrapData.bot_right_nbr, ylexLT, StateL]

/-- **The left step.**  A vertex of the piece in the left state, not on the base edge, has a
neighbour in the piece which is strictly `ylexLT`-above it and again in the left state. -/
theorem StateL.step (he : e < P.n)
 (hk : k < l.length) (hc : l.getD k 0 = c) (hst : StateL P l e c)
    (hnot : P.vtx c ∉ P.edge e) :
    ∃ w, w < P.n ∧ StateL P l e w ∧ ylexLT (P.vtx c) (P.vtx w) ∧
      (P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) k) ∨
        P.vtx w = (P.subPoly l).vtx ((k + 1) % l.length)) := by
  obtain ⟨D, heq, hS, hc'⟩ := hst
  rcases hc' with hcS | rfl
  · exact auto stateL_step_bot hP hl D
  · obtain ⟨D', hi', hS', htS⟩ := auto D.gap_left
    exact auto stateL_step_bot hP hl D'

/-- **The right step.**  A vertex of the piece in the right state, not on the base edge, has a
neighbour in the piece which is strictly `ylexLT`-above it and again in the right state. -/
theorem StateR.step (he : e < P.n)
 (hk : k < l.length) (hc : l.getD k 0 = c) (hst : StateR P l e c)
    (hnot : P.vtx c ∉ P.edge e) :
    ∃ w, w < P.n ∧ StateR P l e w ∧ ylexLT (P.vtx c) (P.vtx w) ∧
      (P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) k) ∨
        P.vtx w = (P.subPoly l).vtx ((k + 1) % l.length)) := by
  obtain ⟨D, heq, hS, hc'⟩ := hst
  rcases hc' with rfl | hcS
  · refine ⟨D.top, D.top_lt hP, ⟨D, heq, hS, Or.inr (D.isTrap.topVtx_mem hP D.free)⟩, ?_,
      D.bot_top_nbr hP hl hk hc (Or.inr hS)⟩
    exact ylexLT_of_snd_lt (D.bot_snd_lt_top_snd hP)
  · by_cases hex : ∃ j ∈ P.sideVtxSet D.i D.j D.y₂, (P.vtx c).1 < (P.vtx j).1
    · grind [Polygon.sideVtxSet, ylexLT, TrapData.top_right_nbr, StateR]
    · push Not at hex
      obtain ⟨D', hj', hS', hbot⟩ := auto D.gap_right
      refine ⟨D'.top, D'.top_lt hP, ⟨D', hj', hS', Or.inr (D'.isTrap.topVtx_mem hP D'.free)⟩, ?_,
        D'.bot_top_nbr hP hl hk (hc.trans hbot.symm) (Or.inr hS')⟩
      rw [← hbot]
      exact ylexLT_of_snd_lt (D'.bot_snd_lt_top_snd hP)

module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Mountain.Pieces

/-!
# Pieces of the mountain decomposition: cells, gaps and boundary recognition

Infrastructure for the proof that every piece of the subdivision of a simple polygon `P` by
`allDiagonals P` is a monotone mountain (`Chazelle.Mountain.PiecesMain`).

Throughout, `l` is a piece (`IsPiece P l`) and `Q = subPoly P l`.

* **Piece segments** (`IsPieceEdge`): a vertex of `P` on a piece segment is one of its endpoints
  (`IsPieceEdge.vtx_eq_of_mem`); two piece segments issued from a common vertex and sharing a
  further point coincide (`IsPieceEdge.eq_of_mem_of_mem`).
* **Boundary recognition** (`IsPiece.nbr_of_boundary`): if the points of a piece segment
  `[P.vtx c, P.vtx w]` issued from the vertex `c` of `Q` (at position `k`) lie on the boundary of
  `Q` near `P.vtx c`, then `P.vtx w` is one of the two neighbours of position `k` in `Q`.
* **Cells** (`TrapData.cellL`, `TrapData.cellR`): the parts of a trapezoid region to the left and
  to the right of its inserted diagonal (the whole region if no diagonal is inserted).  A cell
  meets no boundary point of `Q` (`TrapData.cellL_not_mem_boundaryQ`), so a cell containing an
  interior point of `Q` lies in the interior of `Q` (`TrapData.cellL_subset_intQ`).  The closure
  of a cell contains the points of the closed trapezoid on its side of the diagonal
  (`TrapData.mem_closure_cellL`, …).
* **Gaps** (`TrapData.gap_top`): a portion of the open top side of a trapezoid, free of
  vertices and ending at an interior point of a non-horizontal edge, carries no point of the
  boundary of `P` and no point of an inserted diagonal.
* **The trapezoid above a gap** (`exists_trapData_above`): above an open horizontal segment of
  interior chord points there is a trapezoid whose closed bottom side contains the segment;
  `TrapData.i_eq_of_openEdgePt`, `TrapData.j_eq_of_openEdgePt` identify its side edges.
-/

namespace Chazelle.Mountain

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan Chazelle.Visibility
open Chazelle.EarClip (n_subPoly vtx_subPoly_getD)
open Chazelle.Existence (vtx_mem_boundary)
open Chazelle.Geometry (lerp lerp_fst lerp_snd lerp_zero lerp_one point_ext lerp_mem_segment
  continuous_lerp)

variable {x y g c w w' k k' i j e : ℕ} {d : ℕ × ℕ} {p q z p₀ : Point} {l : List ℕ} {S : Set Point}
  {y₁ y₂ s h a b y₀ : ℝ}

variable {P : Polygon}

/-! ### Piece segments -/

/-- Piece edges are symmetric. -/
theorem IsPieceEdge.symm (h : IsPieceEdge P x y) : IsPieceEdge P y x := by
  grind [IsPieceEdge]

section
variable (hP : P.Simple)
include hP

/-- The two endpoints of a piece edge are distinct. -/
theorem IsPieceEdge.ne (hx : x < P.n) (hy : y < P.n)
    (h : IsPieceEdge P x y) : x ≠ y := by
  have hn := simple_three_le hP
  rcases_h_3
  · intro e; subst e; exact succIdx_ne P hn hx h.symm
  · intro e; subst e; exact succIdx_ne P hn hy h.symm
  · exact (allDiagonals_lt hP h).2.2
  · exact fun e => (allDiagonals_lt hP h).2.2 e.symm

/-- The two endpoint points of a piece edge are distinct. -/
theorem IsPieceEdge.vtx_ne (hx : x < P.n) (hy : y < P.n)
    (h : IsPieceEdge P x y) : P.vtx x ≠ P.vtx y :=
  fun e => h.ne hP hx hy (simple_vtx_inj hP hx hy e)

/-- An allowed diagonal: points of its segment other than its endpoints avoid the boundary. -/
theorem allDiagonals_not_mem_boundary (hd : d ∈ allDiagonals P)
 (hp : p ∈ diagSeg P d) (h1 : p ≠ P.vtx d.1) (h2 : p ≠ P.vtx d.2) :
    p ∉ P.boundary := by
  obtain ⟨s, L, hD, hs, hsL, -⟩ := allDiagonals_isDiagonal hP hd
  have := hD.2.2 p (by rwa [hs, hsL]) (by grind) (by grind)
  omega

/-- **A point of a piece segment lying on the boundary of `P` and different from its endpoints
lies on the edge of `P` that the segment is.** -/
theorem IsPieceEdge.edge_of_mem_boundary (hx : x < P.n) (hy : y < P.n)
    (h : IsPieceEdge P x y) (hq : q ∈ Chazelle.segment (P.vtx x) (P.vtx y))
    (hqx : q ≠ P.vtx x) (hqy : q ≠ P.vtx y) (hg : g < P.n) (hqg : q ∈ P.edge g) :
    (x = g ∧ y = (g + 1) % P.n) ∨ (y = g ∧ x = (g + 1) % P.n) := by
  rcases_h_3
  · -- the segment is edge `x`
    by_cases hxg : x = g
    · grind
    · exfalso
      have := (auto hP.2.2 x g).subset ⟨by grind [Polygon.edge], hqg⟩
      rcases this.1 with e | e
      all_goals grind
  · -- the segment is edge `y`
    by_cases hyg : y = g
    · grind
    · exfalso
      have := (auto hP.2.2 y g).subset ⟨by
          unfold Polygon.edge; rw [← h, Geometry.segment_comm]; omega, hqg⟩
      rcases this.1 with e | e
      all_goals grind
  · exact absurd ⟨g, hg, hqg⟩ (allDiagonals_not_mem_boundary hP h hq hqx hqy)
  · exact absurd ⟨g, hg, hqg⟩ (allDiagonals_not_mem_boundary hP h
      (by unfold diagSeg; rw [Geometry.segment_comm]; omega) hqy hqx)

/-- **A vertex of `P` on a piece segment is one of its endpoints.** -/
theorem IsPieceEdge.vtx_eq_of_mem {z : ℕ} (hx : x < P.n) (hy : y < P.n)
    (hz : z < P.n) (h : IsPieceEdge P x y)
    (hmem : P.vtx z ∈ Chazelle.segment (P.vtx x) (P.vtx y)) : z = x ∨ z = y := by
  by_contra hcon
  push Not at hcon
  rcases h.edge_of_mem_boundary hP hx hy hmem (fun e => hcon.1 (auto simple_vtx_inj)) (fun e => hcon.2 (auto simple_vtx_inj)) hz (Geometry.left_mem_segment _ _) with
    ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals omega

/-- **Two piece segments issued from a common vertex and sharing a further point coincide.** -/
theorem IsPieceEdge.eq_of_mem_of_mem (hc : c < P.n) (hw : w < P.n)
    (hw' : w' < P.n) (h : IsPieceEdge P c w) (h' : IsPieceEdge P c w') {x : Point}
    (hx : x ∈ Chazelle.segment (P.vtx c) (P.vtx w)) (hx' : x ∈ Chazelle.segment (P.vtx c) (P.vtx w'))
    (hxc : x ≠ P.vtx c) : w = w' := by
  obtain ⟨s, hs0, hs1, rfl⟩ := hx
  obtain ⟨s', hs0'⟩ := hx'
  set a := P.vtx c
  set b := P.vtx w
  set b' := P.vtx w'
  have hs : s ≠ 0 := by
    grind
  have hspos : 0 < s := by grind
  have hspos' : 0 < s' := by grind
  rcases le_total s' s with hle | hle
  · -- `w` lies on the segment `[c, w']`
    have hmem : P.vtx w ∈ Chazelle.segment a b' := by
      refine ⟨s' / s, div_nonneg hspos'.le hspos.le, (div_le_one hspos).2 hle, ?_⟩
      grind
    grind [vtx_eq_of_mem]
  · have hmem : P.vtx w' ∈ Chazelle.segment a b := by
      refine ⟨s / s', div_nonneg hspos.le hspos'.le, (div_le_one hspos').2 hle, ?_⟩
      grind
    grind [vtx_eq_of_mem]

end

/-! ### Pieces: indices and boundary -/

/-- The indices of a piece are vertices of `P`. -/
theorem IsPiece.getD_lt (hl : IsPiece P l) (hk : k < l.length) :
    l.getD k 0 < P.n := by
  apply hl.lt
  grind

/-- The vertex at position `k` of a piece is the vertex `l.getD k 0` of `P`. -/
theorem IsPiece.vtx_eq (hk : k < l.length) :
    (P.subPoly l).vtx k = P.vtx (l.getD k 0) :=
  vtx_subPoly_getD P l hk

section
variable (hl : IsPiece P l)
include hl

/-- The cyclic edge of a piece at position `k` is a piece edge. -/
theorem IsPiece.edge_at (hk : k < l.length) :
    IsPieceEdge P (l.getD k 0) (l.getD ((k + 1) % l.length) 0) :=
  hl.edges k hk

/-- Distinct positions of a piece carry distinct vertices of `P`. -/
theorem IsPiece.getD_inj (hk : k < l.length)
    (hk' : k' < l.length) (h : l.getD k 0 = l.getD k' 0) : k = k' := by
  rw [auto EarClip.getD_eq_getElem_of_lt, auto EarClip.getD_eq_getElem_of_lt] at h
  exact (List.Nodup.getElem_inj_iff hl.nodup).1 h

/-- A boundary point of a piece lies on the boundary of `P` or on an inserted diagonal. -/
theorem IsPiece.mem_boundary_cases
    (hp : p ∈ (P.subPoly l).boundary) :
    p ∈ P.boundary ∨ ∃ d ∈ allDiagonals P, p ∈ diagSeg P d := by
  obtain ⟨k, hk, hpk⟩ := hp
  rw [n_subPoly] at hk
  have hk1 : (k + 1) % l.length < l.length := auto Nat.mod_lt
  rw [show (P.subPoly l).edge k =
      Chazelle.segment (P.vtx (l.getD k 0)) (P.vtx (l.getD ((k + 1) % l.length) 0)) by
      grind [Polygon.n, Polygon.subPoly, Polygon.edge, Polygon.vtx]] at hpk
  rcases (hl.edge_at hk).segment_cases (hl.getD_lt hk) (hl.getD_lt hk1) with h | ⟨d⟩
  all_goals grind

/-- A point of a piece segment in the closure of a set of interior points of `Q` lies on the
boundary of `Q`. -/
theorem IsPiece.mem_boundary_of_closure
    (hS : S ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary) (hx : x < P.n)
    (hy : y < P.n) (he : IsPieceEdge P x y)
    (hq : q ∈ Chazelle.segment (P.vtx x) (P.vtx y)) (hcl : q ∈ closure S) :
    q ∈ (P.subPoly l).boundary := by
  have hf : q ∈ (P.subPoly l).filled :=
    (isClosed_filled _).closure_subset (closure_mono (by grind) hcl)
  by_contra hnb
  exact auto hl.not_mem_attached hx hy he hq

end

/-- A point of the closure of a set of interior points of `Q` which is on no boundary point of
`Q` is an interior point. -/
theorem IsPiece.mem_int_of_closure
    (hS : S ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary) (hcl : q ∈ closure S)
    (hq : q ∉ (P.subPoly l).boundary) : q ∈ (P.subPoly l).filled \ (P.subPoly l).boundary :=
  ⟨(isClosed_filled _).closure_subset (closure_mono (by grind) hcl), hq⟩

/-- **Boundary recognition.**  Let `c = l.getD k 0` be the vertex at position `k` of the piece,
and `[P.vtx c, P.vtx w]` a piece segment whose points near `P.vtx c` are boundary points of
`Q`.  Then `P.vtx w` is the vertex of `Q` at one of the two positions adjacent to `k`. -/
theorem IsPiece.nbr_of_boundary (hP : P.Simple) (hl : IsPiece P l)
    (hk : k < l.length) (hw : w < P.n) (hpe : IsPieceEdge P (l.getD k 0) w)
    (hb : ∀ᶠ s in 𝓝[>] 0,
      lerp (P.vtx (l.getD k 0)) (P.vtx w) s ∈ (P.subPoly l).boundary) :
    P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) k) ∨
      P.vtx w = (P.subPoly l).vtx ((k + 1) % l.length) := by
  set_Q
  have hkQ : k < Q.n := by grind [Polygon.n, Polygon.subPoly]
  have hc := hl.getD_lt hk
  set c := l.getD k 0 with hcdef
  obtain ⟨r, hr, hball⟩ := Chazelle.Existence.boundary_near_vtx hQ hkQ
  obtain ⟨s, ⟨hsb, hsB⟩, hs⟩ := (((show Tendsto (lerp (P.vtx c) (P.vtx w)) (𝓝[>] 0) (𝓝 (P.vtx c)) by
      have := (continuous_lerp (P.vtx c) (P.vtx w)).tendsto 0
      rw [lerp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds
    (show P.vtx c ∈ ball (P.vtx c) r from mem_ball_self hr))).and hb |>.and
    (Ioo_mem_nhdsGT (show 0 < 1 by norm_num))).exists
  have hvk : Q.vtx k = P.vtx c := IsPiece.vtx_eq hk
  have hxc :=
    lerp_ne_left (hpe.vtx_ne hP hc hw) hs.1
  rcases hball _ (by rwa [hvk]) hsB with h | h
  · -- the previous edge of `Q`
    have hpk : prevIdx Q k < l.length := by
      have := prevIdx_lt Q hkQ; grind [Polygon.n, Polygon.subPoly]
    have hedge := hl.edge_at hpk
    rw [show (prevIdx Q k + 1) % l.length = k by
        have := prevIdx_succ Q hkQ; grind [Polygon.n, Polygon.subPoly]] at hedge
    rw [IsPiece.vtx_eq hpk, hvk] at h
    rw [IsPiece.vtx_eq hpk]
    left
    rw [Geometry.segment_comm] at h
    have := hpe.eq_of_mem_of_mem hP hc hw (hl.getD_lt hpk) hedge.symm (lerp_mem_segment _ _ hs.1.le hs.2.le) h hxc
    grind
  · have hk1 : (k + 1) % l.length < l.length := auto Nat.mod_lt
    have hedge := hl.edge_at hk
    rw [show Q.n = l.length by rw [hQdef, n_subPoly], IsPiece.vtx_eq hk1, hvk] at h
    rw [IsPiece.vtx_eq hk1]
    right
    have := hpe.eq_of_mem_of_mem hP hc hw (hl.getD_lt hk1) hedge (lerp_mem_segment _ _ hs.1.le hs.2.le) h hxc
    grind

/-! ### Cells of a trapezoid -/

namespace TrapData

/-- **The left cell** of a trapezoid region: the part of the region strictly to the left of the
inserted diagonal from the bottom vertex to the top vertex (the whole region if the two vertices
are adjacent and no diagonal is inserted). -/
def cellL (D : TrapData P) : Set Point :=
  {p | p ∈ D.region ∧ (D.NonAdj → 0 < det (P.vtx D.bot) (P.vtx D.top) p)}

/-- **The right cell** of a trapezoid region: the part strictly to the right of the inserted
diagonal (the whole region if no diagonal is inserted). -/
def cellR (D : TrapData P) : Set Point :=
  {p | p ∈ D.region ∧ (D.NonAdj → det (P.vtx D.bot) (P.vtx D.top) p < 0)}

section
variable (D : TrapData P)

/-- The left cell is convex. -/
theorem convex_cellL : Convex ℝ D.cellL := by
  by_cases h : D.NonAdj
  · rw [show D.cellL = D.region ∩ {p | 0 < 1 * det (P.vtx D.bot) (P.vtx D.top) p} by
        grind [cellL]]
    exact (convex_trapSet P D.i D.j D.y₁ D.y₂).inter (convex_det_pos _ _ 1)
  · rw [show D.cellL = D.region by
        grind [cellL]]
    exact convex_trapSet P D.i D.j D.y₁ D.y₂

/-- The right cell is convex. -/
theorem convex_cellR : Convex ℝ D.cellR := by
  by_cases h : D.NonAdj
  · rw [show D.cellR = D.region ∩ {p | 0 < (-1) * det (P.vtx D.bot) (P.vtx D.top) p} by
        grind [cellR]]
    exact (convex_trapSet P D.i D.j D.y₁ D.y₂).inter (convex_det_pos _ _ (-1))
  · rw [show D.cellR = D.region by
        grind [cellR]]
    exact convex_trapSet P D.i D.j D.y₁ D.y₂

end

section
variable (hP : P.Simple)
include hP

/-- The determinant against the diagonal, in coordinates. -/
theorem det_bot_top (D : TrapData P) (p : Point) :
    det (P.vtx D.bot) (P.vtx D.top) p =
      ((P.vtx D.top).1 - (P.vtx D.bot).1) * (p.2 - D.y₁) - (p.1 - (P.vtx D.bot).1) * (D.y₂ - D.y₁) := by
  unfold det
  rw [D.top_snd hP, D.bot_snd hP]

/-- **The only inserted diagonal through a point of a region is the region's own diagonal.** -/
theorem diag_of_mem_region (D : TrapData P) (hp : p ∈ D.region)
 (hd : d ∈ allDiagonals P) (hpd : p ∈ diagSeg P d) :
    D.NonAdj ∧ det (P.vtx D.bot) (P.vtx D.top) p = 0 := by
  rcases hd with hd | hd
  · obtain ⟨D', hD', rfl⟩ := hd
    rcases auto D'.segment_cases with e | e | e
    · exact auto absurd _ (D.not_mem_region_of_vtx hP (D'.top_lt hP))
    · exact auto absurd _ (D.not_mem_region_of_vtx hP (D'.bot_lt hP))
    · have hdiag := diag_eq_of_region_eq hP D D' (auto (regions_eq_or_disjoint (D.region_mem_regions hP) (D'.region_mem_regions hP)).resolve_right)
      have ht : D.top = D'.top := congrArg Prod.fst hdiag
      have hb : D.bot = D'.bot := congrArg Prod.snd hdiag
      refine ⟨?_, ?_⟩
      · grind [NonAdj]
      · have h0 : det (P.vtx D'.top) (P.vtx D'.bot) p = 0 :=
          Geometry.det_eq_zero_of_mem_segment hpd
        grind
  · exfalso
    exact (D.region_subset_freeRegion hP hp).2 (⟨diagSeg P d, vtxChords_diagSeg_mem_chords hd, hpd⟩)

/-- A point of the left cell is not a boundary point of a piece. -/
theorem cellL_not_mem_boundaryQ (hl : IsPiece P l) (D : TrapData P)
 (hp : p ∈ D.cellL) : p ∉ (P.subPoly l).boundary := by
  intro hb
  rcases hl.mem_boundary_cases hb with h | ⟨d, hd, hpd⟩
  · exact (D.region_subset_interior hP hp.1).2 h
  · obtain ⟨hna, hdet⟩ := D.diag_of_mem_region hP hp.1 hd hpd
    have := hp.2 hna
    grind

/-- A point of the right cell is not a boundary point of a piece. -/
theorem cellR_not_mem_boundaryQ (hl : IsPiece P l) (D : TrapData P)
 (hp : p ∈ D.cellR) : p ∉ (P.subPoly l).boundary := by
  intro hb
  rcases hl.mem_boundary_cases hb with h | ⟨d, hd, hpd⟩
  · exact (D.region_subset_interior hP hp.1).2 h
  · obtain ⟨hna, hdet⟩ := D.diag_of_mem_region hP hp.1 hd hpd
    have := hp.2 hna
    grind

/-- **A left cell containing an interior point of a piece lies in the interior of the piece.** -/
theorem cellL_subset_intQ (hl : IsPiece P l) (D : TrapData P)
 (hp₀ : p₀ ∈ D.cellL)
    (hi : p₀ ∈ (P.subPoly l).filled \ (P.subPoly l).boundary) :
    D.cellL ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary :=
  subset_interior_of_isPreconnected hl.simple D.convex_cellL.isPreconnected
    (fun _ hx => D.cellL_not_mem_boundaryQ hP hl hx) hp₀ hi

/-- **A right cell containing an interior point of a piece lies in the interior of the
piece.** -/
theorem cellR_subset_intQ (hl : IsPiece P l) (D : TrapData P)
 (hp₀ : p₀ ∈ D.cellR)
    (hi : p₀ ∈ (P.subPoly l).filled \ (P.subPoly l).boundary) :
    D.cellR ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary :=
  subset_interior_of_isPreconnected hl.simple D.convex_cellR.isPreconnected
    (fun _ hx => D.cellR_not_mem_boundaryQ hP hl hx) hp₀ hi

end

end TrapData

/-! ### Closures of regions and cells -/

/-- A convex combination of a point of the closed trapezoid and a point of the open trapezoid,
with positive weight on the latter, lies in the open trapezoid. -/
theorem lerp_mem_trapSet {w : Point}
    (hz : z ∈ closedTrap P i j y₁ y₂) (hw : w ∈ P.trapSet i j y₁ y₂) (hs0 : 0 < s)
    (hs1 : s ≤ 1) : lerp z w s ∈ P.trapSet i j y₁ y₂ := by
  obtain ⟨z1, z2, z3, z4⟩ := hz
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have e2 : (lerp z w s).2 = (1 - s) * z.2 + s * w.2 := by grind
  have e1 : (lerp z w s).1 = (1 - s) * z.1 + s * w.1 := by grind
  have hs' : 0 ≤ 1 - s := by linarith
  refine_script_2
  · nlinarith [mul_nonneg hs' (sub_nonneg.2 z1), mul_pos hs0 (sub_pos.2 w1)]
  · nlinarith [mul_nonneg hs' (sub_nonneg.2 z2), mul_pos hs0 (sub_pos.2 w2)]
  · rw [e2, edgeX_combo P i (by ring : (1 - s) + s = 1), e1]
    nlinarith [mul_nonneg hs' (sub_nonneg.2 z3), mul_pos hs0 (sub_pos.2 w3)]
  · rw [e2, edgeX_combo P j (by ring : (1 - s) + s = 1), e1]
    nlinarith [mul_nonneg hs' (sub_nonneg.2 z4), mul_pos hs0 (sub_pos.2 w4)]

namespace TrapData

section
variable (hP : P.Simple) (D : TrapData P)
include hP

/-- **The closed trapezoid lies in the closure of the region.** -/
theorem closedTrap_subset_closure :
    closedTrap P D.i D.j D.y₁ D.y₂ ⊆ closure D.region := by
  intro z hz
  refine mem_closure_of_tendsto (show Tendsto (lerp z D.q) (𝓝[>] 0) (𝓝 z) by
      have := (continuous_lerp z D.q).tendsto 0
      rw [lerp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards_Ioo_mem_nhdsGT_3
  exact lerp_mem_trapSet hz (D.isTrap.q_mem hP D.free.1) hs.1 hs.2.le

/-- A point of the closed trapezoid strictly to the left of the diagonal is in the closure of
the left cell. -/
theorem mem_closure_cellL
    (hz : z ∈ closedTrap P D.i D.j D.y₁ D.y₂)
    (hdet : D.NonAdj → 0 < det (P.vtx D.bot) (P.vtx D.top) z) : z ∈ closure D.cellL := by
  by_cases h : D.NonAdj
  · have := (show IsOpen {p : Point | 0 < det (P.vtx D.bot) (P.vtx D.top) p} by
        have := isOpen_det_pos (P.vtx D.bot) (P.vtx D.top) 1
        grind).inter_closure ⟨hdet h, D.closedTrap_subset_closure hP hz⟩
    have hsub : {p : Point | 0 < det (P.vtx D.bot) (P.vtx D.top) p} ∩ D.region ⊆ D.cellL :=
      fun p hp => ⟨hp.2, fun _ => hp.1⟩
    exact closure_mono hsub this
  · have hsub : D.region ⊆ D.cellL := fun p hp => ⟨hp, by grind⟩
    exact closure_mono hsub (D.closedTrap_subset_closure hP hz)

/-- A point of the closed trapezoid strictly to the right of the diagonal is in the closure of
the right cell. -/
theorem mem_closure_cellR
    (hz : z ∈ closedTrap P D.i D.j D.y₁ D.y₂)
    (hdet : D.NonAdj → det (P.vtx D.bot) (P.vtx D.top) z < 0) : z ∈ closure D.cellR := by
  by_cases h : D.NonAdj
  · have := (show IsOpen {p : Point | det (P.vtx D.bot) (P.vtx D.top) p < 0} by
        have := isOpen_det_pos (P.vtx D.bot) (P.vtx D.top) (-1)
        grind).inter_closure ⟨hdet h, D.closedTrap_subset_closure hP hz⟩
    have hsub : {p : Point | det (P.vtx D.bot) (P.vtx D.top) p < 0} ∩ D.region ⊆ D.cellR :=
      fun p hp => ⟨hp.2, fun _ => hp.1⟩
    exact closure_mono hsub this
  · have hsub : D.region ⊆ D.cellR := fun p hp => ⟨hp, by grind⟩
    exact closure_mono hsub (D.closedTrap_subset_closure hP hz)

/-- A point of the region on the line of the diagonal is in the closure of both cells. -/
theorem mem_closure_cells_of_region
    (hz : z ∈ D.region) (hdet : det (P.vtx D.bot) (P.vtx D.top) z = 0) :
    z ∈ closure D.cellL ∧ z ∈ closure D.cellR := by
  by_cases h : D.NonAdj
  · set b := P.vtx D.bot
    set t := P.vtx D.top
    have hbt : 0 < t.2 - b.2 := by
      have := D.bot_snd_lt_top_snd hP; linarith
    set L := (t.1 - b.1) ^ 2 + (t.2 - b.2) ^ 2 with hL
    let f : ℝ → Point := fun ε => (z.1 - ε * (t.2 - b.2), z.2 + ε * (t.1 - b.1))
    have hf : Continuous f := by fun_prop
    have hf0 : f 0 = z := by grind
    have hdetf : ∀ ε, det b t (f ε) = ε * L := by
      grind
    have hreg : ∀ᶠ ε in 𝓝 0, f ε ∈ D.region := by
      have := hf.tendsto 0
      rw [hf0] at this
      exact this.eventually ((isOpen_trapSet P D.i D.j D.y₁ D.y₂).mem_nhds hz)
    constructor
    · refine mem_closure_of_tendsto (show Tendsto f (𝓝[>] 0) (𝓝 z) by
          have := hf.tendsto 0
          rw [hf0] at this
          exact this.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds hreg, self_mem_nhdsWithin] with ε hε hε0
      refine ⟨hε, fun _ => ?_⟩
      rw [hdetf]
      exact mul_pos hε0 (by positivity)
    · refine mem_closure_of_tendsto (show Tendsto f (𝓝[<] 0) (𝓝 z) by
          have := hf.tendsto 0
          rw [hf0] at this
          exact this.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds hreg, self_mem_nhdsWithin] with ε hε hε0
      refine ⟨hε, fun _ => ?_⟩
      rw [hdetf]
      exact mul_neg_of_neg_of_pos hε0 (by positivity)
  · exact ⟨subset_closure ⟨hz, by grind⟩, subset_closure ⟨hz, by grind⟩⟩

/-- A point of the region on the line of the diagonal lies on the diagonal. -/
theorem mem_diagSeg_of_det (hz : z ∈ D.region)
    (hdet : det (P.vtx D.bot) (P.vtx D.top) z = 0) : z ∈ diagSeg P D.diag := by
  have hb2 := D.bot_snd hP
  have ht2 := D.top_snd hP
  have_h12
  have hz1 := hz.1
  have hz2 := hz.2.1
  rw [D.det_bot_top hP] at hdet
  set s := (D.y₂ - z.2) / (D.y₂ - D.y₁) with hs
  refine ⟨s, div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith),
    ?_⟩
  grind [diag]

/-- On the open left and right side edges, the determinant against the diagonal has the sign of
the corresponding cell. -/
theorem det_side (hna : D.NonAdj) (h1 : D.y₁ < h)
    (h2 : h < D.y₂) :
    0 < det (P.vtx D.bot) (P.vtx D.top) (P.edgeX D.i h, h) ∧
      det (P.vtx D.bot) (P.vtx D.top) (P.edgeX D.j h, h) < 0 := by
  have hb2 := D.bot_snd hP
  have ht2 := D.top_snd hP
  set s := (D.y₂ - h) / (D.y₂ - D.y₁) with hs
  have hne : 0 < D.y₂ - D.y₁ := by linarith
  set d := lerp (P.vtx D.top) (P.vtx D.bot) s with hd'
  have hd : d ∈ D.region := D.isTrap.diag_lerp_mem_trapSet hP D.free hna.1 hna.2 (div_pos (by linarith) hne) ((div_lt_one hne).2 (by linarith))
  have key : ∀ X : ℝ, det (P.vtx D.bot) (P.vtx D.top) (X, h) = (d.1 - X) * (D.y₂ - D.y₁) := by
    grind
  have hdi : P.edgeX D.i h < d.1 := by
    have := hd.2.2.1; grind
  have hdj : d.1 < P.edgeX D.j h := by
    have := hd.2.2.2; grind
  refine ⟨?_, ?_⟩
  · rw [key]; exact mul_pos (by linarith) hne
  · rw [key]; exact mul_neg_of_neg_of_pos (by linarith) hne

end

end TrapData

/-! ### Gaps on the top side -/

/-- If a point strictly between two abscissae `a < x < b` lies on a horizontal segment whose
endpoints are not strictly between `a` and `b` and differ from the point, then the segment
contains the points of abscissae `a` and `b`. -/
theorem horiz_seg_ends {u w : Point} {y x : ℝ} (hu : u.2 = y) (hw : w.2 = y)
    (hx : ((x, y)) ∈ Chazelle.segment u w) (hxu : x ≠ u.1) (hxw : x ≠ w.1)
    (hua : ¬ (a < u.1 ∧ u.1 < b)) (hwa : ¬ (a < w.1 ∧ w.1 < b)) (hx1 : a < x) (hx2 : x < b) :
    ((a, y)) ∈ Chazelle.segment u w ∧ ((b, y)) ∈ Chazelle.segment u w := by
  rw [segment_horizontal_eq_hseg (hu.trans hw.symm)] at hx ⊢
  grind [hseg]

namespace TrapData

section
variable (hP : P.Simple) (D : TrapData P)
include hP

/-- **Gap lemma (top side).**  Let `(a, b) × {y₂}` be a portion of the closed top side of a
trapezoid carrying no vertex of `P`, one of whose ends is an interior point of a
non-horizontal edge `e`.  Then its points are not on the boundary of `P`, are chord points,
and lie on no inserted diagonal. -/
theorem gap_top
    (ha : P.edgeX D.i D.y₂ ≤ a) (hb : b ≤ P.edgeX D.j D.y₂)
    (hnov : ∀ k, k < P.n → (P.vtx k).2 = D.y₂ → a < (P.vtx k).1 → (P.vtx k).1 < b → False)
 (he : e < P.n) (hnh : NonHoriz P e)
    (hend : OpenEdgePt P e (a, D.y₂) ∨ OpenEdgePt P e (b, D.y₂))
    {x : ℝ} (hx1 : a < x) (hx2 : x < b) :
    ((x, D.y₂)) ∉ P.boundary ∧ ((x, D.y₂)) ∈ chordUnion P ∧
      ∀ d ∈ allDiagonals P, ((x, D.y₂)) ∉ diagSeg P d := by
  have hnv : ∀ k, k < P.n → ((x, D.y₂) : Point) ≠ P.vtx k := by
    grind
  have hXb : ((x, D.y₂) : Point) ∉ P.boundary := by
    intro hXb
    obtain ⟨g, hg, t, ht, hXe⟩ := exists_openEdge_of_mem_boundary P hXb hnv
    have hoe : OpenEdgePt P g (x, D.y₂) := ⟨t, ht, hXe⟩
    by_cases hgh : NonHoriz P g
    · exact auto side_edge_false (Or.inr rfl) (D.region_subset_interior hP) rfl
        (D.isTrap.near_top (lt_of_le_of_lt ha hx1) (lt_of_lt_of_le hx2 hb))
    · unfold NonHoriz at hgh
      push Not at hgh
      have hw2 := hgh ▸ (show D.y₂ = (P.vtx g).2 by
            grind).symm
      have hxu : x ≠ (P.vtx g).1 := by grind
      have ends := auto horiz_seg_ends (show D.y₂ = (P.vtx g).2 by
            grind).symm hw2 hoe.mem_edge hxu _
        _ fun h => hnov _ (succIdx_lt P hg) hw2 h.1 h.2
      have hge : g ≠ e := by
        rintro rfl; exact hnh hgh
      rcases hend with hoe' | hoe'
      · exact hoe'.not_mem_other hP he hg hge ends.1
      · exact hoe'.not_mem_other hP he hg hge ends.2
  refine ⟨hXb, (D.isTrap.top_side hP D.free (lt_of_le_of_lt ha hx1) (lt_of_lt_of_le hx2 hb)).resolve_left hXb, ?_⟩
  intro d hd hXd
  rcases hd with hd | hd
  · obtain ⟨D', hD', rfl⟩ := hd
    rcases auto D'.segment_cases with h | h | h
    · exact hnv _ (D'.top_lt hP) h
    · exact hnv _ (D'.bot_lt hP) h
    · exact (D'.region_subset_freeRegion hP h).2 ((D.isTrap.top_side hP D.free (lt_of_le_of_lt ha hx1) (lt_of_lt_of_le hx2 hb)).resolve_left hXb)
  · have hsnd := vtxChords_snd_eq hd
    have hd1 := hd.1
    have hd2 := hd.2.1
    have hy : (P.vtx d.1).2 = D.y₂ := by
      obtain ⟨t, -, -, h⟩ := hXd
      grind
    have ends := horiz_seg_ends hy (hsnd ▸ hy) hXd (by grind) (by grind) (by grind)
      (by grind) hx1 hx2
    rcases hend with hoe' | hoe'
    · exact allDiagonals_not_mem_boundary hP (Or.inr hd) ends.1 (hoe'.ne_vtx hP he hd1)
        (hoe'.ne_vtx hP he hd2) (hoe'.mem_boundary he)
    · exact allDiagonals_not_mem_boundary hP (Or.inr hd) ends.2 (hoe'.ne_vtx hP he hd1)
        (hoe'.ne_vtx hP he hd2) (hoe'.mem_boundary he)

/-- If an interior point `(a, y₁)` of a non-horizontal edge `e` lies on the closed bottom side of
a trapezoid, strictly left of its right end, it is the left corner and `e` is the left side
edge. -/
theorem i_eq_of_openEdgePt
    (hle : P.edgeX D.i D.y₁ ≤ a) (hlt : a < P.edgeX D.j D.y₁) (he : e < P.n)
    (hnh : NonHoriz P e) (hoe : OpenEdgePt P e (a, D.y₁)) : D.i = e := by
  rcases hle.lt_or_eq with h | h
  · exact absurd (auto side_edge_false (Or.inl rfl) (D.region_subset_interior hP) rfl
      (D.isTrap.near_bot h hlt)) not_false
  · by_contra hne
    exact hoe.not_mem_other hP he D.isTrap.hi hne (D.isTrap.mem_edgeL le_rfl (D.isTrap.bot_lt.trans D.isTrap.lt_top).le h.symm)

/-- If an interior point `(b, y₁)` of a non-horizontal edge `e` lies on the closed bottom side of
a trapezoid, strictly right of its left end, it is the right corner and `e` is the right side
edge. -/
theorem j_eq_of_openEdgePt
    (hlt : P.edgeX D.i D.y₁ < b) (hle : b ≤ P.edgeX D.j D.y₁) (he : e < P.n)
    (hnh : NonHoriz P e) (hoe : OpenEdgePt P e (b, D.y₁)) : D.j = e := by
  rcases hle.lt_or_eq with h | h
  · exact absurd (auto side_edge_false (Or.inl rfl) (D.region_subset_interior hP) rfl
      (D.isTrap.near_bot hlt h)) not_false
  · by_contra hne
    exact hoe.not_mem_other hP he D.isTrap.hj hne (D.isTrap.mem_edgeR le_rfl (D.isTrap.bot_lt.trans D.isTrap.lt_top).le h)

end

set_option hygiene false

local macro "have_show_2" : tactic => `(tactic| (
    have := (show Continuous fun δ : ℝ => ((x, D.y₁ + δ) : Point) by fun_prop).tendsto 0
    simp only [add_zero] at this))

section
variable (hP : P.Simple) (hl : IsPiece P l) (D : TrapData P)
include hP hl

/-- **Left cell above a bottom point.**  If the point `(x, y₁)` of the open bottom side, strictly
left of the bottom vertex, is an interior point of a piece, the left cell lies in the interior
of the piece. -/
theorem cellL_subset_of_bot
    {x : ℝ} (hx1 : P.edgeX D.i D.y₁ < x) (hx2 : x < P.edgeX D.j D.y₁)
    (hxb : x < (P.vtx D.bot).1)
    (hxi : ((x, D.y₁)) ∈ (P.subPoly l).filled \ (P.subPoly l).boundary) :
    D.cellL ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary := by
  have_h12
  obtain ⟨δ, ⟨⟨h1, h2⟩, h3⟩, hδ⟩ := (((show Tendsto (fun δ : ℝ => ((x, D.y₁ + δ) : Point)) (𝓝[>] 0) (𝓝 (x, D.y₁)) by
      have_show_2
      exact this.mono_left nhdsWithin_le_nhds).eventually (((D.isTrap.near_bot hx1 hx2).and ((isOpen_filled_sdiff_boundary hl.simple).mem_nhds hxi)).and ((show IsOpen {p : Point | 0 < det (P.vtx D.bot) (P.vtx D.top) p} by
        have := isOpen_det_pos (P.vtx D.bot) (P.vtx D.top) 1
        grind).mem_nhds (show 0 < det (P.vtx D.bot) (P.vtx D.top) (x, D.y₁) by
        rw [D.det_bot_top hP]; nlinarith)))).and self_mem_nhdsWithin).exists
  exact D.cellL_subset_intQ hP hl ⟨(auto h1), fun _ => h3⟩ h2

/-- **Right cell above a bottom point.**  If the point `(x, y₁)` of the open bottom side, strictly
right of the bottom vertex, is an interior point of a piece, the right cell lies in the
interior of the piece. -/
theorem cellR_subset_of_bot
    {x : ℝ} (hx1 : P.edgeX D.i D.y₁ < x) (hx2 : x < P.edgeX D.j D.y₁)
    (hxb : (P.vtx D.bot).1 < x)
    (hxi : ((x, D.y₁)) ∈ (P.subPoly l).filled \ (P.subPoly l).boundary) :
    D.cellR ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary := by
  have_h12
  obtain ⟨δ, ⟨⟨h1, h2⟩, h3⟩, hδ⟩ := (((show Tendsto (fun δ : ℝ => ((x, D.y₁ + δ) : Point)) (𝓝[>] 0) (𝓝 (x, D.y₁)) by
      have_show_2
      exact this.mono_left nhdsWithin_le_nhds).eventually (((D.isTrap.near_bot hx1 hx2).and ((isOpen_filled_sdiff_boundary hl.simple).mem_nhds hxi)).and ((show IsOpen {p : Point | det (P.vtx D.bot) (P.vtx D.top) p < 0} by
        have := isOpen_det_pos (P.vtx D.bot) (P.vtx D.top) (-1)
        grind).mem_nhds (show det (P.vtx D.bot) (P.vtx D.top) (x, D.y₁) < 0 by
        rw [D.det_bot_top hP]; nlinarith)))).and self_mem_nhdsWithin).exists
  exact D.cellR_subset_intQ hP hl ⟨(auto h1), fun _ => h3⟩ h2

end

end TrapData

/-- **The trapezoid above a horizontal segment of interior chord points.**  If every point of
the open segment `(a, b) × {y₀}` is an interior chord point of `P`, some trapezoid has bottom
height `y₀` and a closed bottom side containing the segment. -/
theorem exists_trapData_above (hP : P.Simple) (hab : a < b)
    (hint : ∀ x, a < x → x < b → ((x, y₀)) ∈ P.filled \ P.boundary)
    (hch : ∀ x, a < x → x < b → ((x, y₀)) ∈ chordUnion P) :
    ∃ D : TrapData P, D.y₁ = y₀ ∧ P.edgeX D.i y₀ ≤ a ∧ b ≤ P.edgeX D.j y₀ := by
  set x₀ := (a + b) / 2 with hx₀
  set z : Point := (x₀, y₀) with hz
  have hzi : z ∈ P.filled \ P.boundary := auto hint x₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_filled_sdiff_boundary hP) z hzi
  obtain ⟨g, hg⟩ := exists_pos_le_of_pos (fun k => (P.vtx k).2 - y₀) P.n
  set U := ball z ρ ∩ {p : Point | p.2 < y₀ + g} with hU
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_snd continuous_const)
  obtain ⟨q, ⟨hqb, hqg⟩, hqf, hq1, hq2⟩ := exists_free_of_isOpen hP hUo ⟨mem_ball_self hρ, by grind⟩ hzi
  simp only [hz] at hq1 hq2
  obtain ⟨i, j, y₁, y₂, hT, hreg⟩ := exists_isTrap_region_eq hP hqf
  let D : TrapData P := ⟨q, i, j, y₁, y₂, hqf, hT⟩
  have hV : ∀ y, y₀ < y → y ≤ q.2 → ((x₀, y) : Point) ∈ P.trapSet i j y₁ y₂ := by
    set V := (fun y : ℝ => ((x₀, y) : Point)) '' Ioc y₀ q.2 with hVdef
    have hVc : IsPreconnected V :=
      isPreconnected_Ioc.image _ (by fun_prop : Continuous fun y : ℝ => ((x₀, y) : Point)).continuousOn
    have hsub :=
      hVc.subset_connectedComponentIn (show q ∈ V by grind) (show V ⊆ P.freeRegion by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨hball (by
            rw [mem_ball_iff_abs]
            have hqb' := hqb
            rw [mem_ball_iff_abs] at hqb'
            grind), fun hc => ?_⟩
        obtain ⟨k⟩ := chordUnion_snd hc
        grind)
    grind
  obtain ⟨hc1, hc2, hc3, hc4⟩ := closure_trapSet_subset P i j y₁ y₂ (by
      refine mem_closure_of_tendsto (show Tendsto (fun y : ℝ => ((x₀, y) : Point)) (𝓝[>] y₀) (𝓝 z) by
          exact ((show Continuous fun y : ℝ => ((x₀, y) : Point) by fun_prop).tendsto y₀).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT hq2] with y hy
      grind)
  simp only [hz] at hc1 hc2 hc3 hc4
  refine ⟨D, le_antisymm (by
        by_contra h
        push Not at h
        grind [Polygon.trapSet]) (by
        by_contra h
        push Not at h
        exact (hT.trapSet_subset_freeRegion hP hqf ⟨h, lt_of_lt_of_le hq2 hT.lt_top.le |>.trans_le le_rfl
            |> fun h' => by omega, by
              refine lt_of_le_of_ne hc3 fun e => hzi.2 ⟨i, hT.hi, ?_⟩
              exact hT.mem_edgeL h.le hc2 e.symm, by
              refine lt_of_le_of_ne hc4 fun e => hzi.2 ⟨j, hT.hj, ?_⟩
              exact hT.mem_edgeR h.le hc2 e⟩).2 (auto hch x₀)), ?_, ?_⟩
  · show P.edgeX i y₀ ≤ a
    by_contra h
    push Not at h
    have hX : ((P.edgeX i y₀, y₀) : Point) ∈ P.boundary :=
      ⟨i, hT.hi, auto hT.mem_edgeL _ _ rfl⟩
    grind
  · show b ≤ P.edgeX j y₀
    by_contra h
    have hX : ((P.edgeX j y₀, y₀) : Point) ∈ P.boundary :=
      ⟨j, hT.hj, auto hT.mem_edgeR _ _ rfl⟩
    grind

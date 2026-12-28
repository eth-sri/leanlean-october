module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Mountain.PieceSteps

/-!
# The mountain decomposition theorem

Let `P` be a simple polygon and `l` a piece of the subdivision of `P` by the inserted diagonals
`allDiagonals P` (`IsPiece P l`, `Chazelle.Mountain.Pieces`).  We prove that the piece
`Q = subPoly P l` is a **monotone mountain** (`piece_isMonoAt`): for some position `a`, the
vertices of `Q` read cyclically from position `a + 1` to position `a` are strictly
`ylexLT`-monotone, so the edge `a` of `Q` joins the maximum to the minimum and the other chain is
monotone.

## Proof

Let `m` be the position of the `ylexLT`-lowest vertex `v` of `Q`.

1. **Initial analysis** (`piece_initial`).  Near `v` the interior of `Q` lies above `v`
   (`IsPiece.locMin_lower_exterior`); pick a free point `p` of `P` in the interior of `Q` just
   above `v`, with trapezoid `D`, so that `v` is on the closed bottom side of `D` and the segment
   from `p` to `v` stays in the interior of `Q`.  A case analysis (the cell of `D` containing `p`,
   the position of `v` on the bottom side, the diagonal of `D`) shows that `v` is the lower
   endpoint of a side edge `e` of `D` whose upper endpoint `u` is a neighbour of `v` in `Q` — the
   future **base** — and that the other neighbour `w` of `v` in `Q` is in the left or right walk
   state of `Chazelle.Mountain.PieceSteps` with respect to `e`.  (Points of the bottom side just
   to the left of `v` are `ylexLT`-below `v`; if they were in the piece, an edge of `Q` would leave
   `v` to the left, below `v`.  Points of the bottom side just to the right of `v`, when `v` is the
   bottom vertex, would force an edge of `Q` along the bottom side to a vertex to the right of the
   rightmost bottom vertex.)
2. **The walk** (`walk_chain`, `mono_of_walk`).  Walking along `Q` from `v` away from `u`, each
   vertex other than `u` is in the walk state and not on `e` (the only vertices on `e` are `v` and
   `u`), so its next neighbour is strictly `ylexLT`-higher (`StateL.step`, `StateR.step`).  Hence
   the chain from `v` around to `u` is strictly increasing: `Q` is a monotone mountain with base
   `u v`.

## Main results

* `piece_isMonoAt`: `IsPiece P l → ∃ a < l.length, IsMonoAt (subPoly P l) a`.
* `piece_isMountainAt`: `IsPiece P l → ∃ a < l.length,
    IsMountainAt (subPoly P l) a ∨ IsMountainAt (subPoly P l.reverse) a`.
* `piece_isMountain` (the form used by the stack algorithm of `Chazelle.Mountain.Stack`):
  `IsPiece P l → ∃ s, IsMountain ((subPoly P l).rotate s) ∨
    IsMountain ((subPoly P l.reverse).rotate s)`.
* Reversal: `simple_subPoly_reverse`, `boundary_subPoly_reverse`, `filled_subPoly_reverse`,
  `vtx_subPoly_reverse` (the reversed piece is simple, with the same boundary and filled region;
  generic versions `rev_simple`, `rev_boundary`, `rev_filled`, `rev_chainInc`).
-/

namespace Chazelle.Mountain

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan Chazelle.Visibility
open Chazelle.EarClip (n_subPoly vtx_subPoly_getD)
open Chazelle.Existence (vtx_mem_boundary)
open Chazelle.Geometry (lerp lerp_fst lerp_snd lerp_zero lerp_one point_ext lerp_mem_segment
  continuous_lerp)

variable {k g c u m N uP w n : ℕ} {h y₁ y₂ : ℝ} {l : List ℕ}

variable {P : Polygon}

/-! ### Geometric helpers -/

/-- If a point `z` at the height of `v` but different from `v` lies on the segment from `v` to
`a`, then `a` is at the height of `v`, on the same side of `v` as `z`. -/
theorem ray_nbr {v a z : Point} (hz2 : z.2 = v.2) (hz1 : z.1 ≠ v.1)
    (h : z ∈ Chazelle.segment v a) : a.2 = v.2 ∧ 0 < (z.1 - v.1) * (a.1 - v.1) := by
  obtain ⟨t, ht0⟩ := h
  have e1 : z.1 - v.1 = t * (a.1 - v.1) := by
    grind
  have ha : a.1 - v.1 ≠ 0 := by
    grind
  refine ⟨?_, ?_⟩
  · grind
  · have htpos : 0 < t := by grind
    rw [e1, mul_assoc]
    exact mul_pos htpos (mul_self_pos.2 ha)

/-- **Segments to a vertex.**  Around a vertex `v` of a simple polygon there is a ball such that
for every interior point `p` in it, the half-open segment from `p` to `v` is interior. -/
theorem exists_ball_lerp_interior {Q : Polygon} (hQ : Q.Simple) (hk : k < Q.n) :
    ∃ r > 0, ∀ p ∈ ball (Q.vtx k) r, p ∈ Q.filled \ Q.boundary →
      ∀ s ∈ Ico 0 1, lerp p (Q.vtx k) s ∈ Q.filled \ Q.boundary := by
  set v := Q.vtx k with hv
  set a := Q.vtx (prevIdx Q k) with ha
  set b := Q.vtx ((k + 1) % Q.n) with hb
  obtain ⟨r₁, hr₁, hball⟩ := Chazelle.Existence.boundary_near_vtx hQ hk
  have hav : 0 < dist a v :=
    dist_pos.2 (simple_vtx_ne hQ (prevIdx_lt Q hk) hk (prevIdx_ne Q (simple_three_le hQ) hk))
  have hbv : 0 < dist b v := dist_pos.2 (simple_vtx_succ_ne hQ hk).symm
  set r := min r₁ (min (dist a v) (dist b v)) with hr
  refine ⟨r, by grind, fun p hp hpi => ?_⟩
  have hpv : dist p v < r := hp
  set S := lerp p v '' Ico 0 1 with hS
  intro s hs
  exact subset_interior_of_isPreconnected hQ (isPreconnected_Ico.image _ (continuous_lerp p v).continuousOn) (by
      rintro _ ⟨t, ht, rfl⟩ hxb
      rcases hball _ (ball_subset_ball (min_le_left _ _) ((show S ⊆ ball v r by
            rintro _ ⟨t, ht, rfl⟩
            rw [Geometry.lerp_eq_smul_add_smul]
            exact auto (convex_ball v r) hp (auto mem_ball_self) _ ht.1 (by ring)) ⟨t, ht, rfl⟩)) hxb with h | h
      · rw [Geometry.segment_comm] at h
        rcases mem_segment_or_far ht.2 h with h' | h'
        · apply hpi.2
          refine ⟨prevIdx Q k, prevIdx_lt Q hk, ?_⟩
          rw [edge_prevIdx Q hk, Geometry.segment_comm]
          omega
        grind
      · rcases mem_segment_or_far ht.2 h with h' | h'
        all_goals grind [Polygon.n, Polygon.edge, Polygon.vtx, Polygon.boundary]) ⟨0, by grind, lerp_zero p v⟩ hpi (by grind)

namespace TrapData

/-- Without inserted diagonal, the two cells are the whole region. -/
theorem cellL_eq_cellR (D : TrapData P) (h : ¬ D.NonAdj) : D.cellL = D.cellR := by
  grind [cellL, cellR]

section
variable (hP : P.Simple) (D : TrapData P) (h1 : D.y₁ < h) (h2 : h < D.y₂)
include hP h1 h2

/-- A point of the open left side edge is in the closure of the left cell. -/
theorem left_side_mem_closure : ((P.edgeX D.i h, h)) ∈ closure D.cellL :=
  D.mem_closure_cellL hP ⟨h1.le, h2.le, le_rfl, (D.isTrap.edgeX_lt hP D.free h1 h2).le⟩
    fun hna => (D.det_side hP hna h1 h2).1

/-- A point of the open right side edge is in the closure of the right cell. -/
theorem right_side_mem_closure : ((P.edgeX D.j h, h)) ∈ closure D.cellR :=
  D.mem_closure_cellR hP ⟨h1.le, h2.le, (D.isTrap.edgeX_lt hP D.free h1 h2).le, le_rfl⟩
    fun hna => (D.det_side hP hna h1 h2).2

end

end TrapData

/-- The points of an edge issued from its lower endpoint, just above that endpoint, are the
points of the line of the edge at heights just above. -/
theorem edge_pts_eventually (hNH : NonHoriz P g)
    (hseg : Chazelle.segment (P.vtx c) (P.vtx u) = P.edge g)
    (hcy : (P.vtx c).2 = y₁) (h12 : y₁ < y₂) (hu2 : y₂ ≤ (P.vtx u).2) :
    ∀ᶠ s in 𝓝[>] 0, ∃ h, y₁ < h ∧ h < y₂ ∧
      lerp (P.vtx c) (P.vtx u) s = ((P.edgeX g h, h)) := by
  set s₀ := (y₂ - y₁) / ((P.vtx u).2 - y₁) with hs₀def
  have hs₀ : 0 < s₀ := div_pos (by linarith) (by linarith)
  have hs₀1 : s₀ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
  have hsd : s * ((P.vtx u).2 - y₁) < y₂ - y₁ := by
    have := (lt_div_iff₀ (by linarith)).1 hs.2; linarith
  refine ⟨y₁ + s * ((P.vtx u).2 - y₁), by nlinarith [hs.1], by linarith, ?_⟩
  have hx := ((mem_edge_iff_edgeX hNH).1 (show lerp (P.vtx c) (P.vtx u) s ∈ P.edge g by
      grind [segment])).2
  grind

namespace TrapData

/-- **A vertex at a bottom corner.**  If the vertex `c` lies at the bottom end of the side edge `g`
(`g` is the left or the right side edge of `D`), then `c` is the lower endpoint of `g`; the other
endpoint `u` is adjacent to `c`, the only vertices on `g` are `c` and `u`, and just above `c` the
points of `g` are the points of the open side of the trapezoid. -/
theorem corner_edge (hP : P.Simple) (D : TrapData P) (hc : c < P.n)
    (hg : g = D.i ∨ g = D.j) (hcy : (P.vtx c).2 = D.y₁) (hcx : (P.vtx c).1 = P.edgeX g D.y₁) :
    ∃ u, u < P.n ∧ (u = (c + 1) % P.n ∨ c = (u + 1) % P.n) ∧
      Chazelle.segment (P.vtx c) (P.vtx u) = P.edge g ∧
      (∀ c', c' < P.n → P.vtx c' ∈ P.edge g → c' = c ∨ c' = u) ∧
      ∀ᶠ s in 𝓝[>] 0, ∃ h, D.y₁ < h ∧ h < D.y₂ ∧
        lerp (P.vtx c) (P.vtx u) s = ((P.edgeX g h, h)) := by
  obtain ⟨hgn, hNH, hbot⟩ :
      g < P.n ∧ NonHoriz P g ∧ edgeBot P g ≤ D.y₁ ∧ D.y₂ ≤ edgeTop P g := by
    rcases hg with rfl | rfl
    · exact ⟨D.isTrap.hi, D.isTrap.nhL, D.isTrap.botL, D.isTrap.topL⟩
    · exact ⟨D.isTrap.hj, D.isTrap.nhR, D.isTrap.botR, D.isTrap.topR⟩
  have_h12
  have hu2of : ∀ u : ℕ, edgeTop P g = max (P.vtx c).2 (P.vtx u).2 → D.y₂ ≤ (P.vtx u).2 := by
    grind
  rcases (simple_vtx_mem_edge_iff hP hc hgn).1 (auto (mem_edge_iff_edgeX hNH).2) with hgc | hgc
  · -- `g = c`
    have hseg : Chazelle.segment (P.vtx c) (P.vtx ((c + 1) % P.n)) = P.edge g := by
      grind [Polygon.edge]
    refine ⟨(c + 1) % P.n, succIdx_lt P hc, Or.inl rfl, hseg, ?_,
      edge_pts_eventually hNH hseg hcy h12 (hu2of _ (by grind [edgeTop]))⟩
    intro c' hc' hmem'
    rcases (simple_vtx_mem_edge_iff hP hc' hgn).1 hmem' with h | h
    · omega
    · right; rw [← prevIdx_succ P hc', ← h, hgc]
  · -- `g = prevIdx c`
    have hseg : Chazelle.segment (P.vtx c) (P.vtx (prevIdx P c)) = P.edge g := by
      rw [hgc]; unfold Polygon.edge; rw [prevIdx_succ P hc, Geometry.segment_comm]
    refine ⟨prevIdx P c, prevIdx_lt P hc, Or.inr (prevIdx_succ P hc).symm, hseg, ?_,
      edge_pts_eventually hNH hseg hcy h12 (hu2of _ (by
        rw [hgc]; unfold edgeTop; rw [prevIdx_succ P hc, max_comm]))⟩
    intro c' hc' hmem'
    rcases (simple_vtx_mem_edge_iff hP hc' hgn).1 hmem' with h | h
    · omega
    · left; rw [← prevIdx_succ P hc', ← h, hgc, prevIdx_succ P hc]

end TrapData

/-- **Recognising the base.**  If `u` is adjacent in `P` to the vertex at position `m` of the
piece and the points of the edge between them near that vertex are in the closure of a set of
interior points of the piece, then `u` is a neighbour of position `m` in the piece. -/
theorem IsPiece.base_nbr (hP : P.Simple) (hl : IsPiece P l)
    (hml : m < l.length) (hu : u < P.n)
    (hadj : u = (l.getD m 0 + 1) % P.n ∨ l.getD m 0 = (u + 1) % P.n) {S : Set Point}
    (hS : S ⊆ (P.subPoly l).filled \ (P.subPoly l).boundary)
    (hev : ∀ᶠ s in 𝓝[>] 0, lerp (P.vtx (l.getD m 0)) (P.vtx u) s ∈ closure S) :
    P.vtx u = (P.subPoly l).vtx (prevIdx (P.subPoly l) m) ∨
      P.vtx u = (P.subPoly l).vtx ((m + 1) % l.length) := by
  have hpe : IsPieceEdge P (l.getD m 0) u := hadj.elim Or.inl fun h => Or.inr (Or.inl h)
  apply hl.nbr_of_boundary hP hml hu hpe
  filter_upwards [hev, Ioo_mem_nhdsGT (show 0 < 1 by norm_num)] with s hs hs'
  exact hl.mem_boundary_of_closure hS (hl.getD_lt hml) hu hpe
    (lerp_mem_segment _ _ hs'.1.le hs'.2.le) hs

/-- A small positive number below three positive bounds. -/
theorem exists_small_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ ε, 0 < ε ∧ ε ≤ a ∧ ε < b ∧ ε < c := by
  refine ⟨min a (min b c) / 2, by positivity, ?_, ?_, ?_⟩
  all_goals grind

section
variable (hP : P.Simple) (hl : IsPiece P l)
include hP hl

/-- **Initial analysis at the lowest vertex of a piece.**  Let `m` be the position of the
`ylexLT`-lowest vertex of the piece `Q = subPoly P l`.  There are an edge `e` of `P` whose only
vertices are `l.getD m 0` and `uP`, where `P.vtx uP` is a neighbour of position `m` in `Q` (the
base), and a vertex `w` which is the other neighbour of position `m` in `Q` and is in the left or
the right walk state for `e`. -/
theorem piece_initial
    (hm : IsLocMin (P.subPoly l) m)
    (hmin : ∀ j < (P.subPoly l).n, j ≠ m → ylexLT ((P.subPoly l).vtx m) ((P.subPoly l).vtx j)) :
    ∃ e uP w, e < P.n ∧ uP < P.n ∧ w < P.n ∧
      (∀ c, c < P.n → P.vtx c ∈ P.edge e → c = l.getD m 0 ∨ c = uP) ∧
      (P.vtx uP = (P.subPoly l).vtx (prevIdx (P.subPoly l) m) ∨
        P.vtx uP = (P.subPoly l).vtx ((m + 1) % l.length)) ∧
      (P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) m) ∨
        P.vtx w = (P.subPoly l).vtx ((m + 1) % l.length)) ∧
      P.vtx w ≠ P.vtx uP ∧ (StateL P l e w ∨ StateR P l e w) := by
  set_Q
  have hQn : Q.n = l.length := by rw [hQdef, n_subPoly]
  have hmQ := hm.1
  have hml := hQn ▸ hmQ
  have hmP := hl.getD_lt hml
  set mP := l.getD m 0 with hmPdef
  set v := P.vtx mP with hvdef
  have hvm : Q.vtx m = v := IsPiece.vtx_eq hml
  have hn3 := simple_three_le hQ
  have hQn' : (m + 1) % Q.n = (m + 1) % l.length := by grind
  have hprevl := hQn ▸ prevIdx_lt Q hmQ
  have hnextl : (m + 1) % l.length < l.length := auto Nat.mod_lt
  -- the two neighbours are strictly above `v`
  have hnb : ∀ j, (j = prevIdx Q m ∨ j = (m + 1) % l.length) → ylexLT v (Q.vtx j) := by
    rintro j (rfl | rfl)
    · rw [← hvm]; exact hmin _ (prevIdx_lt Q hmQ) (prevIdx_ne Q hn3 hmQ)
    · rw [← hvm, ← hQn']
      exact hmin _ (succIdx_lt Q hmQ) (succIdx_ne Q hn3 hmQ)
  -- radii
  obtain ⟨rL, hrL, hLE⟩ := hl.locMin_lower_exterior hP hm
  obtain ⟨rB, hrB, hB⟩ := Chazelle.Existence.boundary_near_vtx hQ hmQ
  obtain ⟨rS, hrS, hSeg⟩ := exists_ball_lerp_interior hQ hmQ
  obtain ⟨rT, hrT, hTr⟩ := exists_ball_vtx_trapData hP hmP
  rw [hvm] at hLE hB hSeg
  rw [hQn'] at hB
  -- a boundary point on a horizontal ray from `v` lies on an edge of `Q` at `v`
  have hray : ∀ z : Point, z ∈ ball v rB → z ∈ Q.boundary → z.2 = v.2 → z.1 ≠ v.1 →
      ∃ j, (j = prevIdx Q m ∨ j = (m + 1) % l.length) ∧ (Q.vtx j).2 = v.2 ∧
        0 < (z.1 - v.1) * ((Q.vtx j).1 - v.1) := by
    intro z hz hzb hz2 hz1
    rcases hB z hz hzb with h | h
    · rw [Geometry.segment_comm] at h
      grind [ray_nbr]
    grind [ray_nbr]
  -- the left ray from `v` is not in the piece
  have hleft : ∀ ε, 0 < ε → ε < rL → ε < rB → ((v.1 - ε, v.2) : Point) ∈ Q.filled → False := by
    intro ε hε h1 h2 hz
    have hzL : ((v.1 - ε, v.2) : Point) ∈ ball v rL := by
      rw [mem_ball_iff_abs]
      grind
    have hzB : ((v.1 - ε, v.2) : Point) ∈ ball v rB := by
      rw [mem_ball_iff_abs]
      grind
    have hlt : ylexLT ((v.1 - ε, v.2) : Point) v := auto Or.inr
    have hzb : ((v.1 - ε, v.2) : Point) ∈ Q.boundary := by
      grind
    obtain ⟨j, hj, hj2, hj1⟩ := auto hray _ hzB hzb rfl
    have hjlt : (Q.vtx j).1 < v.1 := by
      nlinarith
    exact ylexLT_asymm (hnb j hj) (auto Or.inr)
  -- an interior point near `v`, above `v`
  set r := min (min rL rB) (min rS rT) with hr
  have hr0 : 0 < r := lt_min (lt_min hrL hrB) (lt_min hrS hrT)
  have hrL' : r ≤ rL := (min_le_left _ _).trans (min_le_left _ _)
  have hrS' : r ≤ rS := (min_le_right _ _).trans (min_le_left _ _)
  have hrT' : r ≤ rT := (min_le_right _ _).trans (min_le_right _ _)
  have hvb : v ∈ Q.boundary := by rw [← hvm]; exact vtx_mem_boundary Q hmQ
  obtain ⟨z, hzi, hzd⟩ :=
    Metric.mem_closure_iff.1 (boundary_subset_closure_interior hQ hvb) r hr0
  have hzball : z ∈ ball v r := by rw [mem_ball, dist_comm]; omega
  have hvz : ylexLT v z := by
    rcases ylexLT_trichotomy z v with h | h | h
    · exact absurd hzi (hLE z (ball_subset_ball hrL' hzball) h)
    all_goals grind
  -- a free point of `P` above `v`, and its trapezoid
  have hUo : IsOpen (ball v r ∩ (Q.filled \ Q.boundary)) :=
    isOpen_ball.inter (isOpen_filled_sdiff_boundary hQ)
  obtain ⟨p, ⟨hpb, hpi⟩, hpf, -, hp2⟩ :=
    auto exists_free_of_isOpen hP hUo _ (hl.interior_subset hzi)
  have hvp : v.2 < p.2 := by
    grind [ylexLT]
  obtain ⟨D, -, hpD, hvD, -⟩ := hTr p (ball_subset_ball hrT' hpb) hpf
  have hmS := auto D.mem_bot_of_lt
  have hvc : v ∈ closedTrap P D.i D.j D.y₁ D.y₂ := closure_trapSet_subset _ _ _ _ _ hvD
  have hseg : ∀ s ∈ Ico 0 1,
      lerp p v s ∈ Q.filled \ Q.boundary ∧ lerp p v s ∈ D.region := by
    intro s hs
    refine ⟨hSeg p (ball_subset_ball hrS' hpb) hpi s hs, ?_⟩
    have e : lerp p v s = lerp v p (1 - s) := by
      grind
    rw [e]
    exact auto lerp_mem_trapSet
  -- common facts
  have_h12
  have hvy : v.2 = D.y₁ := hmS.2.1
  have hvi : P.edgeX D.i D.y₁ ≤ v.1 := hmS.2.2.1
  have hvj : v.1 ≤ P.edgeX D.j D.y₁ := hmS.2.2.2
  obtain_hbmem
  have hvbx : v.1 ≤ (P.vtx D.bot).1 := hbmax mP hmS
  have hfilled : ∀ {S : Set Point}, S ⊆ Q.filled \ Q.boundary → ∀ {x : Point},
      x ∈ closure S → x ∈ Q.filled :=
    fun hS _ hx => (isClosed_filled _).closure_subset (closure_mono (fun y hy => (hS hy).1) hx)
  -- the right ray from `v`, when `v` is the bottom vertex
  have hright : mP = D.bot → v.1 < P.edgeX D.j D.y₁ →
      (∀ ε, 0 < ε → ε ≤ P.edgeX D.j D.y₁ - v.1 → ((v.1 + ε, D.y₁) : Point) ∈ Q.filled) →
      False := by
    intro hmb hvlt hfill
    obtain ⟨ε, hε0, hε1, hεL, hεB⟩ := exists_small_pos (by linarith : 0 < P.edgeX D.j D.y₁ - v.1)
      hrL hrB
    have hzB : ((v.1 + ε, D.y₁) : Point) ∈ ball v rB := by
      rw [mem_ball_iff_abs]
      simp only [add_sub_cancel_left, ← hvy, sub_self, abs_zero]
      exact ⟨by rw [abs_of_pos hε0]; omega, hrB⟩
    have hznot : ((v.1 + ε, D.y₁) : Point) ∉ Q.filled \ Q.boundary := by
      intro hzi'
      obtain ⟨ρ, hρ, hρs⟩ :=
        Metric.isOpen_iff.1 (isOpen_filled_sdiff_boundary hQ) _ hzi'
      set δ := min ρ rL / 2 with hδ
      have hδ0 : 0 < δ := by positivity
      have hδρ : δ < ρ := by have := min_le_left ρ rL; linarith
      have h1 : ((v.1 + ε, D.y₁ - δ) : Point) ∈ ball ((v.1 + ε, D.y₁) : Point) ρ := by
        rw [mem_ball_iff_abs]
        simp only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg]
        exact ⟨hρ, by rw [abs_of_pos hδ0]; omega⟩
      have h2 : ((v.1 + ε, D.y₁ - δ) : Point) ∈ ball v rL := by
        rw [mem_ball_iff_abs]
        simp only [add_sub_cancel_left, ← hvy]
        refine ⟨by rw [abs_of_pos hε0]; omega, ?_⟩
        rw [show v.2 - δ - v.2 = -δ by ring, abs_neg, abs_of_pos hδ0]; grind
      exact hLE _ h2 (auto Or.inl) (hρs h1)
    have hzb : ((v.1 + ε, D.y₁) : Point) ∈ Q.boundary := by
      grind
    obtain ⟨j, hj, hj2, hj1⟩ := auto hray
    have hja : v.1 < (Q.vtx j).1 := by
      nlinarith
    have hjl : j < l.length := by
      omega
    have haP := hl.getD_lt hjl
    have hjv : Q.vtx j = P.vtx (l.getD j 0) := IsPiece.vtx_eq hjl
    rw [hjv] at hj2 hja
    have hpe : IsPieceEdge P mP (l.getD j 0) := by
      rcases hj with rfl | rfl
      · have h := hl.edge_at hprevl
        have hs : (prevIdx Q m + 1) % l.length = m := by
          have := prevIdx_succ Q hmQ; grind
        rw [hs] at h
        exact h.symm
      · exact hl.edge_at hml
    have hax : (P.vtx (l.getD j 0)).1 ≤ P.edgeX D.j D.y₁ := by
      by_contra hgt
      push Not at hgt
      have hs₀ : ((P.edgeX D.j D.y₁, D.y₁) : Point) ∈ Chazelle.segment v (P.vtx (l.getD j 0)) :=
        horiz_mem_segment hvy (hj2.trans hvy) (min_le_of_left_le hvj)
          (le_max_of_le_right hgt.le)
      have hs₀e : ((P.edgeX D.j D.y₁, D.y₁) : Point) ∈ P.edge D.j :=
        D.isTrap.mem_edgeR le_rfl h12.le rfl
      have hs₀v : ((P.edgeX D.j D.y₁, D.y₁) : Point) ≠ v := by grind
      have hs₀a : ((P.edgeX D.j D.y₁, D.y₁) : Point) ≠ P.vtx (l.getD j 0) := by grind
      rcases hpe.edge_of_mem_boundary hP hmP haP hs₀ hs₀v hs₀a D.isTrap.hj hs₀e with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · apply D.isTrap.nhR
        grind
      · apply D.isTrap.nhR
        grind
    have haS : l.getD j 0 ∈ P.sideVtxSet D.i D.j D.y₁ :=
      ⟨haP, hj2.trans hvy, by linarith, hax⟩
    grind
  -- the cell of `D` containing `p`
  have hcase : (D.NonAdj ∧ det (P.vtx D.bot) (P.vtx D.top) p < 0) ∨ p ∈ D.cellL := by
    by_cases hna : D.NonAdj
    · rcases lt_trichotomy (det (P.vtx D.bot) (P.vtx D.top) p) 0 with h | h | h
      · grind
      · exfalso
        exact hl.not_diag _ (Or.inl (D.diag_mem_trapDiagonals hna)) p
          (by rw [interior_filled hQ]; omega) (auto D.mem_diagSeg_of_det)
      · exact Or.inr ⟨hpD, fun _ => h⟩
    · exact Or.inr ⟨hpD, by grind⟩
  rcases hcase with ⟨hna, hneg⟩ | hpL
  · -- `p` is right of the diagonal: the base is the right side edge
    have hSR := D.cellR_subset_intQ hP hl ⟨hpD, fun _ => hneg⟩ hpi
    have hmb : mP = D.bot := by
      by_contra hne
      have hvlt : v.1 < (P.vtx D.bot).1 := lt_of_le_of_ne hvbx fun h => hne
        (simple_vtx_inj hP hmP hbmem.1 (point_ext h (hvy.trans hbmem.2.1.symm)))
      have hdv : 0 < det (P.vtx D.bot) (P.vtx D.top) v := by
        rw [D.det_bot_top hP, hvy]; nlinarith
      set dp := det (P.vtx D.bot) (P.vtx D.top) p with hdp
      set dv := det (P.vtx D.bot) (P.vtx D.top) v with hdv'
      have hden : dp - dv < 0 := by linarith
      have hs0 : 0 < dp / (dp - dv) := div_pos_of_neg_of_neg hneg hden
      have hs1 : dp / (dp - dv) < 1 := (div_lt_one_of_neg hden).2 (by linarith)
      have hdet0 : det (P.vtx D.bot) (P.vtx D.top) (lerp p v (dp / (dp - dv))) = 0 := by
        grind
      obtain ⟨hz1, hz2⟩ := hseg _ ⟨hs0.le, hs1⟩
      exact hl.not_diag _ (Or.inl (D.diag_mem_trapDiagonals hna)) _
        (by rw [interior_filled hQ]; omega) (auto D.mem_diagSeg_of_det)
    have hvcorner : v.1 = P.edgeX D.j D.y₁ := by
      by_contra hne
      apply hright hmb (lt_of_le_of_ne hvj hne)
      intro ε hε hεle
      apply hfilled hSR
      refine D.mem_closure_cellR hP (D.mem_closedTrap_bot (by linarith) (by linarith))
        fun _ => ?_
      rw [D.det_bot_top hP, ← hmb]
      nlinarith
    obtain ⟨u, hu, hadj, -, hon, hev⟩ := D.corner_edge hP hmP (Or.inr rfl) hvy hvcorner
    have hunbr := hl.base_nbr hP hml hu hadj hSR (hev.mono fun s ⟨h, h1, h2, he⟩ => by
      rw [he]; exact D.right_side_mem_closure hP h1 h2)
    have hwnbr := D.bot_top_nbr hP hl hml hmb (Or.inr hSR)
    refine ⟨D.j, u, D.top, D.isTrap.hj, hu, D.top_lt hP, hon, hunbr, hwnbr, ?_,
      Or.inr ⟨D, rfl, hSR, Or.inr (D.isTrap.topVtx_mem hP D.free)⟩⟩
    intro h
    have htu := simple_vtx_inj hP (D.top_lt hP) hu h
    rcases hadj with h' | h'
    · exact auto hna.2
    · exact auto hna.1
  · -- `p` is in the left cell: the base is the left side edge (or the right one)
    have hSL := auto D.cellL_subset_intQ
    have hvcornerL : v.1 = P.edgeX D.i D.y₁ := by
      by_contra hne
      obtain ⟨ε, hε0, hε1, hεL, hεB⟩ := exists_small_pos (by grind : 0 < v.1 - P.edgeX D.i D.y₁)
        hrL hrB
      apply hleft ε hε0 hεL hεB
      rw [hvy]
      apply hfilled hSL
      refine D.mem_closure_cellL hP (D.mem_closedTrap_bot (by linarith) (by linarith))
        fun _ => ?_
      rw [D.det_bot_top hP]
      nlinarith
    obtain ⟨u₀, hu₀, hadj₀, hseg₀, hon₀, hev₀⟩ := D.corner_edge hP hmP (Or.inl rfl) hvy hvcornerL
    have hu₀nbr := hl.base_nbr hP hml hu₀ hadj₀ hSL (hev₀.mono fun s ⟨h, h1, h2, he⟩ => by
      rw [he]; exact D.left_side_mem_closure hP h1 h2)
    by_cases hmb : mP = D.bot
    · by_cases hna : D.NonAdj
      · have hwnbr := D.bot_top_nbr hP hl hml hmb (Or.inl hSL)
        refine ⟨D.i, u₀, D.top, D.isTrap.hi, hu₀, D.top_lt hP, hon₀, hu₀nbr, hwnbr, ?_,
          Or.inl ⟨D, rfl, hSL, Or.inr rfl⟩⟩
        intro h
        have htu := simple_vtx_inj hP (D.top_lt hP) hu₀ h
        rcases hadj₀ with h' | h'
        · exact auto hna.2
        · exact auto hna.1
      · -- no diagonal: `v` is both bottom corners
        have hvj' : v.1 = P.edgeX D.j D.y₁ := by
          by_contra hne
          apply hright hmb (lt_of_le_of_ne hvj hne)
          intro ε hε hεle
          exact hfilled hSL (D.mem_closure_cellL hP
            (D.mem_closedTrap_bot (by linarith) (by linarith)) (by grind))
        obtain ⟨u₁, hu₁, hadj₁, hseg₁, hon₁, hev₁⟩ :=
          D.corner_edge hP hmP (Or.inr rfl) hvy hvj'
        have hSR : D.cellR ⊆ Q.filled \ Q.boundary := by
          rw [← D.cellL_eq_cellR hna]; omega
        have hu₁nbr := hl.base_nbr hP hml hu₁ hadj₁ hSR (hev₁.mono fun s ⟨h, h1, h2, he⟩ => by
          rw [he]; exact D.right_side_mem_closure hP h1 h2)
        have hvu₀ : v ≠ P.vtx u₀ := by
          have hpe : IsPieceEdge P mP u₀ := hadj₀.elim Or.inl fun h => Or.inr (Or.inl h)
          exact hpe.vtx_ne hP hmP hu₀
        have hu01 : P.vtx u₀ ≠ P.vtx u₁ := by
          intro h
          have hne := D.isTrap.ne hP D.free.1
          have hm0 : lerp v (P.vtx u₀) (1 / 2) ∈ P.edge D.i := by
            rw [← hseg₀]; exact auto lerp_mem_segment
          have hm1 : lerp v (P.vtx u₀) (1 / 2) ∈ P.edge D.j := by
            grind
          have hce := (hP.2.2 D.i D.j D.isTrap.hi D.isTrap.hj hne).subset ⟨hm0, hm1⟩
          have hends : ∀ k, (k = D.i ∨ k = (D.i + 1) % P.n) → k = mP ∨ k = u₀ := by
            intro k hk
            refine hon₀ k ?_ ?_
            · rcases hk with rfl | rfl
              · exact D.isTrap.hi
              · exact succIdx_lt P D.isTrap.hi
            · rcases hk with rfl | rfl
              · exact Geometry.left_mem_segment _ _
              · exact Geometry.right_mem_segment _ _
          have hmid : ∀ k, (k = D.i ∨ k = (D.i + 1) % P.n) →
              lerp v (P.vtx u₀) (1 / 2) = P.vtx k → False := by
            intro k hk h'
            rcases hends k hk with h'' | h''
            · rw [h''] at h'; exact auto lerp_ne_left
            · rw [h''] at h'; exact auto lerp_ne_right
          rcases hce.1 with h' | h'
          · exact hmid _ (Or.inl rfl) h'
          · exact hmid _ (Or.inr rfl) h'
        have hwnbr := D.bot_top_nbr hP hl hml hmb (Or.inl hSL)
        have htop : P.vtx D.top = P.vtx u₀ ∨ P.vtx D.top = P.vtx u₁ := by
          rcases hu₀nbr with h0 | h0 <;> rcases hu₁nbr with h1 | h1 <;> rcases hwnbr with h2 | h2 <;> grind
        rcases htop with h | h
        · refine ⟨D.j, u₁, D.top, D.isTrap.hj, hu₁, D.top_lt hP, hon₁, hu₁nbr, hwnbr,
            by rwa [h], Or.inr ⟨D, rfl, hSR, Or.inr (D.isTrap.topVtx_mem hP D.free)⟩⟩
        · refine ⟨D.i, u₀, D.top, D.isTrap.hi, hu₀, D.top_lt hP, hon₀, hu₀nbr, hwnbr,
            by rw [h]; exact hu01.symm, Or.inl ⟨D, rfl, hSL, Or.inr rfl⟩⟩
    · obtain ⟨w, hwS, hwx, hwnbr⟩ := auto D.bot_right_nbr hP hl hml rfl
      refine ⟨D.i, u₀, w, D.isTrap.hi, hu₀, hwS.1, hon₀, hu₀nbr, hwnbr, ?_,
        Or.inl ⟨D, rfl, hSL, Or.inl hwS⟩⟩
      intro h
      have hwe : P.vtx w ∈ P.edge D.i := by
        rw [h, ← hseg₀]; exact Geometry.right_mem_segment _ _
      have hx := ((mem_edge_iff_edgeX D.isTrap.nhL).1 hwe).2
      rw [hwS.2.1] at hx
      linarith

/-! ### The walk -/

/-- **The walk.**  Let `f` enumerate positions of the piece such that the two neighbours of
`f (k + 1)` are `f k` and `f (k + 2)`, and let `St` be a predicate on vertices of `P` such that
every vertex `f k` (`1 ≤ k ≤ n - 2`) satisfying `St` has a neighbour, strictly `ylexLT`-above it,
satisfying `St`.  If `f 1` satisfies `St` and is above `f 0`, the vertices `f 0, f 1, …, f (n-1)`
are strictly increasing. -/
theorem walk_chain (St : ℕ → Prop)
    (f : ℕ → ℕ) (hf : ∀ k, f k < l.length)
    (hnb : ∀ k, k + 2 < l.length →
      ((P.subPoly l).vtx (f k) = (P.subPoly l).vtx (prevIdx (P.subPoly l) (f (k + 1))) ∧
        (P.subPoly l).vtx (f (k + 2)) = (P.subPoly l).vtx ((f (k + 1) + 1) % l.length)) ∨
      ((P.subPoly l).vtx (f k) = (P.subPoly l).vtx ((f (k + 1) + 1) % l.length) ∧
        (P.subPoly l).vtx (f (k + 2)) = (P.subPoly l).vtx (prevIdx (P.subPoly l) (f (k + 1)))))
    (htr : ∀ k, 1 ≤ k → k + 2 ≤ l.length → St (l.getD (f k) 0) →
      ∃ w, w < P.n ∧ St w ∧ ylexLT (P.vtx (l.getD (f k) 0)) (P.vtx w) ∧
        (P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) (f k)) ∨
          P.vtx w = (P.subPoly l).vtx ((f k + 1) % l.length)))
    (h1 : St (l.getD (f 1) 0))
    (h01 : ylexLT ((P.subPoly l).vtx (f 0)) ((P.subPoly l).vtx (f 1))) :
    ∀ k, k + 1 < l.length →
      ylexLT ((P.subPoly l).vtx (f k)) ((P.subPoly l).vtx (f (k + 1))) := by
  set Q := P.subPoly l with hQdef
  have main : ∀ k, 1 ≤ k → k < l.length →
      St (l.getD (f k) 0) ∧ ylexLT (Q.vtx (f (k - 1))) (Q.vtx (f k)) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · grind
      · obtain ⟨hSt, hlt⟩ := auto ih
        obtain ⟨w, hw, hStw, hcw, hnbw⟩ := auto htr k
        rw [← show Q.vtx (f k) = P.vtx (l.getD (f k) 0) from IsPiece.vtx_eq (hf k)] at hcw
        have hn := auto hnb (k - 1)
        rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hn
        have hw' : P.vtx w = Q.vtx (f (k + 1)) := by
          rcases hn with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hnbw with h | h
          · rw [h.trans ha.symm] at hcw
            exact absurd hcw (ylexLT_asymm hlt)
          · grind
          · grind
          · rw [h.trans ha.symm] at hcw
            exact absurd hcw (ylexLT_asymm hlt)
        refine ⟨?_, ?_⟩
        · have hwe :=
            simple_vtx_inj hP hw (hl.getD_lt (hf _)) (hw'.trans (IsPiece.vtx_eq (hf _)))
          grind
        grind
  grind

end

/-- The predecessor of a residue. -/
theorem prevIdx_mod_add_sub {Q : Polygon} (hQN : Q.n = N) (hN : 0 < N) (x : ℕ) :
    prevIdx Q (x % N) = (x + (N - 1)) % N := by
  unfold prevIdx
  rw [hQN, show x % N + N - 1 = x % N + (N - 1) by omega, Nat.mod_add_mod]

section
variable (hP : P.Simple) (hl : IsPiece P l)
include hP hl

/-- **Monotonicity from the walk.**  Let `m` be the position of the lowest vertex of the piece,
`uP` one neighbour of position `m` and `w` the other one, and `St` a walk predicate satisfied by
`w` and propagated upwards from every vertex other than `l.getD m 0` and `uP`.  Then the piece is
a monotone mountain (in one of the two orientations). -/
theorem mono_of_walk
    (hml : m < l.length)
    (hmin : ∀ j < l.length, j ≠ m → ylexLT ((P.subPoly l).vtx m) ((P.subPoly l).vtx j))
    (St : ℕ → Prop) (huP : uP < P.n) (hw : w < P.n)
    (hstep : ∀ k, k < l.length → l.getD k 0 ≠ l.getD m 0 → l.getD k 0 ≠ uP →
      St (l.getD k 0) → ∃ w', w' < P.n ∧ St w' ∧ ylexLT (P.vtx (l.getD k 0)) (P.vtx w') ∧
        (P.vtx w' = (P.subPoly l).vtx (prevIdx (P.subPoly l) k) ∨
          P.vtx w' = (P.subPoly l).vtx ((k + 1) % l.length)))
    (hu : P.vtx uP = (P.subPoly l).vtx (prevIdx (P.subPoly l) m) ∨
      P.vtx uP = (P.subPoly l).vtx ((m + 1) % l.length))
    (hwn : P.vtx w = (P.subPoly l).vtx (prevIdx (P.subPoly l) m) ∨
      P.vtx w = (P.subPoly l).vtx ((m + 1) % l.length))
    (hwu : P.vtx w ≠ P.vtx uP) (hSt : St w) :
    ∃ a < l.length, IsMonoAt (P.subPoly l) a := by
  set Q := P.subPoly l with hQdef
  set N := l.length with hNdef
  have hQn : Q.n = N := by rw [hQdef, n_subPoly]
  have hN3 := hQn ▸ simple_three_le hl.simple
  have hN0 : 0 < N := by omega
  have hmQ := hQn ▸ hml
  have hprevN : prevIdx Q m = (m + (N - 1)) % N := by
    grind [prevIdx]
  -- vertices at positions
  have hvtx : ∀ {k}, k < N → Q.vtx k = P.vtx (l.getD k 0) := IsPiece.vtx_eq
  have hidx : ∀ {k c}, k < N → c < P.n → P.vtx c = Q.vtx k → c = l.getD k 0 :=
    fun hk hc h => auto simple_vtx_inj hP hc (hl.getD_lt hk)
  rcases hu with hu | hu
  · -- forward walk: the base is the edge from position `m - 1` to position `m`
    set f : ℕ → ℕ := fun k => (m + k) % N with hfdef
    have hf : ∀ k, f k < N := fun k => Nat.mod_lt _ hN0
    have hfinj : ∀ k k', k < N → k' < N → f k = f k' → k = k' := fun k k' hk hk' h =>
      Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' m h) hk hk'
    have hf0 : f 0 = m := by exact Nat.mod_eq_of_lt hml
    have chain := walk_chain hP hl St f hf
      (fun k _ => Or.inl ⟨by
          congr 1
          rw [show f (k + 1) = (m + k + 1) % N by grind,
            prevIdx_mod_add_sub hQn hN0, show m + k + 1 + (N - 1) = m + k + N by omega,
            Nat.add_mod_right],
        by
          grind⟩)
      (fun k hk1 hk2 hSk => by
        refine hstep (f k) (hf k) (fun h => ?_) (fun h => ?_) hSk
        · have := auto hfinj k 0 _ _ ((hl.getD_inj (hf k) hml h).trans hf0.symm)
          omega
        · have hu' := hidx (prevIdx_lt Q hmQ |>.trans_eq hQn) huP hu
          rw [← h] at hu'
          have := auto hfinj k (N - 1) _ _
            ((hl.getD_inj (hf k) (prevIdx_lt Q hmQ |>.trans_eq hQn) hu').trans (show f (N - 1) = prevIdx Q m by grind).symm)
          omega)
      (by grind)
      (by
        rw [hf0]
        refine hmin _ (hf 1) fun h => ?_
        have := auto hfinj 1 0 _ _ (h.trans hf0.symm)
        omega)
    refine ⟨prevIdx Q m, prevIdx_lt Q hmQ |>.trans_eq hQn, hl.simple, prevIdx_lt Q hmQ, Or.inl ?_⟩
    intro p hp
    have hpos : ∀ q, (prevIdx Q m + 1 + q) % Q.n = f q := by
      intro q
      rw [← Nat.mod_add_mod, prevIdx_succ Q hmQ, hQn]
    rw [hpos, hpos]
    grind
  · -- backward walk: the base is the edge from position `m` to position `m + 1`
    set f : ℕ → ℕ := fun k => (m + (N - 1) * k) % N with hfdef
    have hf : ∀ k, f k < N := fun k => Nat.mod_lt _ hN0
    have hkey : ∀ k, (f k + k) % N = m % N := by
      intro k
      rw [Nat.mod_add_mod, show m + (N - 1) * k + k = m + N * k by
        rwd [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel],
        Nat.add_mul_mod_self_left]
    have hfeq : ∀ k x, x < N → (x + k) % N = m % N → f k = x := by
      intro k x hx h
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' k ((hkey k).trans h.symm)) (hf k) hx
    have hfinj : ∀ k k', k < N → k' < N → f k = f k' → k = k' := by
      intro k k' hk hk' h
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ (by
          show (f k + k) % N = (f k + k') % N
          grind)) hk hk'
    have hf0 : f 0 = m := by exact Nat.mod_eq_of_lt hml
    have hnext : ∀ k, (f (k + 1) + 1) % N = f k := by
      intro k
      symm
      apply hfeq _ _ (Nat.mod_lt _ hN0)
      grind
    have hprev : ∀ k, prevIdx Q (f (k + 1)) = f (k + 2) := by
      grind [prevIdx_mod_add_sub]
    have chain := walk_chain hP hl St f hf
      (fun k _ => Or.inr ⟨by grind, by grind⟩)
      (fun k hk1 hk2 hSk => by
        refine hstep (f k) (hf k) (fun h => ?_) (fun h => ?_) hSk
        · have := auto hfinj k 0 _ _ ((hl.getD_inj (hf k) hml h).trans hf0.symm)
          omega
        · have hu' := hidx (Nat.mod_lt _ hN0) huP hu
          rw [← h] at hu'
          have := auto hfinj k (N - 1) _ _
            ((hl.getD_inj (hf k) (Nat.mod_lt _ hN0) hu').trans (show f (N - 1) = (m + 1) % N by
              apply hfeq _ _ (Nat.mod_lt _ hN0)
              rw [Nat.mod_add_mod, show m + 1 + (N - 1) = m + N by omega, Nat.add_mod_right]).symm)
          omega)
      (by
        have := auto hidx (hf 1); grind)
      (by
        rw [hf0]
        refine hmin _ (hf 1) fun h => ?_
        grind)
    refine ⟨m, hml, hl.simple, hmQ, Or.inr ?_⟩
    intro p hp
    rw [hQn] at hp ⊢
    have e1 : (m + 1 + (p + 1)) % N = f (N - 2 - p) := by
      symm
      apply hfeq _ _ (Nat.mod_lt _ hN0)
      rw [Nat.mod_add_mod, show m + 1 + (p + 1) + (N - 2 - p) = m + N by omega, Nat.add_mod_right]
    have e2 : (m + 1 + p) % N = f (N - 2 - p + 1) := by
      symm
      apply hfeq _ _ (Nat.mod_lt _ hN0)
      rw [Nat.mod_add_mod, show m + 1 + p + (N - 2 - p + 1) = m + N by omega, Nat.add_mod_right]
    grind

/-- **The mountain decomposition theorem.**  Every piece of the subdivision of a simple polygon
`P` by the inserted diagonals `allDiagonals P` is a monotone mountain: for some position `a`,
the vertices of the piece read cyclically from position `a + 1` to position `a` are strictly
`ylexLT`-increasing or strictly `ylexLT`-decreasing (so the edge `a` of the piece is its base). -/
theorem piece_isMonoAt :
    ∃ a < l.length, IsMonoAt (P.subPoly l) a := by
  set_Q
  have hQn : Q.n = l.length := by rw [hQdef, n_subPoly]
  obtain ⟨m, hm, hmin⟩ := exists_isLocMin hQ
  obtain ⟨e, uP, w, he, huP, hw, hon, hu, hwn, hwu, hst⟩ := piece_initial hP hl hm hmin
  have hnot : ∀ c, c < P.n → c ≠ l.getD m 0 → c ≠ uP → P.vtx c ∉ P.edge e := by
    grind
  rcases hst with hst | hst
  · exact auto mono_of_walk hP hl (hQn ▸ hm.1) _ (StateL P l e) huP hw
      fun k hk h1 h2 hSk => StateL.step hP hl he hk rfl hSk
        (hnot _ (hl.getD_lt hk) h1 h2)
  · exact auto mono_of_walk hP hl (hQn ▸ hm.1) _ (StateR P l e) huP hw
      fun k hk h1 h2 hSk => StateR.step hP hl he hk rfl hSk
        (hnot _ (hl.getD_lt hk) h1 h2)

end

/-! ### Reversing the orientation of a piece -/

/-- The index of the edge of `Q` carrying edge `k` of the reversed polygon (`n` vertices). -/
def revEdge (n k : ℕ) : ℕ := if k + 1 < n then n - 2 - k else n - 1

attribute [grind =] revEdge

section
variable (hk : k < n)
include hk

/-- `revEdge n` maps indices below `n` to indices below `n`. -/
theorem revEdge_lt : revEdge n k < n := by
  grind

/-- `revEdge n` is an involution on indices below `n`. -/
theorem revEdge_revEdge : revEdge n (revEdge n k) = k := by
  grind

end

section Reverse

variable {Q R : Polygon}

section
variable (hn : R.n = Q.n) (hv : ∀ k < Q.n, R.vtx k = Q.vtx (Q.n - 1 - k))
include hn hv

/-- The endpoints of edge `k` of a reversed polygon `R` (`R.vtx k = Q.vtx (n - 1 - k)`) are the
endpoints of edge `revEdge n k` of `Q`, in the opposite order. -/
theorem rev_endpoints
    (hk : k < Q.n) :
    R.vtx k = Q.vtx ((revEdge Q.n k + 1) % Q.n) ∧
      R.vtx ((k + 1) % R.n) = Q.vtx (revEdge Q.n k) := by
  rw [hn]
  unfold revEdge
  split_ifs with h
  · rwd [Nat.mod_eq_of_lt, Nat.mod_eq_of_lt h, hv k hk,
      hv (k + 1) h]
    grind
  · rwd [show Q.n - 1 + 1 = Q.n by omega, Nat.mod_self, show k + 1 = Q.n by omega, Nat.mod_self,
      hv k hk, hv]
    grind

/-- Edge `k` of the reversed polygon is edge `revEdge n k` of `Q`. -/
theorem rev_edge
    (hk : k < Q.n) : R.edge k = Q.edge (revEdge Q.n k) := by
  obtain ⟨e1, e2⟩ := auto rev_endpoints
  unfold Polygon.edge
  rw [e1, e2, Geometry.segment_comm]

/-- **A reversed polygon has the same boundary.** -/
theorem rev_boundary :
    R.boundary = Q.boundary := by
  ext p
  constructor
  · rintro ⟨k, hk, hp⟩
    rw [hn] at hk
    exact ⟨_, revEdge_lt hk, by rw [← auto rev_edge]; omega⟩
  · rintro ⟨j, hj⟩
    refine ⟨revEdge Q.n j, by grind, ?_⟩
    grind [revEdge_lt, revEdge_revEdge, rev_edge]

/-- **A reversed polygon has the same filled region.** -/
theorem rev_filled :
    R.filled = Q.filled := by
  unfold Polygon.filled
  rw [rev_boundary hn hv]

/-- **A reversed simple polygon is simple.** -/
theorem rev_simple
    (hQ : Q.Simple) : R.Simple := by
  refine ⟨hn ▸ hQ.1, fun i j hi hj h => ?_, fun i j hi hj hij => ?_⟩
  · rw [hn] at hi hj
    rw [hv i hi, hv j hj] at h
    have := hQ.2.1 _ _ (by omega) (by omega) h
    omega
  · rw [hn] at hi hj
    rw [auto rev_edge, rev_edge hn hv hj, auto hQ.2.2 _ _ (revEdge_lt hi) (revEdge_lt hj)]
    obtain ⟨a1⟩ := rev_endpoints hn hv hi
    obtain ⟨b1⟩ := auto rev_endpoints
    ext p
    unfold Polygon.commonEndpoints
    grind

end

/-- Two residues adding up to `n - 1` modulo `n`. -/
theorem eq_sub_of_add_mod {v : ℕ} (hu : u < N) (hv : v < N)
    (h : (u + v) % N = (N - 1) % N) : u = N - 1 - v := by
  rw [Nat.mod_eq_of_lt (show N - 1 < N by omega)] at h
  rcases Nat.lt_or_ge (u + v) N with h' | h'
  · rw_mod_eq_of_lt_2
  · rw [Nat.mod_eq_sub_mod h', auto Nat.mod_eq_of_lt] at h; omega

/-- **A decreasing chain becomes increasing after reversal.** -/
theorem rev_chainInc (hn : R.n = Q.n) (hv : ∀ k < Q.n, R.vtx k = Q.vtx (Q.n - 1 - k))
    (h3 : 3 ≤ Q.n) {a : ℕ} (ha : a < Q.n) (h : ChainDec Q a) :
    ChainInc R ((2 * Q.n - 2 - a) % Q.n) := by
  set N := Q.n with hN
  intro p hp
  rw [hn] at hp ⊢
  have hN0 : 0 < N := by omega
  rw [hv _ (Nat.mod_lt _ hN0), hv _ (Nat.mod_lt _ hN0)]
  have key : ∀ q, q + 1 ≤ N →
      N - 1 - (((2 * N - 2 - a) % N) + 1 + q) % N = (a + 1 + (N - 1 - q)) % N := by
    intro q hq
    symm
    apply eq_sub_of_add_mod (Nat.mod_lt _ hN0) (Nat.mod_lt _ hN0)
    rw [(Nat.mod_modEq (a + 1 + (N - 1 - q)) N).add ((Nat.mod_modEq _ N).trans
          (((Nat.mod_modEq (2 * N - 2 - a) N).add_right 1).add_right q)), show a + 1 + (N - 1 - q) + (2 * N - 2 - a + 1 + q) = N - 1 + N * 2 by omega,
      Nat.add_mul_mod_self_left]
  rwd [key, auto key (p + 1)]
  have := auto h (N - 2 - p)
  grind

end Reverse

/-- The reversed piece: its vertices are those of the piece in the opposite order. -/
theorem vtx_subPoly_reverse (P : Polygon) (l : List ℕ) (hk : k < l.length) :
    (P.subPoly l.reverse).vtx k = (P.subPoly l).vtx (l.length - 1 - k) := by
  grind [Polygon.subPoly, Polygon.vtx]

/-- The reversed piece has the same number of vertices. -/
theorem n_subPoly_reverse (P : Polygon) (l : List ℕ) :
    (P.subPoly l.reverse).n = (P.subPoly l).n := by
  grind [Polygon.n, Polygon.subPoly]

/-- **The reversed piece has the same filled region.** -/
theorem filled_subPoly_reverse (P : Polygon) (l : List ℕ) :
    (P.subPoly l.reverse).filled = (P.subPoly l).filled :=
  by grind [rev_filled, Polygon.n, Polygon.subPoly, vtx_subPoly_reverse]

/-- **The reversed piece is simple.** -/
theorem simple_subPoly_reverse (h : (P.subPoly l).Simple) :
    (P.subPoly l.reverse).Simple :=
  by grind [rev_simple, n_subPoly_reverse, Polygon.n, Polygon.subPoly, vtx_subPoly_reverse]

section
variable (hP : P.Simple) (hl : IsPiece P l)
include hP hl

/-- **The mountain decomposition theorem, oriented form.**  Every piece is a monotone mountain
with increasing chain (`IsMountainAt`, base = edge `a`), either as listed or after reversing
its vertex list. -/
theorem piece_isMountainAt :
    ∃ a < l.length, IsMountainAt (P.subPoly l) a ∨ IsMountainAt (P.subPoly l.reverse) a := by
  obtain ⟨a, ha, hQ, haQ, hc⟩ := piece_isMonoAt hP hl
  rcases hc with hc | hc
  · exact ⟨a, ha, Or.inl ⟨hQ, haQ, hc⟩⟩
  · have hn := n_subPoly_reverse P l
    have hlen := n_subPoly P l
    refine ⟨(2 * l.length - 2 - a) % l.length, auto Nat.mod_lt, Or.inr
      ⟨simple_subPoly_reverse hQ, by rw [hn, hlen]; exact auto Nat.mod_lt, ?_⟩⟩
    have := rev_chainInc hn (by grind [Polygon.n, Polygon.subPoly, vtx_subPoly_reverse]) hQ.1 haQ hc
    grind

/-- **The mountain decomposition theorem, in the form used by the stack algorithm.**  Every piece
of the subdivision of a simple polygon by `allDiagonals P` is, after rotation, a monotone
mountain in the sense of `Chazelle.Mountain.IsMountain` (vertices listed in strictly increasing
`ylexLT` order, base = last edge), either with its vertex list as given or reversed.  The
reversed piece has the same boundary and filled region (`boundary_subPoly_reverse`,
`filled_subPoly_reverse`). -/
theorem piece_isMountain :
    ∃ s, IsMountain ((P.subPoly l).rotate s) ∨ IsMountain ((P.subPoly l.reverse).rotate s) := by
  obtain ⟨a, ha, h | h⟩ := piece_isMountainAt hP hl
  · exact ⟨(a + 1) % (P.subPoly l).n, Or.inl ((isMountainAt_iff (by grind [Polygon.n, Polygon.subPoly])).1 h)⟩
  · refine ⟨(a + 1) % (P.subPoly l.reverse).n, Or.inr ((isMountainAt_iff (by
        grind [Polygon.n, Polygon.subPoly])).1 h)⟩

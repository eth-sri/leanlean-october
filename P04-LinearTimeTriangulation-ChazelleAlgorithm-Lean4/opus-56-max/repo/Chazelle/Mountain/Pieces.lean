module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Mountain.Decompose
public import Chazelle.Mountain.Stack

/-!
# Pieces of the mountain decomposition, local extrema and monotone chains

This file sets up the statement of the mountain decomposition theorem (the final open
obligation of `Chazelle.Mountain.Decompose`) and proves its combinatorial part.

## Definitions

* `IsLocMin Q k`, `IsLocMax Q k`: vertex `k` of `Q` is a strict `ylexLT`-local minimum
  (maximum): both cyclic neighbours are strictly `ylexLT`-greater (smaller).
* `ChainInc Q a`: the vertices `Q.vtx ((a+1) % n), …, Q.vtx a`, in cyclic order starting after
  vertex `a`, are strictly `ylexLT`-increasing; `ChainDec Q a`: strictly decreasing.
* `IsMountainAt Q a := Q.Simple ∧ a < Q.n ∧ ChainInc Q a`: `Q` is a monotone mountain with base
  the edge `a` (from the maximum `Q.vtx a` to the minimum `Q.vtx ((a+1) % n)`);
  `isMountainAt_iff`: this is `IsMountain (Q.rotate ((a + 1) % Q.n))` (`Chazelle.Mountain.Stack`).
* `IsMonoAt Q a`: the same up to orientation (`ChainInc Q a ∨ ChainDec Q a`).
* `IsPiece P l`: `l` is a face of the subdivision of `P` by `allDiagonals P`.

## Combinatorics (`chain_of_extrema`, `isMonoAt_of_extrema`)

For a cyclic sequence of pairwise distinct points, if every strict local minimum is at
position `m` and every strict local maximum is at position `M`, and `m`, `M` are cyclically
adjacent, then the sequence is strictly monotone from `m` to `M` the long way round.  (The
global minimum is a local minimum, hence at `m`; walking from `m`, the first descent would be a
local maximum other than `M`.)
-/

namespace Chazelle.Mountain

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan Chazelle.Visibility
open Chazelle.EarClip (n_subPoly vtx_subPoly vtx_subPoly_getD subPoly_rotate subPoly_range)
open Chazelle.Existence (vtx_mem_boundary simple_rotate n_rotate vtx_rotate)

/-! ### Generic cyclic combinatorics -/

section Cyclic

variable {n k : ℕ}

variable {α : Type}

/-- A strict total order given by a relation: transitive, irreflexive, total on distinct
elements. -/
structure StrictTotal (r : α → α → Prop) : Prop where
  trans : ∀ x y z, r x y → r y z → r x z
  irrefl : ∀ x, ¬ r x x
  total : ∀ x y, x ≠ y → r x y ∨ r y x

/-- `ylexLT` is a strict total order. -/
theorem strictTotal_ylexLT : StrictTotal ylexLT :=
  ⟨fun _ _ _ h1 h2 => ylexLT_trans h1 h2, ylexLT_irrefl, by grind [ylexLT]⟩

/-- A finite injective sequence has a strictly smallest element. -/
theorem exists_minimal_idx {r : α → α → Prop} (hr : StrictTotal r) {f : ℕ → α}
    (hn : 0 < n) (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    ∃ k < n, ∀ j < n, j ≠ k → r (f k) (f j) := by
  induction n with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · grind
    · obtain ⟨k, hk, hmin⟩ := auto ih
      rcases hr.total _ _ (show f k ≠ f N by grind) with h | h
      · refine ⟨k, by omega, fun j hj hjk => ?_⟩
        rcases Nat.lt_or_ge j N with hjN | hjN
        · exact hmin j hjN hjk
        · obtain rfl : j = N := by omega
          exact h
      · refine ⟨N, by omega, fun j hj hjk => ?_⟩
        by_cases hjk' : j = k
        · grind
        · exact hr.trans _ _ _ h (auto hmin j)

section
variable (hn : 2 ≤ n) (hk : k < n)
include hn hk

/-- Cyclic predecessor is different from the index (for `2 ≤ n`). -/
theorem pred_mod_ne : (k + n - 1) % n ≠ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show 0 + n - 1 = n - 1 by omega, auto Nat.mod_eq_of_lt]
    omega
  · rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right, auto Nat.mod_eq_of_lt]
    omega

/-- Cyclic successor is different from the index (for `2 ≤ n`). -/
theorem succ_mod_ne : (k + 1) % n ≠ k := by
  by_cases h : k + 1 = n
  · rw [h, Nat.mod_self]; omega
  · rw [auto Nat.mod_eq_of_lt]; omega

end

end Cyclic

/-! ### Local extrema and monotone chains of a polygon -/

/-- Vertex `k` of `Q` is a strict `ylexLT`-local minimum: both cyclic neighbours are strictly
greater. -/
def IsLocMin (Q : Polygon) (k : ℕ) : Prop :=
  k < Q.n ∧ ylexLT (Q.vtx k) (Q.vtx (prevIdx Q k)) ∧ ylexLT (Q.vtx k) (Q.vtx ((k + 1) % Q.n))

/-- The vertices `Q.vtx ((a+1) % n), Q.vtx ((a+2) % n), …, Q.vtx a` (all vertices, cyclically,
starting after `a`) are strictly `ylexLT`-increasing. -/
def ChainInc (Q : Polygon) (a : ℕ) : Prop :=
  ∀ p, p + 1 < Q.n → ylexLT (Q.vtx ((a + 1 + p) % Q.n)) (Q.vtx ((a + 1 + (p + 1)) % Q.n))

/-- The vertices `Q.vtx ((a+1) % n), …, Q.vtx a` are strictly `ylexLT`-decreasing. -/
def ChainDec (Q : Polygon) (a : ℕ) : Prop :=
  ∀ p, p + 1 < Q.n → ylexLT (Q.vtx ((a + 1 + (p + 1)) % Q.n)) (Q.vtx ((a + 1 + p) % Q.n))

/-- **`Q` is a monotone mountain with base edge `a`**: `Q` is simple and the chain from vertex
`(a + 1) % n` (the minimum) around to vertex `a` (the maximum) is strictly `ylexLT`-increasing,
so the base edge `a` joins the maximum to the minimum. -/
def IsMountainAt (Q : Polygon) (a : ℕ) : Prop := Q.Simple ∧ a < Q.n ∧ ChainInc Q a

/-- `Q` is a monotone mountain with base edge `a`, in one of the two orientations. -/
def IsMonoAt (Q : Polygon) (a : ℕ) : Prop :=
  Q.Simple ∧ a < Q.n ∧ (ChainInc Q a ∨ ChainDec Q a)

/-- Simplicity transfers back along a rotation. -/
theorem simple_of_simple_rotate {Q : Polygon} {s : ℕ} (h : (Q.rotate s).Simple) : Q.Simple := by
  rw [show Q.rotate s = Q.subPoly ((List.range Q.n).rotate s) by
      rw [subPoly_rotate, subPoly_range]] at h
  have := simple_subPoly_of_rotate Q h
  rwa [subPoly_range] at this

/-- **`IsMountainAt` is the stack algorithm's `IsMountain` after rotation**: the rotation of
`Q` starting at the minimum `(a + 1) % n` is a monotone mountain in the sense of
`Chazelle.Mountain.IsMountain`. -/
theorem isMountainAt_iff {Q : Polygon} {a : ℕ} (ha : a < Q.n) :
    IsMountainAt Q a ↔ IsMountain (Q.rotate ((a + 1) % Q.n)) := by
  have key : ∀ i, i < Q.n → (Q.rotate ((a + 1) % Q.n)).vtx i = Q.vtx ((a + 1 + i) % Q.n) := by
    grind [Polygon.rotate, Polygon.vtx]
  constructor
  · rintro ⟨hQ, -, hc⟩
    refine ⟨simple_rotate Q _ hQ, fun i hi => ?_⟩
    rw [n_rotate] at hi
    rwd [key, key (i + 1) hi]
    exact hc i hi
  grind [IsMountainAt, Polygon.n, Polygon.rotate, simple_of_simple_rotate, IsMountain, ChainInc]

/-- The global `ylexLT`-minimum of a simple polygon is a strict local minimum. -/
theorem exists_isLocMin {Q : Polygon} (hQ : Q.Simple) :
    ∃ k, IsLocMin Q k ∧ ∀ j < Q.n, j ≠ k → ylexLT (Q.vtx k) (Q.vtx j) := by
  have h3 := hQ.1
  obtain ⟨k, hk, hmin⟩ := auto exists_minimal_idx strictTotal_ylexLT _
    (hQ.2.1)
  exact ⟨k, ⟨hk, hmin _ (prevIdx_lt Q hk) (pred_mod_ne (by omega) hk),
    hmin _ (auto Nat.mod_lt) (succ_mod_ne (by omega) hk)⟩, hmin⟩

/-! ### Pieces -/

/-- The cyclic edge `x → y` of an index list is an edge of `P` (in either direction) or an
inserted diagonal (in either orientation). -/
def IsPieceEdge (P : Polygon) (x y : ℕ) : Prop :=
  y = (x + 1) % P.n ∨ x = (y + 1) % P.n ∨ (x, y) ∈ allDiagonals P ∨ (y, x) ∈ allDiagonals P

/-- **A piece of the subdivision of `P` by `allDiagonals P`**: a list of at least three distinct
vertex indices whose cyclic edges are edges of `P` or inserted diagonals, spanning a simple
polygon whose interior avoids the boundary of `P` and every inserted diagonal, and whose filled
region lies in that of `P`. -/
structure IsPiece (P : Polygon) (l : List ℕ) : Prop where
  nodup : l.Nodup
  lt : ∀ x ∈ l, x < P.n
  three_le : 3 ≤ l.length
  edges : ∀ k < l.length, IsPieceEdge P (l.getD k 0) (l.getD ((k + 1) % l.length) 0)
  simple : (P.subPoly l).Simple
  not_boundary : ∀ p ∈ interior (P.subPoly l).filled, p ∉ P.boundary
  not_diag : ∀ d ∈ allDiagonals P, ∀ p ∈ interior (P.subPoly l).filled, p ∉ diagSeg P d
  filled_subset : (P.subPoly l).filled ⊆ P.filled

/-- The segment of a piece edge is contained in the boundary of `P` (edge case) or is the
segment of an inserted diagonal. -/
theorem IsPieceEdge.segment_cases {P : Polygon} {x y : ℕ} (hx : x < P.n) (hy : y < P.n)
    (h : IsPieceEdge P x y) :
    Chazelle.segment (P.vtx x) (P.vtx y) ⊆ P.boundary ∨
      ∃ d ∈ allDiagonals P, Chazelle.segment (P.vtx x) (P.vtx y) = diagSeg P d := by
  rcases_h_3
  · left; rw [h]; exact Chazelle.Existence.edge_subset_boundary P hx
  · left; rw [h, Geometry.segment_comm]; exact Chazelle.Existence.edge_subset_boundary P hy
  · grind [diagSeg]
  · exact Or.inr ⟨_, h, by rw [diagSeg, Geometry.segment_comm]⟩

/-! ### (b) Free points are dense in the interior -/

/-- Every point of a chord is at the height of a vertex. -/
theorem chordUnion_snd {P : Polygon} {p : Point} (hp : p ∈ chordUnion P) :
    ∃ k < P.n, p.2 = (P.vtx k).2 := by
  obtain_S
  simp [chordEnd_snd]

/-- A finite family of reals has a positive lower bound on its positive members. -/
theorem exists_pos_le_of_pos (f : ℕ → ℝ) (n : ℕ) : ∃ g > 0, ∀ j < n, 0 < f j → g ≤ f j := by
  induction n with
  | zero => exact ⟨1, one_pos, by omega⟩
  | succ N ih =>
    grind

/-- **(b) Free points are dense in the interior.**  Every open set containing an interior point
of a simple polygon contains a free point (interior, off every chord); it can be taken directly
above the given point. -/
theorem exists_free_of_isOpen {P : Polygon} (hP : P.Simple) {U : Set Point} (hU : IsOpen U)
    {z : Point} (hz : z ∈ U) (hzi : z ∈ P.filled \ P.boundary) :
    ∃ p ∈ U, p ∈ P.freeRegion ∧ p.1 = z.1 ∧ z.2 < p.2 := by
  obtain ⟨ε, hε, hball⟩ := auto Metric.isOpen_iff.1 (hU.inter (isOpen_filled_sdiff_boundary hP)) z
  have hfin : (((Finset.range P.n).image fun k => (P.vtx k).2 - z.2) :
      Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨s, hs⟩ := ((Set.Ioo_infinite hε).sdiff hfin).nonempty
  have hmem : ((z.1, z.2 + s) : Point) ∈ ball z ε := by
    rw [mem_ball_iff_abs]
    grind
  grind [chordUnion_snd, Polygon.freeRegion]

/-! ### (c) The regions touching a vertex -/

/-- If the point `lerp p v t` (`t < 1`) lies on the segment `[v, c]`, then `p` lies on `[v, c]`
or is at least as far from `v` as `c`. -/
theorem mem_segment_or_far {p v c : Point} {t : ℝ} (ht1 : t < 1)
    (hx : Geometry.lerp p v t ∈ Chazelle.segment v c) :
    p ∈ Chazelle.segment v c ∨ dist c v ≤ dist p v := by
  obtain ⟨s, hs0, hs1⟩ := hx
  have hμ : 0 ≤ s / (1 - t) := div_nonneg hs0 (show 0 < 1 - t by linarith).le
  rcases le_or_gt (s / (1 - t)) 1 with hle | hgt
  · grind [segment]
  · right
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, show p.1 - v.1 = (s / (1 - t)) * (c.1 - v.1) by
        grind, show p.2 - v.2 = (s / (1 - t)) * (c.2 - v.2) by
        grind,
      abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s / (1 - t))]
    apply max_le_max <;> nlinarith [abs_nonneg (c.1 - v.1), abs_nonneg (c.2 - v.2)]

/-- **(c) Every free point near a vertex sees the vertex.**  Around a vertex `v` of a simple
polygon there is a ball such that for every free point `p` in it, `v` lies in the closure of the
region of `p`. -/
theorem exists_ball_vtx_mem_closure {P : Polygon} (hP : P.Simple) {k : ℕ} (hk : k < P.n) :
    ∃ r > 0, ∀ p ∈ ball (P.vtx k) r, p ∈ P.freeRegion →
      P.vtx k ∈ closure (connectedComponentIn P.freeRegion p) := by
  set_v_2
  obtain ⟨r₁, hr₁, hball⟩ := Chazelle.Existence.boundary_near_vtx hP hk
  have hav : 0 < dist a v :=
    dist_pos.2 (simple_vtx_ne hP (prevIdx_lt P hk) hk (prevIdx_ne P (simple_three_le hP) hk))
  have hbv : 0 < dist b v := dist_pos.2 (simple_vtx_succ_ne hP hk).symm
  obtain ⟨g, hg⟩ := exists_pos_le_of_pos (fun j => |(P.vtx j).2 - v.2|) P.n
  set r := min (min r₁ (dist a v)) (min (dist b v) g) with hr
  have hrr₁ : r ≤ r₁ := by grind
  have key : ∀ p ∈ ball v r, p ∈ P.freeRegion → p.2 ≠ v.2 →
      v ∈ closure (connectedComponentIn P.freeRegion p) := by
    intro p hp hpf hpy
    have hpv : dist p v < r := hp
    set S := Geometry.lerp p v '' Ico 0 1 with hS
    have hSball : S ⊆ ball v r := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Geometry.lerp_eq_smul_add_smul]
      exact auto (convex_ball v r) hp (auto mem_ball_self) _ ht.1 (by ring)
    have hSc : IsPreconnected S :=
      isPreconnected_Ico.image _ (Geometry.continuous_lerp p v).continuousOn
    have hpS : p ∈ S := ⟨0, by grind, Geometry.lerp_zero p v⟩
    have hsub : S ⊆ connectedComponentIn P.freeRegion p :=
      hSc.subset_connectedComponentIn hpS (by
        intro x hx
        refine ⟨(subset_interior_of_isPreconnected hP hSc (by
              rintro _ ⟨t, ht, rfl⟩ hxb
              rcases hball _ (ball_subset_ball hrr₁ ((by grind))) hxb with hx | hx
              · rw [Geometry.segment_comm] at hx
                rcases mem_segment_or_far ht.2 hx with h | h
                · apply hpf.1.2
                  refine ⟨prevIdx P k, prevIdx_lt P hk, ?_⟩
                  rw [edge_prevIdx P hk, Geometry.segment_comm]
                  omega
                grind
              · rcases mem_segment_or_far ht.2 hx with h | h
                · exact hpf.1.2 ⟨k, hk, h⟩
                grind) hpS hpf.1) hx, fun hxc => ?_⟩
        obtain ⟨t, ht, rfl⟩ := hx
        obtain ⟨j⟩ := chordUnion_snd hxc
        have hxv := hSball ⟨t, ht, rfl⟩
        rw [mem_ball_iff_abs] at hxv
        grind)
    refine mem_closure_of_tendsto (show Tendsto (Geometry.lerp p v) (𝓝[<] 1) (𝓝 v) by
        have := ((Geometry.continuous_lerp p v).tendsto 1)
        rw [Geometry.lerp_one] at this
        exact this.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (show 0 < 1 by norm_num)] with t ht
    grind
  refine ⟨r, by grind, fun p hp hpf => ?_⟩
  by_cases hpy : p.2 = v.2
  · -- move up inside the region of `p`
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 (((isOpen_freeRegion hP).connectedComponentIn).inter isOpen_ball) p
      ⟨mem_connectedComponentIn hpf, hp⟩
    obtain ⟨hp'C, hp'b⟩ := hδsub (show ((p.1, p.2 + δ / 2) : Point) ∈ ball p δ by
        rw [mem_ball_iff_abs]
        grind)
    have := key _ hp'b (connectedComponentIn_subset _ _ hp'C) (by simp only; linarith)
    rwa [← connectedComponentIn_eq hp'C] at this
  grind

/-- **(c) The trapezoid of a free point near a vertex.**  Around a vertex `v = P.vtx k` there is a
ball such that every free point `p` in it has trapezoid data `D` (with `D.q = p`) whose region
contains `p` and has `v` in its closure, and then `k` is a vertex of the closed bottom side or
of the closed top side of the trapezoid. -/
theorem exists_ball_vtx_trapData {P : Polygon} (hP : P.Simple) {k : ℕ} (hk : k < P.n) :
    ∃ r > 0, ∀ p ∈ ball (P.vtx k) r, p ∈ P.freeRegion →
      ∃ D : TrapData P, D.q = p ∧ p ∈ D.region ∧ P.vtx k ∈ closure D.region ∧
        (k ∈ P.sideVtxSet D.i D.j D.y₁ ∨ k ∈ P.sideVtxSet D.i D.j D.y₂) := by
  obtain ⟨r, hr, h⟩ := exists_ball_vtx_mem_closure hP hk
  refine ⟨r, hr, fun p hp hpf => ?_⟩
  obtain ⟨i, j, y₁, y₂, hT, hreg⟩ := exists_isTrap_region_eq hP hpf
  let D : TrapData P := ⟨p, i, j, y₁, y₂, hpf, hT⟩
  have hDreg : D.region = connectedComponentIn P.freeRegion p := hreg.symm
  exact ⟨D, rfl, hT.q_mem hP hpf.1, by grind, auto D.vtx_mem_closure_region⟩

/-- A vertex in the closure of a region, strictly below one of its points, is on the closed
bottom side. -/
theorem TrapData.mem_bot_of_lt {P : Polygon} (D : TrapData P) {k : ℕ}
    (hk : k < P.n) (hv : P.vtx k ∈ closure D.region) {p : Point} (hp : p ∈ D.region)
    (hlt : (P.vtx k).2 < p.2) : k ∈ P.sideVtxSet D.i D.j D.y₁ := by
  rcases D.vtx_mem_closure_region hk hv with h | h
  · omega
  · exfalso
    have := hp.2.1
    rw [← h.2.1] at this
    linarith

/-- A vertex in the closure of a region, strictly above one of its points, is on the closed top
side. -/
theorem TrapData.mem_top_of_lt {P : Polygon} (D : TrapData P) {k : ℕ}
    (hk : k < P.n) (hv : P.vtx k ∈ closure D.region) {p : Point} (hp : p ∈ D.region)
    (hlt : p.2 < (P.vtx k).2) : k ∈ P.sideVtxSet D.i D.j D.y₂ := by
  rcases D.vtx_mem_closure_region hk hv with h | h
  · exfalso
    have := hp.1
    rw [← h.2.1] at this
    linarith
  omega

/-! ### (d) The segment attached at a vertex of a side -/

/-- A point of the plane at the height of a vertex set strictly between two abscissae. -/
theorem horiz_mem_segment {a b p : Point} (ha : a.2 = p.2) (hb : b.2 = p.2)
    (h1 : min a.1 b.1 ≤ p.1) (h2 : p.1 ≤ max a.1 b.1) : p ∈ Chazelle.segment a b := by
  rw [segment_horizontal_eq_hseg (ha.trans hb.symm)]
  exact ⟨ha.symm, h1, h2⟩

/-- **The gap lemma.**  Let `m`, `k` be vertices at the same height `y₀`, `m` to the left of `k`,
with no vertex strictly between them at that height, and suppose that just above (`ε = 1`) or
just below (`ε = -1`) every point strictly between them there are only points of a set `U` of
interior points.  Then `m` and `k` are adjacent (the segment is a horizontal edge), or the segment
is a vertex-to-vertex chord in both directions. -/
theorem gap_adjacent_or_chord {P : Polygon} (hP : P.Simple) {y₀ ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {U : Set Point} (hU : U ⊆ P.filled \ P.boundary) {m k : ℕ} (hm : m < P.n) (hk : k < P.n)
    (hmy : (P.vtx m).2 = y₀) (hky : (P.vtx k).2 = y₀) (hlt : (P.vtx m).1 < (P.vtx k).1)
    (hnear : ∀ x, (P.vtx m).1 < x → x < (P.vtx k).1 →
      ∀ᶠ p' in 𝓝 ((x, y₀)), 0 < ε * (p'.2 - y₀) → p' ∈ U)
    (hgap : ∀ j < P.n, (P.vtx j).2 = y₀ → (P.vtx m).1 < (P.vtx j).1 →
      (P.vtx j).1 < (P.vtx k).1 → False) :
    (k = (m + 1) % P.n ∨ m = (k + 1) % P.n) ∨ ((k, m) ∈ vtxChords P ∧ (m, k) ∈ vtxChords P) := by
  have hmk : m ≠ k := by grind
  by_cases hB : ∃ x, (P.vtx m).1 < x ∧ x < (P.vtx k).1 ∧ ((x, y₀) : Point) ∈ P.boundary
  · -- a boundary point in the gap: the segment is a horizontal edge
    left
    obtain ⟨x, hx1, hx2, hxb⟩ := hB
    obtain ⟨g, hg, t, ht, hxe⟩ := auto exists_openEdge_of_mem_boundary P
    by_cases hh : NonHoriz P g
    · exact absurd (side_edge_false hε hU rfl (hnear x hx1 hx2) hg hh
        ⟨t, ht, hxe⟩) not_false
    · unfold NonHoriz at hh
      push Not at hh
      set e1 := P.vtx g with he1
      set e2 := P.vtx ((g + 1) % P.n) with he2
      have hx1e : x = e1.1 + t * (e2.1 - e1.1) := congrArg Prod.fst hxe
      have hy1e : y₀ = e1.2 + t * (e2.2 - e1.2) := congrArg Prod.snd hxe
      have he1y : e1.2 = y₀ := by grind
      have hne12 : e1.1 ≠ e2.1 := by
        grind
      have hg1 := succIdx_lt P hg
      -- the endpoints of the edge are not in the gap
      have hout1 : ¬ ((P.vtx m).1 < e1.1 ∧ e1.1 < (P.vtx k).1) :=
        by grind
      have hout2 : ¬ ((P.vtx m).1 < e2.1 ∧ e2.1 < (P.vtx k).1) :=
        by grind
      have hmem : ∀ c : ℕ, c < P.n → (P.vtx c).2 = y₀ →
          (P.vtx m).1 ≤ (P.vtx c).1 → (P.vtx c).1 ≤ (P.vtx k).1 → P.vtx c ∈ P.edge g := by
        intro c hc hcy hc1 hc2
        apply horiz_mem_segment (he1y.trans hcy.symm) ((show e2.2 = y₀ by grind).trans hcy.symm)
        · rcases lt_or_gt_of_ne hne12 with h12 | h12
          · rw [min_eq_left h12.le]
            by_contra hcon
            push Not at hcon
            have : e1.1 < x := by nlinarith [ht.1]
            grind
          · rw [min_eq_right h12.le]
            by_contra hcon
            push Not at hcon
            have : e2.1 < x := by nlinarith [ht.2]
            grind
        · rcases lt_or_gt_of_ne hne12 with h12 | h12
          · rw [max_eq_right h12.le]
            by_contra hcon
            push Not at hcon
            have : x < e2.1 := by nlinarith [ht.2]
            grind
          · rw [max_eq_left h12.le]
            by_contra hcon
            have : x < e1.1 := by nlinarith [ht.1]
            grind
      have hkg := auto (simple_vtx_mem_edge_iff hP hk hg).1
      have hmg := auto (simple_vtx_mem_edge_iff hP hm hg).1
      rcases hkg with hkg | hkg <;> rcases hmg with hmg | hmg
      · omega
      · right
        rw [← hkg, hmg, prevIdx_succ P hm]
      · left
        rw [← prevIdx_succ P hk, ← hkg, hmg]
      · exfalso
        apply hmk
        rw [← prevIdx_succ P hm, ← prevIdx_succ P hk, ← hmg, ← hkg]
  · -- no boundary point in the gap: a vertex-to-vertex chord
    right
    push Not at hB
    have hint : ∀ x, (P.vtx m).1 < x → x < (P.vtx k).1 →
        ((x, y₀) : Point) ∈ P.filled \ P.boundary := by
      intro x hx1 hx2
      refine ⟨?_, hB x hx1 hx2⟩
      have htend : Tendsto (fun s : ℝ => ((x, y₀ + ε * s) : Point)) (𝓝[>] 0) (𝓝 (x, y₀)) := by
        have := (show Continuous fun s : ℝ => ((x, y₀ + ε * s) : Point) by fun_prop).tendsto 0
        simp only [mul_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (isClosed_filled P).closure_subset (closure_mono (by grind) (show ((x, y₀) : Point) ∈ closure U by
          refine mem_closure_of_tendsto htend ?_
          filter_upwards [htend.eventually (hnear x hx1 hx2), self_mem_nhdsWithin] with s hs hs0
          grind [Polygon.vtx]))
    have hd : 0 < (P.vtx k).1 - (P.vtx m).1 := by linarith
    constructor
    · -- the chord of `k` to the left ends at `m`
      have hpar : chordParam P k (-1) = (P.vtx k).1 - (P.vtx m).1 := by
        apply chordParam_eq_of_first P k (-1) hd
        · rw [show rayPt (P.vtx k) (-1) ((P.vtx k).1 - (P.vtx m).1) = P.vtx m by
              grind]; exact vtx_mem_boundary P hm
        grind
      refine ⟨hk, hm, -1, Or.inr rfl, by
          filter_upwards [Ioo_mem_nhdsGT hd] with t ht
          grind, ?_⟩
      grind [chordEnd]
    · -- the chord of `m` to the right ends at `k`
      have hpar : chordParam P m 1 = (P.vtx k).1 - (P.vtx m).1 := by
        apply chordParam_eq_of_first P m 1 hd
        · rw [show rayPt (P.vtx m) 1 ((P.vtx k).1 - (P.vtx m).1) = P.vtx k by
              grind]; exact vtx_mem_boundary P hk
        grind
      refine ⟨hm, hk, 1, Or.inl rfl, by
          filter_upwards [Ioo_mem_nhdsGT hd] with t ht
          grind, ?_⟩
      grind [chordEnd]

/-- **(d) The attached segment at a vertex of the closed top side.**  If vertex `k` lies on the
closed top side of the trapezoid `D`, some vertex `m` strictly `ylexLT`-below `k` is joined to
`k` by an edge of `P` or an inserted diagonal: when `k` is the top vertex, the bottom vertex
(through the trapezoid diagonal, or the side edge when they are adjacent); otherwise the next
vertex to the left on the top side (through a horizontal edge or a vertex-to-vertex chord). -/
theorem TrapData.attached_top {P : Polygon} (hP : P.Simple) (D : TrapData P) {k : ℕ}
    (hk : k ∈ P.sideVtxSet D.i D.j D.y₂) :
    ∃ m < P.n, ylexLT (P.vtx m) (P.vtx k) ∧ IsPieceEdge P k m := by
  by_cases htop : k = D.top
  · subst htop
    refine ⟨D.bot, D.bot_lt hP, ylexLT_of_snd_lt (D.bot_snd_lt_top_snd hP), ?_⟩
    by_cases hna : D.NonAdj
    · exact Or.inr (Or.inr (Or.inl (Or.inl (D.diag_mem_trapDiagonals hna))))
    · unfold TrapData.NonAdj at hna
      grind [IsPieceEdge]
  · obtain ⟨htmem, htmin⟩ := D.isTrap.topVtx_spec hP D.free
    set S := {j | j ∈ P.sideVtxSet D.i D.j D.y₂ ∧ (P.vtx j).1 < (P.vtx k).1} with hS
    have hSfin : S.Finite := auto (sideVtxSet_finite P D.i D.j D.y₂).subset
    have hSne : S.Nonempty := ⟨D.top, htmem, by
        refine lt_of_le_of_ne (htmin k hk) fun h => htop ?_
        exact simple_vtx_inj hP hk.1 htmem.1
          (Geometry.point_ext h.symm (hk.2.1.trans htmem.2.1.symm))⟩
    obtain ⟨hmS, hmmax⟩ := rightmostVtx_spec P hSfin hSne
    set m := rightmostVtx P S with hmdef
    refine ⟨m, hmS.1.1, Or.inr ⟨hmS.1.2.1.trans hk.2.1.symm, hmS.2⟩, ?_⟩
    have hres := gap_adjacent_or_chord hP (Or.inr rfl) (D.region_subset_interior hP)
      hmS.1.1 hk.1 hmS.1.2.1 hk.2.1 hmS.2
      (fun x hx1 hx2 => D.isTrap.near_top (by linarith [hmS.1.2.2.1]) (by linarith [hk.2.2.2]))
      (by grind [Polygon.sideVtxSet])
    grind [allDiagonals, IsPieceEdge]

/-! ### The `ylexLT` half-planes -/

/-- Points of a segment from `a` towards a `ylexLE`-larger point are `ylexLE`-above `a`. -/
theorem ylexLE_of_mem_segment {a b p : Point} (hab : ylexLE a b)
    (hp : p ∈ Chazelle.segment a b) : ylexLE a p := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hp
  rcases hab with h | ⟨h1, h2⟩
  · rcases ht0.lt_or_eq with ht | ht
    · left; nlinarith
    grind [ylexLE]
  · right; simp only; constructor
    · grind
    · nlinarith

/-- Moving from `x` towards a strictly `ylexLT`-smaller point decreases strictly. -/
theorem ylexLT_lerp_lower {x c : Point} (hc : ylexLT c x) {s : ℝ} (hs : 0 < s) :
    ylexLT (Geometry.lerp x c s) x := by
  rcases hc with h | ⟨h1, h2⟩
  · left; simp only [Geometry.lerp_snd]; nlinarith
  · right; simp only [Geometry.lerp_snd, Geometry.lerp_fst]
    exact ⟨by grind, by nlinarith⟩

/-- The strict `ylexLT`-lower set of a point is convex. -/
theorem convex_ylexLT_lower (x : Point) : Convex ℝ {y : Point | ylexLT y x} := by
  intro y hy z hz a b ha hb hab
  change ylexLT _ _ at hy
  change ylexLT _ _ at hz
  show (a • y + b • z).2 < x.2 ∨ ((a • y + b • z).2 = x.2 ∧ (a • y + b • z).1 < x.1)
  have e2 : a * x.2 + b * x.2 = x.2 := by grind
  have e1 : a * x.1 + b * x.1 = x.1 := by grind
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rcases hy with hy | ⟨hy1, hy2⟩ <;> rcases hz with hz | ⟨hz1, hz2⟩
      · left
        linarith [mul_lt_mul_of_pos_left hy ha', mul_lt_mul_of_pos_left hz hb']
      · left
        rw [hz1]; linarith [mul_lt_mul_of_pos_left hy ha']
      · left
        rw [hy1]; linarith [mul_lt_mul_of_pos_left hz hb']
      · right
        rw [hy1, hz1]
        exact ⟨e2, by linarith [mul_lt_mul_of_pos_left hy2 ha', mul_lt_mul_of_pos_left hz2 hb']⟩
    · subst hb'
      have : a = 1 := by linarith
      subst this; simpa [ylexLT] using hy
  · subst ha'
    have : b = 1 := by linarith
    subst this; simpa [ylexLT] using hz

/-- Near a vertex of a simple polygon both of whose neighbours are `ylexLT`-greater, the
`ylexLT`-lower half-ball avoids the boundary. -/
theorem lower_halfBall_not_boundary {Q : Polygon} (hQ : Q.Simple) {k : ℕ} (hk : IsLocMin Q k) :
    ∃ r > 0, ∀ y ∈ ball (Q.vtx k) r, ylexLT y (Q.vtx k) → y ∉ Q.boundary := by
  obtain ⟨r, hr, hball⟩ := Chazelle.Existence.boundary_near_vtx hQ hk.1
  refine ⟨r, hr, fun y hy hlt hyb => ?_⟩
  rcases hball y hy hyb with h | h
  · rw [Geometry.segment_comm] at h
    exact not_ylexLE_of_ylexLT hlt (ylexLE_of_mem_segment (ylexLE_of_ylexLT hk.2.1) h)
  · exact not_ylexLE_of_ylexLT hlt (ylexLE_of_mem_segment (ylexLE_of_ylexLT hk.2.2) h)

/-! ### Pieces have no reflex local extrema -/

/-- The interior region of a piece lies in the interior region of `P`. -/
theorem IsPiece.interior_subset {P : Polygon} {l : List ℕ} (hl : IsPiece P l) :
    (P.subPoly l).filled \ (P.subPoly l).boundary ⊆ P.filled \ P.boundary := by
  intro y hy
  refine ⟨hl.filled_subset hy.1, hl.not_boundary y ?_⟩
  rw [interior_filled hl.simple]
  omega

/-- A point of the segment attached at a vertex of a piece that is interior to the piece yields
a contradiction. -/
theorem IsPiece.not_mem_attached {P : Polygon} {l : List ℕ} (hl : IsPiece P l) {K m : ℕ}
    (hK : K < P.n) (hm : m < P.n) (he : IsPieceEdge P K m) {y : Point}
    (hy : y ∈ Chazelle.segment (P.vtx K) (P.vtx m))
    (hyi : y ∈ (P.subPoly l).filled \ (P.subPoly l).boundary) : False := by
  have hyi' : y ∈ interior (P.subPoly l).filled := by rw [interior_filled hl.simple]; omega
  grind [not_diag, IsPieceEdge.segment_cases, not_boundary]

/-- **A piece has no reflex local minimum.**  If vertex `k` of a piece `Q = subPoly P l` is a
strict `ylexLT`-local minimum, then near `Q.vtx k` no point strictly `ylexLT`-below it is
interior to `Q` (the interior of `Q` near a local minimum lies above it).  Otherwise a free point
of `P` just below the vertex lies in a trapezoid having the vertex on its closed top side, and the
attached edge or inserted diagonal (`TrapData.attached_top`) enters the interior of `Q`. -/
theorem IsPiece.locMin_lower_exterior {P : Polygon} (hP : P.Simple) {l : List ℕ}
    (hl : IsPiece P l) {k : ℕ} (hk : IsLocMin (P.subPoly l) k) :
    ∃ r > 0, ∀ y ∈ ball ((P.subPoly l).vtx k) r, ylexLT y ((P.subPoly l).vtx k) →
      y ∉ (P.subPoly l).filled \ (P.subPoly l).boundary := by
  set_Q
  have hkQ : k < l.length := by have := hk.1; grind [Polygon.n, Polygon.subPoly]
  set K := l.getD k 0 with hKdef
  have hK : K < P.n := by
    apply hl.lt
    grind
  have hxK : Q.vtx k = P.vtx K := vtx_subPoly_getD P l hkQ
  obtain ⟨r₁, hr₁, hr₁b⟩ := lower_halfBall_not_boundary hQ hk
  obtain ⟨r₂, hr₂, hr₂D⟩ := exists_ball_vtx_trapData hP hK
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y₀ hy₀ hy₀lt hy₀i => ?_⟩
  set x := Q.vtx k with hx
  set r := min r₁ r₂ with hr
  -- the lower half-ball is interior to `Q`
  have hB : ∀ y ∈ ball x r, ylexLT y x → y ∈ Q.filled \ Q.boundary := by
    intro y hy hylt
    exact subset_interior_of_isPreconnected hQ ((convex_ball x r).inter (convex_ylexLT_lower x)).isPreconnected
      (fun z hz => hr₁b z (ball_subset_ball (min_le_left _ _) hz.1) hz.2) (by grind) hy₀i
      (by grind)
  -- a free point of `P` just below `x`
  have hWo : IsOpen (ball x r ∩ {y : Point | y.2 < x.2}) :=
    isOpen_ball.inter (isOpen_lt continuous_snd continuous_const)
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hz : ((x.1, x.2 - r / 2) : Point) ∈ ball x r ∩ {y : Point | y.2 < x.2} := by
    refine ⟨?_, by grind⟩
    rw [mem_ball_iff_abs]
    grind
  obtain ⟨p, ⟨hpb, hpy⟩, hpf, -⟩ := exists_free_of_isOpen hP hWo hz (hl.interior_subset (hB _ hz.1 (Or.inl hz.2)))
  obtain ⟨D, -, hpD, hvD, -⟩ := hr₂D p (by rw [← hxK]; exact ball_subset_ball (min_le_right _ _) hpb) hpf
  obtain ⟨m, hm, hmlt, hme⟩ := D.attached_top hP (auto D.mem_top_of_lt)
  rw [← hxK] at hmlt
  -- a point of the attached segment close to `x`
  obtain ⟨s, hsb, hs⟩ := (((show Tendsto (Geometry.lerp x (P.vtx m)) (𝓝[>] 0) (𝓝 x) by
      have := (Geometry.continuous_lerp x (P.vtx m)).tendsto 0
      rw [Geometry.lerp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds (mem_ball_self hr0))).and
    (Ioo_mem_nhdsGT (show 0 < 1 by norm_num))).exists
  apply hl.not_mem_attached hK hm hme (y := Geometry.lerp x (P.vtx m) s)
  · grind [segment]
  · exact hB _ hsb (ylexLT_lerp_lower hmlt hs.1)

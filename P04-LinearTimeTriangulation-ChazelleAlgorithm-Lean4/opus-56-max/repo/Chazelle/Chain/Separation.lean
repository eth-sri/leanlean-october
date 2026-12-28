module

public import Chazelle.Auto
public import Chazelle.Chain.Chord
public import Chazelle.Visibility.Submap

/-!
# Chord separation in the subchain model (Chazelle's Lemma 2.1)

A *submap* of the chain `C` is a set `S ⊆ chords C`; its free set is `freeOf C S = dom C \ ⋃₀ S`
and its regions `regionsOf C S` are the connected components of the free set.

The main theorem `chord_separates` is Lemma 2.1 in the Euclidean form of
`Chazelle.Visibility.chord_separates`: for `c ∈ S` and a point `z` of `c` in the domain, the
points `z ± (0, ε)` (small `ε > 0`) lie in the free set and in *different* regions.

The proof is uniform for finite chords and box chords.  Every point `q` of the obstacle
`(dom C)ᶜ` that is on the chain, on the slit, or on the perimeter of the box has an *anchor
path*: a polygonal path inside `(dom C)ᶜ` from `q` to the top `slitTop` of the slit
(`exists_anchor`).  For a chord `c = [a, b]` the closed walk `a, b, anchor(b) …, slitTop,
… anchor(a) reversed` is a polygon `Γ` (`walkPoly`) whose boundary lies in `(dom C)ᶜ ∪ c` and
whose only edge meeting the domain is `c`; `Jordan.parity_flip`, valid for any vertex list,
gives the parity flip of `Γ` across `c` (`exists_walk_parity_flip`), and the parity of `Γ` is
constant on every region (regions avoid `Γ.boundary`).
-/

namespace Chazelle

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan

namespace Chain

variable {N i L L' j M k : ℕ} {f g path : ℕ → Point} {q p a b z : Point}

variable (C : Chain)

/-! ### Polygons from functions -/

/-- The polygon with vertices `W 0, …, W (N - 1)`. -/
def funPoly (W : ℕ → Point) (N : ℕ) : Polygon := ⟨(List.range N).map W⟩

section
variable (W : ℕ → Point)

@[simp] theorem funPoly_n (N : ℕ) : (funPoly W N).n = N := by
  simp [funPoly, Polygon.n]

theorem funPoly_vtx (hi : i < N) : (funPoly W N).vtx i = W i := by
  grind [Polygon.vtx, funPoly]

theorem funPoly_edge (hi : i + 1 < N) :
    (funPoly W N).edge i = Chazelle.segment (W i) (W (i + 1)) := by
  unfold Polygon.edge
  rwd [funPoly_n, Nat.mod_eq_of_lt hi, funPoly_vtx, funPoly_vtx W hi]

theorem funPoly_edge_last (hN : 0 < N) :
    (funPoly W N).edge (N - 1) = Chazelle.segment (W (N - 1)) (W 0) := by
  unfold Polygon.edge
  rwd [funPoly_n, Nat.sub_add_cancel hN, Nat.mod_self, funPoly_vtx,
    funPoly_vtx W hN]

end

/-! ### Good paths in the obstacle -/

/-- A path `f 0, f 1, …, f L` all of whose segments lie in the complement of the domain. -/
def GoodPath (f : ℕ → Point) (L : ℕ) : Prop :=
  ∀ i, i < L → Chazelle.segment (f i) (f (i + 1)) ⊆ C.domᶜ

/-- The reverse of the path `f 0, …, f L`. -/
def revPath (f : ℕ → Point) (L : ℕ) (i : ℕ) : Point := f (L - i)

/-- The concatenation of the path `f 0, …, f L` with the path `g 0, …`. -/
def concatPath (f g : ℕ → Point) (L : ℕ) (i : ℕ) : Point := if i ≤ L then f i else g (i - L)

theorem concatPath_zero (f g : ℕ → Point) (L : ℕ) : concatPath f g L 0 = f 0 := by
  simp [concatPath]

section
variable (hf : C.GoodPath f L)
include hf

/-- The reverse of a good path is a good path. -/
theorem goodPath_reverse :
    C.GoodPath (revPath f L) L := by
  intro i hi
  simp only [revPath]
  rw [show L - i = (L - (i + 1)) + 1 by omega, Geometry.segment_comm]
  exact auto hf

/-- Concatenation of good paths meeting at the junction point. -/
theorem goodPath_concat (hg : C.GoodPath g L')
    (hjoin : f L = g 0) : C.GoodPath (concatPath f g L) (L + L') := by
  intro i hi
  simp only [concatPath]
  rcases Nat.lt_or_ge i L with h | h
  · rwd [ite_eq_left, ite_eq_left]
    exact hf i h
  · rw [ite_eq_right (show ¬ (i + 1 ≤ L) by omega)]
    rcases h.lt_or_eq with h' | h'
    · rwd [ite_eq_right]
      rw [show i + 1 - L = (i - L) + 1 by omega]
      exact auto hg
    · subst h'
      rw [ite_eq_left (le_refl L), hjoin]
      rw [show L + 1 - L = 0 + 1 by omega]
      exact auto hg 0

end

/-! ### Anchor paths -/

/-- A point is *anchorable* when it is on the chain, on the slit, or on the perimeter of the
box. -/
def Anchorable (q : Point) : Prop :=
  q ∈ C.set ∨ q ∈ C.slit ∨ |q.1| = C.radius ∨ |q.2| = C.radius

theorem Anchorable.not_mem_dom (hq : C.Anchorable q) : q ∉ C.dom := by
  grind [dom, box, obstacle, Anchorable]

theorem slitTop_mem_slit : C.slitTop ∈ C.slit := Geometry.right_mem_segment _ _

theorem slitTop_snd : C.slitTop.2 = C.radius := rfl

/-- A vertical segment on a side `|x| = R` of the box is outside the domain. -/
theorem vertical_side_subset (hpq : p.1 = q.1) (hp : |p.1| = C.radius) :
    Chazelle.segment p q ⊆ C.domᶜ := by
  grind [dom, box, segment]

/-- A horizontal segment on a side `|y| = R` of the box is outside the domain. -/
theorem horizontal_side_subset (hpq : p.2 = q.2) (hp : |p.2| = C.radius) :
    Chazelle.segment p q ⊆ C.domᶜ := by
  grind [dom, box, segment]

/-- A segment inside a chain edge is outside the domain. -/
theorem segment_subset_of_mem_chainEdge (hj : j < C.m)
    (hp : p ∈ C.chainEdge j) (hq : q ∈ C.chainEdge j) : Chazelle.segment p q ⊆ C.domᶜ := by
  intro x hx
  exact C.set_subset_dom_compl ⟨j, hj, by
      exact Geometry.segment_subset_of_convex (Geometry.segment_convex _ _) hp hq hx⟩

theorem slit_subset_dom_compl' : Chazelle.segment C.top C.slitTop ⊆ C.domᶜ :=
  C.slit_subset_dom_compl

/-- The anchor path of a chain point `q` on edge `j`: `q, vertex j, vertex (j-1), …, vertex 0,
vertex 1, …, vertex topIdx, slitTop`. -/
noncomputable def chainAnchor (q : Point) (j : ℕ) (i : ℕ) : Point :=
  if i = 0 then q
  else if i ≤ j + 1 then C.vertex (j + 1 - i)
  else if i ≤ j + 1 + C.topIdx then C.vertex (i - (j + 1))
  else C.slitTop

theorem chainAnchor_zero (q : Point) (j : ℕ) : C.chainAnchor q j 0 = q := by
  simp [chainAnchor]

theorem chainAnchor_last (q : Point) (j : ℕ) :
    C.chainAnchor q j (j + 1 + C.topIdx + 1) = C.slitTop := by
  grind [chainAnchor]

/-- The vertices of the chain, seen from the anchor path, step along chain edges. -/
theorem vertex_segment_subset (hi : i < C.m) :
    Chazelle.segment (C.vertex i) (C.vertex (i + 1)) ⊆ C.domᶜ := by
  rw [← C.chainEdge_eq i]
  exact fun x hx => C.set_subset_dom_compl ⟨i, hi, hx⟩

/-- The anchor path of a chain point is a good path. -/
theorem goodPath_chainAnchor (hj : j < C.m) (hq : q ∈ C.chainEdge j) :
    C.GoodPath (C.chainAnchor q j) (j + 1 + C.topIdx + 1) := by
  have hT := C.topIdx_le
  intro i hi
  simp only [chainAnchor]
  by_cases hi0 : i = 0
  · subst hi0
    rwd [ite_eq_left, ite_eq_right,
      ite_eq_left]
    exact C.segment_subset_of_mem_chainEdge hj hq (C.vertex_mem_chainEdge j)
  rw [ite_eq_right hi0, ite_eq_right (show ¬ (i + 1 = 0) by omega)]
  by_cases hi1 : i ≤ j + 1
  · rw [ite_eq_left hi1]
    rcases hi1.lt_or_eq with hlt | heq
    · -- going backwards along the chain
      rwd [ite_eq_left]
      rw [show j + 1 - i = (j + 1 - (i + 1)) + 1 by omega, Geometry.segment_comm]
      grind [vertex_segment_subset]
    · -- at vertex `0`: go forward to vertex `1`, or to the slit top if the top is vertex `0`
      subst heq
      rwd [ite_eq_right, Nat.sub_self]
      by_cases hT0 : C.topIdx = 0
      · grind [top, slit_subset_dom_compl', slitTop]
      · grind [vertex_segment_subset]
  · rw [ite_eq_right hi1, ite_eq_right (show ¬ (i + 1 ≤ j + 1) by omega)]
    by_cases hi2 : i ≤ j + 1 + C.topIdx
    · rw [ite_eq_left hi2]
      rcases hi2.lt_or_eq with hlt | heq
      · grind [vertex_segment_subset]
      · rwd [ite_eq_right]
        rw [show C.vertex (i - (j + 1)) = C.top by
            grind [top]]
        exact C.slit_subset_dom_compl'
    omega

/-- **Every anchorable point has an anchor path**: a good path from it to the slit top. -/
theorem exists_anchor (hq : C.Anchorable q) :
    ∃ f L, f 0 = q ∧ f L = C.slitTop ∧ C.GoodPath f L := by
  rcases hq with hq | hq | hq | hq
  · obtain ⟨j, hj, hqj⟩ := hq
    exact ⟨C.chainAnchor q j, j + 1 + C.topIdx + 1, C.chainAnchor_zero q j,
      C.chainAnchor_last q j, C.goodPath_chainAnchor hj hqj⟩
  · refine ⟨fun i => if i = 0 then q else C.slitTop, 1, by simp, by simp, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    simp only [ite_true, zero_add, one_ne_zero, ite_false]
    intro x hx
    apply C.slit_subset_dom_compl
    exact Geometry.segment_subset_of_convex (Geometry.segment_convex _ _) hq
      C.slitTop_mem_slit hx
  · -- on a vertical side: go up to the top side, then along it
    refine ⟨fun i => if i = 0 then q else if i = 1 then (q.1, C.radius) else C.slitTop, 2,
      by simp, by simp, ?_⟩
    grind [GoodPath, horizontal_side_subset, slitTop, vertical_side_subset]
  · -- on a horizontal side: go to the right side, up to the corner, then along the top
    refine ⟨fun i => if i = 0 then q else if i = 1 then (C.radius, q.2)
      else if i = 2 then (C.radius, C.radius) else C.slitTop, 3, by simp, by simp, ?_⟩
    grind [GoodPath, horizontal_side_subset, slitTop, vertical_side_subset]

/-! ### The closed walk of a chord -/

/-- The closed walk of a segment `[a, b]`: `a` followed by a path `path 0 = b, …, path M = a`. -/
def walkFun (a : Point) (path : ℕ → Point) (i : ℕ) : Point := if i = 0 then a else path (i - 1)

/-- The closed walk as a polygon with `M + 1` vertices `a, path 0, …, path (M - 1)`. -/
def walkPoly (a : Point) (path : ℕ → Point) (M : ℕ) : Polygon := funPoly (walkFun a path) (M + 1)

theorem walkFun_zero (a : Point) (path : ℕ → Point) : walkFun a path 0 = a := by simp [walkFun]

theorem walkFun_succ (a : Point) (path : ℕ → Point) (i : ℕ) : walkFun a path (i + 1) = path i := by
  simp [walkFun]

@[simp] theorem walkPoly_n (a : Point) (path : ℕ → Point) (M : ℕ) :
    (walkPoly a path M).n = M + 1 := by simp [walkPoly]

/-- The first edge of the walk is the segment `[a, path 0]`. -/
theorem walkPoly_edge_zero (a : Point) (path : ℕ → Point) (hM : 0 < M) :
    (walkPoly a path M).edge 0 = Chazelle.segment a (path 0) := by
  grind [walkFun, walkPoly, funPoly_edge]

section
variable (hpath : C.GoodPath path M) (hend : path M = a)
include hpath hend

/-- Every edge of the walk other than the first lies in the obstacle. -/
theorem walkPoly_edge_subset
    (hk0 : 0 < k) (hk : k < M + 1) :
    (walkPoly a path M).edge k ⊆ C.domᶜ := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rcases Nat.lt_or_ge (i + 1 + 1) (M + 1) with hlt | hge
  · rw [walkPoly, funPoly_edge _ hlt, walkFun_succ, walkFun_succ]
    exact auto hpath i
  · rwd [walkPoly, show i + 1 = M + 1 - 1 by omega, funPoly_edge_last, walkFun_zero, show M + 1 - 1 = i + 1 by omega, walkFun_succ, ← hend,
      show i = M - 1 by omega]
    have := auto hpath (M - 1)
    grind

/-- The boundary of the walk lies in the obstacle together with the segment `[a, path 0]`. -/
theorem walkPoly_boundary_subset
    (hM : 0 < M) :
    (walkPoly a path M).boundary ⊆ C.domᶜ ∪ Chazelle.segment a (path 0) := by
  rintro p ⟨k, hk, hp⟩
  rw [walkPoly_n] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · grind [walkPoly_edge_zero]
  · left
    exact C.walkPoly_edge_subset hpath hend hk0 hk hp

end

/-- **The parity flip across a segment with anchorable endpoints.**  For a non-vertical segment
`[a, b]` with `a, b` anchorable and a point `z` of the segment in the domain, there is a closed
walk `Γ` with boundary in `(dom C)ᶜ ∪ [a, b]` whose crossing parity flips across the segment at
`z`. -/
theorem exists_walk_parity_flip (ha : C.Anchorable a) (hb : C.Anchorable b)
    (hab : a.1 ≠ b.1) (hz : z ∈ Chazelle.segment a b) (hzd : z ∈ C.dom) :
    ∃ Γ : Polygon, Γ.boundary ⊆ C.domᶜ ∪ Chazelle.segment a b ∧
      ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
        (z.1, z.2 + ε) ∉ Γ.boundary ∧ (z.1, z.2 - ε) ∉ Γ.boundary ∧
          parity Γ (z.1, z.2 + ε) ≠ parity Γ (z.1, z.2 - ε) := by
  obtain ⟨fa, La, ha0, haL, hfa⟩ := C.exists_anchor ha
  obtain ⟨fb, Lb, hb0, hbL, hfb⟩ := C.exists_anchor hb
  set path := concatPath fb (revPath fa La) Lb with hpath_def
  have hpath : C.GoodPath path (Lb + La) := C.goodPath_concat hfb (C.goodPath_reverse hfa) (by grind [revPath])
  have hend : path (Lb + La) = a := by
    grind [concatPath, revPath]
  have hp0 : path 0 = b := by grind [concatPath_zero]
  refine ⟨walkPoly a path (Lb + La), ?_, ?_⟩
  · grind [walkPoly_boundary_subset]
  · have h0n : 0 < (walkPoly a path (Lb + La)).n := by grind [walkPoly_n]
    have hv1 : (walkPoly a path (Lb + La)).vtx ((0 + 1) % (walkPoly a path (Lb + La)).n) = b := by
      rw [walkPoly_n, auto Nat.mod_eq_of_lt, walkPoly, auto funPoly_vtx,
        walkFun_succ, hp0]
    exact parity_flip (walkPoly a path (Lb + La)) h0n (by grind [walkPoly_edge_zero]) (by grind [funPoly_vtx, walkFun, walkPoly]) (by grind [Anchorable.not_mem_dom, funPoly_vtx, walkFun, walkPoly]) (by grind [Anchorable.not_mem_dom]) (by
        intro k hk hk0 hzk
        rw [walkPoly_n] at hk
        exact C.walkPoly_edge_subset hpath hend (Nat.pos_of_ne_zero hk0) hk hzk hzd)

/-! ### Submaps and chord separation -/

/-- The free set of the submap `S`: the domain minus the chords of `S`. -/
def freeOf (S : Set (Set Point)) : Set Point := C.dom \ ⋃₀ S

/-- The regions of the submap `S`: the connected components of its free set. -/
def regionsOf (S : Set (Set Point)) : Set (Set Point) :=
  {U | ∃ z ∈ C.freeOf S, U = connectedComponentIn (C.freeOf S) z}

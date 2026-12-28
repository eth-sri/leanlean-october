module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SpecPhases
public import Chazelle.Core.FactsInterior
public import Chazelle.Core.Setup

/-!
# WP-N, part 1: the top and bottom sides of a trapezoid (distinct heights)

For a simple polygon `Q` with pairwise distinct vertex heights and trapezoid data `D` of a region
`U = D.region` of its horizontal visibility map, with left and right side edges `i`, `j`, heights
`y₁ < y₂` and top and bottom vertices `vt = D.top`, `vb = D.bot`:

* the only boundary point of the open top side `(Lt, Rt) × {y₂}` (with `Lt = edgeX Q i y₂`,
  `Rt = edgeX Q j y₂`) is the vertex `vt` (`top_bdry`); every other point of it is interior, in
  the closure of `U`, and on a chord (`top_chord_pt`);
* a chord meeting the closure of `U` in an interior point does so on the open top or bottom side
  (`touch_cases`);
* a chord through the open top side has its left end at `Lt` or at `vt`, its right end at `vt`
  or at `Rt` (`top_chord_ends`);
* if the open top side is empty, `vt` is the upper end of both side edges (`top_empty`);
* if `vt` is not at the left corner, some chord through the top side ends at the left corner
  (`exists_top_chord_left`), and symmetrically on the right;

and the same for the bottom side.
-/

namespace Chazelle.Core.OutGeom

open Set Filter Topology Chazelle.Visibility
open Chazelle.Mountain (TrapData topVtx botVtx)
open Chazelle.Jordan (simple_vtx_inj simple_openEdge_not_mem_other simple_openEdge_ne_vtx
  exists_openEdge_of_mem_boundary simple_endpoint_of_mem_two succIdx_lt simple_vtx_succ_ne)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext point_ext_iff continuous_lerp)

@[expose] public section

variable {k e v : ℕ} {z : Point} {ε x a b : ℝ} {c : Set Point}

variable {Q : Polygon} (hQ : Q.Simple) (hdh : Q.DistinctHeights) (D : TrapData Q)

/-! ## Vertices at the side heights -/

include hdh in
/-- The top vertex is the only vertex at the top height. -/
theorem vtx_eq_top (hQ : Q.Simple) (hk : k < Q.n) (hy : (Q.vtx k).2 = D.y₂) :
    k = D.top := by
  by_contra hne
  exact hdh k D.top hk (D.top_lt hQ) hne (hy.trans (D.top_snd hQ).symm)

include hdh in
/-- The bottom vertex is the only vertex at the bottom height. -/
theorem vtx_eq_bot (hQ : Q.Simple) (hk : k < Q.n) (hy : (Q.vtx k).2 = D.y₁) :
    k = D.bot := by
  by_contra hne
  exact hdh k D.bot hk (D.bot_lt hQ) hne (hy.trans (D.bot_snd hQ).symm)

include hQ in
/-- The top vertex lies on the closed top side. -/
theorem top_x_mem : Q.edgeX D.i D.y₂ ≤ (Q.vtx D.top).1 ∧ (Q.vtx D.top).1 ≤ Q.edgeX D.j D.y₂ := by
  have h := D.isTrap.topVtx_mem hQ D.free
  exact ⟨h.2.2.1, h.2.2.2⟩

include hQ in
/-- The bottom vertex lies on the closed bottom side. -/
theorem bot_x_mem : Q.edgeX D.i D.y₁ ≤ (Q.vtx D.bot).1 ∧ (Q.vtx D.bot).1 ≤ Q.edgeX D.j D.y₁ := by
  have h := D.isTrap.botVtx_mem hQ D.free
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ## Boundary points of the open sides -/

include hQ in
/-- A boundary point `z` of height `y₀` near which the points on the `ε`-side of the line are in
the region is a vertex (a non-vertex boundary point lies inside a non-horizontal edge, whose
points on the `ε`-side would be boundary points of the region). -/
theorem side_bdry_vtx (hε : ε = 1 ∨ ε = -1) (hz : z ∈ Q.boundary)
    (hdh : Q.DistinctHeights)
    (hnear : ∀ᶠ p' in 𝓝 z, 0 < ε * (p'.2 - z.2) → p' ∈ D.region) :
    ∃ m, m < Q.n ∧ Q.vtx m = z := by
  by_contra hv
  push Not at hv
  obtain ⟨e, he, t, ht, hzt⟩ := auto exists_openEdge_of_mem_boundary Q
  set a := Q.vtx e with ha
  set b := Q.vtx ((e + 1) % Q.n) with hb
  have hab : a.2 ≠ b.2 :=
    hdh e _ he (succIdx_lt Q he) (by grind)
  -- move along the edge towards the `ε` side
  set d := ε * (b.2 - a.2) with hd
  set g : ℝ → Point := fun s => lerp a b (t + s * d) with hg
  obtain ⟨s, ⟨h1, h2⟩, hs⟩ := ((((show Tendsto g (𝓝[>] 0) (𝓝 z) by
        rw [← show g 0 = z by grind]; exact (((continuous_lerp a b).comp (by fun_prop)).tendsto 0).mono_left nhdsWithin_le_nhds).eventually hnear).and ((show Tendsto (fun s : ℝ => t + s * d) (𝓝[>] 0) (𝓝 t) by
        have := (show Continuous (fun s : ℝ => t + s * d) by fun_prop).tendsto 0
        simp only [zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds).eventually (isOpen_Ioo.mem_nhds ht))).and self_mem_nhdsWithin).exists
  exact (D.region_subset_interior hQ (h1 (by
        rw [show (g s).2 - z.2 = s * d * (b.2 - a.2) by
            grind]
        rw [show ε * (s * d * (b.2 - a.2)) = s * (d * d) by grind]
        exact mul_pos hs (auto mul_self_pos.2)))).2 (⟨e, he, Chazelle.Geometry.lerp_mem_segment _ _ h2.1.le h2.2.le⟩)

include hQ hdh in
/-- **The only boundary point of the open top side is the top vertex.** -/
theorem top_bdry (hx1 : Q.edgeX D.i D.y₂ < x) (hx2 : x < Q.edgeX D.j D.y₂)
    (hb : ((x, D.y₂)) ∈ Q.boundary) : ((x, D.y₂)) = Q.vtx D.top := by
  obtain ⟨m⟩ := side_bdry_vtx hQ D (Or.inr rfl) hb hdh (D.isTrap.near_top hx1 hx2)
  grind [vtx_eq_top]

include hQ hdh in
/-- **The only boundary point of the open bottom side is the bottom vertex.** -/
theorem bot_bdry (hx1 : Q.edgeX D.i D.y₁ < x) (hx2 : x < Q.edgeX D.j D.y₁)
    (hb : ((x, D.y₁)) ∈ Q.boundary) : ((x, D.y₁)) = Q.vtx D.bot := by
  obtain ⟨m⟩ := side_bdry_vtx hQ D (Or.inl rfl) hb hdh (D.isTrap.near_bot hx1 hx2)
  grind [vtx_eq_bot]

include hQ hdh in
/-- A point of the open top side other than the top vertex is an interior point of the closure
of the region lying on a chord. -/
theorem top_chord_pt (hx1 : Q.edgeX D.i D.y₂ < x) (hx2 : x < Q.edgeX D.j D.y₂)
    (hne : ((x, D.y₂)) ≠ Q.vtx D.top) :
    ∃ c ∈ chords Q, ((x, D.y₂)) ∈ c ∧ ((x, D.y₂)) ∈ Q.filled \ Q.boundary ∧
      ((x, D.y₂)) ∈ closure D.region := by
  have hc := D.isTrap.top_mem_closure hx1 hx2
  have hnb : ((x, D.y₂) : Point) ∉ Q.boundary := fun hb => hne (auto top_bdry hQ hdh D)
  rcases D.isTrap.top_side hQ D.free hx1 hx2 with hb | ⟨c, hc', hmem⟩
  · grind
  · exact ⟨c, hc', hmem, ⟨D.isTrap.closure_subset_filled hQ D.free hc, hnb⟩, hc⟩

include hQ hdh in
/-- A point of the open bottom side other than the bottom vertex is an interior point of the
closure of the region lying on a chord. -/
theorem bot_chord_pt (hx1 : Q.edgeX D.i D.y₁ < x) (hx2 : x < Q.edgeX D.j D.y₁)
    (hne : ((x, D.y₁)) ≠ Q.vtx D.bot) :
    ∃ c ∈ chords Q, ((x, D.y₁)) ∈ c ∧ ((x, D.y₁)) ∈ Q.filled \ Q.boundary ∧
      ((x, D.y₁)) ∈ closure D.region := by
  have hc := D.isTrap.bot_mem_closure hx1 hx2
  have hnb : ((x, D.y₁) : Point) ∉ Q.boundary := fun hb => hne (auto bot_bdry hQ hdh D)
  rcases D.isTrap.bot_side hQ D.free hx1 hx2 with hb | ⟨c, hc', hmem⟩
  · grind
  · exact ⟨c, hc', hmem, ⟨D.isTrap.closure_subset_filled hQ D.free hc, hnb⟩, hc⟩

include hQ in
/-- **A chord touches the region on its open top or bottom side.** -/
theorem touch_cases (hc : c ∈ chords Q) (hzc : z ∈ c)
    (hzD : z ∈ Q.filled \ Q.boundary) (hzU : z ∈ closure D.region) :
    (z.2 = D.y₂ ∧ Q.edgeX D.i D.y₂ < z.1 ∧ z.1 < Q.edgeX D.j D.y₂) ∨
      (z.2 = D.y₁ ∧ Q.edgeX D.i D.y₁ < z.1 ∧ z.1 < Q.edgeX D.j D.y₁) := by
  obtain ⟨h1, h2, h3, h4⟩ := closure_trapSet_subset Q D.i D.j D.y₁ D.y₂ hzU
  have hnotL : z.1 ≠ Q.edgeX D.i z.2 := fun e =>
    hzD.2 ⟨D.i, D.isTrap.hi, auto D.isTrap.mem_edgeL⟩
  have h4' : z.1 < Q.edgeX D.j z.2 := lt_of_le_of_ne h4 fun e =>
      hzD.2 ⟨D.j, D.isTrap.hj, auto D.isTrap.mem_edgeR⟩
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · exact absurd ⟨h1, h2, by grind, h4'⟩ fun h =>
          (D.region_subset_freeRegion hQ h).2 ⟨c, hc, hzc⟩
    grind
  grind

include hQ hdh in
/-- **The ends of a chord through the open top side**: its left end is the left corner or the
top vertex, its right end the top vertex or the right corner. -/
theorem top_chord_ends (hch : IsHChord Q D.y₂ a b)
    (hz : z ∈ hseg D.y₂ a b) (hzD : z ∈ Q.filled \ Q.boundary)
    (hz1 : Q.edgeX D.i D.y₂ < z.1) (hz2 : z.1 < Q.edgeX D.j D.y₂) :
    Q.edgeX D.i D.y₂ ≤ a ∧ (a = Q.edgeX D.i D.y₂ ∨ a = (Q.vtx D.top).1) ∧
      b ≤ Q.edgeX D.j D.y₂ ∧ (b = Q.edgeX D.j D.y₂ ∨ b = (Q.vtx D.top).1) := by
  obtain ⟨hzy, hza, hzb⟩ := hz
  have_hy12
  have hza' : a < z.1 := by
    rcases hza.lt_or_eq with h | h
    · omega
    · exfalso; apply hzD.2
      rw [show z = ((a, D.y₂) : Point) from point_ext h.symm hzy]; exact hch.left_mem
  have hzb' : z.1 < b := by
    rcases hzb.lt_or_eq with h | h
    · omega
    · exfalso; apply hzD.2
      rw [show z = ((b, D.y₂) : Point) from point_ext h hzy]; exact hch.right_mem
  have ha1 : Q.edgeX D.i D.y₂ ≤ a := by
    by_contra hlt; push Not at hlt
    exact (hch.open_int _ hlt (by linarith)).2 ⟨D.i, D.isTrap.hi, D.isTrap.mem_edgeL hy12 le_rfl rfl⟩
  have hb1 : b ≤ Q.edgeX D.j D.y₂ := by
    by_contra hlt; push Not at hlt
    exact (hch.open_int _ (by linarith) hlt).2 ⟨D.j, D.isTrap.hj, D.isTrap.mem_edgeR hy12 le_rfl rfl⟩
  refine ⟨ha1, ?_, hb1, ?_⟩
  · rcases ha1.lt_or_eq with h | h
    · right
      have := top_bdry hQ hdh D h (by linarith) hch.left_mem
      grind
    grind
  · rcases hb1.lt_or_eq with h | h
    · right
      have := top_bdry hQ hdh D (by linarith) h hch.right_mem
      grind
    grind

include hQ hdh in
/-- **The ends of a chord through the open bottom side.** -/
theorem bot_chord_ends (hch : IsHChord Q D.y₁ a b)
    (hz : z ∈ hseg D.y₁ a b) (hzD : z ∈ Q.filled \ Q.boundary)
    (hz1 : Q.edgeX D.i D.y₁ < z.1) (hz2 : z.1 < Q.edgeX D.j D.y₁) :
    Q.edgeX D.i D.y₁ ≤ a ∧ (a = Q.edgeX D.i D.y₁ ∨ a = (Q.vtx D.bot).1) ∧
      b ≤ Q.edgeX D.j D.y₁ ∧ (b = Q.edgeX D.j D.y₁ ∨ b = (Q.vtx D.bot).1) := by
  obtain ⟨hzy, hza, hzb⟩ := hz
  have_hy12
  have hza' : a < z.1 := by
    rcases hza.lt_or_eq with h | h
    · omega
    · exfalso; apply hzD.2
      rw [show z = ((a, D.y₁) : Point) from point_ext h.symm hzy]; exact hch.left_mem
  have hzb' : z.1 < b := by
    rcases hzb.lt_or_eq with h | h
    · omega
    · exfalso; apply hzD.2
      rw [show z = ((b, D.y₁) : Point) from point_ext h hzy]; exact hch.right_mem
  have ha1 : Q.edgeX D.i D.y₁ ≤ a := by
    by_contra hlt; push Not at hlt
    exact (hch.open_int _ hlt (by linarith)).2 ⟨D.i, D.isTrap.hi, D.isTrap.mem_edgeL le_rfl hy12 rfl⟩
  have hb1 : b ≤ Q.edgeX D.j D.y₁ := by
    by_contra hlt; push Not at hlt
    exact (hch.open_int _ (by linarith) hlt).2 ⟨D.j, D.isTrap.hj, D.isTrap.mem_edgeR le_rfl hy12 rfl⟩
  refine ⟨ha1, ?_, hb1, ?_⟩
  · rcases ha1.lt_or_eq with h | h
    · right
      have := bot_bdry hQ hdh D h (by linarith) hch.left_mem
      grind
    grind
  · rcases hb1.lt_or_eq with h | h
    · right
      have := bot_bdry hQ hdh D (by linarith) h hch.right_mem
      grind
    grind


include hQ hdh in
/-- **An empty top side**: the top vertex is at both upper corners. -/
theorem top_empty (h : Q.edgeX D.j D.y₂ ≤ Q.edgeX D.i D.y₂) :
    Q.vtx D.top = ((Q.edgeX D.i D.y₂, D.y₂)) ∧
      Q.vtx D.top = ((Q.edgeX D.j D.y₂, D.y₂)) := by
  have heq := le_antisymm (D.isTrap.edgeX_le_top hQ D.free) h
  have_hy12
  have h2 : ((Q.edgeX D.i D.y₂, D.y₂) : Point) ∈ Q.edge D.j := auto D.isTrap.mem_edgeR
  obtain ⟨m⟩ := Final.exists_vtx_of_mem_two_edges hQ D.isTrap.hi D.isTrap.hj
    (D.isTrap.ne hQ D.free.1) (D.isTrap.mem_edgeL hy12 le_rfl rfl) h2
  grind [vtx_eq_top]

include hQ hdh in
/-- **An empty bottom side**: the bottom vertex is at both lower corners. -/
theorem bot_empty (h : Q.edgeX D.j D.y₁ ≤ Q.edgeX D.i D.y₁) :
    Q.vtx D.bot = ((Q.edgeX D.i D.y₁, D.y₁)) ∧
      Q.vtx D.bot = ((Q.edgeX D.j D.y₁, D.y₁)) := by
  have heq := le_antisymm (D.isTrap.edgeX_le_bot hQ D.free) h
  have_hy12
  have h2 : ((Q.edgeX D.i D.y₁, D.y₁) : Point) ∈ Q.edge D.j := auto D.isTrap.mem_edgeR
  obtain ⟨m⟩ := Final.exists_vtx_of_mem_two_edges hQ D.isTrap.hi D.isTrap.hj
    (D.isTrap.ne hQ D.free.1) (D.isTrap.mem_edgeL le_rfl hy12 rfl) h2
  grind [vtx_eq_bot]

/-- A chord of `Q` through a point of height `y`, as a horizontal chord at height `y`. -/
theorem chord_hseg (hQ : Q.Simple) (hc : c ∈ chords Q) (hz : z ∈ c) :
    ∃ a b, IsHChord Q z.2 a b ∧ c = hseg z.2 a b := by
  obtain ⟨v, σ, hv, hσ, hdir, rfl, hch⟩ := chords_spec hQ hc
  have hz' := hz
  rw [chordSet_eq_hseg] at hz'
  rw [hz'.1, chordSet_eq_hseg]
  grind

set_option hygiene false

local macro "obtain_a_3" : tactic => `(tactic| (
    obtain ⟨a, b, hch, rfl⟩ := auto chord_hseg))

include hQ hdh in
/-- **Left top corner**: if the top vertex is not at the left upper corner, some chord through
the open top side ends at that corner. -/
theorem exists_top_chord_left (hne : (Q.vtx D.top).1 ≠ Q.edgeX D.i D.y₂) :
    ∃ c ∈ chords Q, ∃ b, IsHChord Q D.y₂ (Q.edgeX D.i D.y₂) b ∧
      c = hseg D.y₂ (Q.edgeX D.i D.y₂) b ∧
      ∃ z ∈ c, z ∈ Q.filled \ Q.boundary ∧ z ∈ closure D.region := by
  obtain ⟨hx1, hx2⟩ := top_x_mem hQ D
  set x := (Q.edgeX D.i D.y₂ + (Q.vtx D.top).1) / 2 with hx
  have hxa : Q.edgeX D.i D.y₂ < x := by grind
  obtain ⟨c, hc, hzc, hzD, hzU⟩ := auto top_chord_pt hQ hdh D hxa (by linarith)
  obtain_a_3
  obtain ⟨-, ha, -⟩ := top_chord_ends hQ hdh D hch hzc hzD hxa (by linarith)
  grind [hseg]

include hQ hdh in
/-- **Right top corner**: if the top vertex is not at the right upper corner, some chord through
the open top side ends at that corner. -/
theorem exists_top_chord_right (hne : (Q.vtx D.top).1 ≠ Q.edgeX D.j D.y₂) :
    ∃ c ∈ chords Q, ∃ a, IsHChord Q D.y₂ a (Q.edgeX D.j D.y₂) ∧
      c = hseg D.y₂ a (Q.edgeX D.j D.y₂) ∧
      ∃ z ∈ c, z ∈ Q.filled \ Q.boundary ∧ z ∈ closure D.region := by
  obtain ⟨hx1, hx2⟩ := top_x_mem hQ D
  set x := ((Q.vtx D.top).1 + Q.edgeX D.j D.y₂) / 2 with hx
  have hxb : x < Q.edgeX D.j D.y₂ := by grind
  obtain ⟨c, hc, hzc, hzD, hzU⟩ := auto top_chord_pt hQ hdh D (by linarith)
  obtain_a_3
  obtain ⟨-, -, -, hb⟩ := top_chord_ends hQ hdh D hch hzc hzD (by linarith) hxb
  grind [hseg]

include hQ hdh in
/-- **Left bottom corner.** -/
theorem exists_bot_chord_left (hne : (Q.vtx D.bot).1 ≠ Q.edgeX D.i D.y₁) :
    ∃ c ∈ chords Q, ∃ b, IsHChord Q D.y₁ (Q.edgeX D.i D.y₁) b ∧
      c = hseg D.y₁ (Q.edgeX D.i D.y₁) b ∧
      ∃ z ∈ c, z ∈ Q.filled \ Q.boundary ∧ z ∈ closure D.region := by
  obtain ⟨hx1, hx2⟩ := bot_x_mem hQ D
  set x := (Q.edgeX D.i D.y₁ + (Q.vtx D.bot).1) / 2 with hx
  have hxa : Q.edgeX D.i D.y₁ < x := by grind
  obtain ⟨c, hc, hzc, hzD, hzU⟩ := auto bot_chord_pt hQ hdh D hxa (by linarith)
  obtain_a_3
  obtain ⟨-, ha, -⟩ := bot_chord_ends hQ hdh D hch hzc hzD hxa (by linarith)
  grind [hseg]

include hQ hdh in
/-- **Right bottom corner.** -/
theorem exists_bot_chord_right (hne : (Q.vtx D.bot).1 ≠ Q.edgeX D.j D.y₁) :
    ∃ c ∈ chords Q, ∃ a, IsHChord Q D.y₁ a (Q.edgeX D.j D.y₁) ∧
      c = hseg D.y₁ a (Q.edgeX D.j D.y₁) ∧
      ∃ z ∈ c, z ∈ Q.filled \ Q.boundary ∧ z ∈ closure D.region := by
  obtain ⟨hx1, hx2⟩ := bot_x_mem hQ D
  set x := ((Q.vtx D.bot).1 + Q.edgeX D.j D.y₁) / 2 with hx
  have hxb : x < Q.edgeX D.j D.y₁ := by grind
  obtain ⟨c, hc, hzc, hzD, hzU⟩ := auto bot_chord_pt hQ hdh D (by linarith)
  obtain_a_3
  obtain ⟨-, -, -, hb⟩ := bot_chord_ends hQ hdh D hch hzc hzD (by linarith) hxb
  grind [hseg]

/-! ## Vertices at the corners are ends of the side edges -/

/-- A vertex on an edge, above the lower end of the edge, is its upper end. -/
theorem endpoint_upper (hQ : Q.Simple) (he : e < Q.n) (hv : v < Q.n)
    (hmem : Q.vtx v ∈ Q.edge e) (hbot : edgeBot Q e < (Q.vtx v).2) :
    (v = e ∧ (Q.vtx ((e + 1) % Q.n)).2 < (Q.vtx v).2) ∨
      (v = (e + 1) % Q.n ∧ (Q.vtx e).2 < (Q.vtx v).2) := by
  unfold edgeBot at hbot
  rcases Chazelle.Existence.eq_endpoint_of_vtx_mem_edge hQ hv he hmem with h | h
  · left
    refine ⟨auto simple_vtx_inj, ?_⟩
    grind
  · right
    refine ⟨simple_vtx_inj hQ hv (succIdx_lt Q he) h, ?_⟩
    grind

/-- A vertex on an edge, below the upper end of the edge, is its lower end. -/
theorem endpoint_lower (hQ : Q.Simple) (he : e < Q.n) (hv : v < Q.n)
    (hmem : Q.vtx v ∈ Q.edge e) (htop : (Q.vtx v).2 < edgeTop Q e) :
    (v = e ∧ (Q.vtx v).2 < (Q.vtx ((e + 1) % Q.n)).2) ∨
      (v = (e + 1) % Q.n ∧ (Q.vtx v).2 < (Q.vtx e).2) := by
  unfold edgeTop at htop
  rcases Chazelle.Existence.eq_endpoint_of_vtx_mem_edge hQ hv he hmem with h | h
  · left
    refine ⟨auto simple_vtx_inj, ?_⟩
    grind
  · right
    refine ⟨simple_vtx_inj hQ hv (succIdx_lt Q he) h, ?_⟩
    grind

include hQ in
/-- The top vertex at the left upper corner is an end of the left edge, above the other end. -/
theorem top_left_upper (h : Q.vtx D.top = ((Q.edgeX D.i D.y₂, D.y₂))) :
    (D.top = D.i ∧ (Q.vtx ((D.i + 1) % Q.n)).2 < (Q.vtx D.top).2) ∨
      (D.top = (D.i + 1) % Q.n ∧ (Q.vtx D.i).2 < (Q.vtx D.top).2) := by
  refine endpoint_upper hQ D.isTrap.hi (D.top_lt hQ) ?_ ?_
  · rw [h]; exact D.isTrap.mem_edgeL ((D.isTrap.bot_lt.trans D.isTrap.lt_top).le) le_rfl rfl
  · rw [D.top_snd hQ]; exact lt_of_le_of_lt D.isTrap.botL (D.isTrap.bot_lt.trans D.isTrap.lt_top)

include hQ in
/-- The top vertex at the right upper corner is an end of the right edge, above the other end. -/
theorem top_right_upper (h : Q.vtx D.top = ((Q.edgeX D.j D.y₂, D.y₂))) :
    (D.top = D.j ∧ (Q.vtx ((D.j + 1) % Q.n)).2 < (Q.vtx D.top).2) ∨
      (D.top = (D.j + 1) % Q.n ∧ (Q.vtx D.j).2 < (Q.vtx D.top).2) := by
  refine endpoint_upper hQ D.isTrap.hj (D.top_lt hQ) ?_ ?_
  · rw [h]; exact D.isTrap.mem_edgeR ((D.isTrap.bot_lt.trans D.isTrap.lt_top).le) le_rfl rfl
  · rw [D.top_snd hQ]; exact lt_of_le_of_lt D.isTrap.botR (D.isTrap.bot_lt.trans D.isTrap.lt_top)

include hQ in
/-- The bottom vertex at the left lower corner is an end of the left edge, below the other end. -/
theorem bot_left_lower (h : Q.vtx D.bot = ((Q.edgeX D.i D.y₁, D.y₁))) :
    (D.bot = D.i ∧ (Q.vtx D.bot).2 < (Q.vtx ((D.i + 1) % Q.n)).2) ∨
      (D.bot = (D.i + 1) % Q.n ∧ (Q.vtx D.bot).2 < (Q.vtx D.i).2) := by
  refine endpoint_lower hQ D.isTrap.hi (D.bot_lt hQ) ?_ ?_
  · rw [h]; exact D.isTrap.mem_edgeL le_rfl ((D.isTrap.bot_lt.trans D.isTrap.lt_top).le) rfl
  · rw [D.bot_snd hQ]; exact lt_of_lt_of_le (D.isTrap.bot_lt.trans D.isTrap.lt_top) D.isTrap.topL

include hQ in
/-- The bottom vertex at the right lower corner is an end of the right edge, below the other
end. -/
theorem bot_right_lower (h : Q.vtx D.bot = ((Q.edgeX D.j D.y₁, D.y₁))) :
    (D.bot = D.j ∧ (Q.vtx D.bot).2 < (Q.vtx ((D.j + 1) % Q.n)).2) ∨
      (D.bot = (D.j + 1) % Q.n ∧ (Q.vtx D.bot).2 < (Q.vtx D.j).2) := by
  refine endpoint_lower hQ D.isTrap.hj (D.bot_lt hQ) ?_ ?_
  · rw [h]; exact D.isTrap.mem_edgeR le_rfl ((D.isTrap.bot_lt.trans D.isTrap.lt_top).le) rfl
  · rw [D.bot_snd hQ]; exact lt_of_lt_of_le (D.isTrap.bot_lt.trans D.isTrap.lt_top) D.isTrap.topR

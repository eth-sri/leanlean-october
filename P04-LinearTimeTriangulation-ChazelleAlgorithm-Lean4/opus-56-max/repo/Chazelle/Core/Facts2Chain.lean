module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Facts2TrapDeg
public import Chazelle.Core.FactsFullDegInt

/-!
# WP-B, part 2: degree `≤ 4` of the full augmented map of a chain model (`FullDegSpec`)

The chain model of a chain `C` (box of half-side `C.radius`, obstacle the chain and the slit) is an
instance of the segment-obstacle setting of `Chazelle.Core.Facts2Trap`: the segments are the chain
edges (ordered by height), the slit and the two vertical sides of the box (`ChainObs.segs`), and
`SegObs.dom C.radius (segs C) = C.dom` (`ChainObs.dom_eq`).  When the host polygon is simple with
pairwise distinct vertex heights:

* the segments satisfy `SegObs.Good` (`ChainObs.good`): chain edges are not horizontal, meet only
  at chain vertices (simplicity), meet the slit only at the top vertex, and the vertices inside the
  box's height range are chain vertices, of distinct heights;
* the vertex chords `C.chords` satisfy `SegObs.FullAt` (`ChainObs.fullAt`): a domain point seen
  horizontally from a chain vertex lies on the chord of that vertex in that direction.

Hence (`SegObs.deg_le_four`) `fullDegLe_chain`: the full augmented map of the chain model has
degree at most `4`, and with the interior half (`fullDeg_interior`) **`fullDegSpec : FullDegSpec`**.

Model dependence: only `C.dom = box \ (chain ∪ slit)`, the vertex chords `C.chords` (through
`FullAt`) and the admissible chords being horizontal chords of the domain are used.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg rayPt)
open Chazelle.Geometry (point_ext)

namespace ChainObs

open SegObs

variable {u w p v : Point} {j k : ℕ} {R x : ℝ}

/-- A segment given by two points, ordered by height (lower end first). -/
noncomputable def ord (u w : Point) : Point × Point := if u.2 < w.2 then (u, w) else (w, u)

theorem seg_ord (u w : Point) : seg (ord u w) = Chazelle.segment u w := by
  unfold ord seg
  split_ifs
  · rfl
  · exact Geometry.segment_comm _ _

theorem ord_up (h : u.2 ≠ w.2) : (ord u w).1.2 < (ord u w).2.2 := by
  grind [ord]

variable (C : Chain)

/-- The left side of the box. -/
noncomputable def sideL : Point × Point := ((-C.radius, -C.radius), (-C.radius, C.radius))

/-- The right side of the box. -/
noncomputable def sideR : Point × Point := ((C.radius, -C.radius), (C.radius, C.radius))

/-- The slit, as a segment. -/
noncomputable def slitSeg : Point × Point := (C.top, C.slitTop)

/-- **The obstacle segments of the chain model**: the chain edges, the slit, the vertical sides
of the box. -/
noncomputable def segs : Set (Point × Point) :=
  {s | ∃ k < C.m, s = ord (C.vertex k) (C.vertex (k + 1))} ∪ {slitSeg C, sideL C, sideR C}

variable {C}

/-- The chain has pairwise distinct vertex indices up to `m`. -/
theorem edgeIdx_inj_le (hj : j ≤ C.m) (hk : k ≤ C.m) (h : C.edgeIdx j = C.edgeIdx k) :
    j = k := by
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' C.s h) (by have := C.m_lt; omega) (by have := C.m_lt; omega)

/-- Distinct chain vertices have distinct heights. -/
theorem vertex_snd_ne (hDH : C.P.DistinctHeights) (hj : j ≤ C.m) (hk : k ≤ C.m)
    (hjk : j ≠ k) : (C.vertex j).2 ≠ (C.vertex k).2 :=
  hDH _ _ (C.edgeIdx_lt j) (C.edgeIdx_lt k) fun h => hjk (edgeIdx_inj_le hj hk h)

theorem side_seg_fst (hR : 0 < R)
    (hp : p ∈ seg (((x, -R), (x, R)))) : p.1 = x ∧ |p.2| ≤ R := by
  obtain ⟨h1⟩ := (mem_seg_iff (by grind)).1 hp
  grind [xAt]

/-- Where a point of an obstacle segment lies. -/
theorem seg_cases {s : Point × Point} (hs : s ∈ segs C) (hp : p ∈ seg s) :
    (p ∈ C.set ∧ ∃ k < C.m, s = ord (C.vertex k) (C.vertex (k + 1))) ∨
      (s = slitSeg C ∧ p ∈ C.slit) ∨ (s = sideL C ∧ p.1 = -C.radius ∧ |p.2| ≤ C.radius) ∨
      (s = sideR C ∧ p.1 = C.radius ∧ |p.2| ≤ C.radius) := by
  rcases_hs
  · left
    refine ⟨⟨k, hk, ?_⟩, k, hk, rfl⟩
    rw [seg_ord] at hp
    rw [C.chainEdge_eq]; omega
  · rcases hs with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, side_seg_fst C.radius_pos hp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, side_seg_fst C.radius_pos hp⟩))

theorem abs_fst_lt_of_set (hp : p ∈ C.set) : |p.1| < C.radius :=
  lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set hp).1 C.coordBound_lt_radius

theorem abs_top_fst_lt : |C.top.1| < C.radius := C.top_mem_box.1

/-- **The domain of the segment obstacles is the chain domain.** -/
theorem dom_eq : dom C.radius (segs C) = C.dom := by
  ext p
  simp only [dom, Chain.dom, Chain.obstacle, Set.mem_sdiff, Set.mem_union]
  refine and_congr_right fun hbox => not_congr ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain_s_7
    rcases seg_cases hs hps with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · grind
    · grind
    · have := hbox.1; grind
    · have := hbox.1; grind
  · rcases hp with ⟨k, hk, hpk⟩ | hp
    · refine seg_subset_obs (Or.inl ⟨k, hk, rfl⟩) ?_
      rw [seg_ord, ← C.chainEdge_eq]; omega
    · exact seg_subset_obs (s := slitSeg C) (Or.inr (by simp)) hp

/-- The vertices within the height range of the box are chain vertices. -/
theorem vert_eq_vertex (hv : IsVert (segs C) v) (hvR : |v.2| < C.radius) :
    ∃ j ≤ C.m, v = C.vertex j := by
  obtain ⟨s, hs, hvs⟩ := hv
  rcases_hs
  · grind [ord]
  · rcases hs with rfl | rfl | rfl
    · rcases hvs with rfl | rfl
      · exact ⟨C.topIdx, C.topIdx_le, rfl⟩
      · simp [slitSeg, Chain.slitTop, abs_of_pos C.radius_pos] at hvR
    all_goals grind [sideL, sideR]

/-- **The segment obstacles of a chain model are good** (simple host, distinct heights). -/
theorem good (hP : C.P.Simple) (hDH : C.P.DistinctHeights) : Good C.radius (segs C) := by
  have_htop
  · refine_union
  · intro s hs
    rcases_hs
    · grind [vertex_snd_ne, ord_up]
    · rcases hs with rfl | rfl | rfl
      · exact htop
      all_goals grind [sideL, sideR]
  · intro_s_4
    · have := C.abs_le_coordBound_of_mem_set h
      grind [Chain.radius]
    · rw [C.mem_slit_iff] at h
      grind [abs_top_fst_lt]
    all_goals grind
  · intro_s
    have hslitL : ∀ {p : Point}, p ∈ C.slit → p.1 = -C.radius → False := by
      intro p h1 h2
      rw [C.mem_slit_iff] at h1
      grind [abs_top_fst_lt]
    have hslitR : ∀ {p : Point}, p ∈ C.slit → p.1 = C.radius → False := by
      intro p h1 h2
      rw [C.mem_slit_iff] at h1
      grind [abs_top_fst_lt]
    rcases_seg_cases
  grind [vertex_snd_ne, vert_eq_vertex]

/-- **The vertex chords of a chain are full** for the segment obstacles: a domain point seen
horizontally from a chain vertex lies on the chord of that vertex in that direction. -/
theorem fullAt {G : Set (Set Point)} (hG : C.chords ⊆ G) : FullAt C.radius (segs C) G := by
  intro v hv hvR z hz hzv hbet
  obtain ⟨j, hj, rfl⟩ := vert_eq_vertex hv hvR
  rw [dom_eq] at hz hbet
  set v := C.vertex j with hvdef
  obtain ⟨σ, hσ, d, hd, hzd, hint⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ d : ℝ, 0 < d ∧
      z = rayPt v σ d ∧ ∀ t, 0 < t → t < d → rayPt v σ t ∈ C.dom := by
    rcases lt_or_gt_of_ne (fun e => C.not_mem_set_of_mem_dom hz (by
        rw [show z = v from point_ext e hzv]; exact C.vertex_mem_set hj)) with h | h
    · refine ⟨-1, Or.inr rfl, v.1 - z.1, by linarith, by grind,
        fun t ht1 ht2 => ?_⟩
      simpa [rayPt, sub_eq_add_neg] using hbet (v.1 - t) (by rw [min_eq_right h.le]; linarith)
          (by rw [max_eq_left h.le]; linarith)
    · refine ⟨1, Or.inl rfl, z.1 - v.1, by linarith, by grind,
        fun t ht1 ht2 => ?_⟩
      simpa [rayPt] using hbet (v.1 + t) (by rw [min_eq_left h.le]; linarith)
          (by rw [max_eq_right h.le]; linarith)
  have hfree : C.DirFree j σ := by
    have e1 : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 d := Ioo_mem_nhdsGT hd
    exact auto e1.mono
  have hle : d ≤ C.chordParam j σ := (auto C.hit_of_initial (C.set_subset_box (C.vertex_mem_set hj))).1
  exact ⟨_, hG ⟨j, σ, hj, hσ, hfree, rfl⟩, by
      rw [auto C.chordSet_eq_image]
      grind⟩

end ChainObs

/-- **The chain half of `FullDegSpec`**: for a chain of a simple polygon with pairwise distinct
vertex heights, the full augmented map of the chain model has degree at most `4`. -/
theorem fullDegLe_chain {C : Chain} (hP : C.P.Simple) (hDH : C.P.DistinctHeights) (Q : Polygon) :
    C.model.FullDegLe Q 4 := by
  intro F hF U hU
  have hdom := ChainObs.dom_eq (C := C)
  show {c | c ∈ C.chords ∪ F ∧ TouchesIn C.dom c U}.ncard ≤ 4
  rw [← hdom]
  refine SegObs.deg_le_four (ChainObs.good hP hDH) ?_
    (C.chords_finite.union hF.1) (ChainObs.fullAt subset_union_left) (by rwa [hdom])
  rintro c (hc | hc)
  · obtain_k_2
  · obtain ⟨y, a, b, hh, -, rfl⟩ := hF.2.1 hc
    grind [SegObs.HCD]

/-- **WP-B: `FullDegSpec`** — the full augmented maps of every chain model of the geometry
polygon and of its interior model have degree at most `4`. -/
theorem fullDegSpec : FullDegSpec := by
  intro P hP hε
  have hQ : P.sheared.Simple := (shearInvariance P.epsOf P).1 hP
  have hDH : P.sheared.DistinctHeights := (goodShear_epsOf hε).2.1
  refine ⟨fun C hC => ?_, fullDeg_interior P hP hε⟩
  grind [fullDegLe_chain]

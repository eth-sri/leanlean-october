module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsWalk

/-!
# WP-B: the chain model satisfies the walk axioms

For a chain `C` of a simple polygon, the chain model `chainModel C` (box-and-slit domain, walk
`C.sideWalk C.sideBeta`, admissible chords `Merge.augChords C`) satisfies the walk axioms
`WalkAx` of `Chazelle.Core.FactsWalk` (`walkAx_chainModel`):

* openness, connectedness, the nondegenerate edges, the trace and the cleanness of the walk are
  `Chazelle.Chain.Sides` (`sideWalk_nd`, `sideWalk_trace`, `sideWalk_clean` with the correct
  turn at the top vertex `sideGood_sideBeta`);
* finite augmented families are chord systems (`Merge.augChordSystem`);
* the endpoints of an augmented chord are on the chain or on an open vertical side of the box, so
  the chord is attached there (`sideSees_chordEnd`, `sideAttach_of_left`) and the positions at an
  endpoint have disjoint left sectors (`sideWalk_disj`);
* **reach**: the first exit of an eastward ray from the domain is on the right side of the box
  (walk edge `3`, going up), on the slit above the top vertex (walk edge `2m + 6`, going up), or
  inside a chain edge, which the tour of the double boundary traverses in both directions, one
  of them upwards.

It also proves the generic first-exit lemma `exists_first_exit`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric Chazelle.Chain
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext lerp_mem_segment)
open Chazelle.Visibility (hseg segment_horizontal_eq_hseg)

variable {z e e' : Point} {R y a b : ℝ} {k : ℕ}

/-- **First exit of a horizontal ray** from an open set lying left of the line `x = R`: the ray
to the east from `z ∈ D` stays in `D` on `[0, s)` and leaves it at `s > 0`. -/
theorem exists_first_exit {D : Set Point} (hD : IsOpen D) (hz : z ∈ D)
    (hR : ∀ x ∈ D, x.1 < R) :
    ∃ s > 0, (∀ s' ∈ Ico 0 s, ((z.1 + s', z.2)) ∈ D) ∧
      ((z.1 + s, z.2)) ∉ D := by
  set T := {s : ℝ | 0 ≤ s ∧ ((z.1 + s, z.2) : Point) ∉ D} with hT
  have hTc : IsClosed T :=
    (isClosed_le continuous_const continuous_id).inter (hD.isClosed_compl.preimage (by fun_prop))
  have hz1 := hR z hz
  have hbdd : BddBelow T := ⟨0, fun s hs => hs.1⟩
  have hmem := hTc.csInf_mem ⟨R - z.1 + 1, by linarith, by grind⟩ hbdd
  refine ⟨sInf T, ?_, fun s' hs' => ?_, hmem.2⟩
  · rcases hmem.1.lt_or_eq with h | h
    · omega
    · exfalso; grind
  · by_contra hs
    exact absurd (auto csInf_le) (not_le.2 hs'.2)

namespace FactsChain

variable (C : Chain)

/-- A horizontal segment as a segment. -/
theorem hseg_eq_segment (hab : a ≤ b) :
    hseg y a b = Chazelle.segment ((a, y)) (b, y) := by
  rw_segment_horizontal_eq_hseg
  grind

/-- An endpoint of an augmented chord is on the chain or on an open vertical side of the box. -/
theorem end_cases (h : IsHChordIn C.dom y a b) (hy : y ≤ C.top.2)
    (he : C.Anchorable e) (he2 : e.2 = y) :
    e ∈ C.set ∨ (|e.1| = C.radius ∧ |e.2| < C.radius) := by
  have hyR : |y| < C.radius := (C.dom_subset_box (h.open_mem ((a + b) / 2) (by linarith [h.lt]) (by linarith [h.lt]))).2
  rcases he with h1 | h1 | h1 | h1
  · grind
  · left
    obtain ⟨e1, e2, -⟩ := C.mem_slit_iff.1 h1
    rw [show e = C.top by grind]; exact C.top_mem_set
  all_goals grind

/-- The walk-end condition at an endpoint of an augmented chord. -/
theorem walkEnd (hP : C.P.Simple) (hee : e ≠ e') (hy : e.2 = e'.2)
    (hopen : ∀ s ∈ Ioo 0 1, lerp e e' s ∈ C.dom)
    (he : e ∈ C.set ∨ (|e.1| = C.radius ∧ |e.2| < C.radius)) :
    WalkEnd (C.sideWalk C.sideBeta) (Chazelle.segment e e') e := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, t, hp, ht, ht1, hpt, hl⟩ := auto C.sideSees_chordEnd hP C.sideBeta
    exact ⟨p, t, auto sideAttach_of_left, hpt⟩
  · intro p p' t t' hp ht ht1 hp' ht' ht1' hne h1 h2
    refine ⟨1, one_pos, fun x _ hx hx' => ?_⟩
    exact auto C.sideWalk_disj hP (C.sideGood_sideBeta hP) hp ht ht1 hp' ht' ht1'
      _ (h2.trans h1.symm) (h1 ▸ he) x

/-- Every chain vertex is a vertex of the corrected walk. -/
theorem vertex_mem_walk (hk : k ≤ C.m) :
    ∃ i < (C.sideWalk C.sideBeta).n, (C.sideWalk C.sideBeta).vtx i = C.vertex k := by
  have hm := C.one_le
  obtain ⟨i, hi, hidx, -⟩ := auto C.sideIdx_visit C.sideBeta (j := k)
  refine ⟨i + 6, by rw [sideWalk_n]; omega, ?_⟩
  rw [C.sideWalk_vtx_tour _ hi.le, sideTour, hidx]
  grind

/-- The two traversals of a chain edge by the tour of the double boundary. -/
theorem tour_edges (hk : k < C.m) :
    (∃ i < 2 * C.m, C.sideIdx C.sideBeta i = k ∧ C.sideIdx C.sideBeta (i + 1) = k + 1) ∧
      (∃ i < 2 * C.m, C.sideIdx C.sideBeta i = k + 1 ∧ C.sideIdx C.sideBeta (i + 1) = k) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi, h1, h2, -⟩ := auto C.sideIdx_visit C.sideBeta (j := k)
    grind
  · obtain ⟨i, hi, h1, h2, -⟩ := auto C.sideIdx_visit C.sideBeta (j := 2 * C.m - 1 - k)
    grind

/-- **Reach for the chain model.** -/
theorem reach (hz : z ∈ C.dom)
    (hzv : ∀ i < (C.sideWalk C.sideBeta).n, z.2 ≠ ((C.sideWalk C.sideBeta).vtx i).2) :
    ∃ s > 0, (∀ s' ∈ Ico 0 s, ((z.1 + s', z.2)) ∈ C.dom) ∧
      ∃ p < (C.sideWalk C.sideBeta).n, ∃ t ∈ Ioo 0 1,
        (C.sideWalk C.sideBeta).sidePt p t = ((z.1 + s, z.2)) ∧
        ((C.sideWalk C.sideBeta).vtx p).2 <
          ((C.sideWalk C.sideBeta).vtx ((p + 1) % (C.sideWalk C.sideBeta).n)).2 := by
  set W := C.sideWalk C.sideBeta with hW
  have hm := C.one_le
  have hn : W.n = 2 * C.m + 7 := C.sideWalk_n _
  have hR := C.radius_pos
  have hbox : ∀ x ∈ C.dom, |x.1| < C.radius ∧ |x.2| < C.radius := fun x hx => C.dom_subset_box hx
  obtain ⟨s, hs, hseg, hq⟩ := auto exists_first_exit C.isOpen_dom hz (R := C.radius)
  refine ⟨s, hs, hseg, ?_⟩
  have hz1 := abs_lt.1 (hbox z hz).1
  have hz2 := abs_lt.1 (hbox z hz).2
  -- `z.2` is not the height of the top of the box, nor of a chain vertex
  have hzR : z.2 ≠ C.radius := by grind
  have hzv' : ∀ k ≤ C.m, z.2 ≠ (C.vertex k).2 := by
    grind [vertex_mem_walk]
  -- the exit point is at abscissa at most `R`
  have hqR : z.1 + s ≤ C.radius := by
    by_contra hgt
    push Not at hgt
    have hs' : s - (z.1 + s - C.radius) / 2 ∈ Ico 0 s := by grind
    grind
  rw [C.mem_dom_iff] at hq
  by_cases hqbox : ((z.1 + s, z.2) : Point) ∈ box C.radius
  · by_cases hqset : ((z.1 + s, z.2) : Point) ∈ C.set
    · -- inside a chain edge
      obtain ⟨k, hk, hmem⟩ := hqset
      rw [C.chainEdge_eq] at hmem
      obtain ⟨s₀, hs₀0, hs₀1, he⟩ := Geometry.mem_segment_iff_lerp.1 hmem
      have he2 := congrArg Prod.snd he
      have hs₀0' : 0 < s₀ := by
        grind
      have hs₀1' : s₀ < 1 := by
        grind
      obtain ⟨⟨i, hi, hi1, hi2⟩, ⟨i', hi', hi1', hi2'⟩⟩ := tour_edges C hk
      have hvi : W.vtx (i + 6) = C.vertex k := by
        rw [hW, C.sideWalk_vtx_tour _ hi.le, sideTour, hi1]
      have hvi1 : W.vtx ((i + 6 + 1) % W.n) = C.vertex (k + 1) := by
        rwd [hW, C.sideWalk_next_tour _ hi, C.sideWalk_vtx_tour, sideTour, hi2]
      have hvi' : W.vtx (i' + 6) = C.vertex (k + 1) := by
        rw [hW, C.sideWalk_vtx_tour _ hi'.le, sideTour, hi1']
      have hvi1' : W.vtx ((i' + 6 + 1) % W.n) = C.vertex k := by
        rwd [hW, C.sideWalk_next_tour _ hi', C.sideWalk_vtx_tour, sideTour, hi2']
      rcases lt_or_gt_of_ne (show (C.vertex k).2 ≠ (C.vertex (k + 1)).2 by
          grind) with hup | hdn
      · refine ⟨i + 6, by omega, s₀, by grind, ?_, by grind⟩
        grind [Polygon.sidePt]
      · refine ⟨i' + 6, by omega, 1 - s₀, by grind, ?_,
          by grind⟩
        grind [Polygon.sidePt]
    · -- on the slit, above the top vertex
      obtain ⟨e1, e2, e3⟩ := C.mem_slit_iff.1 (show ((z.1 + s, z.2) : Point) ∈ C.slit by
          grind)
      have htop : C.top.2 < z.2 := by
        grind [top, topIdx]
      have hzR' : z.2 < C.radius := lt_of_le_of_ne e3 hzR
      have hv0 : W.vtx (2 * C.m + 6) = C.top := by
        rw [hW, C.sideWalk_vtx_tour _ le_rfl, C.sideTour_two_m]
      have hv1 : W.vtx ((2 * C.m + 6 + 1) % W.n) = C.slitTop := by
        rw [hW, C.sideWalk_next_last]; rfl
      refine ⟨2 * C.m + 6, by omega, (z.2 - C.top.2) / (C.radius - C.top.2),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_, ?_⟩
      all_goals grind [Polygon.sidePt, slitTop]
  · -- on the right side of the box
    have hq1 : z.1 + s = C.radius := by
      by_contra hne
      apply hqbox
      refine ⟨by grind, abs_lt.2 hz2⟩
    have hv3 : W.vtx 3 = (C.radius, -C.radius) := C.sideWalk_vtx_three _
    have hv4 : W.vtx ((3 + 1) % W.n) = (C.radius, C.radius) := by
      exact C.sideWalk_vtx_four _
    refine ⟨3, by omega, (z.2 + C.radius) / (2 * C.radius),
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_, ?_⟩
    all_goals grind [Polygon.sidePt]

/-- **The chain model satisfies the walk axioms.** -/
theorem walkAx (hP : C.P.Simple) : WalkAx C.model where
  isOpen := C.isOpen_dom
  preconn := C.dom_connected hP
  nonempty := C.dom_nonempty
  nd := C.sideWalk_nd hP _
  trace := C.sideWalk_trace _
  clean := C.sideWalk_clean hP (C.sideGood_sideBeta hP)
  sys := fun _ hF hfin => Merge.augChordSystem C hF hfin
  ends := by
    intro c hc
    obtain ⟨y, a, b, h, hy, rfl⟩ := hc
    have hopen : ∀ s ∈ Ioo 0 1, lerp ((a, y) : Point) (b, y) s ∈ C.dom := by
      intro_s_2
    have_hab
    have hseg := hseg_eq_segment (y := y) h.lt.le
    have ha := end_cases C h hy (Merge.anchorable_left C h) rfl
    refine ⟨(a, y), (b, y), hab, hseg, rfl, hopen, ?_, ?_⟩
    · grind [walkEnd, Chain.model]
    · rw [hseg, Geometry.segment_comm]
      exact walkEnd C hP hab.symm rfl (WalkAx.open_rev hopen) (end_cases C h hy (Merge.anchorable_right C h) rfl)
  reach := fun z hz hzv => reach C hz hzv

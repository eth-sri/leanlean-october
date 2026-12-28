module

public import Chazelle.Auto
public import Chazelle.Core.Facts2Chain

/-!
# WP-K: the weights of the full visibility map of a chain model

The brute-force procedure of WP-K (`BruteSpec`) computes the **full** vertex-chord map `C.chords`
of a chain and hands it to granularity enforcement, which needs the input to be
`γ`-semigranular.  This file proves the weight bound that makes this work:

* `fullMap_arcWt_le_two`: every arc of every region of the full map meets at most **two** counted
  walk edges, so the full map is `2`-semigranular (`fullMap_semigranular_two`);
* `fullMap_arcWt_le_one`: for a chain of **one** edge, at most one, so the full map is
  `1`-semigranular (`fullMap_semigranular_one`).

The bound `2` is optimal: under a strict local maximum `v` of the chain (for instance the middle
vertex of a two-edge chain whose middle vertex is the top), the sector of the walk below `v` is
convex and contains no horizontal direction, so no chord of any submap is attached there, and the
arc through `v` meets both chain edges at `v` (see the WP-K report: `BruteSpec` is false for
`γ = 1`, `m ≥ 2`).

## Proof

Every region `U` of the full map lies in a trapezoid (`SegObs.Trap.region_subset`) whose two
walls `sL`, `sR` are obstacle segments.  A counted walk edge facing `U` at a parameter whose point
is at no vertex height lies on a wall (`wall_of_faces`): on the left wall it is traversed
downward, on the right wall upward (the region is on the left of the walk).  Each chain edge is
traversed exactly once in each direction by the double-boundary tour (`tour_inj`), so at most one
counted walk edge faces `U` along each wall; for a single edge, the two walls cannot both be the
chain edge.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc regionsIn freeIn)
open Chazelle.Geometry (lerp)

namespace Brute

open SegObs

/-! ## The generic wall lemma (segment obstacles) -/

variable {s : Point × Point} {u v z : Point} {t a b : ℝ} {m j j' i i' p γ : ℕ} {O B : Set ℝ}
  {U : Set Point}

/-- The abscissa of the line of a segment changes linearly with the height. -/
theorem xAt_sub (s : Point × Point) (y y' : ℝ) :
    xAt s y - xAt s y' = (y - y') * ((s.2.1 - s.1.1) / (s.2.2 - s.1.2)) := by
  unfold xAt; ring

/-- Two points of an obstacle segment: the slope relation. -/
theorem slope_of_mem (hs : s.1.2 < s.2.2) (hu : u ∈ seg s)
    (hv : v ∈ seg s) : v.1 - u.1 = (v.2 - u.2) * ((s.2.1 - s.1.1) / (s.2.2 - s.1.2)) := by
  rw [((mem_seg_iff hs).1 hu).2.2, ((mem_seg_iff hs).1 hv).2.2, xAt_sub]

/-- The offset curve tends to the base point. -/
theorem tendsto_offset (u v : Point) (t : ℝ) :
    Tendsto (fun δ => Jordan.offset u v t δ) (𝓝[>] 0) (𝓝 (lerp u v t)) := by
  have := (show Continuous fun δ : ℝ => Jordan.offset u v t δ by
      exact continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  rw [show Jordan.offset u v t 0 = lerp u v t by simp [Jordan.offset]] at this
  exact this.mono_left nhdsWithin_le_nhds

variable {R : ℝ} {S : Set (Point × Point)} {q : Point} {sL sR : Point × Point} {y₁ y₂ : ℝ}

set_option hygiene false

local macro "set_k_3" : tactic => `(tactic| (
    set k := (s.2.1 - s.1.1) / (s.2.2 - s.1.2)
    have e : xAt s (u.2 + t * (v.2 - u.2) + δ * (v.1 - u.1)) - z.1 =
        δ * (v.2 - u.2) * k ^ 2 := by grind))

local macro "rw_ncard_le_one_iff" : tactic => `(tactic| (
    rw [Set.ncard_le_one_iff (auto hfinA.subset)]
    intro p p' hp hp'
    obtain ⟨i, hi, rfl, hcl⟩ := arcEdge_class hP hDH hT hsub hab hp.1
    obtain ⟨i', hi', rfl, hcl'⟩ := arcEdge_class hP hDH hT hsub hab hp'.1))

local macro "have_hk" : tactic => `(tactic| (
    have hk := slope_of_mem hsu huS hvS
    have hx := xAt_sub s (u.2 + t * (v.2 - u.2) + δ * (v.1 - u.1)) z.2))

/-- **The wall lemma.**  Let `U` be inside the trapezoid of `q`.  If the left side of the segment
`u → v` (an obstacle segment `s`) faces the trapezoid at parameter `t`, and the point of parameter
`t` is at no vertex height, then the segment is the left wall traversed downward, or the right wall
traversed upward. -/
theorem wall_of_faces (hS : Good R S) (h : Trap R S q sL sR y₁ y₂)
    (hs : s ∈ S) (hseg : seg s = Chazelle.segment u v) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hnv : ∀ w, IsVert S w → w.2 ≠ (lerp u v t).2)
    (hev : ∀ᶠ δ in 𝓝[>] 0, Jordan.offset u v t δ ∈ tr sL sR y₁ y₂) :
    (v.2 < u.2 ∧ s = sL) ∨ (u.2 < v.2 ∧ s = sR) := by
  set z := lerp u v t with hzdef
  have hz : z ∈ seg s := by grind [segment]
  have hsu := hS.up s hs
  have huS : u ∈ seg s := by rw [hseg]; exact Geometry.left_mem_segment _ _
  have hvS : v ∈ seg s := by rw [hseg]; exact Geometry.right_mem_segment _ _
  have hzc : z ∈ ctr sL sR y₁ y₂ :=
    closure_tr_subset _ _ _ _ (mem_closure_of_tendsto (tendsto_offset u v t) hev)
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hzc
  have hy1 : y₁ < z.2 := by
    refine lt_of_le_of_ne hp1 fun e => ?_
    obtain ⟨w, hw, hwy, -⟩ := h.bot_vertex
    grind
  have hy2 : z.2 < y₂ := by
    refine lt_of_le_of_ne hp2 fun e => ?_
    obtain ⟨w, hw, hwy, -⟩ := h.top_vertex
    grind
  -- a point of the offset curve in the trapezoid
  obtain ⟨δ, hδin, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨-, -, hoL, hoR⟩ := hδin
  rw [Jordan.offset_fst, Jordan.offset_snd] at hoL hoR
  have hz1 : z.1 = u.1 + t * (v.1 - u.1) := rfl
  have hz2 : z.2 = u.2 + t * (v.2 - u.2) := rfl
  have huv : u.2 ≠ v.2 := by
    intro e
    have h1 := hseg ▸ lo_mem_seg s
    have h2 := hseg ▸ hi_mem_seg s
    grind [segment]
  rcases lt_or_eq_of_le hp3 with hlt | heqL
  · rcases lt_or_eq_of_le hp4 with hlt' | heqR
    · exact absurd (h.no_obs hS (seg_subset_obs hs hz) hy1 hy2 hlt hlt') id
    · -- on the right wall
      have hsR : s = sR := by
        by_contra hne
        exact hnv z (hS.cross s hs sR h.hR hne z hz ((mem_seg_iff (hS.up sR h.hR)).2
            ⟨h.botR.trans hy1.le, hy2.le.trans h.topR, heqR⟩)) rfl
      subst hsR
      refine Or.inr ⟨lt_of_le_of_ne ?_ huv, rfl⟩
      by_contra hlt2
      push Not at hlt2
      have_hk
      rw [← heqR, hz2] at hx
      set_k_3
      have h1 : δ * (v.2 - u.2) * k ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg k)
      have h2 : δ * (v.2 - u.2) < 0 := by nlinarith
      grind
  · -- on the left wall
    have hsL : s = sL := by
      by_contra hne
      exact hnv z (hS.cross s hs sL h.hL hne z hz ((mem_seg_iff (hS.up sL h.hL)).2
          ⟨h.botL.trans hy1.le, hy2.le.trans h.topL, heqL.symm⟩)) rfl
    subst hsL
    refine Or.inl ⟨lt_of_le_of_ne ?_ (Ne.symm huv), rfl⟩
    by_contra hlt2
    have_hk
    rw [heqL, hz2] at hx
    set_k_3
    have h1 : 0 ≤ δ * (v.2 - u.2) * k ^ 2 := mul_nonneg (mul_pos hδ (by linarith)).le (sq_nonneg k)
    have h2 : 0 < δ * (v.2 - u.2) := mul_pos hδ (by linarith)
    grind

/-! ## Small facts about the tour of the double boundary -/

/-- The positions of the Euler tour of the path are determined by the pair of consecutive
vertices they visit. -/
theorem sideE_pair_inj (hj : j < 2 * m) (hj' : j' < 2 * m)
    (h1 : Chain.sideE m j = Chain.sideE m j') (h2 : Chain.sideE m (j + 1) = Chain.sideE m (j' + 1)) :
    j = j' := by
  grind

variable {C : Chain}

section
variable (β : Bool) (hi : i < 2 * C.m)
include hi

/-- **Each walk edge of the double boundary is determined by its two ends** (the tour traverses
each chain edge once in each direction). -/
theorem tour_inj (hi' : i' < 2 * C.m)
    (h1 : C.sideIdx β i = C.sideIdx β i') (h2 : C.sideIdx β (i + 1) = C.sideIdx β (i' + 1)) :
    i = i' := by
  have hm := C.two_m_pos
  rw [Chain.sideIdx_eq, Chain.sideIdx_eq] at h1
  rw [Chain.sideIdx_succ, Chain.sideIdx_succ] at h2
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ (sideE_pair_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h1 h2)) hi hi'

/-- The walk edge `i + 6` of the chain model starts at the tour vertex `i`. -/
theorem wa_tour :
    (C.sideWalk β).vtx (i + 6) = C.vertex (C.sideIdx β i) :=
  auto C.sideWalk_vtx_tour β

/-- The walk edge `i + 6` of the chain model ends at the tour vertex `i + 1`. -/
theorem wb_tour :
    (C.sideWalk β).vtx ((i + 6 + 1) % (C.sideWalk β).n) = C.vertex (C.sideIdx β (i + 1)) := by
  rwd [C.sideWalk_n, Nat.mod_eq_of_lt, show i + 6 + 1 = (i + 1) + 6 by ring]
  exact auto C.sideWalk_vtx_tour β

end

/-- The ends of a walk edge of the double boundary span a chain edge. -/
theorem tour_edge (hDH : C.P.DistinctHeights) (β : Bool) (i : ℕ) :
    (C.vertex (C.sideIdx β i)).2 ≠ (C.vertex (C.sideIdx β (i + 1))).2 ∧
      ∃ k < C.m, ChainObs.ord (C.vertex (C.sideIdx β i)) (C.vertex (C.sideIdx β (i + 1))) =
        ChainObs.ord (C.vertex k) (C.vertex (k + 1)) := by
  have hl := C.sideIdx_le β i
  have hl' := C.sideIdx_le β (i + 1)
  have hs := C.sideTour_step β i
  have hv := ChainObs.vertex_snd_ne hDH hl hl' (by omega)
  grind [ChainObs.ord]

/-! ## The classification of the counted walk edges facing a region of the full map -/

/-- The set of keys inside an arc is open. -/
theorem isOpen_sideInArc (a b : ℝ) : IsOpen {x : ℝ | sideInArc a b x} := by
  by_cases hab : a < b
  · simp only [sideInArc, hab, ite_true]
    exact (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)
  · simp only [sideInArc, hab, ite_false]
    exact (isOpen_lt continuous_const continuous_id).union (isOpen_lt continuous_id continuous_const)

/-- A point of an open set of reals can be moved off a finite set. -/
theorem exists_avoid (hO : IsOpen O) (ht : t ∈ O)
    (hB : B.Finite) : ∃ t' ∈ O, t' ∉ B := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO t ht
  obtain ⟨t'⟩ := ((show (Metric.ball t ε).Infinite by
      rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith)).sdiff hB).nonempty
  grind

section
variable (hP : C.P.Simple) (hDH : C.P.DistinctHeights)
include hP hDH

/-- **The classification.**  Let `U` be the region of `z` in the full map, with trapezoid data
`sL, sR`.  A counted walk edge `i + 6` whose open key interval part `(p + t)`, `0 < t < 1`, lies in
an arc of `U` is the left wall traversed downward or the right wall traversed upward. -/
theorem arc_edge_class
    {sL sR : Point × Point} {y₁ y₂ : ℝ} (hT : Trap C.radius (ChainObs.segs C) z sL sR y₁ y₂)
    (hU : connectedComponentIn (freeIn C.dom C.chords) z ⊆ tr sL sR y₁ y₂)
    (hab : C.model.IsArc C.chords (connectedComponentIn (freeIn C.dom C.chords) z) a b)
 (hi : i < 2 * C.m) (ht0 : 0 < t) (ht1 : t < 1)
    (hin : sideInArc a b ((i + 6 : ℕ) + t)) :
    ((C.vertex (C.sideIdx C.sideBeta (i + 1))).2 < (C.vertex (C.sideIdx C.sideBeta i)).2 ∧
        ChainObs.ord (C.vertex (C.sideIdx C.sideBeta i))
          (C.vertex (C.sideIdx C.sideBeta (i + 1))) = sL) ∨
      ((C.vertex (C.sideIdx C.sideBeta i)).2 < (C.vertex (C.sideIdx C.sideBeta (i + 1))).2 ∧
        ChainObs.ord (C.vertex (C.sideIdx C.sideBeta i))
          (C.vertex (C.sideIdx C.sideBeta (i + 1))) = sR) := by
  have hS := ChainObs.good hP hDH
  set u := C.vertex (C.sideIdx C.sideBeta i) with hu
  set v := C.vertex (C.sideIdx C.sideBeta (i + 1)) with hv
  obtain ⟨huv⟩ := tour_edge hDH C.sideBeta i
  set O := {t' | 0 < t' ∧ t' < 1 ∧ sideInArc a b ((i + 6 : ℕ) + t')} with hO
  set B := (fun w : Point => (w.2 - u.2) / (v.2 - u.2)) '' {w | IsVert (ChainObs.segs C) w}
    with hB
  have hBfin : B.Finite := (finite_verts hS).image _
  obtain ⟨t', ⟨ht'0, ht'1, ht'in⟩, ht'B⟩ := exists_avoid (show IsOpen O by
      refine (isOpen_lt continuous_const continuous_id).inter
        ((isOpen_lt continuous_id continuous_const).inter ?_)
      exact (isOpen_sideInArc a b).preimage (continuous_const.add continuous_id)) ⟨ht0, ht1, hin⟩ hBfin
  have hF := auto hab.2.2.2.2.2.2 (i + 6) t' (by show i + 6 < (C.sideWalk C.sideBeta).n; rw [C.sideWalk_n]; omega)
  rcases wall_of_faces hS hT (auto Or.inl) (ChainObs.seg_ord u v) ht'0.le ht'1.le (by
      intro w hw e
      grind) (by
      have e1 : C.model.wa (i + 6) = u := wa_tour C.sideBeta hi
      have e2 : C.model.wb (i + 6) = v := wb_tour C.sideBeta hi
      unfold Model.Faces at hF
      exact auto hF.mono) with ⟨h1⟩ | ⟨h1⟩
  all_goals grind

/-! ## The weight bounds -/

/-- The trapezoid data of a region of the full map. -/
theorem region_trap
    (hz : z ∈ freeIn C.dom C.chords) :
    ∃ sL sR y₁ y₂, Trap C.radius (ChainObs.segs C) z sL sR y₁ y₂ ∧
      connectedComponentIn (freeIn C.dom C.chords) z ⊆ tr sL sR y₁ y₂ := by
  have hS := ChainObs.good hP hDH
  have hfull : FullAt C.radius (ChainObs.segs C) C.chords := ChainObs.fullAt subset_rfl
  rw [← ChainObs.dom_eq (C := C)] at hz ⊢
  obtain ⟨sL, sR, y₁, y₂, hT⟩ := exists_trap hS hfull hz.1 hz.2
  exact ⟨sL, sR, y₁, y₂, hT, auto hT.region_subset⟩

end

/-- The counted walk edges met by an arc (the set whose size is `arcWt`). -/
def arcEdgeSet (C : Chain) (a b : ℝ) : Set ℕ :=
  {p : ℕ | p < C.model.W.n ∧ C.model.counted p ∧
    ∃ t, 0 < t ∧ t < 1 ∧ sideInArc a b (p + t)}

theorem arcWt_eq (a b : ℝ) : C.model.arcWt a b = (arcEdgeSet C a b).ncard := rfl

section
variable (hP : C.P.Simple)
include hP

/-- A member of the edge set of an arc of a region of the full map, with its class. -/
theorem arcEdge_class (hDH : C.P.DistinctHeights)
    {sL sR : Point × Point} {y₁ y₂ : ℝ} (hT : Trap C.radius (ChainObs.segs C) z sL sR y₁ y₂)
    (hU : connectedComponentIn (freeIn C.dom C.chords) z ⊆ tr sL sR y₁ y₂)
    (hab : C.model.IsArc C.chords (connectedComponentIn (freeIn C.dom C.chords) z) a b)
 (hp : p ∈ arcEdgeSet C a b) :
    ∃ i, i < 2 * C.m ∧ p = i + 6 ∧
      (((C.vertex (C.sideIdx C.sideBeta (i + 1))).2 < (C.vertex (C.sideIdx C.sideBeta i)).2 ∧
        ChainObs.ord (C.vertex (C.sideIdx C.sideBeta i))
          (C.vertex (C.sideIdx C.sideBeta (i + 1))) = sL) ∨
      ((C.vertex (C.sideIdx C.sideBeta i)).2 < (C.vertex (C.sideIdx C.sideBeta (i + 1))).2 ∧
        ChainObs.ord (C.vertex (C.sideIdx C.sideBeta i))
          (C.vertex (C.sideIdx C.sideBeta (i + 1))) = sR)) := by
  obtain ⟨-, ⟨hc1, hc2⟩, t⟩ := hp
  refine ⟨p - 6, by omega, by omega, ?_⟩
  have e : ((p - 6 + 6 : ℕ)) = (p : ℝ) := by rw [Nat.sub_add_cancel hc1]
  grind [arc_edge_class]

/-- Two walk edges of the same class are equal. -/
theorem class_inj (hi : i < 2 * C.m) (hi' : i' < 2 * C.m)
    (hord : ChainObs.ord (C.vertex (C.sideIdx C.sideBeta i))
        (C.vertex (C.sideIdx C.sideBeta (i + 1))) =
      ChainObs.ord (C.vertex (C.sideIdx C.sideBeta i'))
        (C.vertex (C.sideIdx C.sideBeta (i' + 1))))
    (hdir : (C.vertex (C.sideIdx C.sideBeta i)).2 < (C.vertex (C.sideIdx C.sideBeta (i + 1))).2 ↔
      (C.vertex (C.sideIdx C.sideBeta i')).2 < (C.vertex (C.sideIdx C.sideBeta (i' + 1))).2)
    (hne : (C.vertex (C.sideIdx C.sideBeta i)).2 ≠ (C.vertex (C.sideIdx C.sideBeta (i + 1))).2)
    (hne' : (C.vertex (C.sideIdx C.sideBeta i')).2 ≠
      (C.vertex (C.sideIdx C.sideBeta (i' + 1))).2) : i = i' := by
  have hl := C.sideIdx_le C.sideBeta
  have key : C.vertex (C.sideIdx C.sideBeta i) = C.vertex (C.sideIdx C.sideBeta i') ∧
      C.vertex (C.sideIdx C.sideBeta (i + 1)) = C.vertex (C.sideIdx C.sideBeta (i' + 1)) := by
    grind [ChainObs.ord]
  exact tour_inj C.sideBeta hi hi' (C.sideVertex_inj hP (hl _) (hl _) key.1)
    (C.sideVertex_inj hP (hl _) (hl _) key.2)

/-- **The arcs of the full map meet at most two counted walk edges.** -/
theorem fullMap_arcWt_le_two (hDH : C.P.DistinctHeights)
    (hU : U ∈ C.model.regions C.chords)
    (hab : C.model.IsArc C.chords U a b) : C.model.arcWt a b ≤ 2 := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨sL, sR, y₁, y₂, hT, hsub⟩ := auto region_trap
  rw [arcWt_eq]
  set A := arcEdgeSet C a b
  set Dn := {p ∈ A | ∀ i, p = i + 6 →
    (C.vertex (C.sideIdx C.sideBeta (i + 1))).2 < (C.vertex (C.sideIdx C.sideBeta i)).2}
  set Up := {p ∈ A | ∀ i, p = i + 6 →
    (C.vertex (C.sideIdx C.sideBeta i)).2 < (C.vertex (C.sideIdx C.sideBeta (i + 1))).2}
  have hfinA : A.Finite := (Set.finite_lt_nat C.model.W.n).subset fun p hp => hp.1
  have hDn : Dn.ncard ≤ 1 := by
    rw_ncard_le_one_iff
    grind [class_inj]
  have hUp : Up.ncard ≤ 1 := by
    rw_ncard_le_one_iff
    grind [class_inj, tour_edge]
  calc A.ncard ≤ (Dn ∪ Up).ncard := Set.ncard_le_ncard (by
      intro p hp
      obtain ⟨i, -, rfl, hcl⟩ := auto arcEdge_class
      grind) ((hfinA.subset (by grind)).union
        (auto hfinA.subset))
    _ ≤ Dn.ncard + Up.ncard := Set.ncard_union_le _ _
    _ ≤ 2 := by omega

/-- **For a chain of one edge, the arcs of the full map meet at most one counted walk edge.** -/
theorem fullMap_arcWt_le_one (hDH : C.P.DistinctHeights) (hm : C.m = 1)
 (hU : U ∈ C.model.regions C.chords)
    (hab : C.model.IsArc C.chords U a b) : C.model.arcWt a b ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨sL, sR, y₁, y₂, hT, hsub⟩ := auto region_trap
  have hLR : sL ≠ sR := by
    intro e; rw [e] at hT; exact lt_irrefl _ (hT.lt_q.trans hT.q_lt)
  rw [arcWt_eq]
  rw [Set.ncard_le_one_iff ((Set.finite_lt_nat C.model.W.n).subset fun p hp => hp.1)]
  intro p p' hp hp'
  obtain ⟨i, hi, rfl, hcl⟩ := arcEdge_class hP hDH hT hsub hab hp
  obtain ⟨i', hi', rfl, hcl'⟩ := arcEdge_class hP hDH hT hsub hab hp'
  obtain ⟨hne⟩ := tour_edge hDH C.sideBeta i
  obtain ⟨hne'⟩ := tour_edge hDH C.sideBeta i'
  grind [class_inj]

/-- **The full map of a chain model is `2`-semigranular** (distinct heights). -/
theorem fullMap_semigranular_two (hDH : C.P.DistinctHeights) :
    C.model.Semigranular C.chords 2 := by
  intro U hU
  refine csSup_le' ?_
  rintro w ⟨ab, hab, rfl⟩
  grind [fullMap_arcWt_le_two]

/-- **The full map of a one-edge chain model is `1`-semigranular** (distinct heights). -/
theorem fullMap_semigranular_one (hDH : C.P.DistinctHeights) (hm : C.m = 1) :
    C.model.Semigranular C.chords 1 := by
  intro U hU
  refine csSup_le' ?_
  rintro w ⟨ab, hab, rfl⟩
  grind [fullMap_arcWt_le_one]

/-- **The full map is `γ`-semigranular** for every `γ ≥ 2`, and for `γ ≥ 1` when the chain has
one edge: exactly the granularities of the corrected `BruteSpec` precondition. -/
theorem fullMap_semigranular (hDH : C.P.DistinctHeights)
    (hγ : C.m = 1 ∧ 1 ≤ γ ∨ 2 ≤ γ) : C.model.Semigranular C.chords γ := by
  grind [Model.Semigranular, fullMap_semigranular_two, fullMap_semigranular_one]

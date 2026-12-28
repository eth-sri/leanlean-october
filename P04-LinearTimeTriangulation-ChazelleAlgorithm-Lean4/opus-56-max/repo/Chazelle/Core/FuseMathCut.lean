module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.WalkEmbedChain

/-!
# The glue points of the fusion are cuts (WP-D math, `design-merge-v2.md` §2.2–2.3)

Let `J` be a junction with union `C = J.whole`, shared vertex `v` and neighbours `u` (on `C₁`),
`w` (on `C₂`), and let `S' = J.fusion S₁ S₂ ∪ glueChords J`.  This file proves the *local* facts
about the walk `W` of the chain model of `C` on which the `γ + 1` bound rests.

* **Clean positions give free directions** (`freeAt_of_sideLeft`, `sideAttach_shoot`): if a
  horizontal direction leaves a position of the walk into its left sector, the ray is free and
  the chord shot along it is attached there.  All freeness facts below come from this.
* **The copies of the shared vertex** (`vkey_nbrs`): a walk vertex of `W` at `v` has its two
  walk neighbours among `u`, `w` and the top of the slit.
* **Every copy of `v` is a cut, except the inner copy of an extremum** (`vkey_cut_or_exc`,
  §2.2 (G1)): under `SharedGeneric` the left sector of a copy contains a horizontal direction —
  so a shared chord is attached there — unless the corner is `u → v → w` or `w → v → u`, turns
  left, and `v` is a local extremum.
* **The cap chord** (`exc_cap_cut`, §2.3): at such an inner copy the cap chord is attached on an
  adjacent walk edge, at a key within distance `1` of the copy.
* **There is at most one inner copy** (`exc_unique`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot SideClean)
open Chazelle.Visibility (rayPt)
open Chazelle.Geometry (lerp)

namespace FuseMath

/-! ## Free directions from the left sectors of the walk -/

variable {p k k' kt g g' L d : ℕ} {t σ ε R τ : ℝ} {C C' : Chain}

theorem rayPt_sub (p : Point) (σ ε : ℝ) : rayPt p σ ε - p = ε • ((σ, 0) : Point) := by
  ext <;> simp [rayPt]; ring

theorem sideLeft_rayPt {W : Polygon} (hε : 0 < ε) :
    sideLeft W p t (rayPt (W.sidePt p t) σ ε) ↔ sideLeft W p t (rayPt (W.sidePt p t) σ 1) := by
  unfold sideLeft sideLeftOf
  rw [rayPt_sub, rayPt_sub, one_smul, Chain.sideCcw_smul hε]

theorem dist_rayPt (q : Point) (hσ : σ = 1 ∨ σ = -1) (hε : 0 ≤ ε) :
    dist (rayPt q σ ε) q = ε := by
  rw [Prod.dist_eq]
  simp only [rayPt, Real.dist_eq, sub_self, abs_zero]
  grind

section
variable (hP : C.P.Simple) (hp : p < C.model.W.n) (ht : 0 ≤ t) (ht1 : t < 1) (hσ : σ = 1 ∨ σ = -1)
include hP hp ht ht1 hσ

/-- **Clean positions give free directions**: if the horizontal direction `σ` leaves a position of
the walk of a chain model into its left sector, the ray from its point is free. -/
theorem freeAt_of_sideLeft
    (hl : sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ 1)) :
    C.FreeAt (C.model.W.sidePt p t) σ := by
  obtain ⟨r, hr, hcl⟩ := (walkAx_chainModel hP).clean p hp t ht ht1
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  by_contra hnd
  refine hcl _ ?_ hnd ((sideLeft_rayPt hε.1).2 hl)
  rw [mem_ball, dist_rayPt _ hσ hε.1.le]
  grind

/-- **The chord shot along a free direction of a position is attached there.** -/
theorem sideAttach_shoot
    (hq : (C.model.W.sidePt p t).2 ≤ C.top.2)
    (hl : sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ 1)) :
    C.FreeAt (C.model.W.sidePt p t) σ ∧
      C.model.W.SideAttach (C.shoot (C.model.W.sidePt p t) σ) p t := by
  have hfree := auto freeAt_of_sideLeft
  refine ⟨hfree, ?_⟩
  obtain ⟨hpos, -⟩ := auto Merge.hit_of_freeAt C
  exact Chain.sideAttach_of_left hp ht ht1 rfl ((sideLeft_rayPt hpos).2 hl)

end

/-- The vertex-chord version: a horizontal direction in the left sector of a walk position at a
chain vertex is free, and the vertex chord is attached there. -/
theorem sideAttach_chordSet (hP : C.P.Simple) (hp : p < C.model.W.n)
 (hk : k ≤ C.m) (hpt : C.model.W.sidePt p 0 = C.vertex k)
    (hσ : σ = 1 ∨ σ = -1) (hl : sideLeft C.model.W p 0 (rayPt (C.vertex k) σ 1)) :
    C.DirFree k σ ∧ C.model.W.SideAttach (C.chordSet k σ) p 0 := by
  rw [← hpt] at hl
  have h := sideAttach_shoot hP hp le_rfl zero_lt_one hσ
    (by rw [hpt]; exact C.vertex_snd_le_top hk) hl
  rw [hpt] at h
  exact h

/-! ## Horizontal directions in a corner at the shared vertex -/

set_option hygiene false

local macro "unfold_sideLeftOf" : tactic => `(tactic| (
    unfold sideLeftOf sideCcw; rw [rayPt_sub_one]
    right; right; right
    refine ⟨Chain.sideCross_self _, Chain.sideDot_self_pos (sub_ne_zero.2 h), Or.inr ?_⟩
    unfold sideDot; simp only [Prod.fst_sub, Prod.snd_sub]; linarith))

local macro "unfold_sideLeftOf_2" : tactic => `(tactic| (
    unfold sideLeftOf sideCcw
    rw [rayPt_sub_one]
    right; right; left
    refine ⟨hcr, hd, ?_⟩
    unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; linarith))

local macro "have_hut" : tactic => `(tactic| (
    have hut : J.sharedU.2 ≤ C.top.2 := auto C.vertex_snd_le_top
    have hwt : J.sharedW.2 ≤ C.top.2 :=
      C.vertex_snd_le_top (by rw [hC, Merge.Junction.whole_m]; have := J.one_le_m₂; omega)))

section Corner

variable {P N v : Point}

theorem det_rayPt_left (P v : Point) (σ : ℝ) : det P v (rayPt v σ 1) = σ * (P.2 - v.2) := by
  grind

theorem det_rayPt_right (v N : Point) (σ : ℝ) : det v N (rayPt v σ 1) = -(σ * (N.2 - v.2)) := by
  grind

theorem rayPt_sub_one (v : Point) (σ : ℝ) : rayPt v σ 1 - v = ((σ, 0)) := by
  ext <;> simp [rayPt]

/-- A full-turn corner contains the direction east when the neighbour is not at the same height. -/
theorem corner_full (h : P.2 ≠ v.2) : sideLeftOf P v P (rayPt v 1 1) := by
  unfold sideLeftOf sideCcw
  rw [rayPt_sub_one]
  right; right; right
  refine ⟨Chain.sideCross_self _, auto Chain.sideDot_self_pos,
    Or.inl ?_⟩
  unfold_sideCross

section
variable (hR : v.2 < R)
include hR

/-- Coming down the slit to a vertex whose next neighbour is lower: the sector contains east. -/
theorem corner_east (hN : N.2 < v.2) :
    sideLeftOf ((v.1, R)) v N (rayPt v 1 1) := by
  unfold sideLeftOf
  rw [rayPt_sub_one]
  refine Chain.sideCcw_east (by simp) (by simp; linarith) rfl one_pos (by simp; linarith)
    (by grind) ?_
  unfold_sideCross

/-- Arriving at a vertex from a lower neighbour and going up the slit: the sector contains
west. -/
theorem corner_west (hP : P.2 < v.2) :
    sideLeftOf P v ((v.1, R)) (rayPt v (-1) 1) := by
  unfold sideLeftOf
  rw [rayPt_sub_one]
  refine Chain.sideCcw_west (by simp) (by simp; linarith) rfl (by norm_num) (by simp; linarith)
    (by grind) ?_
  unfold_sideCross

end

/-- **A corner with neighbours off the horizontal line of the vertex** contains a horizontal
direction, unless it turns left with both neighbours on the same side (the inner corner of a
local extremum). -/
theorem corner_pair (hP : P.2 ≠ v.2) (hN : N.2 ≠ v.2) :
    (∃ σ, (σ = 1 ∨ σ = -1) ∧ sideLeftOf P v N (rayPt v σ 1)) ∨
      (0 < det P v N ∧ 0 < (P.2 - v.2) * (N.2 - v.2)) := by
  rcases lt_trichotomy (det P v N) 0 with hneg | hzero | hpos
  · left
    rcases lt_or_gt_of_ne hN with hN' | hN'
    · refine ⟨1, Or.inl rfl, (Chain.sideLeftOf_iff_neg hneg).2 (Or.inl ?_)⟩
      grind
    · refine ⟨-1, Or.inr rfl, (Chain.sideLeftOf_iff_neg hneg).2 (Or.inl ?_)⟩
      grind [det_rayPt_left]
  · left
    have hcr : sideCross (N - v) (P - v) = 0 := by rw [Chain.sideCross_corner]; omega
    rcases lt_or_gt_of_ne (show sideDot (N - v) (P - v) ≠ 0 by
        intro hd
        have L := Chain.side_lagrange (N - v) (P - v)
        have h1 := Chain.sideDot_self_pos (show N - v ≠ 0 by grind)
        have h2 := Chain.sideDot_self_pos (show P - v ≠ 0 by grind)
        nlinarith) with hd | hd
    · rcases lt_or_gt_of_ne hN with hN' | hN'
      · refine_inl
        unfold_sideLeftOf_2
      · refine ⟨-1, Or.inr rfl, ?_⟩
        unfold_sideLeftOf_2
    · refine_inl
      unfold sideLeftOf sideCcw
      rw [rayPt_sub_one]
      right; right; right
      refine ⟨hcr, hd, Or.inl ?_⟩
      unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]
      grind
  · rcases lt_or_gt_of_ne hP with hP' | hP' <;> rcases lt_or_gt_of_ne hN with hN' | hN'
    · right; exact ⟨hpos, by nlinarith⟩
    · left
      refine ⟨-1, Or.inr rfl, (Chain.sideLeftOf_iff_pos hpos).2 ⟨?_, ?_⟩⟩
      all_goals grind [det_rayPt_left]
    · left
      refine ⟨1, Or.inl rfl, (Chain.sideLeftOf_iff_pos hpos).2 ⟨?_, ?_⟩⟩
      all_goals grind [det_rayPt_right]
    · right; exact ⟨hpos, by nlinarith⟩

/-- A full-turn corner at a vertex different from its neighbour contains a horizontal
direction. -/
theorem corner_full_ne (h : P ≠ v) : ∃ σ, (σ = 1 ∨ σ = -1) ∧ sideLeftOf P v P (rayPt v σ 1) := by
  by_cases h2 : P.2 = v.2
  · rcases lt_or_gt_of_ne (show P.1 ≠ v.1 by grind) with hl | hg
    · refine_inl
      unfold_sideLeftOf
    · refine ⟨-1, Or.inr rfl, ?_⟩
      unfold_sideLeftOf
  grind [corner_full]

end Corner

/-! ## The copies of the shared vertex on the walk of `C` -/

section Shared

variable (J : Merge.Junction)

section
variable (hP : J.P.Simple)
include hP

/-- The neighbours of a copy of the shared vertex on the walk of `C`: `u`, `w`, or the top of the
slit (then the shared vertex is the top of `C`). -/
theorem vkey_nbrs (hk : k < J.whole.model.W.n)
    (hv : J.whole.model.W.vtx k = J.sharedV) :
    6 ≤ k ∧
    (J.whole.model.W.sidePrev k 0 = J.sharedU ∨
      J.whole.model.W.sidePrev k 0 = J.sharedW ∨
      (J.whole.model.W.sidePrev k 0 = J.whole.slitTop ∧ J.sharedV = J.whole.top)) ∧
    (J.whole.model.W.sideNext k = J.sharedU ∨ J.whole.model.W.sideNext k = J.sharedW ∨
      (J.whole.model.W.sideNext k = J.whole.slitTop ∧ J.sharedV = J.whole.top)) := by
  set C := J.whole with hC
  have hP' : C.P.Simple := hP
  have hm₁ : J.m₁ ≤ C.m := by grind [Merge.Junction.whole]
  have hvbox : J.sharedV ∈ Chain.box C.radius := C.set_subset_box (C.vertex_mem_set hm₁)
  rw [WalkEmbed.cm_n C] at hk
  have h6 : 6 ≤ k := by
    by_contra h
    rw [← hv, WalkEmbed.cm_W] at hvbox
    interval_cases k
    · exact WalkEmbed.slitTop_not_mem_box C hvbox
    · exact WalkEmbed.corner_not_mem_box C (Or.inr rfl) hvbox
    · exact WalkEmbed.corner_not_mem_box C (Or.inr rfl) hvbox
    · exact WalkEmbed.corner_not_mem_box C (Or.inl rfl) hvbox
    · exact WalkEmbed.corner_not_mem_box C (Or.inl rfl) hvbox
    · exact WalkEmbed.slitTop_not_mem_box C hvbox
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 6 := ⟨k - 6, by omega⟩
  have hi : i ≤ 2 * C.m := by omega
  have hidx : C.sideIdx C.sideBeta i = J.m₁ := by
    rw [WalkEmbed.cm_W, C.sideWalk_vtx_tour _ hi] at hv
    exact C.sideVertex_inj hP' (C.sideIdx_le _ _) hm₁ hv
  refine ⟨by omega, ?_, ?_⟩
  · unfold Polygon.sidePrev
    rw [ite_eq_left rfl, WalkEmbed.cm_W]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · right; right
      rw [C.sideWalk_prev_six, C.sideWalk_vtx_five]
      refine ⟨rfl, ?_⟩
      rw [← hv, WalkEmbed.cm_W, zero_add, C.sideWalk_vtx_six]
    · rwd [auto C.sideWalk_prev_tour, C.sideWalk_vtx_tour]
      have hs := C.sideTour_step C.sideBeta (i - 1)
      grind [Chain.sideTour, Merge.Junction.sharedW, Merge.Junction.sharedU]
  · unfold Polygon.sideNext
    rw [WalkEmbed.cm_W]
    rcases lt_or_eq_of_le hi with hi' | rfl
    · rwd [C.sideWalk_next_tour _ hi', C.sideWalk_vtx_tour]
      have hs := C.sideTour_step C.sideBeta i
      grind [Chain.sideTour, Merge.Junction.sharedW, Merge.Junction.sharedU]
    · right; right
      rw [C.sideWalk_next_last]
      refine ⟨rfl, ?_⟩
      rw [← hv, WalkEmbed.cm_W, C.sideWalk_vtx_tour _ le_rfl, C.sideTour_two_m]

/-- The inner-corner condition at a copy `k` of the shared vertex: the corner is `u → v → w` or
`w → v → u`, it turns left, and `v` is a local extremum. -/
def InnerCopy (k : ℕ) : Prop :=
  ((J.whole.model.W.sidePrev k 0 = J.sharedU ∧ J.whole.model.W.sideNext k = J.sharedW) ∨
    (J.whole.model.W.sidePrev k 0 = J.sharedW ∧ J.whole.model.W.sideNext k = J.sharedU)) ∧
  0 < det (J.whole.model.W.sidePrev k 0) J.sharedV (J.whole.model.W.sideNext k) ∧
  SharedExtremum J

/-- **Every copy of the shared vertex is a cut of the revised fusion, except an inner copy**
(design doc §2.2 (G1)). -/
theorem vkey_cut_or_inner (hgen : SharedGeneric J) (S₁ S₂ : Set (Set Point))
 (hk : k < J.whole.model.W.n) (hv : J.whole.model.W.vtx k = J.sharedV) :
    J.whole.model.IsCut (J.fusion S₁ S₂ ∪ J.glueChords) k ∨ InnerCopy J k := by
  set C := J.whole with hC
  obtain ⟨-, hPr, hNx⟩ := auto vkey_nbrs J
  set W := C.model.W with hW
  set Pr := W.sidePrev k 0 with hPr_def
  set Nx := W.sideNext k with hNx_def
  have hm₁ : J.m₁ ≤ C.m := by grind [Merge.Junction.whole]
  have hu := hgen.1
  have hw := hgen.2.1
  have_hut
  have hR := C.top_snd_lt_radius
  -- the height of each neighbour differs from that of `v`
  have hne : ∀ X, (X = J.sharedU ∨ X = J.sharedW ∨ (X = C.slitTop ∧ J.sharedV = C.top)) →
      X.2 ≠ J.sharedV.2 := by
    grind [Chain.slitTop]
  -- a horizontal direction in the sector gives a cut
  have hcut : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → sideLeftOf Pr J.sharedV Nx (rayPt J.sharedV σ 1) →
      C.model.IsCut (J.fusion S₁ S₂ ∪ J.glueChords) k := by
    intro σ hσ hl
    have hpt : W.sidePt k 0 = C.vertex J.m₁ := by rwa [Chain.sidePt_zero]
    obtain ⟨hfree, hA⟩ := sideAttach_chordSet hP hk hm₁ hpt hσ (by unfold sideLeft; rwa [hpt])
    refine ⟨C.chordSet J.m₁ σ, Or.inl (Merge.Junction.sharedChords_subset_fusion J S₁ S₂
      ⟨σ, hσ, hfree, rfl⟩), k, 0, hA, by simp⟩
  by_cases hPN : Pr = Nx
  · left
    refine hcut 1 (Or.inl rfl) ?_
    grind [corner_full]
  rcases hPr with hPu | hPw | ⟨hPs, hvT⟩
  · rcases hNx with hNu | hNw | ⟨hNs⟩
    · grind
    · grind [SharedExtremum, corner_pair, InnerCopy]
    · left
      refine hcut (-1) (Or.inr rfl) ?_
      grind [corner_west, Chain.slitTop]
  · rcases hNx with hNu | hNw | ⟨hNs⟩
    · rcases corner_pair (hne _ (Or.inr (Or.inl hPw))) (hne _ (Or.inl hNu)) with ⟨σ⟩ | hexc
      · grind
      · right
        refine ⟨by grind, hexc.1, ?_⟩
        unfold SharedExtremum; rw [← hPw, ← hNu, mul_comm]; grind
    · grind
    · left
      refine hcut (-1) (Or.inr rfl) ?_
      grind [corner_west, Chain.slitTop]
  · left
    refine hcut 1 (Or.inl rfl) ?_
    grind [corner_east, Chain.slitTop]

/-- **There is at most one inner copy**: two inner copies have the same corner, hence overlapping
left sectors at the same point, so they are the same walk position (`Chain.sideWalk_disj`). -/
theorem inner_unique (hk : k < J.whole.model.W.n)
    (hk' : k' < J.whole.model.W.n) (hv : J.whole.model.W.vtx k = J.sharedV)
    (hv' : J.whole.model.W.vtx k' = J.sharedV) (h : InnerCopy J k) (h' : InnerCopy J k') :
    k = k' := by
  set_C_2
  obtain ⟨hc, hdet, -⟩ := h
  obtain ⟨hc', hdet', -⟩ := h'
  -- the same corner
  have hsame : W.sidePrev k 0 = W.sidePrev k' 0 ∧ W.sideNext k = W.sideNext k' := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · grind
    · exfalso; rw [h1, h2] at hdet; rw [h3, h4] at hdet'
      grind
    · exfalso; rw [h1, h2] at hdet; rw [h3, h4] at hdet'
      grind
    grind
  by_contra hne
  set Pr := W.sidePrev k 0
  set Nx := W.sideNext k
  set v := J.sharedV
  have hpt : W.sidePt k 0 = v := by grind [Polygon.sidePt]
  have hpt' : W.sidePt k' 0 = v := by grind [Polygon.sidePt]
  have hleft : ∀ j, W.sidePt j 0 = v → W.sidePrev j 0 = Pr → W.sideNext j = Nx →
      sideLeft W j 0 (Pr + Nx - v) := by
    intro j hj hp hn
    unfold sideLeft
    rw [hj, hp, hn, Chain.sideLeftOf_iff_pos hdet]
    constructor
    · have : det Pr v (Pr + Nx - v) = det Pr v Nx := by
        unfold det; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
      grind
    · have : det v Nx (Pr + Nx - v) = det Pr v Nx := by
        unfold det; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
      grind
  exact auto C.sideWalk_disj hP (C.sideGood_sideBeta hP) hk le_rfl zero_lt_one hk' le_rfl zero_lt_one
    _ (by show W.sidePt k' 0 = W.sidePt k 0; grind)
    (Or.inl (by show W.sidePt k 0 ∈ C.set; rw [hpt]; exact C.vertex_mem_set (by grind [Merge.Junction.whole]))) (Pr + Nx - v)
    ⟨hleft k hpt rfl rfl, hleft k' hpt' hsame.1.symm hsame.2.symm⟩

end

/-! ### The cap chord -/

omit J in
/-- The sign computation of the cap chord shot from the arm after the corner. -/
theorem cap_left_next {v N P : Point} (hPc : P.2 = v.2 + τ * (N.2 - v.2))
    (hdet : 0 < det P v N) :
    0 < det v N (rayPt (lerp v N τ) (if P.1 < (lerp v N τ).1 then -1 else 1) 1) := by
  have key : det P v N = -(P.1 - (lerp v N τ).1) * (N.2 - v.2) := by
    grind
  rw [show ∀ σ : ℝ, det v N (rayPt (lerp v N τ) σ 1) = -(σ * (N.2 - v.2)) by
      grind]
  split_ifs with hlt
  · nlinarith
  · push Not at hlt
    rcases hlt.lt_or_eq with h1 | h1
    · nlinarith
    grind

omit J in
/-- The sign computation of the cap chord shot from the arm before the corner. -/
theorem cap_left_prev {v N P : Point} (hNc : N.2 = v.2 + τ * (P.2 - v.2))
    (hdet : 0 < det P v N) :
    0 < det P v (rayPt (lerp v P τ) (if N.1 < (lerp v P τ).1 then -1 else 1) 1) := by
  have key : det P v N = (P.2 - v.2) * (N.1 - (lerp v P τ).1) := by
    grind
  rw [show ∀ σ : ℝ, det P v (rayPt (lerp v P τ) σ 1) = σ * (P.2 - v.2) by
      grind]
  split_ifs with hlt
  · nlinarith
  · push Not at hlt
    rcases hlt.lt_or_eq with h1 | h1
    · nlinarith
    grind

/-- The parameter of the cap origin on the far arm lies in `(0, 1)`, and the cap origin is at the
height of the near neighbour. -/
theorem cap_param (hgen : SharedGeneric J) (hext : SharedExtremum J) :
    let τ := (J.capNear.2 - J.sharedV.2) / (J.capFar.2 - J.sharedV.2)
    0 < τ ∧ τ < 1 ∧ J.capNear.2 = J.sharedV.2 + τ * (J.capFar.2 - J.sharedV.2) ∧
      ((J.capNear = J.sharedU ∧ J.capFar = J.sharedW) ∨
        (J.capNear = J.sharedW ∧ J.capFar = J.sharedU)) := by
  obtain ⟨hu, hw, huw⟩ := hgen
  unfold SharedExtremum at hext
  unfold Merge.Junction.capNear Merge.Junction.capFar
  set du := J.sharedU.2 - J.sharedV.2
  set dw := J.sharedW.2 - J.sharedV.2
  have hdu : du ≠ 0 := sub_ne_zero.2 hu
  have hdw : dw ≠ 0 := sub_ne_zero.2 hw
  split_ifs with h
  · intro τ
    refine ⟨?_, ?_, ?_, by grind⟩
    · rcases lt_or_gt_of_ne hdw with hn | hp
      · exact div_pos_of_neg_of_neg (by nlinarith) hn
      · exact div_pos (by nlinarith) hp
    · rcases lt_or_gt_of_ne hdw with hn | hp
      · rw [abs_of_neg (by nlinarith), abs_of_neg hn] at h
        exact (div_lt_one_of_neg hn).2 (by linarith)
      · rw [abs_of_pos (by nlinarith), abs_of_pos hp] at h
        exact (div_lt_one hp).2 h
    grind
  · intro τ
    refine ⟨?_, ?_, ?_, by grind⟩
    · rcases lt_or_gt_of_ne hdu with hn | hp
      · exact div_pos_of_neg_of_neg (by nlinarith) hn
      · exact div_pos (by nlinarith) hp
    · rcases lt_or_gt_of_ne hdu with hn | hp
      · have hdw' : dw < 0 := by nlinarith
        exact auto (div_lt_one_of_neg hn).2
      · have hdw' : 0 < dw := by nlinarith
        exact auto (div_lt_one hp).2
    grind

/-- **The cap chord is a cut next to the inner copy** (design doc §2.3): at the inner copy `k`
of the shared vertex, the cap chord is attached on the walk edge after `k` (key in `(k, k + 1)`)
or on the walk edge before `k` (key in `(k - 1, k)`). -/
theorem inner_cap_cut (hP : J.P.Simple) (hgen : SharedGeneric J) (S₁ S₂ : Set (Set Point))
 (hk : k < J.whole.model.W.n) (hv : J.whole.model.W.vtx k = J.sharedV)
    (h : InnerCopy J k) :
    ∃ q, J.whole.model.IsCut (J.fusion S₁ S₂ ∪ J.glueChords) q ∧
      ((k < q ∧ q < k + 1) ∨ (k - 1 < q ∧ q < k)) := by
  set_C_2
  obtain ⟨hc, hdet, hext⟩ := h
  obtain ⟨hτ0⟩ := cap_param J hgen hext
  set τ := (J.capNear.2 - J.sharedV.2) / (J.capFar.2 - J.sharedV.2) with hτ
  have hk6 := (auto vkey_nbrs J).1
  set v := J.sharedV with hv_def
  have hm₁ : J.m₁ ≤ C.m := by grind [Merge.Junction.whole]
  have_hut
  have hcap : ∀ p t, p < W.n → 0 ≤ t → t < 1 → W.sidePt p t = J.capOrigin →
      sideLeft W p t (rayPt J.capOrigin J.capDir 1) →
      C.model.IsCut (J.fusion S₁ S₂ ∪ J.glueChords) (p + t) := by
    intro p t hp ht ht1 hpt hl
    have hσ : J.capDir = 1 ∨ J.capDir = -1 := by
      grind [Merge.Junction.capDir]
    have hq : (W.sidePt p t).2 ≤ C.top.2 := by
      grind [Merge.Junction.capOrigin]
    rw [← hpt] at hl
    obtain ⟨hfree⟩ := sideAttach_shoot hP hp ht ht1 hσ hq hl
    grind [Model.IsCut, capChords, Merge.Junction.glueChords]
  -- the two cases: the far neighbour is next or previous
  have hcase : (W.sideNext k = J.capFar ∧ W.sidePrev k 0 = J.capNear) ∨
      (W.sidePrev k 0 = J.capFar ∧ W.sideNext k = J.capNear) := by
    grind
  rcases hcase with ⟨hN⟩ | ⟨hPr⟩
  · -- the cap chord is attached on the walk edge after `k`
    set N := W.sideNext k
    set Pp := W.sidePrev k 0
    have hN' : W.vtx ((k + 1) % W.n) = N := rfl
    have hO : J.capOrigin = lerp v N τ := by
      grind [Merge.Junction.capOrigin]
    have hl : sideLeft W k τ (rayPt J.capOrigin J.capDir 1) := by
      rw [Chain.sideLeft_edge (by grind) (by grind), hv, hN', hO, show J.capDir = if Pp.1 < (lerp v N τ).1 then -1 else 1 by
          grind [Merge.Junction.capDir]]
      refine cap_left_next ?_ ?_
      all_goals grind
    grind [Polygon.sidePt]
  · -- the cap chord is attached on the walk edge before `k`
    set N := W.sideNext k
    set Pp := W.sidePrev k 0
    have hk1 : (k - 1 + 1) % W.n = k := by rwd [Nat.sub_add_cancel, Nat.mod_eq_of_lt hk]
    have hPk : W.vtx (k - 1) = Pp := by
      show _ = W.sidePrev k 0
      unfold Polygon.sidePrev
      rwd [ite_eq_left rfl, show k + W.n - 1 = (k - 1) + W.n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt]
    have hO : J.capOrigin = lerp v Pp τ := by
      grind [Merge.Junction.capOrigin]
    refine ⟨_, auto hcap (k - 1) (1 - τ) _ (by linarith) (by linarith) (by grind [Polygon.sidePt]) (by
        rw [Chain.sideLeft_edge (by grind) (by grind),
          hk1, hPk, hv, hO, show J.capDir = if N.1 < (lerp v Pp τ).1 then -1 else 1 by
            grind [Merge.Junction.capDir]]
        refine cap_left_prev ?_ ?_
        all_goals grind), Or.inr ?_⟩
    have : ((k - 1 : ℕ) : ℝ) = k - 1 := by rwd [Nat.cast_sub]; simp
    grind

end Shared



/-! ## The copy of a top vertex that carried a slit -/

/-- **The walk corner at the top vertex contains a free horizontal direction**: at the corner
`tour(2m-1) → top → tour(1)` of a chain (the copy of the top vertex that carries the slit, seen
without the slit), some horizontal direction lies in the left sector. -/
theorem top_sector (C' : Chain) (hP' : C'.P.Simple) :
    ∃ σ, (σ = 1 ∨ σ = -1) ∧ sideLeftOf (C'.sideTour C'.sideBeta (2 * C'.m - 1)) C'.top
      (C'.sideTour C'.sideBeta 1) (rayPt C'.top σ 1) := by
  set β := C'.sideBeta
  by_cases hT : C'.topIdx = 0 ∨ C'.topIdx = C'.m
  · rw [C'.sideTour_one_eq_last β hT]
    exact corner_full_ne (C'.sideTour_last_ne_top hP' β)
  push Not at hT
  have hT0 := Nat.pos_of_ne_zero hT.1
  have hTm : C'.topIdx < C'.m := lt_of_le_of_ne C'.topIdx_le hT.2
  have hgood := C'.sideGood_sideBeta hP'
  rcases hgood with h | h | hmain
  · omega
  · omega
  -- the neighbours
  have hlow : (C'.vertex (C'.topIdx - 1)).2 < C'.top.2 := by
    by_contra hc
    push Not at hc
    have := auto C'.topIdx_min _ fun i hi =>
      (C'.vertex_snd_le_top hi).trans hc
    omega
  have hhigh : (C'.vertex (C'.topIdx + 1)).2 ≤ C'.top.2 := auto C'.vertex_snd_le_top
  have hnb : (C'.sideTour β 1 = C'.vertex (C'.topIdx + 1) ∧
      C'.sideTour β (2 * C'.m - 1) = C'.vertex (C'.topIdx - 1)) ∨
      (C'.sideTour β 1 = C'.vertex (C'.topIdx - 1) ∧
        C'.sideTour β (2 * C'.m - 1) = C'.vertex (C'.topIdx + 1)) := by
    unfold Chain.sideTour
    cases hb : β
    · obtain ⟨h1⟩ := C'.sideIdx_nbrs_false hT0 hTm
      grind
    · obtain ⟨h1⟩ := C'.sideIdx_nbrs_true hT0 hTm
      grind
  set N := C'.sideTour β 1
  set P := C'.sideTour β (2 * C'.m - 1)
  set t := C'.top
  have hN2 : N.2 ≤ t.2 := by grind
  have hU2 : 0 < (C'.slitTop - t).2 := by
    simp only [Chain.slitTop, Prod.snd_sub, t]; linarith [C'.top_snd_lt_radius]
  have hB : N - t ≠ 0 := sub_ne_zero.2 (C'.sideTour_one_ne_top hP' β)
  have hA : P - t ≠ 0 := sub_ne_zero.2 (C'.sideTour_last_ne_top hP' β)
  by_cases hE : (N - t).2 = 0 ∧ 0 ≤ (N - t).1
  · -- the next neighbour is level to the east: the sector contains west
    have hN' : N = C'.vertex (C'.topIdx + 1) := by
      rcases hnb with ⟨h1, -⟩ | ⟨h1, -⟩
      · omega
      · exfalso; have := hE.1; simp only [Prod.snd_sub] at this; grind
    have hPl : P.2 < t.2 := by
      grind
    refine ⟨-1, Or.inr rfl, ?_⟩
    unfold sideLeftOf; rw [rayPt_sub_one]
    exact Chain.sideCcw_sub_right hB (fun e => by rw [e] at hU2; simp at hU2) hA hmain (auto Chain.sideCcw_west (X := ((-1), 0)) (by simp [Chain.slitTop, t]) hU2 rfl _
        (by simp only [Prod.snd_sub]; linarith) hA (by
          unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; grind))
  · refine_inl
    unfold sideLeftOf; rw [rayPt_sub_one]
    exact Chain.sideCcw_sub_left hB hmain (Chain.sideCcw_east (X := (1, 0)) (by simp [Chain.slitTop, t]) hU2 rfl one_pos
        (by simp only [Prod.snd_sub]; linarith) hB (by
          grind [sideCross, sideDot]))

/-- **The copy of a top vertex of `C₁` or `C₂` that carried a slit is a cut** (§2.2 (G2)/(G3)):
at a walk vertex of `C` whose corner is the slit corner `tour(2m'-1) → top' → tour(1)` of the
side chain `C'`, a top chord of `C` is attached. -/
theorem topglue_cut (J : Merge.Junction) (hP : J.P.Simple) (S₁ S₂ : Set (Set Point))
    (hP' : C'.P.Simple) (hkt : kt ∈ topIdxs J) (hktm : kt ≤ J.whole.m)
    (hvert : J.whole.vertex kt = C'.top) (hk : k < J.whole.model.W.n)
    (hprev : J.whole.model.W.sidePrev k 0 = C'.sideTour C'.sideBeta (2 * C'.m - 1))
    (hpt : J.whole.model.W.vtx k = C'.top)
    (hnext : J.whole.model.W.sideNext k = C'.sideTour C'.sideBeta 1) :
    J.whole.model.IsCut (J.fusion S₁ S₂ ∪ J.glueChords) k := by
  obtain ⟨σ, hσ, hl⟩ := top_sector C' hP'
  have hpt' : J.whole.model.W.sidePt k 0 = J.whole.vertex kt := by
    grind [Polygon.sidePt]
  obtain ⟨hfree⟩ := sideAttach_chordSet hP hk hktm hpt' hσ (by unfold sideLeft; grind)
  grind [Model.IsCut, Merge.Junction.glueChords, topChords]

/-! ## Cuts transfer from a side walk to the walk of `C` -/

/-- **Cut transfer along an agreement** (the walk embedding preserves cuts): a cut of `Sᵢ` at a
position of an agreeing stretch of the walk of the side chain `C'` gives a cut of the revised
fusion at the same offset of the walk of `C` — through the fused chord contained in the old
chord at its endpoint (`Merge.end_mem_fusion`), or through a shared chord if the endpoint is the
shared vertex. -/
theorem cut_transfer (J : Merge.Junction) (hP : J.P.Simple) (hP' : C'.P.Simple)
    {Si S' : Set (Set Point)} (hsub : Si ⊆ C'.augChords)
    (hend : ∀ c ∈ Si, (Merge.lend c ≠ J.shared → ∃ e ∈ S', Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared → ∃ e ∈ S', Merge.rend c ∈ e ∧ e ⊆ c))
    (hshared : J.sharedChords ⊆ S')
 (hA : WalkEmbed.Agree J.whole.model.W C'.model.W g g' L)
 (hd : d < L) (ht : 0 ≤ t) (ht1 : t < 1) (hdt : 0 < d + t)
    (hc : C'.model.IsCut Si (((g' + d) % C'.model.W.n : ℕ) + t)) :
    J.whole.model.IsCut S' (((g + d) % J.whole.model.W.n : ℕ) + t) := by
  set W := J.whole.model.W with hW
  set_W
  obtain ⟨c, hcS, p, t', hA', hkey⟩ := hc
  obtain ⟨hpe, hte⟩ := Chain.sideKey_inj ht ht1 hA'.2.1 hA'.2.2.1 hkey
  subst hpe hte
  set p' := (g' + d) % W'.n
  set q := W'.sidePt p' t
  have hq : q ∈ c := hA'.2.2.2.1
  have hqd : q ∉ C'.dom := (walkAx_chainModel hP').trace _ hA'.1 t ht ht1.le
  obtain ⟨y, a, b, hH, hy, rfl, hl, hr⟩ := Merge.augChords_spec (hsub hcS)
  have hqe : q = (a, y) ∨ q = (b, y) := by
    obtain ⟨hq2, hqa, hqb⟩ := hq
    rcases_lt_or_eq
  have hpt : W.sidePt ((g + d) % W.n) t = q := hA.sidePt_eq hd t
  by_cases hv : q = J.shared
  · -- the endpoint is the shared vertex: a shared chord is attached here
    obtain ⟨r, hr0, hsec⟩ := hA'.2.2.2.2
    have hab := hH.lt
    obtain ⟨σ, hσ, hdir⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        sideLeft W' p' t (rayPt q σ 1) := by
      set ε := min (r / 2) ((b - a) / 2) with hε
      have_hε0_3
      rcases hqe with hqa | hqb
      · refine ⟨1, Or.inl rfl, (sideLeft_rayPt hε0).1 (hsec _ ?_ ?_ ?_)⟩
        all_goals grind [Visibility.hseg, dist_rayPt]
      · refine ⟨-1, Or.inr rfl, (sideLeft_rayPt hε0).1 (hsec _ ?_ ?_ ?_)⟩
        all_goals grind [Visibility.hseg, dist_rayPt]
    have_hvq
    exact ⟨_, hshared ⟨σ, hσ, hfree, rfl⟩, _, t, hAt, rfl⟩
  · obtain ⟨hL, hR⟩ := hend _ hcS
    rcases hqe with hqa | hqb
    · obtain ⟨e, he, hqe, hec⟩ := auto hL
      rw [hl, ← hqa] at hqe
      exact ⟨e, he, _, t, auto hA.sideAttach_subset, rfl⟩
    · obtain ⟨e, he, hqe, hec⟩ := auto hR
      rw [hr, ← hqb] at hqe
      exact ⟨e, he, _, t, auto hA.sideAttach_subset, rfl⟩

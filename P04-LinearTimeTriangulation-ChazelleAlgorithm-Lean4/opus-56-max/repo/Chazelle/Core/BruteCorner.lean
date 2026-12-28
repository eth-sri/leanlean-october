module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.BruteWeight
public import Chazelle.Core.FuseMathCut

/-!
# WP-K: the corners of the walk of a chain model and the orientation bit

The brute-force procedure decides, at each walk vertex of the double-boundary tour, which
horizontal directions leave the vertex into its left sector (the vertex chords attached there),
and it computes the orientation bit `sideBeta` of the chain descriptor.  Both reduce to sign tests
of the sign kernel:

* `sideCcw_horiz`: a horizontal direction `(σ, 0)` lies in the counterclockwise arc from `B` to
  `A` (both non-horizontal) iff, when `A` and `B` point to the same vertical side, the arc is not
  convex (`sideCross B A ≤ 0`, both horizontal directions), and otherwise iff `σ = 1 ↔ B.2 < 0`;
* `corner_iff`: at the tour position `i ≤ 2m` (walk vertex `i + 6`), the direction `σ` is in the
  left sector iff `emitR (prevPt i) v (nextPt i) σ` (heights of the two walk neighbours and one
  orientation);
* `sideBeta_iff`: the orientation bit as a combination of abscissa, height and orientation tests.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideCcw sideCross sideDot sideLeft sideLeftOf)
open Chazelle.Visibility (rayPt OpenEdgePt)

namespace Brute

/-! ## Horizontal directions in an arc of directions -/

variable {A B a v b : Point} {σ t h : ℝ} {i p k j : ℕ}

theorem sideDot_key (h : sideCross B A = 0) :
    sideDot B A * A.2 = B.2 * (A.1 ^ 2 + A.2 ^ 2) := by
  unfold sideCross at h; grind [sideDot]

set_option hygiene false

local macro "unfold_sideCcw" : tactic => `(tactic| (
    unfold sideCcw
    rw [show sideCross B ((σ, 0) : Point) = -σ * B.2 by unfold sideCross; ring, show sideCross ((σ, 0) : Point) A = σ * A.2 by unfold sideCross; ring]
    constructor))

theorem sideCcw_horiz_same (hAB : 0 < A.2 * B.2) (hσ : σ = 1 ∨ σ = -1) :
    sideCcw B ((σ, 0)) A ↔ sideCross B A ≤ 0 := by
  have_hσ2
  have hA0 : A.2 ≠ 0 := by rintro h; rw [h, zero_mul] at hAB; grind
  have hB0 : B.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hAB; grind
  unfold_sideCcw
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exfalso
      nlinarith
    all_goals grind
  · intro h
    rcases h.lt_or_eq with h | h
    · right; left
      refine ⟨h, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith [mul_pos_of_neg_of_neg (auto lt_of_le_of_ne hc.1) (lt_of_le_of_ne hc.2 (mul_ne_zero (by grind) hA0))]
    · right; right; right
      have hk := sideDot_key h
      have hpos : 0 < A.1 ^ 2 + A.2 ^ 2 := by positivity
      refine ⟨h, ?_, by grind⟩
      by_contra hd
      have : sideDot B A * A.2 * A.2 ≤ 0 ∨ True := Or.inr trivial
      rcases lt_or_gt_of_ne hA0 with ha | ha
      · have hb : B.2 < 0 := by
          by_contra hb; push Not at hb
          have := hb.lt_or_eq; rcases this with hb | hb
          · nlinarith
          grind
        nlinarith [mul_neg_of_neg_of_pos hb hpos]
      · have hb : 0 < B.2 := by
          by_contra hb; push Not at hb
          rcases hb.lt_or_eq with hb | hb
          · nlinarith
          grind
        nlinarith [mul_pos hb hpos]

theorem sideCcw_horiz_opp (hAB : A.2 * B.2 < 0) (hσ : σ = 1 ∨ σ = -1) :
    sideCcw B ((σ, 0)) A ↔ 0 < -σ * B.2 := by
  have_hσ2
  have hA0 : A.2 ≠ 0 := by rintro h; rw [h, zero_mul] at hAB; grind
  have hpos : 0 < A.1 ^ 2 + A.2 ^ 2 := by positivity
  have hsame : 0 < σ * A.2 → 0 < -σ * B.2 := by
    intro h
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h.le hc]
  have hsame' : 0 < -σ * B.2 → 0 < σ * A.2 := by
    intro h
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc h.le]
  unfold_sideCcw
  · rintro (⟨-, h2, -⟩ | ⟨-, h2 | h2⟩ | ⟨-, -, h2⟩ | ⟨h1, h2, -⟩)
    · omega
    · omega
    · grind
    · omega
    · exfalso
      have hk := sideDot_key h1
      rcases lt_or_gt_of_ne hA0 with ha | ha
      · nlinarith [mul_pos (by nlinarith) hpos]
      · nlinarith [mul_neg_of_neg_of_pos (by nlinarith) hpos]
  · intro h
    rcases lt_trichotomy (sideCross B A) 0 with h1 | h1 | h1
    · grind
    · right; right; left
      refine ⟨h1, ?_, h⟩
      have hk := sideDot_key h1
      rcases lt_or_gt_of_ne hA0 with ha | ha
      · nlinarith [mul_pos (show 0 < B.2 by nlinarith) hpos]
      · nlinarith [mul_neg_of_neg_of_pos (by nlinarith) hpos]
    grind

/-- The emission rule at a corner `a → v → b` for the horizontal direction `σ`. -/
def emitR (a v b : Point) (σ : ℝ) : Prop :=
  if (v.2 < a.2 ↔ v.2 < b.2) then ¬ 0 < det a v b else (σ = 1 ↔ b.2 < v.2)

/-- **The horizontal directions in the left sector of a corner** whose neighbours are at other
heights. -/
theorem sideLeftOf_horiz (ha : a.2 ≠ v.2) (hb : b.2 ≠ v.2)
    (hσ : σ = 1 ∨ σ = -1) : sideLeftOf a v b (rayPt v σ 1) ↔ emitR a v b σ := by
  unfold sideLeftOf emitR
  rw [FuseMath.rayPt_sub_one]
  have hA : (a - v).2 = a.2 - v.2 := rfl
  have hB : (b - v).2 = b.2 - v.2 := rfl
  have hA0 : a.2 - v.2 ≠ 0 := sub_ne_zero.2 ha
  by_cases hs : (v.2 < a.2 ↔ v.2 < b.2)
  · rw [ite_eq_left hs, sideCcw_horiz_same (by
        rw [hA, hB]
        rcases lt_or_gt_of_ne hA0 with h1 | h1
        · exact auto mul_pos_of_neg_of_neg
        · exact auto mul_pos) hσ, Chain.sideCross_corner]
    grind
  · rw [ite_eq_right hs, sideCcw_horiz_opp (by
        rw [hA, hB]
        rcases lt_or_gt_of_ne hA0 with h1 | h1
        · exact auto mul_neg_of_neg_of_pos
        · exact auto mul_neg_of_pos_of_neg) hσ, hB]
    rcases_hσ

/-! ## The corners of the walk of a chain model -/

variable {C : Chain}

/-- The chain vertex at tour position `i`. -/
noncomputable def vPt (C : Chain) (i : ℕ) : Point := C.vertex (C.sideIdx C.sideBeta i)

/-- The walk vertex before tour position `i` (the top of the slit before position `0`). -/
noncomputable def prevPt (C : Chain) (i : ℕ) : Point :=
  if i = 0 then C.slitTop else C.vertex (C.sideIdx C.sideBeta (i - 1))

/-- The walk vertex after tour position `i` (the top of the slit after position `2m`). -/
noncomputable def nextPt (C : Chain) (i : ℕ) : Point :=
  if i = 2 * C.m then C.slitTop else C.vertex (C.sideIdx C.sideBeta (i + 1))

theorem walk_vtx_tour (hi : i ≤ 2 * C.m) : C.model.W.vtx (i + 6) = vPt C i :=
  C.sideWalk_vtx_tour C.sideBeta hi

theorem walk_n : C.model.W.n = 2 * C.m + 7 := C.sideWalk_n C.sideBeta

section
variable (hi : i ≤ 2 * C.m)
include hi

theorem walk_prev :
    C.model.W.vtx ((i + 6 + C.model.W.n - 1) % C.model.W.n) = prevPt C i := by
  rwd [walk_n, show i + 6 + (2 * C.m + 7) - 1 = (i + 5) + (2 * C.m + 7) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt]
  unfold prevPt
  split_ifs with h
  · subst h; rfl
  · rw [show i + 5 = (i - 1) + 6 by omega]; exact auto C.sideWalk_vtx_tour

theorem walk_next :
    C.model.W.vtx ((i + 6 + 1) % C.model.W.n) = nextPt C i := by
  unfold nextPt
  split_ifs with h
  · subst h; exact C.sideWalk_vtx_wrap C.sideBeta
  · rwd [walk_n, Nat.mod_eq_of_lt, show i + 6 + 1 = (i + 1) + 6 by ring]
    exact auto C.sideWalk_vtx_tour

end

theorem vPt_zero : vPt C 0 = C.top := C.sideTour_zero _

theorem vPt_two_m : vPt C (2 * C.m) = C.top := C.sideTour_two_m _

section
variable (hDH : C.P.DistinctHeights)
include hDH

/-- Consecutive tour vertices are at different heights. -/
theorem vPt_succ_ne (i : ℕ) : (vPt C (i + 1)).2 ≠ (vPt C i).2 := by
  have hs := C.sideTour_step C.sideBeta i
  exact ChainObs.vertex_snd_ne hDH (C.sideIdx_le C.sideBeta (i + 1)) (C.sideIdx_le C.sideBeta i) (by omega)

theorem prevPt_ne (hi : i ≤ 2 * C.m) :
    (prevPt C i).2 ≠ (vPt C i).2 := by
  unfold prevPt
  split_ifs with h
  · subst h; rw [vPt_zero]; exact ne_of_gt C.top_snd_lt_radius
  · have := vPt_succ_ne hDH (i - 1)
    grind [vPt]

theorem nextPt_ne (hi : i ≤ 2 * C.m) :
    (nextPt C i).2 ≠ (vPt C i).2 := by
  unfold nextPt
  split_ifs with h
  · subst h; rw [vPt_two_m]; exact ne_of_gt C.top_snd_lt_radius
  · exact vPt_succ_ne hDH i

/-- **The horizontal directions leaving the walk vertex `i + 6` into its left sector.** -/
theorem corner_iff (hi : i ≤ 2 * C.m)
    (hσ : σ = 1 ∨ σ = -1) :
    sideLeft C.model.W (i + 6) 0 (rayPt (vPt C i) σ 1) ↔
      emitR (prevPt C i) (vPt C i) (nextPt C i) σ := by
  rw [Chain.sideLeft_zero, walk_prev hi, walk_vtx_tour hi, walk_next hi]
  grind [prevPt_ne, sideLeftOf_horiz, nextPt_ne]

/-- At tour position `0` only the direction east is emitted. -/
theorem emitR_zero :
    emitR (prevPt C 0) (vPt C 0) (nextPt C 0) σ ↔ σ = 1 := by
  have hn : (nextPt C 0).2 < (vPt C 0).2 := by
    have hne := nextPt_ne hDH (i := 0) (by omega)
    have : (nextPt C 0).2 ≤ C.top.2 := by
      unfold nextPt; rw [ite_eq_right (by have := C.one_le; omega)]
      exact C.vertex_snd_le_top (C.sideIdx_le _ _)
    grind [vPt_zero]
  have hp : (vPt C 0).2 < (prevPt C 0).2 := by
    rw [vPt_zero]; unfold prevPt; exact C.top_snd_lt_radius
  grind [emitR]

/-- At tour position `2m` only the direction west is emitted. -/
theorem emitR_two_m (hσ : σ = 1 ∨ σ = -1) :
    emitR (prevPt C (2 * C.m)) (vPt C (2 * C.m)) (nextPt C (2 * C.m)) σ ↔ σ = -1 := by
  have hp : (prevPt C (2 * C.m)).2 < (vPt C (2 * C.m)).2 := by
    have hne := prevPt_ne hDH le_rfl
    have : (prevPt C (2 * C.m)).2 ≤ C.top.2 := by
      unfold prevPt; rw [ite_eq_right (by have := C.one_le; omega)]
      exact C.vertex_snd_le_top (C.sideIdx_le _ _)
    grind [vPt_two_m]
  have hn : (vPt C (2 * C.m)).2 < (nextPt C (2 * C.m)).2 := by
    rw [vPt_two_m]; unfold nextPt; rw [ite_eq_left rfl]; exact C.top_snd_lt_radius
  grind [emitR]

end

/-! ## Positions of the walk at a chain vertex -/

/-- **A position of the walk at a chain vertex is a tour vertex** (parameter `0`). -/
theorem pos_of_vertex (hP : C.P.Simple)
    (hp : p < C.model.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1) (hk : k ≤ C.m)
    (h : C.model.W.sidePt p t = C.vertex k) :
    t = 0 ∧ ∃ i, i ≤ 2 * C.m ∧ p = i + 6 ∧ C.sideIdx C.sideBeta i = k := by
  have hn := walk_n (C := C)
  rw [hn] at hp
  have hbox := (Chain.mem_box_iff.1 (C.set_subset_box (C.vertex_mem_set hk)))
  have hR := C.radius_pos
  have htop := C.top_snd_lt_radius
  have hvt := C.vertex_snd_le_top hk
  have habs1 := abs_lt.1 hbox.1
  have habs2 := abs_lt.1 hbox.2
  unfold Polygon.sidePt at h
  rw [hn] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [Geometry.lerp_fst, Geometry.lerp_snd] at hx hy
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl] at hx hy h
  have hwrap := C.sideWalk_vtx_wrap C.sideBeta
  rw [C.sideWalk_n] at hwrap
  by_cases hp6 : p < 6
  · exfalso
    interval_cases p
    · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_zero, C.sideWalk_vtx_one] at hy
      simp only [Chain.slitTop] at hy; linarith
    · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_one, C.sideWalk_vtx_two] at hx
      grind
    · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_two, C.sideWalk_vtx_three] at hy
      grind
    · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_three, C.sideWalk_vtx_four] at hx
      grind
    · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_four, C.sideWalk_vtx_five] at hy
      simp only [Chain.slitTop] at hy; linarith
    · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_five, show (5 + 1) = 6 from rfl, show (C.sideWalk C.sideBeta).vtx 6 = C.top by
          rwd [show 6 = 0 + 6 from rfl, C.sideWalk_vtx_tour, C.sideTour_zero]] at hy
      simp only [Chain.slitTop] at hy
      nlinarith
  by_cases hpl : p = 2 * C.m + 6
  · subst hpl
    rw [hwrap, C.sideWalk_vtx_tour _ le_rfl, C.sideTour_two_m] at hy
    simp only [Chain.slitTop] at hy
    have ht : t = 0 := by
      by_contra hne
      have : 0 < t := by grind
      nlinarith
    subst ht
    refine ⟨rfl, 2 * C.m, le_rfl, rfl, ?_⟩
    rw [C.sideIdx_two_m]
    exact C.sideVertex_inj hP C.topIdx_le hk (show C.top = C.vertex k by
        have := h
        rw [C.sideWalk_vtx_tour _ le_rfl, C.sideTour_two_m] at this
        grind)
  · set i := p - 6 with hi
    have hpi : p = i + 6 := by omega
    have hi2 : i < 2 * C.m := by omega
    rw [hpi, auto Nat.mod_eq_of_lt, show i + 6 + 1 = (i + 1) + 6 by ring,
      auto C.sideWalk_vtx_tour, auto C.sideWalk_vtx_tour] at h
    unfold Chain.sideTour at h
    set k₁ := C.sideIdx C.sideBeta i
    set k₂ := C.sideIdx C.sideBeta (i + 1)
    have hk₁ : k₁ ≤ C.m := C.sideIdx_le _ _
    have hk₂ : k₂ ≤ C.m := C.sideIdx_le _ _
    have ht : t = 0 := by
      by_contra hne
      have ht' : 0 < t := by grind
      -- the point is in the open part of a chain edge
      obtain ⟨kk, hkk, t', ht'0, ht'1, hlerp⟩ : ∃ kk, kk < C.m ∧ ∃ t', 0 < t' ∧ t' < 1 ∧
          Geometry.lerp (C.vertex k₁) (C.vertex k₂) t =
            Geometry.lerp (C.vertex kk) (C.vertex (kk + 1)) t' := by
        rcases C.sideTour_step C.sideBeta i with hs | hs
        · grind
        · refine ⟨k₂, by omega, 1 - t, by linarith, by linarith, ?_⟩
          grind
      exact (show OpenEdgePt C.P (C.edgeIdx kk) (C.vertex k) by
          refine ⟨t', by grind, ?_⟩
          rw [← h, hlerp]
          unfold Chain.vertex
          rw [C.edgeIdx_succ]).ne_vtx hP (C.edgeIdx_lt _) (C.edgeIdx_lt k) rfl
    subst ht
    refine ⟨rfl, i, hi2.le, hpi, ?_⟩
    exact auto C.sideVertex_inj

/-! ## The top index and the orientation bit -/

/-- The top index is the index of any topmost vertex (distinct heights). -/
theorem topIdx_eq_of_max (hDH : C.P.DistinctHeights) (hj : j ≤ C.m)
    (htop : ∀ i, i ≤ C.m → (C.vertex i).2 ≤ (C.vertex j).2) : C.topIdx = j := by
  by_contra hne
  exact ChainObs.vertex_snd_ne hDH C.topIdx_le hj hne (le_antisymm (htop C.topIdx C.topIdx_le) (C.vertex_snd_le_top hj))

/-- **The orientation bit** in terms of sign tests, for a top vertex that is not the first
vertex (`a` is the vertex before the top, `b` the one after; `b` may be outside the chain). -/
theorem sideCcw_up (hh : 0 < h) (ha : a.2 < v.2) (hb : b.2 ≠ v.2) :
    sideCcw (b - v) (0, h) (a - v) ↔
      (0 < det a v b ∧ v.1 < b.1 ∧ a.1 < v.1) ∨ (det a v b < 0 ∧ (v.1 < b.1 ∨ a.1 < v.1)) ∨
      (det a v b = 0 ∧ v.2 < b.2 ∧ v.1 < b.1) ∨ (det a v b = 0 ∧ b.2 < v.2) := by
  have hA : (a - v).2 < 0 := by simp only [Prod.snd_sub]; linarith
  -- the dot product at a straight corner
  have hdot : det a v b = 0 → (sideDot (b - v) (a - v) < 0 ↔ v.2 < b.2) ∧
      (0 < sideDot (b - v) (a - v) ↔ b.2 < v.2) := by
    intro hd
    have hk := sideDot_key (by rwa [Chain.sideCross_corner a v b])
    have hpos : 0 < (a - v).1 ^ 2 + (a - v).2 ^ 2 := by nlinarith
    rw [show (b - v).2 = b.2 - v.2 from rfl] at hk
    constructor
    · constructor
      · intro hc; by_contra hc'; push Not at hc'; nlinarith [mul_nonneg (sub_nonneg.2 hc') hpos.le]
      · intro hc; by_contra hc'; push Not at hc'
        nlinarith [mul_pos (sub_pos.2 hc) hpos, mul_nonpos_of_nonneg_of_nonpos hc' hA.le]
    · constructor
      · intro hc; by_contra hc'; push Not at hc'
        rcases hc'.lt_or_eq with hc' | hc'
        · nlinarith [mul_pos (sub_pos.2 hc') hpos]
        grind
      · intro hc
        nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hc) hpos]
  unfold sideCcw
  rw [Chain.sideCross_corner a v b, show sideCross (b - v) (0, h) = h * (b.1 - v.1) by
      unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; ring, show sideCross (0, h) (a - v) = h * (v.1 - a.1) by
      unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; ring, show sideDot (b - v) (0, h) = h * (b.2 - v.2) by
      unfold sideDot; simp only [Prod.fst_sub, Prod.snd_sub]; ring, show 0 < h * (b.1 - v.1) ↔ v.1 < b.1 by
      constructor
      · intro hc; by_contra hc'; nlinarith
      · intro hc; exact mul_pos hh (by linarith), show 0 < h * (v.1 - a.1) ↔ a.1 < v.1 by
      constructor
      · intro hc; by_contra hc'; nlinarith
      · intro hc; exact mul_pos hh (by linarith)]
  constructor
  · grind
  · rintro (h1 | h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · grind
    · grind
    · grind
    · refine Or.inr (Or.inr (Or.inr ⟨h1, by grind, Or.inr ?_⟩))
      nlinarith [mul_neg_of_pos_of_neg hh (sub_neg.2 h2)]

/-- The orientation bit is `false` when the top is the first vertex. -/
theorem sideBeta_of_top_zero (h0 : C.topIdx = 0) : C.sideBeta = false := by
  cases hb : C.sideBeta with
  | false => rfl
  | true =>
    have := C.sideBeta_eq_true_iff.1 hb
    rw [h0, show 0 - 1 = 0 from rfl, show C.vertex 0 - C.top = 0 by grind [Chain.top]] at this
    unfold sideCcw sideCross sideDot at this
    simp at this

/-- **The orientation bit** for a top vertex that is not the first vertex. -/
theorem sideBeta_iff (hDH : C.P.DistinctHeights) (h0 : 0 < C.topIdx) :
    C.sideBeta = true ↔
      (0 < det (C.vertex (C.topIdx - 1)) C.top (C.vertex (C.topIdx + 1)) ∧
          C.top.1 < (C.vertex (C.topIdx + 1)).1 ∧ (C.vertex (C.topIdx - 1)).1 < C.top.1) ∨
        (det (C.vertex (C.topIdx - 1)) C.top (C.vertex (C.topIdx + 1)) < 0 ∧
          (C.top.1 < (C.vertex (C.topIdx + 1)).1 ∨ (C.vertex (C.topIdx - 1)).1 < C.top.1)) ∨
        (det (C.vertex (C.topIdx - 1)) C.top (C.vertex (C.topIdx + 1)) = 0 ∧
          C.top.2 < (C.vertex (C.topIdx + 1)).2 ∧ C.top.1 < (C.vertex (C.topIdx + 1)).1) ∨
        (det (C.vertex (C.topIdx - 1)) C.top (C.vertex (C.topIdx + 1)) = 0 ∧
          (C.vertex (C.topIdx + 1)).2 < C.top.2) := by
  rw [C.sideBeta_eq_true_iff, show C.slitTop - C.top = ((0 : ℝ), C.radius - C.top.2) by
      unfold Chain.slitTop; ext <;> simp]
  exact sideCcw_up (by linarith [C.top_snd_lt_radius]) (by
      have hne := ChainObs.vertex_snd_ne hDH (j := C.topIdx - 1) (by
        have := C.topIdx_le; omega) C.topIdx_le (by omega)
      grind [Chain.top, Chain.topIdx]) (by
      intro e
      refine hDH _ _ (C.edgeIdx_lt _) (C.edgeIdx_lt _) ?_ e
      intro e'
      have hs := C.edgeIdx_succ C.topIdx
      rw [e'] at hs
      have hx := C.edgeIdx_lt C.topIdx
      have hn : 2 ≤ C.P.n := by have := C.add_one_le; have := C.one_le; omega
      generalize C.edgeIdx C.topIdx = x at hs hx
      rcases Nat.lt_or_ge (x + 1) C.P.n with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at hs; omega
      · rw [show x + 1 = C.P.n by omega, Nat.mod_self] at hs; omega)

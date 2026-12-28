module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXDef

/-!
# Down phase, extraction (D6): the corrected walk of a chain from index `0`

For a chain `C` of a simple polygon with `C.s = 0` (chain vertex `k` is `C.P.vtx k`) and the walk
`C.sideWalk C.sideBeta`:

* `walk_vtx`, `walk_next`, `walk_prev`: the tour vertices at, after and before walk edge `p`
  (`tK`, `kNext`, `kPrev`: up on side `A`, down on side `B`);
* `walk_sector_edge`: inside a tour edge the left sector is the left half-plane of the edge;
* `walk_sector_vtx`: at a tour vertex away from the two chain ends the left sector lies in the
  corner `kPrev → tK → kNext` (also at the top vertex next to the slit, `SideGood`);
* `walk_box`: the points of the box and slit edges are far, or above the top vertex.
-/

namespace Chazelle.Core.DrvX

@[expose] public section

open Set
open Chazelle.Chain (sideE sideLeft sideLeftOf sideCcw)

variable {k p m u x M : ℕ} {t : ℝ}

/-- The next chain vertex along side `A` (up) or `B` (down). -/
def kNext (A : Bool) (k : ℕ) : ℕ := if A then k + 1 else k - 1

/-- The previous chain vertex along side `A` (up) or `B` (down). -/
def kPrev (A : Bool) (k : ℕ) : ℕ := if A then k - 1 else k + 1

variable {C : Chain}

theorem chain_vertex_eq (hs : C.s = 0) (hk : k < C.P.n) : C.vertex k = C.P.vtx k := by
  unfold Chain.vertex Chain.edgeIdx; rw [hs, zero_add, Nat.mod_eq_of_lt hk]

section
variable (β : Bool) (i : ℕ)

theorem sideIdx_eq_tK : C.sideIdx β i = tK C.m C.topIdx β (i + 6) := by
  grind [Chain.sideIdx, tK, tS, tU, Chain.sideS]

theorem tU_eq :
    tU C.m C.topIdx β (i + 6) = (C.sideS β + i) % (2 * C.m) := by
  grind [tS, tU, Chain.sideS]

end

/-- **The tour vertex at the start of walk edge `p`.** -/
theorem walk_vtx (hs : C.s = 0) (hm : C.m + 1 = C.P.n) (β : Bool) (h6 : 6 ≤ p)
    (hp : p ≤ 2 * C.m + 6) : (C.sideWalk β).vtx p = C.P.vtx (tK C.m C.topIdx β p) := by
  obtain_i
  rwd [C.sideWalk_vtx_tour]
  grind [sideIdx_eq_tK, tK, Chain.sideTour, chain_vertex_eq]

theorem sideE_succ' (hu : u < 2 * m) :
    sideE m (u + 1) = kNext (decide (u < m)) (sideE m u) := by
  grind [kNext]

/-- **The tour vertex at the end of walk edge `p`.** -/
theorem walk_next (hs : C.s = 0) (hm : C.m + 1 = C.P.n) (β : Bool) (h6 : 6 ≤ p)
    (hp : p < 2 * C.m + 6) :
    (C.sideWalk β).vtx ((p + 1) % (C.sideWalk β).n) =
      C.P.vtx (kNext (decide (tU C.m C.topIdx β p < C.m)) (tK C.m C.topIdx β p)) := by
  obtain_i
  have hm1 := C.one_le
  rwd [C.sideWalk_next_tour, C.sideWalk_vtx_tour]
  unfold Chain.sideTour
  have hle := C.sideIdx_le β (i + 1)
  rw [auto chain_vertex_eq, C.sideIdx_succ, tK, tU_eq, sideE_succ' (Nat.mod_lt (C.sideS β + i) (show 0 < 2 * C.m by omega))]

theorem sideE_pred' (hu0 : 1 ≤ u) (hu : u < 2 * m) (hum : u ≠ m) :
    sideE m (u - 1) = kPrev (decide (u < m)) (sideE m u) := by
  grind [kPrev]

theorem mod_pred (hM : 0 < M) (hx : 1 ≤ x % M) : (x - 1) % M = x % M - 1 := by
  have h1 := Nat.div_add_mod x M
  rw [show x - 1 = M * (x / M) + (x % M - 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt x hM; omega)]

/-- **The tour vertex before walk edge `p`** (away from the chain ends). -/
theorem walk_prev (hs : C.s = 0) (hm : C.m + 1 = C.P.n) (β : Bool) (h7 : 7 ≤ p)
    (hp : p ≤ 2 * C.m + 6) (hu0 : tU C.m C.topIdx β p ≠ 0) (hum : tU C.m C.topIdx β p ≠ C.m) :
    (C.sideWalk β).vtx ((p + (C.sideWalk β).n - 1) % (C.sideWalk β).n) =
      C.P.vtx (kPrev (decide (tU C.m C.topIdx β p < C.m)) (tK C.m C.topIdx β p)) := by
  obtain ⟨i, rfl⟩ : ∃ i, p = (i + 1) + 6 := ⟨p - 7, by omega⟩
  rwd [C.sideWalk_prev_tour, C.sideWalk_vtx_tour]
  unfold Chain.sideTour
  have hle := C.sideIdx_le β (i + 1 - 1)
  rwd [chain_vertex_eq, Nat.add_sub_cancel, Chain.sideIdx_eq, tK]
  have hu := tU_lt (T := C.topIdx) β C.one_le (i + 1 + 6)
  rwd [← sideE_pred']
  congr 1
  rw [tU_eq] at hu0 ⊢
  rwd [← mod_pred, show C.sideS β + (i + 1) - 1 = C.sideS β + i by omega]

/-! ## Sectors -/

/-- **Inside a tour edge** the left sector is the left half-plane of the chain edge. -/
theorem walk_sector_edge (hP : C.P.Simple) (hs : C.s = 0) (hm : C.m + 1 = C.P.n) (β : Bool)
 (h6 : 6 ≤ p) (hp : p < 2 * C.m + 6) (ht : t ∈ Ioo 0 1) (x : Point) :
    sideLeft (C.sideWalk β) p t x ↔
      0 < det (C.P.vtx (tK C.m C.topIdx β p))
        (C.P.vtx (kNext (decide (tU C.m C.topIdx β p < C.m)) (tK C.m C.topIdx β p))) x := by
  rw [Chazelle.Chain.sideLeft_edge (by
      obtain_i
      rwd [C.sideWalk_next_tour, C.sideWalk_vtx_tour,
        C.sideWalk_vtx_tour]
      unfold Chain.sideTour
      rcases C.sideTour_step β i with h | h
      · rw [h]; exact C.sideVertex_succ_ne hP _
      · rw [← h]; exact (C.sideVertex_succ_ne hP _).symm) ht, walk_vtx hs hm β h6 hp.le, walk_next hs hm β h6 hp]

set_option hygiene false

local macro "have_e2_2" : tactic => `(tactic| (
    have e2 := walk_next hs hm β (show 6 ≤ 6 by omega) (show 6 < 2 * C.m + 6 by omega)
    rwd [show 6 = 0 + 6 from rfl, C.sideWalk_next_tour,
      C.sideWalk_vtx_tour] at e2))

local macro "have_hT0" : tactic => `(tactic| (
    have hT0 : C.topIdx ≠ 0 := by
      rw [← hT]; exact fun h0 => hu0 ((tK_eq_zero_iff β hm1 _).1 h0)
    have hTm : C.topIdx ≠ C.m := by
      grind [tK]))

/-- **At a tour vertex** away from the chain ends, the left sector lies in the corner of the
chain on the side of the position (at the top vertex: the sub-corner beside the slit). -/
theorem walk_sector_vtx (hP : C.P.Simple) (hs : C.s = 0) (hm : C.m + 1 = C.P.n)
    (h6 : 6 ≤ p) (hp : p ≤ 2 * C.m + 6) (hu0 : tU C.m C.topIdx C.sideBeta p ≠ 0)
    (hum : tU C.m C.topIdx C.sideBeta p ≠ C.m) {x : Point}
    (h : sideLeft (C.sideWalk C.sideBeta) p 0 x) :
    sideLeftOf
      (C.P.vtx (kPrev (decide (tU C.m C.topIdx C.sideBeta p < C.m)) (tK C.m C.topIdx C.sideBeta p)))
      (C.P.vtx (tK C.m C.topIdx C.sideBeta p))
      (C.P.vtx (kNext (decide (tU C.m C.topIdx C.sideBeta p < C.m)) (tK C.m C.topIdx C.sideBeta p)))
      x := by
  set β := C.sideBeta with hβ
  have hm1 := C.one_le
  rcases lt_or_eq_of_le h6 with h7 | h6'
  · rcases lt_or_eq_of_le hp with hp' | hp'
    · -- an inner tour vertex
      obtain_i
      rwd [C.sideLeft_tour_inner] at h
      have e1 := auto walk_prev hs hm β _ hp'.le
      have e2 := walk_next hs hm β h6 hp'
      have e3 := walk_vtx hs hm β h6 hp'.le
      rwd [C.sideWalk_prev_tour, C.sideWalk_vtx_tour] at e1
      rwd [C.sideWalk_next_tour, C.sideWalk_vtx_tour] at e2
      rwd [C.sideWalk_vtx_tour] at e3
      grind
    · -- the last position, up the slit
      subst hp'
      rw [C.sideLeft_tour_last] at h
      have hT : tK C.m C.topIdx β (2 * C.m + 6) = C.topIdx := by
        exact C.sideIdx_two_m β
      have_hT0
      have e1 := auto walk_prev hs hm β
      rwd [C.sideWalk_prev_tour, C.sideWalk_vtx_tour] at e1
      have_e2_2
      have hU : tU C.m C.topIdx β (2 * C.m + 6) = tU C.m C.topIdx β 6 := tU_last _ _ _
      rw [(tK_last _ _ _).symm, ← hU] at e2
      rw [← e1, ← show C.top = C.P.vtx (tK C.m C.topIdx β (2 * C.m + 6)) by
          grind [Chain.top, Chain.topIdx, chain_vertex_eq], ← e2]
      exact Chazelle.Chain.sideCcw_sub_right (sub_ne_zero.2 (C.sideTour_one_ne_top hP β))
        (sub_ne_zero.2 C.sideSlitTop_ne_top)
        (sub_ne_zero.2 (C.sideTour_last_ne_top hP β)) (by
          rcases C.sideGood_sideBeta hP with h' | h' | h'
          all_goals omega) h
  · -- the first position, down the slit
    subst h6'
    rw [show 6 = 0 + 6 from rfl, C.sideLeft_tour_first] at h
    have hT : tK C.m C.topIdx β 6 = C.topIdx := by
      exact C.sideIdx_zero β
    have_hT0
    have hU : tU C.m C.topIdx β (2 * C.m + 6) = tU C.m C.topIdx β 6 := tU_last _ _ _
    have e1 := walk_prev hs hm β (by omega) le_rfl
      (by omega) (by omega)
    rwd [C.sideWalk_prev_tour, C.sideWalk_vtx_tour, hU,
      tK_last _ _ _] at e1
    have_e2_2
    have hTop : C.top = C.P.vtx (tK C.m C.topIdx β (0 + 6)) := by
      grind [Chain.top, Chain.topIdx, chain_vertex_eq]
    rw [show (0 + 6) = 6 from rfl] at hTop e2
    rw [← e1, ← hTop, ← e2]
    exact Chazelle.Chain.sideCcw_sub_left (sub_ne_zero.2 (C.sideTour_one_ne_top hP β)) (by
        rcases C.sideGood_sideBeta hP with h' | h' | h'
        all_goals omega) h

/-! ## The box and the slit -/

/-- **The points of the box and slit edges** (and of the slit above the top vertex) are outside
the square of the coordinates of `C.P`, or above all its vertices. -/
theorem walk_box (β : Bool) (_ht0 : 0 ≤ t) (ht1 : t < 1)
    (hp : p ≤ 5 ∨ (p = 2 * C.m + 6 ∧ 0 < t)) :
    C.P.coordBound < |((C.sideWalk β).sidePt p t).1| ∨
      C.P.coordBound < |((C.sideWalk β).sidePt p t).2| ∨
      C.top.2 < ((C.sideWalk β).sidePt p t).2 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := C.sidePt_box β t
  have hr := C.coordBound_lt_radius
  have htr := C.top_snd_lt_radius
  rcases hp with hp | ⟨rfl, ht⟩
  · interval_cases p
    · grind
    · grind
    · grind
    · grind
    · grind
    · right; right; rw [b5]; nlinarith
  · right; right; rw [b6]; nlinarith

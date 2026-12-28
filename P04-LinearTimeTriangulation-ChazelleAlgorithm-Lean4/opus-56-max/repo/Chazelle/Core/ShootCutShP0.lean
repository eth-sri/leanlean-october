module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShMerge

/-!
# WP-G, part 47: the segments of a kind-0 piece

For a kind-0 piece from `x` to `y` (`D = pcD n x.edge y.edge` further edges), the `d`-th
segment runs from `pcU x d` to `pcV y D d` on the walk edge `pcEdge n x.edge d`
(`pc0_geo`, `pc0_seg`), and the last edge is the edge of `y` (`pcEdge_D`).
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Geometry (lerp lerp_fst lerp_snd)

namespace ShootCut

variable {n sE eE d N : ℕ} {x y : WPos}

/-- The start of the `d`-th segment. -/
def pcU (n : ℕ) (x : WPos) (d : ℕ) : WPos := if d = 0 then x else ⟨pcEdge n x.edge d, 0⟩

/-- The end of the `d`-th segment. -/
def pcV (n : ℕ) (x y : WPos) (D d : ℕ) : WPos :=
  if d = D then y else ⟨pcEdge n x.edge (d + 1), 0⟩

theorem pcEdge_D (hs : sE < n) (he : eE < n) : pcEdge n sE (pcD n sE eE) = eE := by
  unfold pcEdge pcD
  rcases Nat.lt_or_ge eE sE with h | h
  · rw [Nat.mod_eq_of_lt (show eE + n - sE < n by omega),
      show sE + (eE + n - sE) = eE + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt he]
  · rw [show eE + n - sE = (eE - sE) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show eE - sE < n by omega), show sE + (eE - sE) = eE by omega,
      Nat.mod_eq_of_lt he]

theorem pcEdge_lt (hn : 0 < n) (d : ℕ) : pcEdge n sE d < n := Nat.mod_lt _ hn

theorem pcEdge_succ (n sE d : ℕ) : pcEdge n sE (d + 1) = (pcEdge n sE d + 1) % n := by
  unfold pcEdge; grind

variable {C : Chain} {Q : Polygon}

/-- **The ends of the `d`-th segment** as points of the walk edge. -/
theorem pc0_pts (hxn : x.edge < 2 * C.m + 7) (hyn : y.edge < 2 * C.m + 7)
    (hd : d ≤ pcD (2 * C.m + 7) x.edge y.edge) :
    C.model.pos Q (pcU (2 * C.m + 7) x d) =
        lerp (C.model.wa (pcEdge (2 * C.m + 7) x.edge d))
          (C.model.wb (pcEdge (2 * C.m + 7) x.edge d)) (pcA (C.model.param Q x) d) ∧
      C.model.pos Q (pcV (2 * C.m + 7) x y (pcD (2 * C.m + 7) x.edge y.edge) d) =
        lerp (C.model.wa (pcEdge (2 * C.m + 7) x.edge d))
          (C.model.wb (pcEdge (2 * C.m + 7) x.edge d))
          (pcB (pcD (2 * C.m + 7) x.edge y.edge) (C.model.param Q y) d) := by
  have hnW := chainModel_n C
  set n := 2 * C.m + 7
  set D := pcD n x.edge y.edge
  constructor
  · unfold pcU pcA
    by_cases h0 : d = 0
    · subst h0
      simp only [↓reduceIte]
      rw [show pcEdge n x.edge 0 = x.edge by unfold pcEdge; rw [Nat.add_zero, Nat.mod_eq_of_lt hxn]]
      rfl
    · simp only [h0, ↓reduceIte]; rfl
  grind [Model.wa, pcEdge_succ, pcEdge_D, Model.wb, Model.pos, pcV, Model.param, pcB]

theorem pc0_ab (hx : C.model.ProperPos Q N x)
    (hy : C.model.ProperPos Q N y) (hxn : x.edge < 2 * C.m + 7)
    (hyn : y.edge < 2 * C.m + 7)
    (hwt : C.model.arcWt (C.model.key Q x) (C.model.key Q y) ≤ 1) (d : ℕ) :
    0 ≤ pcA (C.model.param Q x) d ∧
      pcA (C.model.param Q x) d ≤ pcB (pcD (2 * C.m + 7) x.edge y.edge)
        (C.model.param Q y) d ∧
      pcB (pcD (2 * C.m + 7) x.edge y.edge) (C.model.param Q y) d ≤ 1 := by
  have hx0 := hx.1
  have hx1 := hx.2.1
  have hy0 := hy.1
  have hy1 := hy.2.1
  unfold pcA pcB
  by_cases h0 : d = 0 <;> by_cases hD : d = pcD (2 * C.m + 7) x.edge y.edge
  · -- one edge
    rw [ite_eq_left h0, ite_eq_left hD]
    exact ⟨hx0, (piece0_nowrap hx hy (by
        have := pcEdge_D hxn hyn
        rw [← hD, h0] at this
        unfold pcEdge at this; rw [Nat.add_zero, Nat.mod_eq_of_lt hxn] at this; omega) hxn hwt).le, hy1.le⟩
  all_goals grind


/-- The segments `0 … d' - 1` of a kind-0 piece. -/
def segSet (C : Chain) (Q : Polygon) (x y : WPos) (d' : ℕ) : Set Point :=
  ⋃ d ∈ List.range d', seg (C.model.pos Q (pcU (2 * C.m + 7) x d))
    (C.model.pos Q (pcV (2 * C.m + 7) x y (pcD (2 * C.m + 7) x.edge y.edge) d))

theorem segSet_zero (x y : WPos) : segSet C Q x y 0 = ∅ := by
  unfold segSet; simp

theorem segSet_succ (x y : WPos) (d : ℕ) : segSet C Q x y (d + 1) = segSet C Q x y d ∪
    seg (C.model.pos Q (pcU (2 * C.m + 7) x d))
      (C.model.pos Q (pcV (2 * C.m + 7) x y (pcD (2 * C.m + 7) x.edge y.edge) d)) := by
  unfold segSet
  rw [List.range_succ]
  ext p; simp [or_comm]

set_option hygiene false

local macro "rintro_d_2" : tactic => `(tactic| (
    rintro ⟨d, hd, hp⟩
    refine ⟨d, hd, ?_⟩
    obtain ⟨hU, hV⟩ := auto pc0_pts (Q := Q) hxn hyn (d := d)))

/-- **The segments of a kind-0 piece cover it.** -/
theorem segSet_full (hx : C.model.ProperPos Q N x)
    (hy : C.model.ProperPos Q N y) (hxn : x.edge < 2 * C.m + 7)
    (hyn : y.edge < 2 * C.m + 7)
    (hwt : C.model.arcWt (C.model.key Q x) (C.model.key Q y) ≤ 1) :
    segSet C Q x y (pcD (2 * C.m + 7) x.edge y.edge + 1) =
      C.model.arcSet (C.model.key Q x) (C.model.key Q y) := by
  rw [auto piece0_union]
  unfold segSet pcSet
  ext p
  simp only [mem_iUnion, List.mem_range, exists_prop]
  constructor
  · rintro_d_2
    obtain_a0_3
    rw [chainModel_n C, auto subSeg_eq_seg, ← hU, ← hV]; omega
  · rintro_d_2
    obtain_a0_3
    rw [chainModel_n C, auto subSeg_eq_seg, ← hU, ← hV] at hp; omega

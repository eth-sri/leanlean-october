module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoConv

/-!
# The sweep RAM (WP-D), answers: the classes of walk positions

Walk positions of a chain model that the answers convert to the model of `C` (`PosClass`): a
vertical side of the box, a tour edge, or the start of the up-slit edge (the top).  Points on the
query ray (strictly inside the height band of the box) of the chain or of the box are of this
class (`posClass_of`), and so are the query positions (`query_abs`: a query point lies strictly
inside the height band — the bottom corners of the box have no horizontal direction in their left
sector).  Their points are points of the chain or of a vertical side of the box (`posClass_pt`).
-/

namespace Chazelle.Core.SweepIo

open WalkEmbed
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc sideLeftOf sideCcw sideCross)

@[expose] public section

variable {C : Chain} {Q : Polygon} {x : WPos} {σ : ℝ}

theorem absy_lt (C : Chain) {p : Point} (hp : p ∈ C.set) : |p.2| < C.radius :=
  lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set hp).2 C.coordBound_lt_radius

/-- **The positions converted to the model of `C`.** -/
def PosClass (C : Chain) (Q : Polygon) (x : WPos) : Prop :=
  (x.edge = 1 ∨ x.edge = 3) ∨ (6 ≤ x.edge ∧ x.edge < 2 * C.m + 6) ∨
    (x.edge = 2 * C.m + 6 ∧ C.model.param Q x = 0)

theorem pos_eq_sidePt' (C : Chain) (Q : Polygon) (x : WPos) :
    C.model.pos Q x = C.model.W.sidePt x.edge (C.model.param Q x) := rfl

set_option hygiene false

local macro "rcases_edge" : tactic => `(tactic| (
    rcases (show x.edge = 0 ∨ x.edge = 1 ∨ x.edge = 2 ∨ x.edge = 3 ∨ x.edge = 4 ∨ x.edge = 5 by
      omega) with h | h | h | h | h | h))

local macro "rcases_edge_2" : tactic => `(tactic| (
    rcases (show x.edge < 6 ∨ (6 ≤ x.edge ∧ x.edge < 2 * C.m + 6) ∨ x.edge = 2 * C.m + 6 by
      omega) with hlt | hmid | hend))

/-- **Points of the chain or of the box on a ray strictly inside the height band** have positions
of the class. -/
theorem posClass_of (he : x.edge < C.model.W.n)
    (h0 : 0 ≤ C.model.param Q x) (h1 : C.model.param Q x < 1)
    (hy : |(C.model.pos Q x).2| < C.radius)
    (hc : (C.model.pos Q x).2 ≤ C.top.2 ∨ |(C.model.pos Q x).1| = C.radius) :
    PosClass C Q x := by
  have hn := cm_n C
  have hR := C.radius_pos
  have htR := C.top_snd_lt_radius
  have htx := C.abs_top_fst_lt_radius
  set t := C.model.param Q x with ht
  rw [pos_eq_sidePt' C Q x, ← ht] at hy hc
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := C.sidePt_box C.sideBeta t
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl] at hy hc
  unfold PosClass
  rcases_edge_2
  · rcases_edge
    · grind
    · omega
    · grind
    · omega
    · grind
    · exfalso
      rw [h, b5] at hy hc; simp only at hy hc
      rcases hc with hc | hc
      · nlinarith
      grind
  · omega
  · refine Or.inr (Or.inr ⟨hend, ?_⟩)
    rw [hend, b6] at hc; simp only at hc
    rcases hc with hc | hc
    · rcases h0.lt_or_eq with h0 | h0
      · nlinarith
      grind
    grind

/-- **The points of the class** are points of the chain or of a vertical side of the box. -/
theorem posClass_pt (hx : PosClass C Q x)
    (h0 : 0 ≤ C.model.param Q x) (h1 : C.model.param Q x < 1)
    (hy : |(C.model.pos Q x).2| < C.radius) :
    C.model.pos Q x ∈ C.set ∨
      (|(C.model.pos Q x).1| = C.radius ∧ |(C.model.pos Q x).2| < C.radius) := by
  have hR := C.radius_pos
  set t := C.model.param Q x with ht
  rw [pos_eq_sidePt' C Q x, ← ht] at hy ⊢
  obtain ⟨b0⟩ := C.sidePt_box C.sideBeta t
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl] at hy ⊢
  rcases hx with (h | h) | ⟨h6⟩ | ⟨hend, hz⟩
  · grind
  · grind
  · left
    have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := x.edge - 6)
    grind
  · left
    rw [hend, ht, hz]
    exact C.sideWalk_tour_pt_mem C.sideBeta le_rfl (fun _ => rfl) le_rfl
      one_pos

/-- **The bottom corners of the box have no horizontal direction in their left sector.** -/
theorem not_sideLeft_bottom (C : Chain) (_hσ : σ = 1 ∨ σ = -1) {p : ℕ}
    (hp : p = 2 ∨ p = 3) :
    ¬ sideLeft C.model.W p 0 (rayPt (C.model.W.sidePt p 0) σ 1) := by
  have hR := C.radius_pos
  have hn := cm_n C
  have_hW_4
  unfold sideLeft sideLeftOf Polygon.sidePrev Polygon.sideNext sideCcw
  rw [hW, Chazelle.Chain.sidePt_zero, ite_eq_left rfl]
  rw [hW] at hn
  rcases hp with rfl | rfl
  · rw [show (2 + (C.sideWalk C.sideBeta).n - 1) % (C.sideWalk C.sideBeta).n = 1 by
        rwd [hn, show 2 + (2 * C.m + 7) - 1 = 1 + (2 * C.m + 7) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt],
      show (2 + 1) % (C.sideWalk C.sideBeta).n = 3 by exact auto Nat.mod_eq_of_lt,
      C.sideWalk_vtx_one, C.sideWalk_vtx_two, C.sideWalk_vtx_three]
    simp only [sideCross, Chazelle.Chain.sideDot, rayPt, Prod.fst_sub, Prod.snd_sub]
    intro h
    rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith
  · rw [show (3 + (C.sideWalk C.sideBeta).n - 1) % (C.sideWalk C.sideBeta).n = 2 by
        rwd [hn, show 3 + (2 * C.m + 7) - 1 = 2 + (2 * C.m + 7) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt],
      show (3 + 1) % (C.sideWalk C.sideBeta).n = 4 by exact auto Nat.mod_eq_of_lt,
      C.sideWalk_vtx_two, C.sideWalk_vtx_three, C.sideWalk_vtx_four]
    simp only [sideCross, Chazelle.Chain.sideDot, rayPt, Prod.fst_sub, Prod.snd_sub]
    intro h
    rcases h with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith

/-- **A query point lies strictly inside the height band of the box.** -/
theorem query_abs (he : x.edge < C.model.W.n)
    (h0 : 0 ≤ C.model.param Q x) (h1 : C.model.param Q x < 1)
    (htop : (C.model.pos Q x).2 ≤ C.top.2) (hσ : σ = 1 ∨ σ = -1)
    (hsec : sideLeft C.model.W x.edge (C.model.param Q x)
      (rayPt (C.model.pos Q x) σ 1)) :
    |(C.model.pos Q x).2| < C.radius := by
  have hn := cm_n C
  have hR := C.radius_pos
  have htR := C.top_snd_lt_radius
  have htl := (abs_lt.1 (absy_lt C C.top_mem_set)).1
  set t := C.model.param Q x with ht
  rw [pos_eq_sidePt' C Q x, ← ht] at htop hsec ⊢
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := C.sidePt_box C.sideBeta t
  have_hW_4
  rcases_edge_2
  · rcases_edge
    · grind
    · rw [hW, h, b1]; simp only
      rw [hW, h, b1] at htop; rw [abs_lt]; constructor <;> nlinarith
    · exfalso
      have ht0 : t = 0 := by
        rcases h0.lt_or_eq with h0 | h0
        · exfalso
          apply Sweep.not_sideLeft_horizontal h0 h1 (W := C.model.W) (p := 2) _ σ
          · grind
          · rw [hW, C.sideWalk_vtx_two, show (2 + 1) % (C.sideWalk C.sideBeta).n = 3 by
              rw [C.sideWalk_n]; exact auto Nat.mod_eq_of_lt, C.sideWalk_vtx_three]
        grind
      grind [not_sideLeft_bottom]
    · rcases h0.lt_or_eq with h0' | h0'
      · rw [hW, h, b3]; simp only
        rw [abs_lt]; constructor <;> nlinarith
      grind [not_sideLeft_bottom]
    · grind
    · rw [hW, h, b5] at htop; nlinarith
  · have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := x.edge - 6)
    grind [absy_lt]
  · rw [hW, hend, b6] at htop ⊢; simp only at htop ⊢
    have ht0 : t = 0 := by nlinarith
    grind

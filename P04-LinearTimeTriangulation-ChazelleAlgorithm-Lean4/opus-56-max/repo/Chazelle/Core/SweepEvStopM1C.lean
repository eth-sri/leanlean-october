module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopTasks3
public import Chazelle.Core.SweepEvStopBrute2
public import Chazelle.Core.SweepIoCand1G

/-!
# The sweep (WP-D), stage 2: the candidate of `C₁` of a stop origin, mathematics

* `m1c_wall`: a wall code (`kind = 1`): the origin's position `(oPE, oPH)` of the walk of `C₂` is
  on a vertical side of the box; in the walk of `C₁` the same position (box twin) is the origin,
  with the ray in its left sector;
* `m1c_noarr`: without an arrival position in the walk of `C₁`, the direction is not free for `C₁`
  (shared code).
-/

namespace Chazelle.Core.SweepEv

open Set SweepIo SweepPrim WalkEmbed Sweep SweepStop
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {J : Merge.Junction} {P : Polygon} {N : NF}

/-- **A wall code** in the walk of `C₁`: the box twin of the origin's position. -/
theorem m1c_wall (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N) {k b e h : ℕ}
    (hok : StOK P J N 1 k b) (hpos : OrgPos P J N 1 k b e h) :
    (e = 1 ∨ e = 3) ∧ e < J.left.model.W.n ∧
      J.left.model.ProperPos P.sheared P.n ⟨e, h⟩ ∧
      J.left.model.pos P.sheared ⟨e, h⟩ = J.stOrig P.sheared N 1 k b ∧
      |(J.stOrig P.sheared N 1 k b).2| < J.left.radius ∧
      |(J.stOrig P.sheared N 1 k b).1| = J.left.radius ∧
      sideLeft J.left.model.W e (J.left.model.param P.sheared ⟨e, h⟩)
        (rayPt (J.stOrig P.sheared N 1 k b) (dirOf b) 1) := by
  have hok' := hok
  obtain ⟨-, hb, hw, -⟩ := hok
  obtain ⟨hk, hlt⟩ := hw rfl
  obtain ⟨he, hpp, hcl, hz, -, hend⟩ := hpos
  have he6 : e < 6 := by grind
  have hbox : e = 1 ∨ e = 3 := by
    grind [PosClass]
  obtain ⟨-, -, hy, -, hx1⟩ := auto stOrig_facts
  obtain ⟨ha, hbw, hpar, hposT⟩ :=
    boxTwin_pos (C₁ := J.right) (C₂ := J.left) rfl hbox P.sheared h
  have hR := J.whole.radius_pos
  -- the ray in the left sector in the walk of `C₂`
  have hA := endPos_attach hN hk (1 - b)
  rw [← hend rfl] at hA
  obtain ⟨y, a', b', hab, hset, hl, hr, -⟩ := rec_ends hN hk
  have hpt : J.right.model.W.sidePt e (J.right.model.param P.sheared ⟨e, h⟩) =
      J.right.model.pos P.sheared ⟨e, h⟩ := rfl
  have hsl₂ := SweepStop.sideLeft_of_attach hA (SweepStop.dirOf_cases' b) (ε := b' - a') (by linarith) (by
      intro s hs0 hs1
      rw [hpt, hend rfl, hset]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
      · rw [show endPos N k (1 - 0) = (N.chord k).rpos by unfold endPos; simp, hr, dirOf_zero]
        grind [Visibility.hseg]
      · rw [show endPos N k (1 - 1) = (N.chord k).lpos by unfold endPos; simp, hl, dirOf_one]
        grind [Visibility.hseg])
  rw [hpt, hz] at hsl₂
  -- the parameter is positive
  refine ⟨hbox, by rw [cm_n]; omega,
    by grind [Core.Model.ProperPos], by grind, hy, hx1 rfl, ?_⟩
  rw [← hpar]
  exact (Cand1.sideLeft_congr (by
      intro h0
      have e0 : J.right.model.pos P.sheared ⟨e, h⟩ = J.right.model.wa e := by
        grind [Model.pos]
      rw [hz] at e0
      rw [e0] at hy
      unfold Model.wa at hy
      rw [show J.right.model.W = J.right.sideWalk J.right.sideBeta from rfl] at hy
      rcases hbox with h' | h' <;> rw [h'] at hy
      · rw [J.right.sideWalk_vtx_one] at hy; grind [Merge.Junction.right, Merge.Junction.whole, Chain.radius]
      · rw [J.right.sideWalk_vtx_three] at hy; grind [Merge.Junction.right, Merge.Junction.whole, Chain.radius]) ha hbw _).1 hsl₂

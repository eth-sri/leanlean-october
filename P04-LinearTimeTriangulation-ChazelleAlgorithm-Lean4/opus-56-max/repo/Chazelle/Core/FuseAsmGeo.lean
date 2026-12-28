module

public import Chazelle.Auto
public import Chazelle.Core.FuseAsmPt
public import Chazelle.Core.SweepQueryL
public import Chazelle.Core.SweepPrimCapRam

/-!
# WP-F fusion assembly, part 9: where the point queries are

* The shared vertex is the walk vertex `6 + tpos C₁ m₁` of `C₁` and `6 + tpos C₂ 0` of `C₂`; the
  next walk vertices are its neighbours `u` (on `C₁`) and `w` (on `C₂`) (`left_next`,
  `right_next`).
* The cap origin is the point of the walk edge leaving the shared vertex towards the far arm, at
  the height code of the nearer neighbour (`capPos_left`, `capPos_right`).
-/

namespace Chazelle.Core.FuseAsm

@[expose] public section

open WalkEmbed
open Chazelle.Chain (sideE)

variable {m e h : ℕ}

variable (J : Merge.Junction)

theorem sideE_succ_m (hm : 1 ≤ m) : sideE m ((m + 1) % (2 * m)) = m - 1 := by
  unfold sideE
  rcases Nat.lt_or_ge (m + 1) (2 * m) with h | h
  · rw [Nat.mod_eq_of_lt h, auto ite_eq_right]; omega
  grind

/-- The walk vertex after the shared vertex in the walk of `C₁` is `u`. -/
theorem left_next : J.left.model.W.vtx (6 + J.left.tpos J.m₁ + 1) = J.sharedU := by
  have hn := cm_n J.left
  have hτ := tpos_lt J.left J.m₁
  have := auto walk_tour J.left J.m₁ 1
  rwd [Nat.mod_eq_of_lt] at this
  rw [this]
  unfold Chain.tourV
  simp only [Merge.Junction.left_m]
  rw [sideE_succ_m J.one_le_m₁]
  rfl

/-- The walk vertex after the shared vertex in the walk of `C₂` is `w`. -/
theorem right_next : J.right.model.W.vtx (6 + J.right.tpos 0 + 1) = J.sharedW := by
  have hn := cm_n J.right
  have hτ := tpos_lt J.right 0
  have := auto walk_tour J.right 0 1
  rwd [Nat.mod_eq_of_lt] at this
  rw [this]
  unfold Chain.tourV
  simp only [Merge.Junction.right_m, zero_add]
  rw [Nat.mod_eq_of_lt (by have := J.one_le_m₂; omega), show sideE J.m₂ 1 = 1 by unfold sideE; rw [ite_eq_left J.one_le_m₂]]
  unfold Merge.Junction.sharedW
  rw [Merge.Junction.whole_vertex_add]

/-- The point of a walk position on the edge from `a` to `b` at the height of `h`. -/
theorem pos_edge {M : Model} {Q : Polygon} {a b : Point} (ha : M.W.vtx e = a)
    (hb : M.W.vtx ((e + 1) % M.W.n) = b) (hne : a.2 ≠ b.2) :
    M.pos Q ⟨e, h + 1⟩ = Geometry.lerp a b (((Q.vtx h).2 - a.2) / (b.2 - a.2)) := by
  grind [Model.wa, Model.wb, Model.pos, Model.param]

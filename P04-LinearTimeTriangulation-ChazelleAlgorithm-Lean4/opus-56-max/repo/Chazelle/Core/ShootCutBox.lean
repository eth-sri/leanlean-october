module

public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutPos

/-!
# WP-G, part 26: keys and parameters on one walk edge

* `param_pos_iff`: the parameter of a proper position `⟨p, j + 1⟩` is positive iff the edge is
  not horizontal and the height of `Q.vtx j` differs from the one of the start of the edge
  (the test `posP`);
* `key_lt_iff`: two positions of one edge with height codes `≥ 1` are in key order iff the edge
  is not horizontal and their heights are in the order of the edge (the test `keyLess`);
* the box block of a chain model: all walk heights lie in `[-R, R]` (`walk_y_bounds`), the box
  edges `0, 2, 4` are horizontal (`box_horizontal`), and an inner position on the box edges
  `1, 3, 5` has a positive parameter (`box_param_pos`).
-/

namespace Chazelle.Core

@[expose] public section

namespace ShootCut

variable {n p j h₁ h₂ q : ℕ}

section
variable (M : Model)

theorem param_succ (Q : Polygon) (p j : ℕ) :
    M.param Q ⟨p, j + 1⟩ = if (M.wa p).2 = (M.wb p).2 then 0
      else ((Q.vtx j).2 - (M.wa p).2) / ((M.wb p).2 - (M.wa p).2) := rfl

/-- **A positive parameter** (`posP`). -/
theorem param_pos_iff (Q : Polygon) (hx : M.ProperPos Q n ⟨p, j + 1⟩) :
    0 < M.param Q ⟨p, j + 1⟩ ↔ ((M.wa p).2 ≠ (M.wb p).2 ∧ (M.W.vtx p).2 ≠ (Q.vtx j).2) := by
  have h0 := hx.1
  grind [Model.wa, Model.param]

/-- **Two positions of one edge in key order** (`keyLess`). -/
theorem key_lt_iff (Q : Polygon) (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) :
    M.key Q ⟨p, h₁⟩ < M.key Q ⟨p, h₂⟩ ↔ ((M.wa p).2 ≠ (M.wb p).2 ∧
      NFLoc.dirOf (Q.vtx (h₁ - 1)).2 (Q.vtx (h₂ - 1)).2 = NFLoc.dirOf (M.wa p).2 (M.wb p).2) := by
  obtain ⟨a, rfl⟩ : ∃ a, h₁ = a + 1 := ⟨h₁ - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, h₂ = b + 1 := ⟨h₂ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold Model.key
  simp only [param_succ]
  set A := (M.wa p).2
  set B := (M.wb p).2
  set y₁ := (Q.vtx a).2
  set y₂ := (Q.vtx b).2
  by_cases hh : A = B
  · grind
  · rw [ite_eq_right hh, ite_eq_right hh]
    unfold NFLoc.dirOf
    rcases lt_or_gt_of_ne hh with hAB | hAB
    · rw [ite_eq_left hAB, add_lt_add_iff_left, div_lt_div_iff_of_pos_right (by linarith)]
      grind
    · rw [ite_eq_right (not_lt.2 hAB.le), ite_eq_left hAB, add_lt_add_iff_left,
        div_lt_div_right_of_neg (by linarith)]
      grind

end

variable (C : Chain) (Q : Polygon)

theorem walk_vtx_box (hq : q ≤ 5) :
    (C.model.W.vtx q).2 = C.radius ∨ (C.model.W.vtx q).2 = -C.radius := by
  show ((C.sideWalk C.sideBeta).vtx q).2 = C.radius ∨ ((C.sideWalk C.sideBeta).vtx q).2 = -C.radius
  interval_cases q
  · left; rfl
  · left; rw [C.sideWalk_vtx_one]
  · right; rw [C.sideWalk_vtx_two]
  · right; rw [C.sideWalk_vtx_three]
  · left; rw [C.sideWalk_vtx_four]
  · left; rfl

/-- **All walk heights lie in `[-R, R]`.** -/
theorem walk_y_bounds (hq : q < 2 * C.m + 7) :
    -C.radius ≤ (C.model.W.vtx q).2 ∧ (C.model.W.vtx q).2 ≤ C.radius := by
  have hR := C.radius_pos
  rcases (show q ≤ 5 ∨ 6 ≤ q by omega) with h | h
  · grind [walk_vtx_box]
  · obtain_i_2
    show -C.radius ≤ ((C.sideWalk C.sideBeta).vtx (i + 6)).2 ∧
      ((C.sideWalk C.sideBeta).vtx (i + 6)).2 ≤ C.radius
    rwd [C.sideWalk_vtx_tour]
    have := abs_lt.1 (C.set_subset_box (C.vertex_mem_set (C.sideIdx_le C.sideBeta i))).2
    grind [Chain.sideTour]

/-- The box edges `0, 2, 4` are horizontal. -/
theorem box_horizontal (hp : p = 0 ∨ p = 2 ∨ p = 4) :
    (C.model.wa p).2 = (C.model.wb p).2 := by
  unfold Model.wa Model.wb
  rw [chainModel_n C]
  show ((C.sideWalk C.sideBeta).vtx p).2 = ((C.sideWalk C.sideBeta).vtx ((p + 1) % (2 * C.m + 7))).2
  rcases hp with rfl | rfl | rfl
  · rfl
  · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_two, C.sideWalk_vtx_three]
  · rfl

/-- **An inner position on the box edges `1, 3, 5`** has a positive parameter. -/
theorem box_param_pos (hp : p = 1 ∨ p = 3 ∨ p = 5)
    (hx : C.model.ProperPos Q n ⟨p, j + 1⟩)
    (hin : C.model.InnerPt (C.model.pos Q ⟨p, j + 1⟩)) :
    0 < C.model.param Q ⟨p, j + 1⟩ := by
  have hR := C.radius_pos
  have hnh : (C.model.wa p).2 ≠ (C.model.wb p).2 := by
    rw [show C.model.wa p = (C.sideWalk C.sideBeta).vtx p from rfl, show C.model.wb p = (C.sideWalk C.sideBeta).vtx (p + 1) by
        unfold Model.wb; rwd [chainModel_n C, Nat.mod_eq_of_lt]; rfl]
    rcases hp with rfl | rfl | rfl
    · rw [C.sideWalk_vtx_one, C.sideWalk_vtx_two]; grind
    · rw [C.sideWalk_vtx_three, C.sideWalk_vtx_four]; grind
    · rwd [C.sideWalk_vtx_five, show (5 + 1) = 0 + 6 from rfl,
        C.sideWalk_vtx_tour, C.sideTour_zero]
      have := C.top_snd_lt_radius
      grind [Chain.slitTop]
  -- the point of the position is at the height of `Q.vtx j`
  obtain ⟨⟨q, q', hq, hq', hlo, hhi⟩, -⟩ := hin
  rw [show (C.model.pos Q ⟨p, j + 1⟩).2 = (Q.vtx j).2 by
      grind [Model.pos, Model.param]] at hlo hhi
  rw [chainModel_n C] at hq hq'
  have b1 := walk_y_bounds C hq
  have b2 := walk_y_bounds C hq'
  refine (param_pos_iff _ Q hx).2 ⟨hnh, ?_⟩
  show ((C.sideWalk C.sideBeta).vtx p).2 ≠ (Q.vtx j).2
  rcases hp with rfl | rfl | rfl
  · rw [C.sideWalk_vtx_one]; grind
  · rw [C.sideWalk_vtx_three]; grind
  · rw [C.sideWalk_vtx_five, Chazelle.Chain.slitTop_snd]; grind

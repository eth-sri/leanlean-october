module

public import Chazelle.Core.ShootCutPiece

/-!
# WP-G, part 3: the weights of the kind-0 pieces of the arc-cutter

A kind-0 piece must weigh at most `1` (`CutterOK`).  The cutter emits the following kind-0
pieces (walk positions `x`, `y` of the walk proper, `n = 2m + 7` walk edges of `chainModel C`):

* a piece inside one walk edge (`wt_within`: the rest of the edge of the start, the part of the
  edge of the end, a single edge, or a whole subarc inside one edge);
* a piece through the **uncounted block** `U` (walk edges `2m + 6, 0, …, 5`: up the slit, the box,
  down the slit): from a position of `U` to the walk vertex `6` (`wt_U_to_six`, weight `0`),
  from the walk vertex `2m + 5` to a position of `U` (`wt_last_to_U`, weight `≤ 1`: the edge
  `2m + 5` is counted), or between two positions of `U` in walk order (`wt_U_U`, weight `0`).
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideE sideInArc)

namespace ShootCut

variable {e n : ℕ} {x y : WPos}

/-- **A piece within one walk edge** weighs at most `1`. -/
theorem wt_within (M : Model) {a b : ℝ} (hab : a < b) (ha : e ≤ a)
    (hb : b ≤ e + 1) : M.arcWt a b ≤ 1 :=
  WalkEmbed.arcWt_le_one_of_within M hab ha hb

/-- The key of a position of the walk proper lies in `[edge, edge + 1)`. -/
theorem key_bounds {M : Model} {Q : Polygon} (hx : M.ProperPos Q n x) :
    x.edge ≤ M.key Q x ∧ M.key Q x < x.edge + 1 := by
  unfold Model.key
  exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩

section
variable (M : Model) (Q : Polygon)

/-- **From a position to the end of its edge** (a walk vertex). -/
theorem wt_to_next (hx : M.ProperPos Q n x) :
    M.arcWt (M.key Q x) ((x.edge + 1 : ℕ)) ≤ 1 := by
  grind [wt_within, key_bounds]

/-- **From the start vertex of an edge to a position strictly inside it.** -/
theorem wt_from_start (hy : M.ProperPos Q n y)
    (hpos : 0 < M.param Q y) : M.arcWt y.edge (M.key Q y) ≤ 1 := by
  grind [wt_within, key_bounds, Model.key]

/-- **Two positions of one edge, in order.** -/
theorem wt_same (hx : M.ProperPos Q n x)
    (hy : M.ProperPos Q n y) (he : x.edge = y.edge) (hlt : M.key Q x < M.key Q y) :
    M.arcWt (M.key Q x) (M.key Q y) ≤ 1 := by
  grind [wt_within, key_bounds]

end

/-! ## The uncounted block -/

variable (C : Chain)

/-- The walk edge `p` lies in the uncounted block `U` (`2m + 6` or `0 … 5`). -/
def InU (p : ℕ) : Prop := p ≤ 5 ∨ p = 2 * C.m + 6

/-- The weight of a chain model in closed form, for positions of the walk proper. -/
theorem arcWt_chain (Q : Polygon) (hx : C.model.ProperPos Q n x)
    (hy : C.model.ProperPos Q n y) :
    C.model.arcWt (C.model.key Q x) (C.model.key Q y) =
      arcWtNat 6 (2 * C.m + 6) x.edge (C.model.param Q x) y.edge
        (C.model.param Q y) :=
  C.model.arcWt_key (fun p hp => chainModel_counted_iff C p hp)
    (by rw [chainModel_n]; omega) Q ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩

theorem keyCeil_le (e : ℕ) (f : ℝ) : keyCeil e f ≤ e + 1 := by
  grind [keyCeil]

theorem le_keyCeil (e : ℕ) (f : ℝ) : e ≤ keyCeil e f := by
  grind [keyCeil]

/-- The vertex position `⟨p, 0⟩` is proper. -/
theorem proper_vtx (M : Model) (Q : Polygon) (n p : ℕ) : M.ProperPos Q n ⟨p, 0⟩ :=
  ⟨le_rfl, by simp, Nat.zero_le _⟩

section
variable (Q : Polygon)

/-- **From a position of `U` to the walk vertex `6`**: weight `0`. -/
theorem wt_U_to_six (hx : C.model.ProperPos Q n x)
    (hU : InU C x.edge) :
    C.model.arcWt (C.model.key Q x) (6 : ℕ) = 0 := by
  rw [show ((6 : ℕ)) = C.model.key Q ⟨6, 0⟩ by simp, arcWt_chain C Q hx (proper_vtx _ Q n 6)]
  unfold arcWtNat
  rw [show keyCeil 6 (C.model.param Q ⟨6, 0⟩) = 6 by
      grind [keyCeil, Model.param]]
  split_ifs with h
  · omega
  · rcases hU with hU | hU
    · exfalso
      apply h
      have : (x.edge : ℝ) + 1 ≤ 6 := by exact_mod_cast (by omega : x.edge + 1 ≤ 6)
      simp only [param_hgt0, add_zero]
      push_cast
      linarith [hx.2.1]
    omega

/-- **From the walk vertex `2m + 5` to a position of `U`**: weight at most `1`. -/
theorem wt_last_to_U (hy : C.model.ProperPos Q n y)
    (hU : InU C y.edge) :
    C.model.arcWt ((2 * C.m + 5 : ℕ)) (C.model.key Q y) ≤ 1 := by
  rw [show ((2 * C.m + 5 : ℕ)) = C.model.key Q ⟨2 * C.m + 5, 0⟩ by simp, arcWt_chain C Q (proper_vtx _ Q n _) hy]
  have hc' := keyCeil_le y.edge (C.model.param Q y)
  unfold arcWtNat
  dsimp only
  split_ifs with h
  · omega
  · rcases hU with hU | hU
    · omega
    · exfalso
      apply h
      simp only [param_hgt0, add_zero]
      rw [hU]
      push_cast
      linarith [hy.1]

/-- The order of the uncounted block: `2m + 6` first, then `0, …, 5`. -/
def uIdx (p : ℕ) : ℕ := if p = 2 * C.m + 6 then 0 else p + 1

/-- **Two positions of `U` in walk order** (on different edges, the second later in `U`):
weight `0`. -/
theorem wt_U_U (hx : C.model.ProperPos Q n x)
    (hy : C.model.ProperPos Q n y) (hxU : InU C x.edge) (hyU : InU C y.edge)
    (hlt : uIdx C x.edge < uIdx C y.edge) :
    C.model.arcWt (C.model.key Q x) (C.model.key Q y) = 0 := by
  rw [arcWt_chain C Q hx hy]
  have hc := le_keyCeil y.edge (C.model.param Q y)
  have hc' := keyCeil_le y.edge (C.model.param Q y)
  have hm := C.one_le
  have hx1 := hx.2.1
  have hy0 := hy.1
  unfold uIdx at hlt
  unfold arcWtNat
  rcases hxU with hxU | hxU <;> rcases hyU with hyU | hyU
  · rw [ite_eq_right (by omega : x.edge ≠ 2 * C.m + 6), ite_eq_right (by omega : y.edge ≠ 2 * C.m + 6)] at hlt
    have : (x.edge : ℝ) + 1 ≤ y.edge := by exact_mod_cast (by omega : x.edge + 1 ≤ y.edge)
    grind
  all_goals grind

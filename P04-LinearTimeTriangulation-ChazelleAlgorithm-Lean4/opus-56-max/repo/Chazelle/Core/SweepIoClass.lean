module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoRec

/-!
# The sweep RAM (WP-D), answers: walk positions of the shared vertex and of the top

The walk positions of a chain vertex `k` are the tour vertices `6 + i` with `sideIdx i = k`
(`vtx_pos_iff`).  For an end vertex of the chain (`k = 0`, the shared vertex of `C₂`, or `k = m`,
the shared vertex of `C₁`) these are `6 + tpos C k` and, when `tpos C k = 0`, also `2m + 6`
(`endIdx`); for the top vertex `T` they are `0`, `2m` and `midT` (`topIdx_iff`).  With a
normalised height code (`0` iff the parameter is `0`) these are index tests on the RAM.
-/

namespace Chazelle.Core.SweepIo

open WalkEmbed
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc sideE)

@[expose] public section

variable {k p a n i : ℕ} {x : WPos}

/-- **The walk positions of a chain vertex.** -/
theorem vtx_pos_iff (C : Chain) (hP : C.P.Simple) (hk : k ≤ C.m)
    (hp : p < C.model.W.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    C.model.W.sidePt p t = C.vertex k ↔
      t = 0 ∧ ∃ i, i ≤ 2 * C.m ∧ p = i + 6 ∧ C.sideIdx C.sideBeta i = k := by
  constructor
  · exact SweepPrim.vertex_positions C hP hk hp ht0 ht1
  · rintro ⟨rfl, i, hi, rfl, hidx⟩
    rw [Chazelle.Chain.sidePt_zero]
    show_sideWalk
    rw [C.sideWalk_vtx_tour _ hi]
    grind [Chain.sideTour]

/-- A residue of a number below `3 n`. -/
theorem mod_three (_hn : 0 < n) (ha : a < 3 * n) :
    a % n = if a < n then a else if a < 2 * n then a - n else a - 2 * n := by
  split_ifs with h1 h2
  · exact Nat.mod_eq_of_lt h1
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
  · rw [auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt]
    omega

/-- **The tour positions of an end vertex.** -/
theorem endIdx (C : Chain) (hk : k = 0 ∨ k = C.m) (hi : i ≤ 2 * C.m) :
    C.sideIdx C.sideBeta i = k ↔ i = C.tpos k ∨ (i = 2 * C.m ∧ C.tpos k = 0) := by
  have hS := C.sideS_lt C.sideBeta
  have hm := C.one_le
  rw [Chain.sideIdx_eq]
  unfold Chain.tpos bS sideE
  set S := C.sideS C.sideBeta
  rwd [mod_three,
    mod_three]
  grind

/-- The middle visit of the top in the tour. -/
noncomputable def midT (C : Chain) : ℕ :=
  if C.sideBeta then 2 * C.m - 2 * C.topIdx else if C.topIdx < C.m then 2 * C.topIdx else 0

/-- **The tour positions of the top vertex.** -/
theorem topIdx_iff (C : Chain) (hi : i ≤ 2 * C.m) :
    C.sideIdx C.sideBeta i = C.topIdx ↔ i = 0 ∨ i = 2 * C.m ∨ i = midT C := by
  have hT := C.topIdx_le
  have hm := C.one_le
  rw [Chain.sideIdx_eq]
  unfold midT sideE Chain.sideS
  cases hβ : C.sideBeta
  · simp only [Bool.false_eq_true, ite_false]
    rwd [mod_three]
    grind
  · simp only [ite_true]
    rwd [mod_three]
    grind

/-! ## Positions -/

/-- The normalised height code is `0` iff the parameter is `0` (proper positions). -/
theorem nhgt_eq_zero_iff (M : Model) (Q : Polygon) (u : WPos) :
    nhgt M Q u = 0 ↔ M.param Q u = 0 := by
  grind [nhgt, Model.param, Core.Model.normOf]

section
variable (C : Chain) (hP : C.P.Simple)
include hP

/-- **A position is at an end vertex** (`k = 0` or `k = m`) iff its parameter is `0` and its edge
is `6 + tpos C k`, or `2m + 6` when `tpos C k = 0`. -/
theorem atEnd_iff (hk : k = 0 ∨ k = C.m) (Q : Polygon)
 (hx : x.edge < C.model.W.n) (h0 : 0 ≤ C.model.param Q x)
    (h1 : C.model.param Q x < 1) :
    C.model.pos Q x = C.vertex k ↔ C.model.param Q x = 0 ∧
      (x.edge = 6 + C.tpos k ∨ (x.edge = 2 * C.m + 6 ∧ C.tpos k = 0)) := by
  rwd [pos_eq_sidePt' C Q x, vtx_pos_iff]
  constructor
  · grind [endIdx]
  · rintro ⟨ht, h | ⟨h⟩⟩
    · have hτ := tpos_lt C k
      refine ⟨ht, C.tpos k, by omega, by omega, (endIdx C hk (by omega)).2 (Or.inl rfl)⟩
    · refine ⟨ht, 2 * C.m, le_rfl, by omega, auto (endIdx C hk le_rfl).2⟩

/-- **A position is at the top** iff its parameter is `0` and its edge is `6`, `2m + 6` or
`6 + midT`. -/
theorem atTop_iff (Q : Polygon)
    (hx : x.edge < C.model.W.n) (h0 : 0 ≤ C.model.param Q x)
    (h1 : C.model.param Q x < 1) :
    C.model.pos Q x = C.top ↔ C.model.param Q x = 0 ∧
      (x.edge = 6 ∨ x.edge = 2 * C.m + 6 ∨ x.edge = 6 + midT C) := by
  have hmid : midT C ≤ 2 * C.m := by
    grind [midT]
  show _ = C.vertex C.topIdx ↔ _
  rw [pos_eq_sidePt' C Q x, auto vtx_pos_iff C hP C.topIdx_le]
  constructor
  · grind [topIdx_iff]
  · rintro ⟨ht, h | h | h⟩
    · exact ⟨ht, 0, by omega, by omega, (topIdx_iff C (by omega)).2 (Or.inl rfl)⟩
    · exact ⟨ht, 2 * C.m, le_rfl, by omega, auto (topIdx_iff C le_rfl).2⟩
    · exact ⟨ht, midT C, hmid, by omega, auto (topIdx_iff C hmid).2⟩

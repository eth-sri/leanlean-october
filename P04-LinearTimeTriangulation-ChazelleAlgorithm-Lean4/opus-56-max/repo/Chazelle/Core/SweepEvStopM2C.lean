module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopTasks3
public import Chazelle.Core.SweepEvStopRC
public import Chazelle.Core.SweepEvGen
public import Chazelle.Core.SweepIoRec

/-!
# The sweep (WP-D), stage 2: the candidate of `C₂` of a stop origin (task M2, part 1)

`m2cS sh` (shared and top codes): `callArr` in the walk of `C₂` from the origin's position
`(oPE, oPH)` for the reversed direction (flag `m2F`, arrival `(pE2, pH2)`); without arrival the
empty result; otherwise the local hit from the arrival (`lhSave`).  `m2cW sh` (wall codes): the
local hit from `(oPE, oPH)` (the end of the chord record, an attachment of it: `m2c_wall_left`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam Sweep SweepStop
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

/-! ## Mathematics -/

variable {k b e h : ℕ}

/-- **The end of a chord record looks along the chord**: at the position of the end `1 - b` of
chord `k`, the direction `dirOf b` (towards the other end) is in the left sector. -/
theorem m2c_wall_left {C : Chain} {Q : Polygon} {N : NF} (hN : C.model.IsNF Q N)
    (hk : k < N.nChords) (hb : b ≤ 1) :
    sideLeft C.model.W (endPos N k (1 - b)).edge
      (C.model.param Q (endPos N k (1 - b)))
      (rayPt (C.model.pos Q (endPos N k (1 - b))) (dirOf b) 1) := by
  obtain ⟨y, l, r, hlr, heq, hl, hr, -⟩ := rec_ends hN hk
  have hA := hN.2.2.1 k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · exact sideLeft_of_attach hA.2 (Or.inr rfl) (show 0 < r - l by linarith)
        fun s hs0 hs => by
          show rayPt (C.model.pos Q (N.chord k).rpos) (-1) s ∈ _
          grind [Visibility.hseg]
  · exact sideLeft_of_attach hA.1 (Or.inl rfl) (show 0 < r - l by linarith)
        fun s hs0 hs => by
          show rayPt (C.model.pos Q (N.chord k).lpos) 1 s ∈ _
          grind [Visibility.hseg]

/-! ## The program -/

/-- Set the local hit's input from the position `(e, h)` and the direction code `oB`. -/
def m2cSet (e h : ℕ) : List Instr := [.copyN lE e, .copyN lH h, .copyN lD oB]

/-- **Shared and top codes.** -/
def m2cS (sh : Stmt) : Stmt :=
  callArr (sw 21) oPE oPH oB m2F ;;
    .ifLtN m2F K1 (noRes r2F)
      (block (m2cSet pE2 pH2) ;; lhSave sh gMD2 gCD2 (sw 4) (sw 34) r2F)

/-- **Wall codes.** -/
def m2cW (sh : Stmt) : Stmt :=
  block (m2cSet oPE oPH) ;; lhSave sh gMD2 gCD2 (sw 4) (sw 34) r2F

/-- **The candidate of `C₂`.** -/
def m2c (sh : Stmt) : Stmt :=
  .ifLtN oKd K1 (m2cS sh) (.ifLtN K1 oKd (m2cS sh) (m2cW sh))

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (m f : ℕ → ℕ)

theorem m2cSet_val (_he : e ≠ lE ∧ e ≠ lH) (hh : h ≠ lE) :
    regB m (m2cSet e h) f lE = f e ∧ regB m (m2cSet e h) f lH = f h ∧
      regB m (m2cSet e h) f lD = f oB ∧
      (∀ q, q ≠ lE → q ≠ lH → q ≠ lD → regB m (m2cSet e h) f q = f q) := by
  have n1 : lE ≠ lH := by grind
  have n2 : lE ≠ lD := by grind
  have n3 : lH ≠ lD := by grind
  have nb : oB ≠ lE ∧ oB ≠ lH := by grind
  refine ⟨?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩ <;>
    simp [m2cSet, regB, regI, upd, nb.1,
      nb.2, *]

theorem m2cSet_ok (e h : ℕ) : okB W m (m2cSet e h) f :=
  ⟨auto iscr_sw,
    auto iscr_sw,
    auto iscr_sw, trivial⟩

end

/-- The cost of a branch. -/
def m2cK (T Fg D : ℕ) : ℕ := 35007 + (3 + (lhRunK T Fg D + 7) + 2)

attribute [grind =] m2cK

theorem m2cK_le (T Fg D : ℕ) : m2cK T Fg D + 4 ≤ (κGen D + 40000) * (Fg + T + 1) := by
  have h1 : lhRunK T Fg D + 7 ≤ genK Fg D T := by grind
  have h2 := genK_le Fg D T
  rw [show (κGen D + 40000) * (Fg + T + 1) = κGen D * (Fg + T + 1) + 40000 * (Fg + T + 1) by
      ring]
  have e : m2cK T Fg D + 4 = (lhRunK T Fg D + 7) + 35016 := by unfold m2cK; ring
  omega

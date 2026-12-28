module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0CandBsSpec

/-!
# The sweep RAM (WP-D), answers: the slot table of the side-0 stop and table candidates

The initialisation of `S0CandSpec` builds a **slot table** at the base `sB = sw 620`: one slot of
three words per log record `i < E` and direction `s ≤ 1` (`s = 0`: east, `dS 0 = 1`; `s = 1`: west)
at `slotA B i s = B + 6 i + 3 s`: a flag, and (flag `1`) a walk position `(e, h)` of the model of
`C₂` whose point is a candidate origin (`CandAt`) for the point of log record `i` in the direction
of the slot (`SlotOK`).  Every stop record (direction code `b`, slot `sOf b`) and every regular
table entry `j` with flag `1` (slot `j % 2`) is attached at a log record with the same position
whose slot is flagged (`AuxCore`).

`Aux` is `AuxCore` up to the registers outside `sw 0 … 699` and `sw 11`, and the memory above a
bound `A₀` below the allocator: it is robust along `IInv` (`aux_iinv`) and under writes of
`sw 11` (`aux_sw11`); `aux_of_core` turns `AuxCore` at the end of the initialisation into `Aux`.

`InitPartSpec`: the contract of the initialisation (`InitSpec` with this `Aux`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Machine Programs SweepRam

@[expose] public section

variable {P : Polygon} {W v : ℕ} {J : Merge.Junction} {N₂ : NF} {c₀ c c' : Config}

/-- The base of the slot table. -/
def sB : ℕ := sw 620

/-- The slot of a stop record with direction code `b` (`0` for east). -/
def sOf (b : ℕ) : ℕ := if b = 1 then 0 else 1

/-- The direction of slot `s`. -/
noncomputable def dS (s : ℕ) : ℝ := if s = 0 then 1 else -1

/-- The address of slot `(i, s)`. -/
def slotA (B i s : ℕ) : ℕ := B + 6 * i + 3 * s

attribute [grind =] sB sOf slotA

/-- The walk position of log record `i` (memory `m`, base `AL`). -/
def logPos (m : ℕ → ℕ) (AL i : ℕ) : WPos := ⟨m (AL + 7 * i), m (AL + 7 * i + 1)⟩

/-- The point of the walk of `C` at log record `i`. -/
noncomputable def logPt (P : Polygon) (J : Merge.Junction) (m : ℕ → ℕ) (AL i : ℕ) : Point :=
  J.whole.model.W.sidePt (logPos m AL i).edge
    (J.whole.model.param P.sheared (logPos m AL i))

/-- **A good slot**: flag `≤ 1`; flag `1`: a proper position of the model of `C₂` whose point is a
candidate origin for the point of log record `i` in the direction of the slot. -/
def SlotOK (P : Polygon) (J : Merge.Junction) (m : ℕ → ℕ) (B AL i s : ℕ) : Prop :=
  m (slotA B i s) ≤ 1 ∧
    (m (slotA B i s) = 1 →
      m (slotA B i s + 1) < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n ⟨m (slotA B i s + 1), m (slotA B i s + 2)⟩ ∧
      S0C.CandAt J (J.right.model.pos P.sheared ⟨m (slotA B i s + 1), m (slotA B i s + 2)⟩)
        (dS s) (logPt P J m AL i))

/-- A regular endpoint query: its origin is a point of `C₂`, neither the shared vertex nor the
top. -/
def ValidO (J : Merge.Junction) (Q : Polygon) (N : NF) (j : ℕ) : Prop :=
  J.endOrigin Q N j ∈ J.right.set ∧ J.endOrigin Q N j ≠ J.shared ∧
    J.endOrigin Q N j ≠ J.right.top

/-- **The slot table** in the configuration `c`. -/
def AuxCore (P : Polygon) (J : Merge.Junction) (N₂ : NF) (c : Config) : Prop :=
  c.nreg sB + 6 * rd c bSweep 301 ≤ c.nreg ALLOC ∧
  rd c bSweep 300 + 7 * rd c bSweep 301 ≤ c.nreg ALLOC ∧
  rd c bSweep 200 + 5 * rd c bSweep 201 ≤ c.nreg ALLOC ∧
  rd c bSweep 302 + 3 * (2 * N₂.nChords) ≤ c.nreg ALLOC ∧
  (∀ i, i < rd c bSweep 301 → ∀ s, s ≤ 1 →
    SlotOK P J c.nmem (c.nreg sB) (rd c bSweep 300) i s) ∧
  (∀ x, x < rd c bSweep 201 → ∃ i, i < rd c bSweep 301 ∧
    c.nmem (rd c bSweep 300 + 7 * i) = c.nmem (rd c bSweep 200 + 5 * x) ∧
    J.whole.model.param P.sheared (logPos c.nmem (rd c bSweep 300) i) =
      J.whole.model.param P.sheared
        ⟨c.nmem (rd c bSweep 200 + 5 * x), c.nmem (rd c bSweep 200 + 5 * x + 1)⟩ ∧
    c.nmem (slotA (c.nreg sB) i (sOf (c.nmem (rd c bSweep 200 + 5 * x + 4)))) = 1) ∧
  (∀ j, j < 2 * N₂.nChords → ValidO J P.sheared N₂ j → c.nmem (rd c bSweep 302 + 3 * j) = 1 →
    ∃ i, i < rd c bSweep 301 ∧
    c.nmem (rd c bSweep 300 + 7 * i) = c.nmem (rd c bSweep 302 + 3 * j + 1) ∧
    J.whole.model.param P.sheared (logPos c.nmem (rd c bSweep 300) i) =
      J.whole.model.param P.sheared
        ⟨c.nmem (rd c bSweep 302 + 3 * j + 1), c.nmem (rd c bSweep 302 + 3 * j + 2)⟩ ∧
    c.nmem (slotA (c.nreg sB) i (j % 2)) = 1)

/-- **The auxiliary fact of the side-0 initialisation**: the slot table, for every configuration
agreeing on the fixed registers (except `sw 11`) and on the memory below a bound `A₀`. -/
def Aux (P : Polygon) (J : Merge.Junction) (N₂ : NF) (c : Config) : Prop :=
  ∃ A₀, A₀ ≤ c.nreg ALLOC ∧ ∀ c' : Config, (agreesOn q c' c, IFix q → q ≠ sw 11) →
    (sameBelow A₀ c'.nmem c.nmem) → A₀ ≤ c'.nreg ALLOC → AuxCore P J N₂ c'

/-- `Aux` is robust along `IInv`. -/
theorem aux_iinv
    (h : Aux P J N₂ c₀) (hI : IInv W c₀ c) : Aux P J N₂ c := by
  obtain ⟨A₀, hA₀, h⟩ := h
  refine ⟨A₀, le_trans hA₀ hI.hA, fun c' hr hm hA => h c' (fun q hq hq11 => ?_)
    (fun a ha => ?_) hA⟩
  · rw [hr q hq hq11, hI.hin q hq]
  · rwd [hm a ha, hI.hm]

/-- `Aux` survives a write of `sw 11`. -/
theorem aux_sw11
    (h : Aux P J N₂ c) : Aux P J N₂ { c with nreg := upd c.nreg (sw 11) v } := by
  obtain ⟨A₀, hA₀, h⟩ := h
  have hAl : upd c.nreg (sw 11) v ALLOC = c.nreg ALLOC := by grind
  refine ⟨A₀, by grind,
    fun c' hr hm hA => h c' (fun q hq hq11 => ?_) hm hA⟩
  rw [hr q hq hq11]
  exact auto upd_other

theorem rd_sw (c : Config) (k : ℕ) : rd c bSweep k = c.nreg (sw k) := rfl

section
variable (h : AuxCore P J N₂ c)
include h

/-- **`AuxCore` is local**: it depends only on the fixed registers other than `sw 11` and on the
memory below the allocator. -/
theorem auxCore_transport
    (hr : agreesOn q c' c, IFix q → q ≠ sw 11)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    AuxCore P J N₂ c' := by
  have fx : ∀ k, k < 700 → k ≠ 11 → c'.nreg (sw k) = c.nreg (sw k) := by grind
  obtain ⟨b1, b2, b3, b4, hsl, hst⟩ := h
  simp only [AuxCore, rd_sw] at *
  rwd [show c'.nreg sB = c.nreg sB by grind, fx, fx, fx, fx, fx]
  set B := c.nreg sB
  set AL := c.nreg (sw 300)
  set E := c.nreg (sw 301)
  set AS := c.nreg (sw 200)
  set S := c.nreg (sw 201)
  set AT := c.nreg (sw 302)
  have mL0 : ∀ i, i < E → c'.nmem (AL + 7 * i) = c.nmem (AL + 7 * i) := by grind
  have mB : ∀ i, i < E → ∀ s, s ≤ 1 → ∀ d, d < 3 →
      c'.nmem (slotA B i s + d) = c.nmem (slotA B i s + d) :=
    by grind
  have hlogPos : ∀ i, i < E → logPos c'.nmem AL i = logPos c.nmem AL i := fun i hi => by
    grind [logPos]
  have hlogPt : ∀ i, i < E → logPt P J c'.nmem AL i = logPt P J c.nmem AL i := fun i hi => by
    grind [logPt]
  refine ⟨by omega, by omega, by omega, by omega, fun i hi s hs => ?_, fun x hx => ?_,
    fun j hj hv hf => ?_⟩
  · obtain ⟨f1⟩ := hsl i hi s hs
    unfold SlotOK
    grind
  all_goals grind

/-- **`AuxCore` gives `Aux`.** -/
theorem aux_of_core : Aux P J N₂ c :=
  ⟨c.nreg ALLOC, le_rfl, fun _c' hr hm hA => auxCore_transport h hr hm hA⟩

end

/-- **`Aux` at a configuration gives `AuxCore` there.** -/
theorem core_of_aux
    (h : Aux P J N₂ c) : AuxCore P J N₂ c := by
  grind [Aux]

/-- **The contract of the initialisation** of the side-0 stop and table candidates. -/
def InitPartSpec : Prop := ∃ initC κ, InitSpec initC Aux κ

attribute [grind =] InitPartSpec

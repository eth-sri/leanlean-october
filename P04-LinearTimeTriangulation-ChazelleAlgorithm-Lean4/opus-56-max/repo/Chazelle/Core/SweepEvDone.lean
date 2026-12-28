module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvTasks4
public import Chazelle.Core.SweepEvOrigin
public import Chazelle.Core.SweepEvCount

/-!
# The sweep (WP-D), stage 3: the last iteration (task L2, `DoneTask`)

When the next-key step finds no candidate (`dF = 1`), the outputs are those of the invariant at
the start of the iteration:

* the stops (`StopData`) and the log (`LoopInv.log`) are unchanged in memory;
* the log is complete (`LogOK`) given that no cut of `F₂⁺` lies after the last key (`hnc`);
* the table (`TabOK`): a slot is the one of the invariant (`TabInv`) or an accepted triple of the
  batch (`BatchA`); a valid query without an entry has its first hit in `C` on `C₂`, since a hit
  on the `C₁` part (`originTask`) is either at an offset `≤` the key (flag by `TabInv`) or a cut
  after the last key;
* the log size from the measure and `countTask`.

`done_out`: the outputs, from `EvEnv`, `LoopInv`, `IterRel`, `dF = 1`, the chord family of `F₂⁺`
and the absence of cuts after the last key.
-/

namespace Chazelle.Core.SweepEv

open Set Programs SweepIo
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {r x : ℕ}

/-- The output registers of the finalisation. -/
theorem fin_rd (c : Config) : rd c.finCfg bSweep 200 = c.nreg sB ∧
    rd c.finCfg bSweep 201 = c.nreg sC ∧ rd c.finCfg bSweep 300 = c.nreg lB ∧
    rd c.finCfg bSweep 301 = c.nreg lC ∧ rd c.finCfg bSweep 302 = c.nreg cTB ∧
    c.finCfg.nmem = c.nmem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [rd, Config.finCfg, finL, SweepIo.regB, SweepIo.regI, bandReg, bSweep, SweepRam.sw, sB, sC, lB,
      lC, cTB]

section done

variable {P : Polygon} {J : Merge.Junction} {N₁ N₂ : NF} {c₀ c cw cs co c' : Config}

section
variable (hIt : IterRel P J N₁ N₂ c cw cs co c')
include hIt

/-- **The registers kept by the iteration** (window, reset, batch; the next key in its
no-candidate case is handled by the caller). -/
theorem done_iter_keep (hr : 240000 ≤ r ∧ r < 250000)
    (hW : ¬ WR r) (hb : r ≠ bF ∧ r ≠ bN) (hO : ¬ OrgR r) (hL : ¬ LR r) :
    co.nreg r = c.nreg r := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, hWr⟩, -, ⟨-, -, -, hRr⟩, ⟨hBr, -⟩, -⟩ := hIt
  rw [auto hBr r (band_sw_not hr), hRr r hb.1 hb.2, auto hWr r (band_sw_not hr)]

/-- **The memory kept by the iteration**, below the allocator of `c` and outside the table. -/
theorem done_iter_mem
    (hT : c.nreg cTB = c₀.nreg cTB) (hT' : cs.nreg cTB = c₀.nreg cTB)
    (hx : x < c.nreg ALLOC) (hxT : x < c.nreg cTB ∨ c.nreg cTB + 6 * N₂.nChords ≤ x) :
    co.nmem x = c.nmem x := by
  obtain ⟨⟨rs, -, -, -, -, -, -, -, -, -, hWm, hWr⟩, hAw, ⟨hRm, -, -, hRr⟩, ⟨-, -, A, hB⟩, -⟩ :=
    hIt
  rw [auto hB.memT x, hRm, hWm x hx]

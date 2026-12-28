module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoAsm3
public import Chazelle.Core.SweepEvWinArcs
public import Chazelle.Core.MergeAsmDesc
public import Chazelle.Core.NFBuildSpec

/-!
# The sweep RAM (WP-D), the assembly (piece I), part 4: `asmGoal`

**`asmGoal : AsmGoal`**: from stages 2/3 (`SweepEvSpec`), a side-0 initialisation (`InitSpec`)
and the query loop (`LoopSpec`), the sweep `SweepSpecH` with the program `asmProg`.

The run: `preS` (side saved in `sw 99`, `sw 7 := 0`), stage 0 (`initS_exec`, `St0`, hence `St0S`),
stages 2/3 (`SweepEv.Pre` from the precondition and `St0S`; `SweepEv.Post`), the initialisation
of the answers (`ansInit_exec`), which gives `AEnv` at its end (`asm_aenv` below), the side-0
initialisation (`InitSpec`, `Aux`), `sw 11 := ALLOC` (`ABase`), the loop (`LoopSpec`).
-/

namespace Chazelle.Core.SweepIo

open Programs SweepRam

@[expose] public section

variable {A E r : ℕ}

variable {P : Polygon} {W : ℕ}

/-- A chord list below a bound survives a change of the memory above it. -/
theorem chordList_keep {m m' : ℕ → ℕ} {L : List (ℕ × ℕ × ℕ)} (h : ChordListAt m A L)
    (hb : A + 3 * L.length ≤ E) (he : sameBelow E m' m) : ChordListAt m' A L := by
  grind [ChordListAt]

theorem bands_sub (hr : bandOf r ∉ sweepBands ∪ oracleBands) :
    bandOf r ∉ ({bSweep, bLocate} : Finset ℕ) := by
  grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- **The environment of the answer phase after `ansInit`.** -/
theorem asm_aenv {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction} {H : Host}
    {N₁ N₂ : NF} {c c₃ c₄ : Config} (hXl : X.CapLocal) (hG : P.GoodEnv)
    (hWh : hostWords P.n ≤ W) (hX : X.holds P c.nmem (c.nreg (sw 10)) (c.nreg ALLOC))
    (hcap : c.nreg (sw 5) ≤ X.cap P c.nmem (c.nreg (sw 10))) (hP : J.P.Simple)
    (hOk₁ : Ok P J.left.model) (hOk₂ : Ok P J.right.model)
    (hNW₁ : NFWithin c.nmem (c.nreg (sw 3)) (c.nreg ALLOC) N₁)
    (hNW₂ : NFWithin c.nmem (c.nreg (sw 4)) (c.nreg ALLOC) N₂)
    (hNF₁ : J.left.model.IsNF P.sheared N₁) (hNF₂ : J.right.model.IsNF P.sheared N₂)
    (hdeg₁ : J.left.model.DegLe (N₁.F J.left.model P.sheared) (c.nreg (sw 6)))
    (hdeg₂ : J.right.model.DegLe (N₂.F J.right.model P.sheared) (c.nreg (sw 6)))
    (hsg₁ : J.left.model.Semigranular (N₁.F J.left.model P.sheared) (c.nreg (sw 5)))
    (hsg₂ : J.right.model.Semigranular (N₂.F J.right.model P.sheared) (c.nreg (sw 5)))
    (hWm : 2 * J.whole.m + 7 ≤ W)
    -- after stages 2/3
    (hst₃ : SweepEv.St0S P c₃ H J) (hout₃ : SweepEv.Out P J N₂ c₃)
    (hs₃ : rd c₃ bSweep 200 + 5 * rd c₃ bSweep 201 ≤ c₃.nreg ALLOC)
    (hl₃ : rd c₃ bSweep 300 + 7 * rd c₃ bSweep 301 ≤ c₃.nreg ALLOC)
    (ht₃ : rd c₃ bSweep 302 + 3 * (2 * N₂.nChords) ≤ c₃.nreg ALLOC)
    (hS : rd c₃ bSweep 201 ≤ 16 * (N₁.nChords + N₂.nChords + 1))
    (hLg : rd c₃ bSweep 301 ≤ 16 * (N₁.nChords + N₂.nChords + 1))
    (hr₃ : ∀ j, j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 10 → c₃.nreg (sw j) = c.nreg (sw j))
    (hm₃ : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem) (hA₃ : c.nreg ALLOC ≤ c₃.nreg ALLOC)
    -- after `ansInit`
    (hK : Consts c₄) (z30 : c₄.nreg (sw 30) = c₃.nreg ALLOC)
    (z31 : c₄.nreg (sw 31) = c₃.nreg ALLOC + 6) (z0 : c₄.nmem (c₃.nreg ALLOC) = 0)
    (zq : ∀ j, j < 5 → c₄.nmem (c₃.nreg ALLOC + 1 + j) = c₃.nmem (c₃.nreg (sw 20) + j))
    (z6 : c₄.nmem (c₃.nreg ALLOC + 6) = 0)
    (zl : ∀ j, j < 5 → c₄.nmem (c₃.nreg ALLOC + 6 + 1 + j) = c₃.nmem (c₃.nreg (sw 21) + j))
    (tb : c₄.nreg TBR = c₃.nreg ALLOC + 12) (ta : c₄.nreg ALLOC = c₄.nreg TBR + c₄.nreg TLR)
    (t64 : 64 * (N₁.nChords + N₂.nChords + 1) ≤ 2 ^ c₄.nreg TLR)
    (ttab : ∀ i, i < c₄.nreg TLR → c₄.nmem (c₄.nreg TBR + i) = 2 ^ i)
    (m₄ : sameBelow (c₃.nreg ALLOC) c₄.nmem c₃.nmem)
    (r₄ : ∀ j, j < 700 → j ≠ 30 → j ≠ 31 → j ≠ 96 → j ≠ 97 → j ≠ 98 → j ≠ 600 → j ≠ 601 →
      (j < 610 ∨ 616 < j) → c₄.nreg (sw j) = c₃.nreg (sw j)) :
    AEnv P W X Ok J H N₁ N₂ (c.nreg ALLOC) c₄ := by
  set A₀ := c.nreg ALLOC with hA₀
  set A₃ := c₃.nreg ALLOC with hA₃d
  have hA₄ : A₃ + 12 ≤ c₄.nreg ALLOC := by omega
  have r : ∀ j, j < 30 → c₄.nreg (sw j) = c₃.nreg (sw j) := by grind
  have rr : ∀ j, (j = 200 ∨ j = 201 ∨ j = 300 ∨ j = 301 ∨ j = 302) →
      c₄.nreg (sw j) = c₃.nreg (sw j) := by grind
  have e3 : c₄.nreg (sw 3) = c.nreg (sw 3) := by grind
  have e4 : c₄.nreg (sw 4) = c.nreg (sw 4) := by grind
  have e5 : c₄.nreg (sw 5) = c.nreg (sw 5) := by grind
  have e6 : c₄.nreg (sw 6) = c.nreg (sw 6) := by grind
  have e10 : c₄.nreg (sw 10) = c.nreg (sw 10) := by grind
  have m : sameBelow A₀ c₄.nmem c.nmem := by grind
  obtain ⟨b3, -⟩ := Restore.nf_bounds hNW₁
  obtain ⟨b4, -⟩ := Restore.nf_bounds hNW₂
  have hK₁ : c.nmem (c.nreg (sw 3)) = N₁.nChords := hNW₁.nfAt.1
  have hK₂ : c.nmem (c.nreg (sw 4)) = N₂.nChords := hNW₂.nfAt.1
  -- the stage-0 state with the new model descriptors
  have hst₃' := hst₃
  obtain ⟨-, -, -, -, -, -, d20, w20, d21, w21, -⟩ := hst₃'
  obtain ⟨md30, mw30, -⟩ := auto modelDesc_of_copy (A := A₃) (E' := c₄.nreg ALLOC) w20 d20
    le_rfl m₄ z0 zq
  obtain ⟨md31, mw31, -⟩ := auto modelDesc_of_copy w21 d21
    _ m₄ z6 zl
  have hst₄ : SweepEv.St0S P c₄ H J := by
    refine st0S_md hst₃ ((by grind)) m₄ (by omega) ?_ ?_ ?_ ?_
    all_goals grind
  have h20 := w20.1
  have h21 := w21.1
  have hnar₁ := SweepEv.arcsTask J.left P.sheared N₁ hP hNF₁
  have hnar₂ := SweepEv.arcsTask J.right P.sheared N₂ hP hNF₂
  refine
    { hG := hG
      hWh := hWh
      hX := ?_
      hcap := ?_
      hP := hP
      hOk₁ := hOk₁
      hOk₂ := hOk₂
      hN₁ := by rw [e3]; exact Robust.transport hNW₁ m
      hN₂ := by rw [e4]; exact Robust.transport hNW₂ m
      hNF₁ := hNF₁
      hNF₂ := hNF₂
      hdeg₁ := by grind
      hdeg₂ := by grind
      hsg₁ := by grind
      hsg₂ := by grind
      hst := hst₄
      hE := by omega
      hWm := hWm
      hK := hK
      htab := ttab
      hbig₁ := by omega
      hbig₂ := by omega
      hbigE := ?_
      hTB := by omega
      hTW := by omega
      hout := auto out_transport
      hstops := ?_
      hlog := ?_
      htabw := ?_
      hK₁ := by grind
      hK₂ := by grind
      hmd₁ := by grind
      hmd₂ := fun j hj => by
        rwd [z31, zl j hj, r, m₄] }
  · rw [e10]
    exact auto X.mono _ _ _ _ _ _ (auto X.local_ _ _ _ _ _ _ hX)
  · rw [e5, e10, auto hXl]; omega
  · rw [show rd c₄ bSweep 201 = rd c₃ bSweep 201 from rr 201 (by simp),
      show rd c₄ bSweep 301 = rd c₃ bSweep 301 from rr 301 (by simp)]
    omega
  · rw [show rd c₄ bSweep 200 = rd c₃ bSweep 200 from rr 200 (by simp),
      show rd c₄ bSweep 201 = rd c₃ bSweep 201 from rr 201 (by simp)]
    omega
  · rw [show rd c₄ bSweep 300 = rd c₃ bSweep 300 from rr 300 (by simp),
      show rd c₄ bSweep 301 = rd c₃ bSweep 301 from rr 301 (by simp)]
    omega
  · rw [show rd c₄ bSweep 302 = rd c₃ bSweep 302 from rr 302 (by simp)]
    omega

module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopFace
public import Chazelle.Core.SweepEvFace3
public import Chazelle.Core.SweepEvStopTasks

/-!
# The sweep (WP-D), stage 2: the regions faced at a position of the walk of `C₂` (task F, RAM 1)

`frLoc pe ph`: `faceLoc` (`SweepEvFace2`) at a general proper position `(pe, ph)` of the walk of
`C₂`: double identification (spine answer `j`), the regions of the arcs at `j - 1`, `j`, `j + 1`,
the ends of the arc at `j`.  Post `LocOutG`, run step `frLoc_irs`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

/-- The prefix at the position `(pe, ph)`. -/
def frLoc (pe ph : ℕ) : Stmt :=
  locJ (sw 31) (sw 4) pe ph lJ ;;
    block [.copyN lNF (sw 4)] ;;
      block nbrHead ;; nbrJ ;; block nbrRegsL ;; block faceRead

variable {P : Polygon} {W : ℕ} {c₀ c : Config}
variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

/-- **The post of the prefix** at the position `(pe, ph)`. -/
def LocOutG (P : Polygon) (J : Merge.Junction) (N₂ : NF) (pe ph : ℕ) (c c' : Config) : Prop :=
  ∃ j, j < N₂.arcs.length ∧
    (¬ J.right.model.IsCut (N₂.F J.right.model P.sheared) (J.right.model.key P.sheared ⟨c.nreg pe, c.nreg ph⟩) →
      N₂.F J.right.model P.sheared = ∅ ∨
        sideInArc (sk J.right.model P.sheared N₂ j) (ek J.right.model P.sheared N₂ j)
          (J.right.model.key P.sheared ⟨c.nreg pe, c.nreg ph⟩)) ∧
    (J.right.model.IsCut (N₂.F J.right.model P.sheared) (J.right.model.key P.sheared ⟨c.nreg pe, c.nreg ph⟩) →
      sk J.right.model P.sheared N₂ j = J.right.model.key P.sheared ⟨c.nreg pe, c.nreg ph⟩ ∨
        ek J.right.model P.sheared N₂ j = J.right.model.key P.sheared ⟨c.nreg pe, c.nreg ph⟩) ∧
    c'.nreg lR0 = (N₂.arc (sj N₂ (predP N₂.arcs.length j))).reg ∧
    c'.nreg lR1 = (N₂.arc (sj N₂ j)).reg ∧
    c'.nreg lR2 = (N₂.arc (sj N₂ (succP N₂.arcs.length j))).reg ∧
    c'.nreg fSE = (N₂.arc (sj N₂ j)).s.edge ∧ c'.nreg fSH = (N₂.arc (sj N₂ j)).s.hgt ∧
    c'.nreg fEE = (N₂.arc (sj N₂ j)).e.edge ∧ c'.nreg fEH = (N₂.arc (sj N₂ j)).e.hgt ∧
    c'.nmem = c.nmem ∧ c'.nreg ALLOC = c.nreg ALLOC ∧
    ∀ r, bandOf r ∉ oracleBands → (r < sw 1102 ∨ sw 1203 < r) → c'.nreg r = c.nreg r

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The prefix at a general position** `(pe, ph)`. -/
theorem frLoc_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    {pe ph : ℕ} (hpr : 240000 ≤ pe ∧ pe < 250000 ∧ 240000 ≤ ph ∧ ph < 250000)
    (hfe : c.nreg pe < J.right.model.W.n)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg pe, c.nreg ph⟩)
    (hroom : c.nreg ALLOC + faceLocK (c₀.nreg TLR) ≤ W) :
    IRS P W c₀ (frLoc pe ph) c (faceLocK (c₀.nreg TLR)) (LocOutG P J N₂ pe ph c) := by
  have hNF := E.hNF₂
  obtain ⟨hmd, hmwf⟩ := E.md₂ hI
  have hNT := E.nt₂ hI
  have hNA := hNT.nfAt
  obtain_htab
  have hAc := hI.hA
  -- 1. locate
  refine IRS.mono (K := (5500 * (c.nreg TLR + 1) + 9) + (1 + (6 + (7 + (21 + 14)))))
    (IRS.seq (auto locJ_irs hI E.hG E.hWh
      _
      _ hmd hmwf E.hP) ?_)
    (by grind) fun _ h => h
  rintro c₁ hI₁ - - ⟨hj1, hl1, hl2, k1'⟩
  set j := c₁.nreg lJ with hjd
  have_keep1
  have hm2 : c₂.nmem = c.nmem := by grind
  have_c2NF
  rintro c₃ hI₃ - - hc3
  obtain ⟨v3A, v3SB⟩ := nbrHead_val c₂.nmem c₂.nreg hK₂.2.1 hK₂.2.2.2.1 hK₂.2.2.1
  have_c3r
  have_hjP
  have_c4AB
  have hsjl : ∀ p, p < N₂.arcs.length → sj N₂ p < N₂.arcs.length := fun p hp =>
    NFLoc.seq_lt hNF hp
  have_harcv
  rintro_c₅
  have_hm5
  have_hK₅
  obtain_v6SE
  refine_j
  · rw_hc6_3
  · rw_hc6_4
  · rw_hc6
  · rw_hc6_2

module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvLTProg
public import Chazelle.Core.DownPhaseDrvLTMath
public import Chazelle.Core.DownPhaseDrvDMain

/-!
# Down-phase level tail (D12), part 3: the straight-line pieces and the reservation

`ltInit_exec`, `ltRes_exec` (the reservation of `5 K₂` words), `ltMid_exec`, `ltB1_exec`,
`ltB2_exec`, `ltB3_exec`, `ltArgs_exec`, `ltRd_exec`.
-/

namespace Chazelle.Core.DrvLT

open Machine Programs SignK BuildRam
open SortL (seg)

@[expose] public section

variable {c c' : Config} {K₂ A T p D a ℓ b D₂ j BB K M : ℕ}

theorem inDrv_BL : DrvD.InDrv BL := by
  grind [DrvD.InDrv]

theorem BL_mono {B : ℕ → Bool} (h : ∀ r, B r = true → BL r = true)
    (hf : FrameM B c c') : FrameM BL c c' := hf.mono h

section exec

variable {P : Polygon} {W : ℕ}

theorem ltInit_exec (c : Config) (hw : WordsBounded W c) (hW : 3 ≤ W) :
    runsEq P W ltInit c 5 c', c'.nreg 211100 = 1 ∧ c'.nreg 211101 = 3 ∧
      c'.nreg 210034 = 1 ∧ c'.nreg 211110 = c.nreg ALLOC ∧ c'.nreg 211111 = 0 ∧
      FrameB (fun r => decide (r = 211100 ∨ r = 211101 ∨ r = 210034 ∨ r = 211110 ∨
        r = 211111)) c c' := by
  obtain ⟨c', k, ex, hk, q⟩ : runsEq P W ltInit c 5 c',
    (c'.nreg 211100 = 1 ∧ c'.nreg 211101 = 3 ∧ c'.nreg 210034 = 1 ∧
        c'.nreg 211110 = c.nreg ALLOC ∧ c'.nreg 211111 = 0) := by
    exec_block
    all_goals grind
  exact ⟨c', k, ex, hk, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, auto exec_frameB⟩

/-- The registers of the reservation. -/
def Bres (r : ℕ) : Bool := decide (r = 211111) || decide (r = 9999)

attribute [grind =] Bres

/-- **The reservation** of `5 K₂` words. -/
theorem ltRes_exec (hw : WordsBounded W c) (h12 : c.nreg 211012 = K₂)
    (h11 : c.nreg 211111 = 0) (h00 : c.nreg 211100 = 1) (hW : c.nreg ALLOC + 5 * K₂ + 1 ≤ W)
    (A₀ : ℕ) :
    ∃ c' k, Exec P W ltRes c c' k ∧ k ≤ 8 * K₂ + 2 ∧ c'.nreg ALLOC = c.nreg ALLOC + 5 * K₂ ∧
      c'.nreg 211111 = K₂ ∧ FrameB Bres c c' ∧ Restore.RF DrvR.drvBands A₀ c c' k := by
  let Inv : ℕ → Config → Prop := fun j e => WordsBounded W e ∧ e.nreg 211111 = j ∧
    e.nreg 211012 = K₂ ∧ e.nreg 211100 = 1 ∧ e.nreg ALLOC = c.nreg ALLOC + 5 * j ∧
    FrameB Bres c e ∧ j ≤ K₂
  have key : ∀ j e, j < K₂ → Inv j e → ∃ e' k, Exec P W ltResBody e e' k ∧ Inv (j + 1) e' ∧
      Restore.RF DrvR.drvBands A₀ e e' k ∧ k = 6 := by
    intro_j_2
    obtain ⟨e', k, ex, hk, q⟩ : runsEq P W ltResBody e 6 e',
      (e'.nreg 211111 = j + 1 ∧ e'.nreg 9999 = c.nreg ALLOC + 5 * (j + 1)) := by
      exec_block <;> grind
    have hf' : FrameB Bres e e' := auto exec_frameB
    have hnot : ∀ r, bandOf r ∉ DrvR.drvBands → r ≠ ALLOC → Bres r = false := by grind
    refine ⟨e', k, ex, ⟨ex.wb_right, q.1, by grind,
      by grind, by grind, hf.trans hf', hj⟩,
      ⟨by grind, fun r _ =>
        auto WalkKey.exec_rframe ex (B := fun _ => false) _ r rfl, by grind,
        by grind, hf'.2.2.2.2, ?_, ?_⟩, hk⟩
    all_goals grind
  obtain ⟨c', k, ex, ⟨j, w', h1, h2, -, h4, hf, hjle⟩, hx, RFl, hk⟩ := auto Restore.whileLtN_frame (W := W) (b := 211012) (fun e => ∃ j, Inv j e) (fun e => K₂ - e.nreg 211111) 6 _
    (fun e ⟨j, hI⟩ ht => by
      obtain_hw
      exact ⟨e', k, ex, by grind, RF', by grind⟩) ⟨0, (show Inv 0 c by grind)⟩
  have hjR : j = K₂ := by omega
  subst hjR
  refine ⟨c', k, ex, ?_, h4, h1, hf, RFl⟩
  omega

theorem ltMid_exec (c : Config) (hw : WordsBounded W c)
    (h12 : c.nreg 211012 = K₂) (h10 : c.nreg 211110 = A) (h09 : c.nreg 211009 = T)
    (hW : A + 3 * K₂ ≤ W) :
    runsEq P W ltMid c 7 c', c'.nreg 211112 = A + 3 * K₂ ∧
      c'.nreg 211113 = A ∧ c'.nreg 211114 = A + 3 * K₂ ∧ c'.nreg 211130 = 0 ∧
      c'.nreg 211131 = T ∧
      FrameB (fun r => decide (r = 211147 ∨ (211112 ≤ r ∧ r ≤ 211114) ∨ r = 211130 ∨
        r = 211131)) c c' := by
  obtain ⟨c', k, ex, hk, q⟩ : runsEq P W ltMid c 7 c',
    (c'.nreg 211112 = A + 3 * K₂ ∧ c'.nreg 211113 = A ∧ c'.nreg 211114 = A + 3 * K₂ ∧
        c'.nreg 211130 = 0 ∧ c'.nreg 211131 = T) := by
    exec_block
    all_goals grind
  exact ⟨c', k, ex, hk, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, auto exec_frameB⟩

/-- The registers `ltB1` writes. -/
def B1 (r : ℕ) : Bool := decide (211140 ≤ r ∧ r ≤ 211145) || decide (210061 ≤ r ∧ r ≤ 210063)

attribute [grind =] B1

section
variable (e : Config) (hw : WordsBounded W e)
include hw

theorem ltB1_exec (h31 : e.nreg 211131 = p)
    (h00 : e.nreg 211100 = 1) (h13 : e.nreg 211113 = D) (hW : p + 2 ≤ W)
    (hW3 : 3 * e.nmem (p + 1) ≤ W) :
    runsEq P W ltB1 e 11 e', e'.nreg 211140 = e.nmem p ∧
      e'.nreg 211143 = e.nmem (p + 1 + 1) ∧ e'.nreg 211144 = 3 * e.nmem (p + 1) ∧
      e'.nreg 211145 = 2 * e.nmem (p + 1) ∧ e'.nreg 210061 = 3 * e.nmem (p + 1) ∧
      e'.nreg 210062 = e.nmem p ∧ e'.nreg 210063 = D ∧ e'.nmem = e.nmem ∧ FrameB B1 e e' := by
  obtain ⟨e', k, ex, hk⟩ : runsEq P W ltB1 e 11 e', (e'.nreg 211140 = e.nmem p ∧
      e'.nreg 211143 = e.nmem (p + 1 + 1) ∧ e'.nreg 211144 = 3 * e.nmem (p + 1) ∧
      e'.nreg 211145 = 2 * e.nmem (p + 1) ∧ e'.nreg 210061 = 3 * e.nmem (p + 1) ∧
      e'.nreg 210062 = e.nmem p ∧ e'.nreg 210063 = D) := by
    exec_block <;> config_simp <;> grind
  have hf := auto exec_frameB ex (B := B1)
  grind

/-- The registers `ltB2` writes. -/
def B2 (r : ℕ) : Bool := decide (r = 211113) || decide (210061 ≤ r ∧ r ≤ 210063)

attribute [grind =] B2

theorem ltB2_exec
    (h13 : e.nreg 211113 = a) (h44 : e.nreg 211144 = 3 * ℓ) (h45 : e.nreg 211145 = 2 * ℓ)
    (h43 : e.nreg 211143 = b) (h14 : e.nreg 211114 = D₂) (hW : a + 3 * ℓ ≤ W) :
    runsEq P W ltB2 e 4 e', e'.nreg 211113 = a + 3 * ℓ ∧
      e'.nreg 210061 = 2 * ℓ ∧ e'.nreg 210062 = b ∧ e'.nreg 210063 = D₂ ∧ e'.nmem = e.nmem ∧
      FrameB B2 e e' := by
  obtain ⟨e', k, ex, hk⟩ : runsEq P W ltB2 e 4 e',
    (e'.nreg 211113 = a + 3 * ℓ ∧ e'.nreg 210061 = 2 * ℓ ∧ e'.nreg 210062 = b ∧
        e'.nreg 210063 = D₂) := by
    exec_block
    all_goals grind
  have hf := auto exec_frameB ex (B := B2)
  grind

/-- The registers `ltB3` writes. -/
def B3 (r : ℕ) : Bool := decide (r = 211114) || decide (r = 211131) || decide (r = 211130)

attribute [grind =] B3

theorem ltB3_exec
    (h14 : e.nreg 211114 = D₂) (h45 : e.nreg 211145 = 2 * ℓ) (h31 : e.nreg 211131 = p)
    (h01 : e.nreg 211101 = 3) (h30 : e.nreg 211130 = j) (h00 : e.nreg 211100 = 1)
    (hW : D₂ + 2 * ℓ ≤ W) (hW2 : p + 3 ≤ W) (hW3 : j + 1 ≤ W) :
    runsEq P W ltB3 e 3 e', e'.nreg 211114 = D₂ + 2 * ℓ ∧
      e'.nreg 211131 = p + 3 ∧ e'.nreg 211130 = j + 1 ∧ e'.nmem = e.nmem ∧
      FrameB B3 e e' := by
  obtain ⟨e', k, ex, hk⟩ : runsEq P W ltB3 e 3 e',
    (e'.nreg 211114 = D₂ + 2 * ℓ ∧ e'.nreg 211131 = p + 3 ∧ e'.nreg 211130 = j + 1) := by
    exec_block
    all_goals grind
  have hf := auto exec_frameB ex (B := B3)
  grind

end

theorem ltArgs_exec (c : Config) (hw : WordsBounded W c)
    (h10 : c.nreg 211110 = A) (h12 : c.nreg 211012 = K₂) (h112 : c.nreg 211112 = BB)
    (h03 : c.nreg 210003 = K) (h13 : c.nreg 211013 = M) (h01 : c.nreg 211101 = 3)
    (hW : 4 * K + 3 ≤ W) (hW' : 4 * M ≤ W) :
    runsEq P W ltArgs c 10 c', c'.nreg 210020 = A ∧ c'.nreg 210021 = K₂ ∧
      c'.nreg 210022 = BB ∧ c'.nreg 210023 = 4 * K + 3 ∧ c'.nreg 210024 = 4 * M ∧
      c'.nmem = c.nmem ∧
      FrameB (fun r => decide ((210020 ≤ r ∧ r ≤ 210024) ∨ r = 211150 ∨ r = 211151)) c c' := by
  obtain ⟨c', k, ex, hk⟩ : runsEq P W ltArgs c 10 c', (c'.nreg 210020 = A ∧ c'.nreg 210021 = K₂ ∧
      c'.nreg 210022 = BB ∧ c'.nreg 210023 = 4 * K + 3 ∧ c'.nreg 210024 = 4 * M) := by
    exec_block
    all_goals grind
  have hf := auto exec_frameB ex
    (B := fun r => decide ((210020 ≤ r ∧ r ≤ 210024) ∨ r = 211150 ∨ r = 211151))
  grind

theorem ltRd_exec (c : Config) (hw : WordsBounded W c) (hW : 134 ≤ W) :
    runsEq P W ltRd c 2 c', c'.nreg 216000 = 134 ∧
      c'.nreg 216001 = c.nreg 211007 ∧ c'.nmem = c.nmem ∧
      FrameB (fun r => decide (r = 216000 ∨ r = 216001)) c c' := by
  obtain ⟨c', k, ex, hk⟩ : runsEq P W ltRd c 2 c',
    (c'.nreg 216000 = 134 ∧ c'.nreg 216001 = c.nreg 211007) := by
    exec_block
    all_goals grind
  have hf := auto exec_frameB ex (B := fun r => decide (r = 216000 ∨ r = 216001))
  grind

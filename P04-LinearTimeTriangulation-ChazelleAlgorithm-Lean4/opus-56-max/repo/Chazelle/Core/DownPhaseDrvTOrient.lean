module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Final.RamOrient
public import Chazelle.Core.DownPhaseDrvTList
public import Chazelle.Core.NFBuildMain

/-!
# Down-phase transition (D2), RAM part 1: the `LeftInside` bit

`orientT` computes the orientation bit of the interior model of `Q = Qof P` into register
`190001` (band `bTrans = 19`): `1` iff `Mountain.LeftInside Q`.  It runs the final stage's
orientation program `Final.orientStmt` (the corner sign at a lexicographically lowest vertex,
`Final.orientStmt_exec`), whose registers lie in band `0`; they are saved in band `19` before
and restored after (`saveO`, `restO`), so that the net effect is confined to band `19`
(`orientT_exec`).
-/

namespace Chazelle.Core.DrvT

open Machine Machine.Stmt Programs BuildRam

@[expose] public section

/-! ## The program -/

/-- Save the natural registers `230 … 236`. -/
def saveN : Stmt := block [.copyN 190230 230, .copyN 190231 231, .copyN 190232 232,
  .copyN 190233 233, .copyN 190234 234, .copyN 190235 235, .copyN 190236 236]

/-- Save the real registers `100`, `230 … 243`. -/
def saveR : Stmt := block [.copyR 190100 100, .copyR 190230 230, .copyR 190231 231,
  .copyR 190232 232, .copyR 190233 233, .copyR 190234 234, .copyR 190235 235,
  .copyR 190236 236, .copyR 190237 237, .copyR 190238 238, .copyR 190239 239,
  .copyR 190240 240, .copyR 190241 241, .copyR 190242 242, .copyR 190243 243]

/-- Restore the natural registers. -/
def restN : Stmt := block [.copyN 230 190230, .copyN 231 190231, .copyN 232 190232,
  .copyN 233 190233, .copyN 234 190234, .copyN 235 190235, .copyN 236 190236]

/-- Restore the real registers. -/
def restR : Stmt := block [.copyR 100 190100, .copyR 230 190230, .copyR 231 190231,
  .copyR 232 190232, .copyR 233 190233, .copyR 234 190234, .copyR 235 190235,
  .copyR 236 190236, .copyR 237 190237, .copyR 238 190238, .copyR 239 190239,
  .copyR 240 190240, .copyR 241 190241, .copyR 242 190242, .copyR 243 190243]

/-- The bit: `190001 := (0 < orient Q)`. -/
def bitO : Stmt := block [.constR 190300 0, .constN 190001 0] ;;
  .ifLtR 190300 100 (.instr (.constN 190001 1)) .skip

/-- **The `LeftInside` bit** into register `190001`. -/
def orientT : Stmt :=
  saveN ;; saveR ;; Final.orientStmt ;; bitO ;; restN ;; restR

/-- The registers of band `19`. -/
def B19 (r : ℕ) : Bool := decide (190000 ≤ r ∧ r < 200000)

/-- The registers of the bit. -/
def Bbit (r : ℕ) : Bool := decide (r = 190001 ∨ r = 190300)

/-- The natural registers restored. -/
def BrN (r : ℕ) : Bool := decide (230 ≤ r ∧ r ≤ 236)

/-- The real registers restored. -/
def BrR (r : ℕ) : Bool := decide (r = 100 ∨ (230 ≤ r ∧ r ≤ 243))

attribute [grind =] B19 Bbit BrN BrR

theorem wrM_saveN : wrM B19 saveN = true := by decide
theorem wrM_saveR : wrM B19 saveR = true := by decide
theorem wrM_bitO : wrM Bbit bitO = true := by decide
theorem wrM_restN : wrM BrN restN = true := by decide
theorem wrM_restR : wrM BrR restR = true := by decide

section exec

variable {P : Polygon} {W : ℕ}

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem saveN_exec :
    runsEq P W saveN c 7 c', (∀ i, 230 ≤ i → i ≤ 236 → c'.nreg (190000 + i) = c.nreg i) ∧
      FrameM B19 c c' ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem := by
  obtain ⟨c', k, e, hk, h1, h2, hm⟩ : runsEq P W saveN c 7 c',
    (∀ i, 230 ≤ i → i ≤ 236 → c'.nreg (190000 + i) = c.nreg i) ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem := by
    exec_block
    grind
  exact ⟨c', k, e, hk, h1, exec_frameM e wrM_saveN, h2, hm⟩

theorem saveR_exec :
    runsEq P W saveR c 15 c',
      (∀ i, (i = 100 ∨ (230 ≤ i ∧ i ≤ 243)) → c'.rreg (190000 + i) = c.rreg i) ∧
      FrameM B19 c c' ∧ c'.nreg = c.nreg ∧ c'.nmem = c.nmem := by
  obtain ⟨c', k, e, hk, h1, h2, hm⟩ : runsEq P W saveR c 15 c',
    (∀ i, (i = 100 ∨ (230 ≤ i ∧ i ≤ 243)) → c'.rreg (190000 + i) = c.rreg i) ∧
      c'.nreg = c.nreg ∧ c'.nmem = c.nmem := by
    exec_block
    refine ⟨rfl, fun i hi => ?_, rfl, rfl⟩
    rcases hi with rfl | ⟨h1, h2⟩
    · config_simp
    · interval_cases i <;> config_simp
  exact ⟨c', k, e, hk, h1, exec_frameM e wrM_saveR, h2, hm⟩

theorem restN_exec :
    runsEq P W restN c 7 c', (∀ i, 230 ≤ i → i ≤ 236 → c'.nreg i = c.nreg (190000 + i)) ∧
      FrameM BrN c c' ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem := by
  obtain ⟨c', k, e, hk, h1, h2, hm⟩ : runsEq P W restN c 7 c',
    (∀ i, 230 ≤ i → i ≤ 236 → c'.nreg i = c.nreg (190000 + i)) ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem := by
    exec_block
    grind
  exact ⟨c', k, e, hk, h1, exec_frameM e wrM_restN, h2, hm⟩

theorem restR_exec :
    runsEq P W restR c 15 c',
      (∀ i, (i = 100 ∨ (230 ≤ i ∧ i ≤ 243)) → c'.rreg i = c.rreg (190000 + i)) ∧
      FrameM BrR c c' ∧ c'.nreg = c.nreg ∧ c'.nmem = c.nmem := by
  obtain ⟨c', k, e, hk, h1, h2, hm⟩ : runsEq P W restR c 15 c',
    (∀ i, (i = 100 ∨ (230 ≤ i ∧ i ≤ 243)) → c'.rreg i = c.rreg (190000 + i)) ∧
      c'.nreg = c.nreg ∧ c'.nmem = c.nmem := by
    exec_block
    refine ⟨rfl, fun i hi => ?_, rfl, rfl⟩
    rcases hi with rfl | ⟨h1, h2⟩
    · config_simp
    · interval_cases i <;> config_simp
  exact ⟨c', k, e, hk, h1, exec_frameM e wrM_restR, h2, hm⟩

theorem bitO_exec (hW : 1 ≤ W) :
    runs P W bitO c 4 c', c'.nreg 190001 ≤ 1 ∧
      (c'.nreg 190001 = 1 ↔ 0 < c.rreg 100) ∧ c'.rreg 100 = c.rreg 100 ∧
      FrameM Bbit c c' ∧ c'.nmem = c.nmem := by
  obtain ⟨c', k, e, hk, h1, h2, h3, hm⟩ : runs P W bitO c 4 c',
    c'.nreg 190001 ≤ 1 ∧ (c'.nreg 190001 = 1 ↔ 0 < c.rreg 100) ∧ c'.rreg 100 = c.rreg 100 ∧
      c'.nmem = c.nmem := by
    refine spec_seq ?_
    exec_block
    · omega
    by_cases h : 0 < c.rreg 100
    · refine spec_ifLtR_true (by grind) ?_
      refine_spec_instr
      grind
    · refine spec_ifLtR_false (by grind) ?_
      refine spec_skip ‹WordsBounded _ _› ?_
      grind
  exact ⟨c', k, e, hk, h1, h2, h3, exec_frameM e wrM_bitO, hm⟩

end

/-- **The `LeftInside` bit.** -/
theorem orientT_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c) :
    runs P W orientT c (14 * P.n + 120) c',
      c'.nreg 190001 ≤ 1 ∧ (c'.nreg 190001 = 1 ↔ P.sheared.LeftInside) ∧
      FrameM B19 c c' ∧ c'.nmem = c.nmem := by
  obtain ⟨c₀, k₀, e₀, hk₀⟩ := saveN_exec (P := P) c hw
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := saveR_exec (P := P) c₀ e₀.wb_right
  obtain ⟨c₂, k₂, e₂, hk₂⟩ :=
    auto Final.orientStmt_exec (shearRel_Qof hG.2) ((shearInvariance P.epsOf P).1 hG.1) c₁ e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto bitO_exec (P := P) c₂ e₂.wb_right
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := restN_exec (P := P) c₃ e₃.wb_right
  obtain ⟨c₅, k₅, e₅, hk₅⟩ := restR_exec (P := P) c₄ e₄.wb_right
  refine ⟨c₅, k₀ + (k₁ + (k₂ + (k₃ + (k₄ + k₅)))),
    e₀ ;; e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, ?_, ?_,
    ⟨fun r hr => ?_, fun r hr => ?_, ?_, ?_⟩, by grind⟩
  all_goals grind [Mountain.orient]

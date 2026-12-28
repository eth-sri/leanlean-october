module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopM1C

/-!
# The sweep (WP-D), stage 2: the candidate of `C₁` of a stop origin, the program

`m1cP br sh`: by the kind of the code,
* shared (`0`): `callArr` in the walk of `C₁` (`CD₁`) from the vertex position `(sw 46, K0)` of the
  shared vertex, then (if an arrival exists) the local hit `lhSave` from it, else no result;
* wall (`1`): the local hit `lhSave` from `(oPE, oPH)` (the box twin in the walk of `C₁`);
* top (`2`): `callSym` of the top of `C₂` (`(6, 0)` in the walk of `C₂`) into `brOS`; if it is
  above the top of `C₁` (`callKb` against `cT1`), no result; else the brute-force shot
  (`BruteTask`, direction `oB`) and the copy of its result into `r1F`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

/-! ## Registers and programs -/

/-- The scratch of the candidate of `C₁` (`callArr` output, `callKb` output). -/
def m1o : ℕ := sw 4027

/-- The output register of `callSym` (the symbolic point at `brOS = m1s + 1`). -/
def m1s : ℕ := sw 4079

attribute [grind =] m1o m1s

def m1cL0 : List Instr := [.copyN lE (m1o + 1), .copyN lH (m1o + 2), .copyN lD oB]
def m1cL1 : List Instr := [.copyN lE oPE, .copyN lH oPH, .copyN lD oB]
def m1cCp : List Instr :=
  [.copyN r1F brF, .copyN (r1F + 1) (brF + 1), .copyN (r1F + 2) (brF + 2),
    .copyN (r1F + 3) (brF + 3), .copyN (r1F + 4) (brF + 4), .copyN (r1F + 5) (brF + 5),
    .copyN (r1F + 6) (brF + 6)]

/-- The shared code. -/
def m1cK0 (sh : Stmt) : Stmt :=
  callArr CD₁ (sw 46) K0 oB m1o ;;
    .ifLtN K0 m1o (block m1cL0 ;; lhSave sh MD₁ CD₁ (sw 3) (sw 33) r1F) (noRes r1F)

/-- The wall code. -/
def m1cK1 (sh : Stmt) : Stmt := block m1cL1 ;; lhSave sh MD₁ CD₁ (sw 3) (sw 33) r1F

/-- The top code. -/
def m1cK2 (br : Stmt → Stmt) (sh : Stmt) : Stmt :=
  SweepIo.callSym (sw 21) K6 K0 m1s ;;
    callKb cT1 brOS 1 m1o ;;
      .ifLtN K0 m1o (noRes r1F) (block [.copyN brOD oB] ;; br sh ;; block m1cCp)

/-- **The candidate of `C₁`.** -/
def m1cP (br : Stmt → Stmt) (sh : Stmt) : Stmt :=
  .ifLtN oKd K1 (m1cK0 sh) (.ifLtN oKd K2 (m1cK1 sh) (m1cK2 br sh))

/-- The body of `BruteTask`. -/
def StbBody (br : Stmt → Stmt) (κ : ℕ) : Prop :=
  BruteOn br κ

theorem stbBody_of (h : BruteTask) : ∃ br κ, StbBody br κ := h

/-! ## Small run steps -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **No result.** -/
theorem m1c_noRes {C : Chain} {a : Point} {σ : ℝ} {G : Prop} (hI : IInv W c₀ c) (hng : ¬ G) :
    IRS P W c₀ (noRes r1F) c 1 (fun c' => ResOK P C a σ G r1F c' ∧
      keeps c' c [r1F] ∧ c'.nmem = c.nmem) := by
  refine (IRS.instr1 (i := .constN r1F 0) hI ⟨by grind, Nat.zero_le _⟩).mono le_rfl ?_
  rintro c' rfl
  have e0 : regI c.nmem (.constN r1F 0) c.nreg r1F = 0 := upd_same _ _ _
  refine ⟨⟨by grind,
    by grind,
    by grind⟩, fun r hr => auto upd_other, rfl⟩

set_option hygiene false

local macro "simp_m1cL1" : tactic => `(tactic| (
    simp [m1cL1, regB, regI, upd, lE, lH, lD, oPE, oPH, oB, sw]))

local macro "simp_m1cL0" : tactic => `(tactic| (
    simp [m1cL0, regB, regI, upd, lE, lH, lD, m1o, oB, sw]))

section
variable (m f : ℕ → ℕ)

theorem m1cL0_val :
    regB m m1cL0 f lE = f (m1o + 1) ∧ regB m m1cL0 f lH = f (m1o + 2) ∧
      regB m m1cL0 f lD = f oB ∧
      (∀ q, q ≠ lE → q ≠ lH → q ≠ lD → regB m m1cL0 f q = f q) := by
  refine ⟨?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩
  · simp_m1cL0
  · simp_m1cL0
  · simp_m1cL0
  · simp only [m1cL0, regB, regI]
    grind

theorem m1cL1_val :
    regB m m1cL1 f lE = f oPE ∧ regB m m1cL1 f lH = f oPH ∧ regB m m1cL1 f lD = f oB ∧
      (∀ q, q ≠ lE → q ≠ lH → q ≠ lD → regB m m1cL1 f q = f q) := by
  refine ⟨?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩
  · simp_m1cL1
  · simp_m1cL1
  · simp_m1cL1
  · simp only [m1cL1, regB, regI]
    grind

theorem m1cL_ok {W : ℕ} : okB W m m1cL0 f ∧ okB W m m1cL1 f := by
  simp only [m1cL0, m1cL1, okB, okI]
  grind

theorem m1cCp_val :
    (∀ i, i < 7 → regB m m1cCp f (r1F + i) = f (brF + i)) ∧
      (∀ q, (q < r1F ∨ r1F + 6 < q) → regB m m1cCp f q = f q) := by
  refine ⟨fun i hi => ?_, fun q hq => ?_⟩
  · interval_cases i <;> simp [m1cCp, regB, regI, upd, r1F, brF, sw]
  · refine_regB_other
    simp only [m1cCp, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]

theorem m1cCp_ok {W : ℕ} : okB W m m1cCp f := by
  simp only [m1cCp, okB, okI]
  grind

end

section
variable (J : Merge.Junction) (Q : Polygon) (N : NF) (k b : ℕ)

theorem stOrig_zero :
    J.stOrig Q N 0 k b = J.shared := by unfold Merge.Junction.stOrig; simp

theorem stOrig_two :
    J.stOrig Q N 2 k b = J.right.top := by unfold Merge.Junction.stOrig; simp

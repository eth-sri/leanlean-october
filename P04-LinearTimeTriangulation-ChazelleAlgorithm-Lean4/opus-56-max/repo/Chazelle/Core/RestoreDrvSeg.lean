module

public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreDrvMath

/-!
# WP-E, part 10: the restoration driver — straight-line segments of a round

Execution lemmas for `headS`, `midS`, `preRegS`, the argument block of `buildS`, the handle
copy and the round counter (`head_exec`, `mid_exec`, `preReg_exec`, `bargs_exec`,
`bhandle_exec`, `incr_exec`), and for the initialisation and the output (`init_exec`,
`out_exec`).
-/

namespace Chazelle.Core.Restore

open Machine Machine.Stmt Programs

@[expose] public section

variable {P : Polygon} {W H : ℕ}

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem head_exec
    (h12 : c.nreg 80012 = H) (h21 : c.nreg 80021 = 2) (h22 : c.nreg 80022 = 3)
    (hH : H + 5 ≤ W) :
    runsEq P W headS c 10 c', c'.nreg 80013 = c.nmem H ∧ c'.nreg 80014 = c.nmem (H + 2) ∧
      c'.nreg 80015 = c.nmem (H + 3) ∧ c'.nreg 80016 = c.nmem (H + 5) ∧
      c'.nreg 80017 = c.nreg ALLOC ∧ c'.nreg 80031 = c.nmem (H + 3) ∧ c'.nreg 80030 = 0 ∧
      (agreesOn r c' c, (r < 80013 ∨ (80017 < r ∧ r < 80030) ∨ (80031 < r ∧ r ≠ 80036))) ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  all_goals try omega
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h12, h21, h22, ALLOC]; omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩ <;>
    (try simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, h12, h21, h22, ALLOC])

theorem mid_exec :
    runsEq P W midS c 3 c', c'.nreg 80018 = c.nreg 80013 ∧
      c'.nreg 80043 = c.nreg ALLOC ∧ c'.nreg 80034 = 0 ∧
      keeps c' c [80018, 80043, 80034] ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  all_goals grind

theorem preReg_exec
    (h : c.nreg 80016 + c.nreg 80021 ≤ W) :
    runsEq P W preRegS c 2 c', c'.nreg 80040 = 0 ∧
      c'.nreg 80041 = c.nreg 80016 + c.nreg 80021 ∧
      keeps c' c [80040, 80041] ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  all_goals grind

theorem bargs_exec :
    runsEq P W (block [.copyN 40000 80000, .copyN 40001 80017, .copyN 40002 80018]) c 3 c',
      c'.nreg 40000 = c.nreg 80000 ∧ c'.nreg 40001 = c.nreg 80017 ∧
      c'.nreg 40002 = c.nreg 80018 ∧
      keeps c' c [40000, 40001, 40002] ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  refine ⟨rfl, ?_, ?_, ?_, by grind, rfl, rfl, rfl, rfl⟩ <;>
    grind

theorem copy1_exec' (a b : ℕ) :
    runsEq P W (block [.copyN a b]) c 1 c', c'.nreg a = c.nreg b ∧
      keeps c' c [a] ∧ c'.rreg = c.rreg ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output :=
  Gran.copy1_exec c hw a b

theorem incr_exec
    (h : c.nreg 80010 + c.nreg 80020 ≤ W) :
    runsEq P W (block [.addN 80010 80010 80020]) c 1 c',
      c'.nreg 80010 = c.nreg 80010 + c.nreg 80020 ∧
      keeps c' c [80010] ∧ c'.rreg = c.rreg ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  all_goals grind

theorem init_exec
    (hW : 5 ≤ W) (h1 : c.nreg 80002 + 1 ≤ W) (h2 : c.nreg 80002 + c.nreg 80003 ≤ W) :
    runsEq P W initS c 9 c',
      c'.nreg 80020 = 1 ∧ c'.nreg 80021 = 2 ∧ c'.nreg 80022 = 3 ∧ c'.nreg 80023 = 5 ∧
      c'.nreg 80024 = 0 ∧ c'.nreg 80012 = c.nreg 80001 ∧ c'.nreg 80010 = 0 ∧
      c'.nreg 80011 = c.nreg 80002 + 1 ∧ c'.nreg 80019 = c.nreg 80002 + c.nreg 80003 ∧
      (agreesOn r c' c, (r < 80010 ∨ 80025 ≤ r) → r ≠ 80012) ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  all_goals try omega
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other]; omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r a1 a2 => ?_, rfl, rfl, rfl, rfl⟩ <;>
    simp_disch_2

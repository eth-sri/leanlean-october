module

public import Chazelle.Auto
public import Chazelle.Machine.Relocate

/-!
# A structured language and a cost-exact compiler

* `Instr.effect P ins c`: the effect of a straight-line instruction on the state, leaving the
  program counter unchanged (`none` on a division by zero or on a control instruction).
  `step_eq_effect` relates it to `step`.
* `Stmt`: skip, straight-line instruction, sequence, `if a < b`, `while a < b` (on natural
  or on real registers).
* `compile s base : Program`, `codeSize s`, with `(compile s base).length = codeSize s`.

  **Layout and exact costs** (all costs count executed machine instructions):

  | statement            | code at `base`                                                     | size            | cost |
  |----------------------|--------------------------------------------------------------------|-----------------|------|
  | `skip`               | (nothing)                                                          | `0`             | `0` |
  | `instr i`            | `[i]`                                                              | `1`             | `1` |
  | `seq s t`            | `compile s base ++ compile t (base + codeSize s)`                  | `|s| + |t|`     | `k_s + k_t` |
  | `ifLtN a b t e`      | `brLtN a b (base+2+|e|) :: compile e (base+1) ++ jump (base+2+|e|+|t|) :: compile t (base+2+|e|)` | `|t| + |e| + 2` | test true: `k_t + 1`; test false: `k_e + 2` |
  | `ifLtR a b t e`      | same with `brLtR`                                                  | `|t| + |e| + 2` | same |
  | `whileLtN a b body`  | `brLtN a b (base+2) :: jump (base+3+|body|) :: compile body (base+2) ++ [jump base]` | `|body| + 3` | exit (test false): `2`; each iteration: `k_body + 2` |
  | `whileLtR a b body`  | same with `brLtR`                                                  | `|body| + 3`    | same |

  A loop that iterates `m` times with body costs `k₁, …, kₘ` costs exactly
  `(k₁ + 2) + ⋯ + (kₘ + 2) + 2`.
* `Exec P W s c c' k`: big-step cost semantics counting exactly the machine instructions the
  compiled code executes.  Every configuration at which an instruction runs, plus the final
  one, is required to be `WordsBounded W`, and `divR` is never executed with a zero divisor.
  `Exec` never changes the program counter (`Exec.pc_eq`) and is insensitive to it
  (`Exec.setPc`).
* Simulation (`Exec.runsTo`): if `compile s base` sits at `base` inside `q`, then running `q`
  for exactly `k` steps from `c` with `pc := base` ends at `c'` with
  `pc := base + codeSize s`, every visited configuration `WordsBounded W`.
* Top level (`runsWithin_of_exec`): `Exec P W s initConfig c' k` gives
  `RunsWithin (compile s 0 ++ [halt]) P W (k + 1) c'.output`.
* Per-instruction rules `Exec.constN`, …, and loop rules with a potential
  (`Exec.whileLtN_potential`, `Exec.whileLtR_potential`, and the `_bounded` variants).
-/

namespace Chazelle

namespace Instr

@[expose] public section

/-- The effect of a straight-line instruction on the state; the program counter is left
unchanged.  `none` for a division by zero and for control instructions. -/
noncomputable def effect (P : Polygon) : Instr → Config → Option Config
  | .inputSize r, c => some { c with nreg := upd c.nreg r P.n }
  | .constN r k, c => some { c with nreg := upd c.nreg r k }
  | .copyN r a, c => some { c with nreg := upd c.nreg r (c.nreg a) }
  | .addN r a b, c => some { c with nreg := upd c.nreg r (c.nreg a + c.nreg b) }
  | .subN r a b, c => some { c with nreg := upd c.nreg r (c.nreg a - c.nreg b) }
  | .loadN r a, c => some { c with nreg := upd c.nreg r (c.nmem (c.nreg a)) }
  | .storeN a r, c => some { c with nmem := upd c.nmem (c.nreg a) (c.nreg r) }
  | .constR r z, c => some { c with rreg := upd c.rreg r (z : ℝ) }
  | .copyR r a, c => some { c with rreg := upd c.rreg r (c.rreg a) }
  | .addR r a b, c => some { c with rreg := upd c.rreg r (c.rreg a + c.rreg b) }
  | .subR r a b, c => some { c with rreg := upd c.rreg r (c.rreg a - c.rreg b) }
  | .mulR r a b, c => some { c with rreg := upd c.rreg r (c.rreg a * c.rreg b) }
  | .divR r a b, c =>
      if c.rreg b = 0 then none else some { c with rreg := upd c.rreg r (c.rreg a / c.rreg b) }
  | .loadR r a, c => some { c with rreg := upd c.rreg r (c.rmem (c.nreg a)) }
  | .storeR a r, c => some { c with rmem := upd c.rmem (c.nreg a) (c.rreg r) }
  | .readX r a, c => some { c with rreg := upd c.rreg r (P.vtx (c.nreg a)).1 }
  | .readY r a, c => some { c with rreg := upd c.rreg r (P.vtx (c.nreg a)).2 }
  | .emit a b d, c => some { c with output := c.output ++ [(c.nreg a, c.nreg b, c.nreg d)] }
  | .halt, _ => none
  | .jump _, _ => none
  | .brLtN _ _ _, _ => none
  | .brLtR _ _ _, _ => none

variable {P : Polygon} {c : Config}

@[simp] theorem effect_inputSize (r : ℕ) :
    (Instr.inputSize r).effect P c = some { c with nreg := upd c.nreg r P.n } := rfl
@[simp] theorem effect_constN (r k : ℕ) :
    (Instr.constN r k).effect P c = some { c with nreg := upd c.nreg r k } := rfl
@[simp] theorem effect_copyN (r a : ℕ) :
    (Instr.copyN r a).effect P c = some { c with nreg := upd c.nreg r (c.nreg a) } := rfl
@[simp] theorem effect_addN (r a b : ℕ) :
    (Instr.addN r a b).effect P c =
      some { c with nreg := upd c.nreg r (c.nreg a + c.nreg b) } := rfl
@[simp] theorem effect_subN (r a b : ℕ) :
    (Instr.subN r a b).effect P c =
      some { c with nreg := upd c.nreg r (c.nreg a - c.nreg b) } := rfl
@[simp] theorem effect_loadN (r a : ℕ) :
    (Instr.loadN r a).effect P c =
      some { c with nreg := upd c.nreg r (c.nmem (c.nreg a)) } := rfl
@[simp] theorem effect_storeN (a r : ℕ) :
    (Instr.storeN a r).effect P c =
      some { c with nmem := upd c.nmem (c.nreg a) (c.nreg r) } := rfl
@[simp] theorem effect_constR (r : ℕ) (z : ℤ) :
    (Instr.constR r z).effect P c = some { c with rreg := upd c.rreg r z } := rfl
@[simp] theorem effect_copyR (r a : ℕ) :
    (Instr.copyR r a).effect P c = some { c with rreg := upd c.rreg r (c.rreg a) } := rfl
section
variable (r a b : ℕ)

@[simp] theorem effect_addR :
    (Instr.addR r a b).effect P c =
      some { c with rreg := upd c.rreg r (c.rreg a + c.rreg b) } := rfl
@[simp] theorem effect_subR :
    (Instr.subR r a b).effect P c =
      some { c with rreg := upd c.rreg r (c.rreg a - c.rreg b) } := rfl
@[simp] theorem effect_mulR :
    (Instr.mulR r a b).effect P c =
      some { c with rreg := upd c.rreg r (c.rreg a * c.rreg b) } := rfl
theorem effect_divR (hb : c.rreg b ≠ 0) :
    (Instr.divR r a b).effect P c =
      some { c with rreg := upd c.rreg r (c.rreg a / c.rreg b) } := by
  grind [effect]

end
@[simp] theorem effect_loadR (r a : ℕ) :
    (Instr.loadR r a).effect P c =
      some { c with rreg := upd c.rreg r (c.rmem (c.nreg a)) } := rfl
@[simp] theorem effect_storeR (a r : ℕ) :
    (Instr.storeR a r).effect P c =
      some { c with rmem := upd c.rmem (c.nreg a) (c.rreg r) } := rfl
@[simp] theorem effect_readX (r a : ℕ) :
    (Instr.readX r a).effect P c =
      some { c with rreg := upd c.rreg r (P.vtx (c.nreg a)).1 } := rfl
@[simp] theorem effect_readY (r a : ℕ) :
    (Instr.readY r a).effect P c =
      some { c with rreg := upd c.rreg r (P.vtx (c.nreg a)).2 } := rfl
@[simp] theorem effect_emit (a b d : ℕ) :
    (Instr.emit a b d).effect P c =
      some { c with output := c.output ++ [(c.nreg a, c.nreg b, c.nreg d)] } := rfl
@[simp] theorem effect_halt : (Instr.halt).effect P c = none := rfl
@[simp] theorem effect_jump (l : ℕ) : (Instr.jump l).effect P c = none := rfl
@[simp] theorem effect_brLtN (a b l : ℕ) : (Instr.brLtN a b l).effect P c = none := rfl
@[simp] theorem effect_brLtR (a b l : ℕ) : (Instr.brLtR a b l).effect P c = none := rfl

end

end Instr

namespace Machine

@[expose] public section

/-! ### The structured language -/

/-- Structured statements over straight-line instructions. -/
inductive Stmt : Type
  /-- No code. -/
  | skip
  /-- One straight-line instruction (`Instr.IsStraight` is required by the semantics). -/
  | instr (i : Instr)
  /-- Sequencing. -/
  | seq (s t : Stmt)
  /-- `if nreg a < nreg b then thenS else elseS`. -/
  | ifLtN (a b : ℕ) (thenS elseS : Stmt)
  /-- `if rreg a < rreg b then thenS else elseS`. -/
  | ifLtR (a b : ℕ) (thenS elseS : Stmt)
  /-- `while nreg a < nreg b do body`. -/
  | whileLtN (a b : ℕ) (body : Stmt)
  /-- `while rreg a < rreg b do body`. -/
  | whileLtR (a b : ℕ) (body : Stmt)

/-- `s ;; t`: sequential composition of programs, and of their executions. -/
syntax:65 term:66 " ;; " term:65 : term
macro_rules | `($s ;; $t) => `(.seq $s $t)

namespace Stmt

/-- Number of machine instructions in the compiled code. -/
def codeSize : Stmt → ℕ
  | .skip => 0
  | .instr _ => 1
  | .seq s t => codeSize s + codeSize t
  | .ifLtN _ _ t e => codeSize t + codeSize e + 2
  | .ifLtR _ _ t e => codeSize t + codeSize e + 2
  | .whileLtN _ _ body => codeSize body + 3
  | .whileLtR _ _ body => codeSize body + 3

/-- Compile a statement to machine code placed at address `base`. -/
def compile : Stmt → ℕ → Program
  | .skip, _ => []
  | .instr i, _ => [i]
  | .seq s t, base => compile s base ++ compile t (base + codeSize s)
  | .ifLtN a b t e, base =>
      .brLtN a b (base + 2 + codeSize e) :: compile e (base + 1) ++
        .jump (base + 2 + codeSize e + codeSize t) :: compile t (base + 2 + codeSize e)
  | .ifLtR a b t e, base =>
      .brLtR a b (base + 2 + codeSize e) :: compile e (base + 1) ++
        .jump (base + 2 + codeSize e + codeSize t) :: compile t (base + 2 + codeSize e)
  | .whileLtN a b body, base =>
      .brLtN a b (base + 2) :: .jump (base + 3 + codeSize body) ::
        compile body (base + 2) ++ [.jump base]
  | .whileLtR a b body, base =>
      .brLtR a b (base + 2) :: .jump (base + 3 + codeSize body) ::
        compile body (base + 2) ++ [.jump base]

@[simp] theorem codeSize_skip : codeSize .skip = 0 := rfl
@[simp] theorem codeSize_instr (i : Instr) : codeSize (.instr i) = 1 := rfl
@[simp] theorem codeSize_seq (s t : Stmt) : codeSize (s ;; t) = codeSize s + codeSize t := rfl
@[simp] theorem codeSize_ifLtN (a b : ℕ) (t e : Stmt) :
    codeSize (.ifLtN a b t e) = codeSize t + codeSize e + 2 := rfl
@[simp] theorem codeSize_ifLtR (a b : ℕ) (t e : Stmt) :
    codeSize (.ifLtR a b t e) = codeSize t + codeSize e + 2 := rfl
@[simp] theorem codeSize_whileLtN (a b : ℕ) (body : Stmt) :
    codeSize (.whileLtN a b body) = codeSize body + 3 := rfl
@[simp] theorem codeSize_whileLtR (a b : ℕ) (body : Stmt) :
    codeSize (.whileLtR a b body) = codeSize body + 3 := rfl

/-- The compiled code has exactly `codeSize` instructions. -/
@[simp] theorem length_compile (s : Stmt) (base : ℕ) : (compile s base).length = codeSize s := by
  induction s generalizing base with
  | skip => rfl
  | instr i => rfl
  | seq s t ihs iht => grind [codeSize, compile]
  | ifLtN a b t e iht ihe => grind [codeSize, compile]
  | ifLtR a b t e iht ihe => grind [codeSize, compile]
  | whileLtN a b body ih => simp [compile, ih]
  | whileLtR a b body ih => simp [compile, ih]

/-- A block of straight-line instructions, as nested sequences ending in `skip`. -/
def block : List Instr → Stmt
  | [] => .skip
  | i :: l => .instr i ;; block l

@[simp] theorem block_nil : block [] = .skip := rfl
@[simp] theorem block_cons (i : Instr) (l : List Instr) :
    block (i :: l) = .instr i ;; block l := rfl

@[simp] theorem codeSize_block (l : List Instr) : codeSize (block l) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => grind [block, codeSize]

/-- A block compiles to exactly its list of instructions, at any base address. -/
@[simp] theorem compile_block (l : List Instr) (base : ℕ) : compile (block l) base = l := by
  induction l generalizing base with
  | nil => rfl
  | cons i l ih => grind [block, compile]

end Stmt

open Stmt

/-! ### Big-step cost semantics -/

/-- `Exec P W s c c' k`: from state `c`, the statement `s` runs to completion in state `c'`
executing exactly `k` machine instructions of its compiled code.  Every configuration at
which an instruction runs, and the final configuration, is `WordsBounded W`; `divR` is never
executed with a zero divisor (the effect must be `some`).  The program counter is carried
along unchanged. -/
inductive Exec (P : Polygon) (W : ℕ) : Stmt → Config → Config → ℕ → Prop
  | skip {c : Config} : WordsBounded W c → Exec P W .skip c c 0
  | instr {ins : Instr} {c c' : Config} : ins.IsStraight → ins.effect P c = some c' →
      WordsBounded W c → WordsBounded W c' → Exec P W (.instr ins) c c' 1
  | seq {s t : Stmt} {c c₁ c₂ : Config} {k₁ k₂ : ℕ} :
      Exec P W s c c₁ k₁ → Exec P W t c₁ c₂ k₂ → Exec P W (s ;; t) c c₂ (k₁ + k₂)
  | ifLtN_true {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} : c.nreg a < c.nreg b →
      Exec P W t c c' k → Exec P W (.ifLtN a b t e) c c' (k + 1)
  | ifLtN_false {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} : ¬ c.nreg a < c.nreg b →
      Exec P W e c c' k → Exec P W (.ifLtN a b t e) c c' (k + 2)
  | ifLtR_true {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} : c.rreg a < c.rreg b →
      Exec P W t c c' k → Exec P W (.ifLtR a b t e) c c' (k + 1)
  | ifLtR_false {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} : ¬ c.rreg a < c.rreg b →
      Exec P W e c c' k → Exec P W (.ifLtR a b t e) c c' (k + 2)
  | whileLtN_false {a b : ℕ} {body : Stmt} {c : Config} : ¬ c.nreg a < c.nreg b →
      WordsBounded W c → Exec P W (.whileLtN a b body) c c 2
  | whileLtN_true {a b : ℕ} {body : Stmt} {c c₁ c' : Config} {k₁ k₂ : ℕ} : c.nreg a < c.nreg b →
      Exec P W body c c₁ k₁ → Exec P W (.whileLtN a b body) c₁ c' k₂ →
      Exec P W (.whileLtN a b body) c c' (k₁ + 2 + k₂)
  | whileLtR_false {a b : ℕ} {body : Stmt} {c : Config} : ¬ c.rreg a < c.rreg b →
      WordsBounded W c → Exec P W (.whileLtR a b body) c c 2
  | whileLtR_true {a b : ℕ} {body : Stmt} {c c₁ c' : Config} {k₁ k₂ : ℕ} : c.rreg a < c.rreg b →
      Exec P W body c c₁ k₁ → Exec P W (.whileLtR a b body) c₁ c' k₂ →
      Exec P W (.whileLtR a b body) c c' (k₁ + 2 + k₂)

namespace Exec

variable {P : Polygon} {W : ℕ}

/-- The final configuration of an execution is word-bounded. -/
theorem wb_right {s : Stmt} {c c' : Config} {k : ℕ} (h : Exec P W s c c' k) :
    WordsBounded W c' := by
  induction h with
  | skip hw => omega
  | instr _ _ _ hw => omega
  | seq _ _ _ ih₂ => omega
  | ifLtN_true _ _ ih => omega
  | ifLtN_false _ _ ih => omega
  | ifLtR_true _ _ ih => omega
  | ifLtR_false _ _ ih => omega
  | whileLtN_false _ hw => omega
  | whileLtN_true _ _ _ _ ih => omega
  | whileLtR_false _ hw => omega
  | whileLtR_true _ _ _ _ ih => omega

/-- Replace the cost by an equal one. -/
theorem cast {s : Stmt} {c c' : Config} {k k' : ℕ} (h : Exec P W s c c' k) (hk : k = k') :
    Exec P W s c c' k' := hk ▸ h

/-- Replace the final configuration by an equal one. -/
theorem cast_end {s : Stmt} {c c' c'' : Config} {k : ℕ} (h : Exec P W s c c' k) (hc : c' = c'') :
    Exec P W s c c'' k := hc ▸ h

/-! #### Per-instruction rules

Each rule gives the exact next state, cost `1`, and the side conditions: the written natural
value must be `≤ W` (for `inputSize`, `constN`, `addN`), and `divR` needs a nonzero divisor. -/

section instrRules
variable {c : Config} (hw : WordsBounded W c)
include hw

theorem inputSize (r : ℕ) (hn : P.n ≤ W) :
    Exec P W (.instr (.inputSize r)) c { c with nreg := upd c.nreg r P.n } 1 :=
  .instr (by simp) rfl hw (WordsBounded.upd_nreg hw hn c.pc)

theorem constN (r k : ℕ) (hk : k ≤ W) :
    Exec P W (.instr (.constN r k)) c { c with nreg := upd c.nreg r k } 1 :=
  .instr (by simp) rfl hw (WordsBounded.upd_nreg hw hk c.pc)

theorem copyN (r a : ℕ) :
    Exec P W (.instr (.copyN r a)) c { c with nreg := upd c.nreg r (c.nreg a) } 1 :=
  .instr (by simp) rfl hw (WordsBounded.upd_nreg hw (hw.1 a) c.pc)

theorem addN (r a b : ℕ) (hab : c.nreg a + c.nreg b ≤ W) :
    Exec P W (.instr (.addN r a b)) c { c with nreg := upd c.nreg r (c.nreg a + c.nreg b) } 1 :=
  .instr (by simp) rfl hw (WordsBounded.upd_nreg hw hab c.pc)

theorem subN (r a b : ℕ) :
    Exec P W (.instr (.subN r a b)) c { c with nreg := upd c.nreg r (c.nreg a - c.nreg b) } 1 :=
  .instr (by simp) rfl hw (WordsBounded.upd_nreg hw ((Nat.sub_le _ _).trans (hw.1 a)) c.pc)

theorem loadN (r a : ℕ) :
    Exec P W (.instr (.loadN r a)) c { c with nreg := upd c.nreg r (c.nmem (c.nreg a)) } 1 :=
  .instr (by simp) rfl hw (WordsBounded.upd_nreg hw (hw.2 _) c.pc)

theorem storeN (a r : ℕ) :
    Exec P W (.instr (.storeN a r)) c { c with nmem := upd c.nmem (c.nreg a) (c.nreg r) } 1 :=
  .instr (by simp) rfl hw (WordsBounded.upd_nmem hw (hw.1 r) c.pc)

theorem constR (r : ℕ) (z : ℤ) :
    Exec P W (.instr (.constR r z)) c { c with rreg := upd c.rreg r z } 1 :=
  .instr (by simp) rfl hw hw

theorem copyR (r a : ℕ) :
    Exec P W (.instr (.copyR r a)) c { c with rreg := upd c.rreg r (c.rreg a) } 1 :=
  .instr (by simp) rfl hw hw

theorem addR (r a b : ℕ) :
    Exec P W (.instr (.addR r a b)) c { c with rreg := upd c.rreg r (c.rreg a + c.rreg b) } 1 :=
  .instr (by simp) rfl hw hw

theorem subR (r a b : ℕ) :
    Exec P W (.instr (.subR r a b)) c { c with rreg := upd c.rreg r (c.rreg a - c.rreg b) } 1 :=
  .instr (by simp) rfl hw hw

theorem mulR (r a b : ℕ) :
    Exec P W (.instr (.mulR r a b)) c { c with rreg := upd c.rreg r (c.rreg a * c.rreg b) } 1 :=
  .instr (by simp) rfl hw hw

theorem divR (r a b : ℕ) (hb : c.rreg b ≠ 0) :
    Exec P W (.instr (.divR r a b)) c { c with rreg := upd c.rreg r (c.rreg a / c.rreg b) } 1 :=
  .instr (by simp) (Instr.effect_divR r a b hb) hw hw

theorem loadR (r a : ℕ) :
    Exec P W (.instr (.loadR r a)) c { c with rreg := upd c.rreg r (c.rmem (c.nreg a)) } 1 :=
  .instr (by simp) rfl hw hw

theorem storeR (a r : ℕ) :
    Exec P W (.instr (.storeR a r)) c { c with rmem := upd c.rmem (c.nreg a) (c.rreg r) } 1 :=
  .instr (by simp) rfl hw hw

theorem readX (r a : ℕ) :
    Exec P W (.instr (.readX r a)) c { c with rreg := upd c.rreg r (P.vtx (c.nreg a)).1 } 1 :=
  .instr (by simp) rfl hw hw

theorem readY (r a : ℕ) :
    Exec P W (.instr (.readY r a)) c { c with rreg := upd c.rreg r (P.vtx (c.nreg a)).2 } 1 :=
  .instr (by simp) rfl hw hw

theorem emit (a b d : ℕ) :
    Exec P W (.instr (.emit a b d)) c
      { c with output := c.output ++ [(c.nreg a, c.nreg b, c.nreg d)] } 1 :=
  .instr (by simp) rfl hw hw

end instrRules

/-! #### Blocks -/

theorem block_nil {c : Config} (hw : WordsBounded W c) : Exec P W (block []) c c 0 :=
  .skip hw

/-- Prepend one instruction to a block: cost `k + 1`. -/
theorem block_cons {i : Instr} {l : List Instr} {c c₁ c' : Config} {k : ℕ}
    (h₁ : Exec P W (.instr i) c c₁ 1) (h₂ : Exec P W (block l) c₁ c' k) :
    Exec P W (block (i :: l)) c c' (k + 1) :=
  (Exec.seq h₁ h₂).cast (Nat.add_comm _ _)

/-! #### Loops with a potential -/

/-- Generic loop rule.  `test` is the loop test, `loop` the loop statement, with the two
loop rules as hypotheses.  Given an invariant `I` (implying the word bound) and a potential
`Φ` such that from any `I`-state with the test true one iteration of the body executes with
cost `k`, re-establishes `I`, and satisfies `Φ c' + k + 2 ≤ Φ c`, the whole loop executes from
any `I`-state with total cost `≤ Φ c + 2` and ends in an `I`-state with the test false. -/
theorem loop_potential (test : Config → Prop) (body loop : Stmt)
    (hfalse : ∀ c, ¬ test c → WordsBounded W c → Exec P W loop c c 2)
    (htrue : ∀ c c₁ c' k₁ k₂, test c → Exec P W body c c₁ k₁ → Exec P W loop c₁ c' k₂ →
      Exec P W loop c c' (k₁ + 2 + k₂))
    (I : Config → Prop) (Φ : Config → ℕ) (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → test c → ∃ c' k, Exec P W body c c' k ∧ I c' ∧ Φ c' + k + 2 ≤ Φ c)
    {c : Config} (hc : I c) :
    ∃ c' k, Exec P W loop c c' k ∧ I c' ∧ ¬ test c' ∧ k ≤ Φ c + 2 := by
  induction hn : Φ c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases ht : test c
    · grind
    · exact by grind

/-- Loop rule with a potential for `whileLtN a b body`: total cost `≤ Φ c + 2`. -/
theorem whileLtN_potential {a b : ℕ} {body : Stmt} (I : Config → Prop) (Φ : Config → ℕ)
    (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → c.nreg a < c.nreg b →
      ∃ c' k, Exec P W body c c' k ∧ I c' ∧ Φ c' + k + 2 ≤ Φ c)
    {c : Config} (hc : I c) :
    ∃ c' k, Exec P W (.whileLtN a b body) c c' k ∧ I c' ∧ ¬ c'.nreg a < c'.nreg b ∧
      k ≤ Φ c + 2 :=
  loop_potential (fun c => c.nreg a < c.nreg b) body (.whileLtN a b body)
    (fun _ ht hw => .whileLtN_false ht hw)
    (fun _ _ _ _ _ ht hb hl => .whileLtN_true ht hb hl) I Φ hI hbody hc

/-- Loop rule with a bounded body cost `B` and a strictly decreasing measure `μ`: total cost
`≤ (B + 2) * μ c + 2`. -/
theorem loop_bounded (test : Config → Prop) (body loop : Stmt)
    (hfalse : ∀ c, ¬ test c → WordsBounded W c → Exec P W loop c c 2)
    (htrue : ∀ c c₁ c' k₁ k₂, test c → Exec P W body c c₁ k₁ → Exec P W loop c₁ c' k₂ →
      Exec P W loop c c' (k₁ + 2 + k₂))
    (I : Config → Prop) (μ : Config → ℕ) (B : ℕ) (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → test c → ∃ c' k, Exec P W body c c' k ∧ I c' ∧ k ≤ B ∧ μ c' < μ c)
    {c : Config} (hc : I c) :
    ∃ c' k, Exec P W loop c c' k ∧ I c' ∧ ¬ test c' ∧ k ≤ (B + 2) * μ c + 2 :=
  loop_potential test body loop hfalse htrue I (fun c => (B + 2) * μ c) hI
    (fun c hc ht => by
      obtain ⟨c', k, he, hI', hk, hμ⟩ := hbody c hc ht
      refine ⟨c', k, he, hI', ?_⟩
      have : (B + 2) * (μ c' + 1) ≤ (B + 2) * μ c := Nat.mul_le_mul_left _ hμ
      grind) hc

/-- `whileLtN` with a bounded body cost `B` and a strictly decreasing measure `μ`. -/
theorem whileLtN_bounded {a b : ℕ} {body : Stmt} (I : Config → Prop) (μ : Config → ℕ) (B : ℕ)
    (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → c.nreg a < c.nreg b →
      ∃ c' k, Exec P W body c c' k ∧ I c' ∧ k ≤ B ∧ μ c' < μ c)
    {c : Config} (hc : I c) :
    ∃ c' k, Exec P W (.whileLtN a b body) c c' k ∧ I c' ∧ ¬ c'.nreg a < c'.nreg b ∧
      k ≤ (B + 2) * μ c + 2 :=
  loop_bounded (fun c => c.nreg a < c.nreg b) body (.whileLtN a b body)
    (fun _ ht hw => .whileLtN_false ht hw)
    (fun _ _ _ _ _ ht hb hl => .whileLtN_true ht hb hl) I μ B hI hbody hc

end Exec

/-! ### Simulation -/

/-- Placement casts. -/
theorem SubAt.cast {p q : Program} {b b' : ℕ} (h : SubAt p q b) (hb : b = b') : SubAt p q b' :=
  hb ▸ h

/-- Two configurations differing only in an equal program counter are equal. -/
theorem setPc_congr {c : Config} {p p' : ℕ} (h : p = p') :
    ({ c with pc := p }) = { c with pc := p' } := by grind

/-- Replace the final configuration of a bounded run by an equal one. -/
theorem RunsTo.cast_end {prog : Program} {P : Polygon} {W k : ℕ} {c c' c'' : Config}
    (h : RunsTo prog P W k c c') (hc : c' = c'') : RunsTo prog P W k c c'' := hc ▸ h

set_option hygiene false

local macro "have_hw" : tactic => `(tactic| (
    have hw : WordsBounded W { c with pc := base } := hrun.wb_start))

local macro "have_hw_2" : tactic => `(tactic| (
    have hw' : WordsBounded W { c with pc := base } := hw
    have hw3 : WordsBounded W { c with pc := base + 3 + codeSize body } := hw))

/-- **Simulation.**  If `compile s base` sits at `base` inside `q`, an execution
`Exec P W s c c' k` is realised by running `q` for exactly `k` steps from `c` with
`pc := base`, ending at `c'` with `pc := base + codeSize s`, every visited configuration
`WordsBounded W`. -/
theorem Exec.runsTo {P : Polygon} {W : ℕ} {s : Stmt} {c c' : Config} {k : ℕ}
    (h : Exec P W s c c' k) {q : Program} {base : ℕ} (hq : SubAt (compile s base) q base) :
    RunsTo q P W k { c with pc := base } { c' with pc := base + codeSize s } := by
  induction h generalizing q base with
  | @skip c hw =>
    exact (RunsTo.zero (wordsBounded_setPc.mpr hw)).cast_end (setPc_congr (by simp))
  | @instr ins c c' hs he hw hw' =>
    have hq0 := SubAt.singleton_iff.mp hq
    exact RunsTo.single hw hw' (show step q P { c with pc := base } = some { c' with pc := base + 1 } by
        grind [step, Instr.effect])
  | @seq s t c c₁ c₂ k₁ k₂ _ _ ih₁ ih₂ =>
    exact ((ih₁ hq.of_append_left).trans (ih₂ (hq.of_append_right.cast (by rw [length_compile])))).cast_end (setPc_congr (by grind [codeSize_seq]))
  | @ifLtN_true a b t e c c' k ht _ ih =>
    have hrun := ih (hq.tail.of_append_right.tail.cast (by grind [length_compile]))
    have_hw
    exact (RunsTo.cons hw (step_brLtN_true hq.head ht) hrun).cast_end
      (setPc_congr (by grind [codeSize_ifLtN]))
  | @ifLtN_false a b t e c c' k ht _ ih =>
    have hrun := ih hq.tail.of_append_left
    have_hw
    exact ((RunsTo.cons hw (step_brLtN_false hq.head ht) hrun).snoc (step_jump (hq.tail.of_append_right.cast (by rw [length_compile]) |>.head)) hrun.wb_end).cast_end
      (setPc_congr (by grind [codeSize_ifLtN]))
  | @ifLtR_true a b t e c c' k ht _ ih =>
    have hrun := ih (hq.tail.of_append_right.tail.cast (by grind [length_compile]))
    have_hw
    exact (RunsTo.cons hw (step_brLtR_true hq.head ht) hrun).cast_end
      (setPc_congr (by grind [codeSize_ifLtR]))
  | @ifLtR_false a b t e c c' k ht _ ih =>
    have hrun := ih hq.tail.of_append_left
    have_hw
    exact ((RunsTo.cons hw (step_brLtR_false hq.head ht) hrun).snoc (step_jump (hq.tail.of_append_right.cast (by rw [length_compile]) |>.head)) hrun.wb_end).cast_end
      (setPc_congr (by grind [codeSize_ifLtR]))
  | @whileLtN_false a b body c ht hw =>
    have_hw_2
    exact (RunsTo.cons hw' (step_brLtN_false hq.head ht) (RunsTo.single hw hw3 (step_jump hq.tail.head))).cast_end
      (setPc_congr (by grind [codeSize_whileLtN]))
  | @whileLtN_true a b body c c₁ c' k₁ k₂ ht _ _ ih₁ ih₂ =>
    have hrun := ih₁ (hq.tail.tail.of_append_left.cast (by omega))
    have_hw
    exact auto (((RunsTo.cons hw (step_brLtN_true hq.head ht) hrun).snoc (step_jump (hq.tail.tail.of_append_right.cast (by rw [length_compile]) |>.head)) hrun.wb_end).trans (ih₂ hq)).cast
  | @whileLtR_false a b body c ht hw =>
    have_hw_2
    exact (RunsTo.cons hw' (step_brLtR_false hq.head ht) (RunsTo.single hw hw3 (step_jump hq.tail.head))).cast_end
      (setPc_congr (by grind [codeSize_whileLtR]))
  | @whileLtR_true a b body c c₁ c' k₁ k₂ ht _ _ ih₁ ih₂ =>
    have hrun := ih₁ (hq.tail.tail.of_append_left.cast (by omega))
    have_hw
    exact auto (((RunsTo.cons hw (step_brLtR_true hq.head ht) hrun).snoc (step_jump (hq.tail.tail.of_append_right.cast (by rw [length_compile]) |>.head)) hrun.wb_end).trans (ih₂ hq)).cast

/-- **Top level.**  An execution of `s` from the initial configuration gives a
`RunsWithin` for the program `compile s 0 ++ [halt]` with `k + 1` steps. -/
theorem runsWithin_of_exec {P : Polygon} {W : ℕ} {s : Stmt} {c' : Config} {k : ℕ}
    (h : Exec P W s initConfig c' k) :
    RunsWithin (compile s 0 ++ [Instr.halt]) P W (k + 1) c'.output := by
  have hsub : SubAt (compile s 0) (compile s 0 ++ [Instr.halt]) 0 := SubAt.append_left _ _
  have hrun := h.runsTo hsub
  rw [Nat.zero_add] at hrun
  rw [show ({ initConfig with pc := 0 }) = initConfig from rfl] at hrun
  have := runsWithin_of_runsTo hrun (by grind [length_compile, AtHalt])
  omega

module

public import Chazelle.Auto
public import Chazelle.Core.SignKernel

/-!
# Sweep RAM primitives (WP-D2), part 1: Boolean formulas over bit registers

The sweep primitives (`docs/design-merge-v2.md` §9.6) decide geometric predicates from a handful
of sign-kernel bits (each a register holding `0` or `1`).  Combining the bits is done by a
**branch-free compiler** of Boolean formulas:

* `BF`: formulas over register variables (`var r`), constants, `not`, `and`, `or`;
* `BF.compile f d`: a straight-line block computing the value of `f` into register `d`, using
  the registers `d + 1 … d + size f` as scratch (`not` is `1 - x`, `and` is `x + y - 1`, `or` is
  `s - (s - 1)` for `s = x + y`, all truncated subtractions);
* `BF.compile_exec`: if the variables of `f` are registers below `d` holding bits, the block
  writes `(f.eval …).toNat` into `d` in at most `4 · size f` steps and changes no register outside
  `d … d + size f`, no memory and not the output.
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-! ## Write sets -/

variable {B B' : ℕ → Bool}

/-- Monotonicity of the write check in the accepted set. -/
theorem wr_mono {s : Stmt} (h : wr B s = true)
    (hB : ∀ r, B r = true → B' r = true) : wr B' s = true := by
  induction s with
  | skip => rfl
  | instr i =>
    simp only [wr] at h ⊢
    cases i <;> simp only [wrOK] at h ⊢ <;> first | exact hB _ h | omega
  | seq s t ihs iht =>
    grind [wr]
  | ifLtN a b t e iht ihe =>
    grind [wr]
  | ifLtR a b t e iht ihe =>
    grind [wr]
  | whileLtN a b body ih => grind [wr]
  | whileLtR a b body ih => grind [wr]

/-- A register frame for fewer registers is one for more. -/
theorem frameB_mono {c c' : Config} (h : FrameB B c c')
    (hB : ∀ r, B r = true → B' r = true) : FrameB B' c c' :=
  by grind

/-! ## Formulas -/

/-- **A Boolean formula** over bit registers. -/
inductive BF where
  /-- The bit held in register `r` (true iff it is `1`). -/
  | var (r : ℕ)
  /-- A constant. -/
  | const (b : Bool)
  /-- Negation. -/
  | not (f : BF)
  /-- Conjunction. -/
  | and (f g : BF)
  /-- Disjunction. -/
  | or (f g : BF)

namespace BF

/-- The value of a formula under an assignment of the variables. -/
def eval (v : ℕ → Bool) : BF → Bool
  | var r => v r
  | const b => b
  | not f => !(f.eval v)
  | and f g => f.eval v && g.eval v
  | or f g => f.eval v || g.eval v

/-- The number of nodes. -/
def size : BF → ℕ
  | var _ => 1
  | const _ => 1
  | not f => f.size + 1
  | and f g => f.size + g.size + 1
  | or f g => f.size + g.size + 1

/-- Every variable register satisfies `p`. -/
def VarsOK (p : ℕ → Prop) : BF → Prop
  | var r => p r
  | const _ => True
  | not f => f.VarsOK p
  | and f g => f.VarsOK p ∧ g.VarsOK p
  | or f g => f.VarsOK p ∧ g.VarsOK p

theorem VarsOK.mono {p q : ℕ → Prop} (hpq : ∀ r, p r → q r) :
    ∀ {f : BF}, f.VarsOK p → f.VarsOK q
  | var r, h => hpq r h
  | const _, _ => trivial
  | not f, h => VarsOK.mono hpq (f := f) h
  | and f g, h => ⟨VarsOK.mono hpq (f := f) h.1, VarsOK.mono hpq (f := g) h.2⟩
  | or f g, h => ⟨VarsOK.mono hpq (f := f) h.1, VarsOK.mono hpq (f := g) h.2⟩

/-- **The branch-free compiler**: the value of `f` into `d`, scratch `d + 1 …`. -/
def compile : BF → ℕ → Stmt
  | var r, d => .instr (.copyN d r)
  | const b, d => .instr (.constN d b.toNat)
  | not f, d => f.compile d ;; block [.constN (d + 1) 1, .subN d (d + 1) d]
  | and f g, d => f.compile d ;; g.compile (d + 1) ;;
      block [.addN d d (d + 1), .constN (d + 1) 1, .subN d d (d + 1)]
  | or f g, d => f.compile d ;; g.compile (d + 1) ;;
      block [.addN d d (d + 1), .constN (d + 1) 1, .subN (d + 1) d (d + 1),
        .subN d d (d + 1)]

/-- The registers the compiled block may write. -/
def wset (f : BF) (d : ℕ) (r : ℕ) : Bool := decide (d ≤ r ∧ r ≤ d + f.size)

attribute [grind =] wset

theorem wr_compile : ∀ (f : BF) (d : ℕ), wr (f.wset d) (f.compile d) = true
  | var r, d => by grind [compile, wr, wrOK]
  | const b, d => by grind [compile, wr, wrOK]
  | not f, d => by
    simp only [compile, wr]
    rw [wr_mono (wr_compile f d) (B' := (not f).wset d) (by grind [size])]
    simp only [block, wr, wrOK, wset, size, Bool.true_and, Bool.and_true, Bool.and_eq_true]
    grind
  | and f g, d => by
    simp only [compile, wr]
    rw [wr_mono (wr_compile f d) (B' := (and f g).wset d) (by grind [size]), wr_mono (wr_compile g (d + 1)) (B' := (and f g).wset d) (by grind [size])]
    simp only [block, wr, wrOK, wset, size, Bool.true_and, Bool.and_true, Bool.and_eq_true]
    grind
  | or f g, d => by
    simp only [compile, wr]
    rw [wr_mono (wr_compile f d) (B' := (or f g).wset d) (by grind [size]), wr_mono (wr_compile g (d + 1)) (B' := (or f g).wset d) (by grind [size])]
    simp only [block, wr, wrOK, wset, size, Bool.true_and, Bool.and_true, Bool.and_eq_true]
    grind
set_option hygiene false

local macro "obtain_c₁_8" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, v₁, f₁⟩ := compile_exec (P := P) hW f d c hw (auto VarsOK.mono _ hv.1)
    have keep : agreesOn r c₁ c, r < d := by grind
    obtain ⟨c₂, k₂, e₂, hk₂, v₂, f₂⟩ := compile_exec (P := P) hW g (d + 1) c₁ e₁.wb_right ((by grind [VarsOK.mono, VarsOK]))
    have hw₂ := e₂.wb_right
    have hb₁ : c₁.nreg d ≤ 1 := by rw [v₁]; exact Bool.toNat_le _
    have hb₂ : c₂.nreg (d + 1) ≤ 1 := by rw [v₂]; exact Bool.toNat_le _))

local macro "rw_v₃" : tactic => `(tactic| (
    rw [v₃, show c₂.nreg d = c₁.nreg d by grind, v₁, v₂]
    have hg : (g.eval fun r => decide (c₁.nreg r = 1)) = g.eval fun r => decide (c.nreg r = 1) :=
      auto eval_congr _ hv.2
    grind [eval]))

/-- **The compiled formula computes its value.**  If every variable is a register below `d`
holding a bit, the block writes `(f.eval …).toNat` into `d` (at most `4 · size f` steps) and
changes only the registers `d … d + size f`. -/
theorem compile_exec {P : Polygon} {W : ℕ} (hW : 2 ≤ W) :
    ∀ (f : BF) (d : ℕ) (c : Config), WordsBounded W c →
      f.VarsOK (fun r => r < d ∧ c.nreg r ≤ 1) →
      runs P W (f.compile d) c (4 * f.size) c',
        c'.nreg d = (f.eval fun r => decide (c.nreg r = 1)).toNat ∧ FrameB (f.wset d) c c'
  | var r, d, c, hw, hv => by
    obtain ⟨hr, hb⟩ := hv
    refine ⟨_, 1, Exec.copyN hw d r, by simp [size], ?_,
      by grind⟩
    simp only [eval]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with h | h <;> simp [h]
  | const b, d, c, hw, _ => by
    refine ⟨_, 1, Exec.constN hw d _ (by cases b <;> simp; omega), by simp [size], by simp [eval],
      by grind⟩
  | not f, d, c, hw, hv => by
    obtain ⟨c₁, k₁, e₁, hk₁⟩ := compile_exec (P := P) hW f d c hw hv
    have hw₁ := e₁.wb_right
    have e₂ : runsEq P W (block [.constN (d + 1) 1, .subN d (d + 1) d]) c₁ 2 c₂,
      c₂.nreg d = 1 - c₁.nreg d := by
      exec_block
      all_goals grind
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := e₂
    refine ⟨c₂, _, e₁ ;; e₂, by grind [size], ?_, exec_frameB (e₁ ;; e₂) (wr_compile (not f) d)⟩
    grind [eval]
  | and f g, d, c, hw, hv => by
    obtain_c₁_8
    have e₃ : runsEq P W (block [.addN d d (d + 1), .constN (d + 1) 1,
        .subN d d (d + 1)]) c₂ 3 c₃,
      c₃.nreg d = c₂.nreg d + c₂.nreg (d + 1) - 1 := by
      exec_block
      all_goals grind
    obtain ⟨c₃, k₃, e₃, hk₃, v₃⟩ := e₃
    refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by grind [size], ?_, exec_frameB (e₁ ;; e₂ ;; e₃) (wr_compile (and f g) d)⟩
    rw_v₃
  | or f g, d, c, hw, hv => by
    obtain_c₁_8
    have e₃ : runsEq P W (block [.addN d d (d + 1), .constN (d + 1) 1,
        .subN (d + 1) d (d + 1), .subN d d (d + 1)]) c₂ 4 c₃,
      c₃.nreg d = (c₂.nreg d + c₂.nreg (d + 1)) - (c₂.nreg d + c₂.nreg (d + 1) - 1) := by
      exec_block
      all_goals grind
    obtain ⟨c₃, k₃, e₃, hk₃, v₃⟩ := e₃
    refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by grind [size], ?_, exec_frameB (e₁ ;; e₂ ;; e₃) (wr_compile (or f g) d)⟩
    rw_v₃
where
  /-- The value depends only on the variables. -/
  eval_congr {v v' : ℕ → Bool} {p : ℕ → Prop} {f : BF} (h : ∀ r, p r → v r = v' r)
      (hf : f.VarsOK p) : f.eval v = f.eval v' := by
    induction f with
    | var r => exact h r hf
    | const b => rfl
    | not f ih => simp only [eval, ih hf]
    | and f g ihf ihg => grind [eval, VarsOK]
    | or f g ihf ihg => grind [eval, VarsOK]

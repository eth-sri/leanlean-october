module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTOps

/-!
# WP-E, the candidate test on the RAM, part 9: composing run steps

`RS P W c₀ s c K Q`: from `c`, the statement `s` runs in at most `K` steps to a configuration
satisfying the run invariant and `Q`, within the relative frame of the run.  The combinators
(`RS.seq`, `RS.ifT`, `RS.ifF`, `RS.while`, …) compose such facts; `RS.reg` covers one register
instruction on a scratch register of band `bRestore` (`Scr`), `RS.op` a step of a model
operation (`TStep`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim

variable {r v q K K' a b : ℕ} {f : ℕ → ℕ} {s t e body : Stmt} {Q Q' : Config → Prop}

/-- **A run step**: `s` runs from `c` in at most `K` steps to a configuration of the run
satisfying `Q`. -/
def RS (P : Polygon) (W : ℕ) (c₀ : Config) (s : Stmt) (c : Config) (K : ℕ)
    (Q : Config → Prop) : Prop :=
  ∃ c' k, Exec P W s c c' k ∧ k ≤ K ∧ TInv W c₀ c' ∧ RF dBands (c₀.nreg ALLOC) c c' k ∧ Q c'

theorem bit01 {c : Config} {p : Prop} (h : BitIs c r p) :
    (c.nreg r = 0 ∧ ¬ p) ∨ (c.nreg r = 1 ∧ p) := by
  grind [BitIs]

theorem upd_eq : upd f r v r = v := by grind

theorem upd_ne (h : q ≠ r) : upd f r v q = f q := by grind

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem RS.mono (h : RS P W c₀ s c K Q)
    (hK : K ≤ K') (hQ : ∀ c', Q c' → Q' c') : RS P W c₀ s c K' Q' := by
  grind [RS]

theorem RS.seq {s t : Stmt} {K₁ K₂ : ℕ} {Q₁ Q₂ : Config → Prop} (h₁ : RS P W c₀ s c K₁ Q₁)
    (h₂ : ∀ c₁, TInv W c₀ c₁ → c₁.nreg ALLOC ≤ c.nreg ALLOC + K₁ → Q₁ c₁ →
      RS P W c₀ t c₁ K₂ Q₂) : RS P W c₀ (.seq s t) c (K₁ + K₂) Q₂ := by
  obtain_c₁_2

theorem RS.ifT
    (ht : c.nreg a < c.nreg b) (h : RS P W c₀ t c K Q) : RS P W c₀ (.ifLtN a b t e) c (K + 2) Q := by
  obtain_c_2
  exact_c_9

theorem RS.ifF
    (ht : ¬ c.nreg a < c.nreg b) (h : RS P W c₀ e c K Q) :
    RS P W c₀ (.ifLtN a b t e) c (K + 2) Q := by
  obtain_c_2
  exact_c_10

theorem RS.skip {K : ℕ} {Q : Config → Prop} (hI : TInv W c₀ c) (hq : Q c) :
    RS P W c₀ .skip c K Q :=
  ⟨c, 0, .skip hI.hw, by omega, hI, RF.refl c 0, hq⟩

/-- **A step of a model operation.** -/
theorem RS.op
    (h : ∃ c' k, Exec P W s c c' k ∧ k ≤ K ∧ Q c' ∧ TStep W c₀ c c' k) :
    RS P W c₀ s c K (fun c' => Q c' ∧ agreesOn q c' c, 80000 ≤ q → q < 90000) := by
  grind [RS, TStep]

/-- A scratch or output register of the test (band `bRestore` from `83010` on, off the constants
`83020 … 83023`). -/
def Scr (r : ℕ) : Prop := 83010 ≤ r ∧ r < 90000 ∧ (r < 83020 ∨ 83024 ≤ r)

attribute [grind =] Scr

section
variable (hI : TInv W c₀ c) (hr : Scr r)
include hI hr

/-- **One register instruction** on a scratch register. -/
theorem RS.reg {i : Instr}
    (hex : Exec P W (.instr i) c { c with nreg := upd c.nreg r v } 1) :
    RS P W c₀ (.instr i) c 1 (fun c' => c'.nreg = upd c.nreg r v) := by
  obtain ⟨hI'⟩ := auto hI.regs (k := 1) hex.wb_right
    _ rfl rfl rfl rfl
  grind [RS]

theorem RS.const (hv : v ≤ W) :
    RS P W c₀ (.instr (.constN r v)) c 1 (fun c' => c'.nreg = upd c.nreg r v) :=
  RS.reg hI hr (Exec.constN hI.hw r v hv)

theorem RS.copy :
    RS P W c₀ (.instr (.copyN r a)) c 1 (fun c' => c'.nreg = upd c.nreg r (c.nreg a)) :=
  RS.reg hI hr (Exec.copyN hI.hw r a)

theorem RS.add (hab : c.nreg a + c.nreg b ≤ W) :
    RS P W c₀ (.instr (.addN r a b)) c 1 (fun c' => c'.nreg = upd c.nreg r (c.nreg a + c.nreg b)) :=
  RS.reg hI hr (Exec.addN hI.hw r a b hab)

end

/-- **A loop**: an invariant `I` and a measure `μ`; each iteration costs at most `Kb` and lowers
`μ`.  The allocator must leave room for all iterations. -/
theorem RS.while (I : Config → Prop) (μ : Config → ℕ) (Kb : ℕ)
    (hpos : ∀ c, I c → c.nreg a < c.nreg b → 0 < μ c)
    (hbody : ∀ c, TInv W c₀ c → I c → c.nreg a < c.nreg b → c.nreg ALLOC + Kb ≤ W →
      RS P W c₀ body c Kb fun c' => I c' ∧ μ c' < μ c)
    (hI : TInv W c₀ c) (hc : I c) (hroom : c.nreg ALLOC + (Kb + 2) * μ c ≤ W) :
    RS P W c₀ (.whileLtN a b body) c ((Kb + 2) * μ c + 2)
      (fun c' => I c' ∧ ¬ c'.nreg a < c'.nreg b) := by
  induction_hn_2

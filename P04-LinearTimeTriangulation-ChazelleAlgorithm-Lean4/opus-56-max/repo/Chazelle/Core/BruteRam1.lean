module

public import Chazelle.Auto
public import Chazelle.Core.BruteSig

/-!
# WP-K on the RAM, part 1: constants and the top index

Registers of band `bBrute = 18` (`180000 + i`):

| reg | content |
|---|---|
| `180000, 180001, 180002` | inputs `a`, `m`, `γ`; `180003` the output |
| `180010` | `n` |
| `180011` | `1` |
| `180012` | `2m` |
| `180013` | the top index `T` (computed by `topS`) |
| `180014` | the orientation bit |
| `180015` | the tour start `S` |
| `180016, 180017, 180018` | the allocator at entry `A₀`, the model descriptor `A₀ + 4`, the chord list `A₀ + 10` |
| `180019, 180024` | the number of triples written and the next address |
| `180020 … 180022` | the top-index scan |
| `180023, 180025` | `m + 1`, `2m + 1` |
| `180026, 180027, 180028` | the constants `3`, `6`, `0` |
| `180030 …` | the main loop and the far-end scan |

`initS` sets the constants; `topS` scans the chain for the highest vertex (`topS_exec`: the
result is `C.topIdx`, by distinct heights).
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {C : Chain} {k W d x y t a b m : ℕ} {P : Polygon}

section
variable (hk : C.s + k < C.P.n)
include hk

/-- A chain vertex is the vertex `s + k` of the host (no wrap-around). -/
theorem vertex_eq : C.vertex k = C.P.vtx (C.s + k) := by
  unfold Chain.vertex Chain.edgeIdx; rw [Nat.mod_eq_of_lt hk]

theorem edgeIdx_eq : C.edgeIdx k = C.s + k := by
  unfold Chain.edgeIdx; rw [Nat.mod_eq_of_lt hk]

end

/-- The write set of the brute-force procedure's own statements: the kernel's registers and
band `18`. -/
def Bm (r : ℕ) : Bool := Bk r || decide (180000 ≤ r ∧ r < 190000)

attribute [grind =] Bm

theorem frameB_mono {B B' : ℕ → Bool} {c c' : Config} (h : FrameB B c c')
    (hB : ∀ r, B' r = false → B r = false) : FrameB B' c c' :=
  by grind

/-! ## Constants -/

/-- The constants. -/
def initS : Stmt :=
  block [.inputSize 180010, .constN 180011 1, .addN 180012 180001 180001, .copyN 180016 9999,
    .constN 180026 3, .constN 180027 6, .constN 180028 0, .addN 180023 180001 180011,
    .addN 180025 180012 180011]

theorem initS_exec (c : Config) (hw : WordsBounded W c)
    (hW : P.n + 2 * c.nreg 180001 + 7 ≤ W) :
    runsEq P W initS c 9 c', c'.nreg 180010 = P.n ∧ c'.nreg 180011 = 1 ∧
      c'.nreg 180012 = 2 * c.nreg 180001 ∧ c'.nreg 180016 = c.nreg 9999 ∧
      c'.nreg 180026 = 3 ∧ c'.nreg 180027 = 6 ∧ c'.nreg 180028 = 0 ∧
      c'.nreg 180023 = c.nreg 180001 + 1 ∧ c'.nreg 180025 = 2 * c.nreg 180001 + 1 ∧
      FrameB (fun r => decide (180010 ≤ r ∧ r < 180030)) c c' := by
  exec_block
  · omega
  · omega
  · grind
  · omega
  · omega
  · omega
  · grind
  · grind
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, by grind, rfl, rfl, rfl⟩⟩
    all_goals first
      | (simp (disch := omega) only [Config.nreg_mk, Machine.upd_same, Machine.upd_other]; omega)
      | simp (disch := omega) only [Config.nreg_mk, Machine.upd_same, Machine.upd_other]
      | skip
    simp only [decide_eq_false_iff_not] at hr
    simp (disch := omega) only [Config.nreg_mk, Machine.upd_other]


/-! ## Boolean operations on bit registers (`180011` holds `1`) -/

/-- `d := x ∧ y` (`x + y - 1`). -/
def andS (d x y : ℕ) : Stmt := block [.addN d x y, .subN d d 180011]

/-- `d := x ∨ y` (`x + y - (x + y - 1)`), with scratch `t`. -/
def orS (d x y t : ℕ) : Stmt := block [.addN d x y, .subN t d 180011, .subN d d t]

/-- `d := ¬ x` (`1 - x`). -/
def notS (d x : ℕ) : Stmt := block [.subN d 180011 x]

section
variable (hW : 2 ≤ W) (c : Config) (hw : WordsBounded W c) (hd : d ≠ 180011)
include hW hw hd

theorem andS_exec
    (h1 : c.nreg 180011 = 1) (hx : c.nreg x ≤ 1)
    (hy : c.nreg y ≤ 1) :
    runsEq P W (andS d x y) c 2 c', c'.nreg d = c.nreg x + c.nreg y - 1 ∧
      FrameB (fun r => decide (r = d)) c c' := by
  exec_block
  all_goals grind

theorem orS_exec
    (ht : t ≠ 180011) (hdt : d ≠ t) (h1 : c.nreg 180011 = 1)
    (hx : c.nreg x ≤ 1) (hy : c.nreg y ≤ 1) :
    runsEq P W (orS d x y t) c 3 c',
      c'.nreg d = (c.nreg x + c.nreg y) - (c.nreg x + c.nreg y - 1) ∧
      FrameB (fun r => decide (r = d ∨ r = t)) c c' := by
  exec_block
  all_goals grind

end

theorem notS_exec (c : Config) (hw : WordsBounded W c)
 (_hd : d ≠ 180011) (h1 : c.nreg 180011 = 1) :
    runsEq P W (notS d x) c 1 c', c'.nreg d = 1 - c.nreg x ∧
      FrameB (fun r => decide (r = d)) c c' := by
  exec_block
  grind

/-! ## The top index -/

/-- One step of the top-index scan: compare `v_best` with `v_k`, keep the higher. -/
def topBody : Stmt :=
  block [.addN 180021 180000 180013, .addN 180022 180000 180020] ;;
    testS 1 (.v 180021) (.v 180022) (.v 180021) 180029 ;;
      .ifLtN 180029 180011 .skip (.instr (.copyN 180013 180020)) ;;
        .instr (.addN 180020 180020 180011)

/-- The top-index scan. -/
def topS : Stmt :=
  block [.constN 180013 0, .constN 180020 1] ;; .whileLtN 180020 180023 topBody

/-- The write set of the scan. -/
def Btop (r : ℕ) : Bool :=
  Bk r || decide (r = 180013 ∨ (180020 ≤ r ∧ r < 180023) ∨ r = 180029)

attribute [grind =] Btop

section
variable (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
  (h0 : c.nreg 180000 = a) (h11 : c.nreg 180011 = 1)
include hG hW hw h0 h11

theorem topBody_exec
    (h13 : c.nreg 180013 = b) (h20 : c.nreg 180020 = k) (hb : a + b < P.n) (hk : a + k < P.n) :
    runs P W topBody c 253 c', FrameB Btop c c' ∧
      c'.nreg 180020 = k + 1 ∧
      c'.nreg 180013 = if (P.sheared.vtx (a + b)).2 < (P.sheared.vtx (a + k)).2 then k else b := by
  obtain ⟨c₁, k₁, e₁, hk₁, q21, q22, R₁⟩ : runsEq P W (block [.addN 180021 180000 180013, .addN 180022 180000 180020]) c 2 c₁,
    c₁.nreg 180021 = a + b ∧ c₁.nreg 180022 = a + k ∧ FrameB Btop c c₁ ∧
      keeps c₁ c [180021, 180022] := by
    exec_block
    all_goals grind
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, bit₂, sig₂⟩ := auto testS_exec hG hW (op := 1) _
    (x := .v 180021) (y := .v 180022) (z := .v 180021) (d := 180029) (auto Or.inr)
    (auto Or.inr) (auto Or.inr) c₁ e₁.wb_right
    (by grind [SymPt.Lt, Src.pt]) (by grind [SymPt.Lt, Src.pt])
    (by grind [SymPt.Lt, Src.pt])
  simp only [Src.pt, SymPt.eval, SignTest, q21, q22] at sig₂
  have c11 : c₂.nreg 180011 = 1 := by
    grind
  have c13 : c₂.nreg 180013 = b := by grind
  obtain ⟨c₃, k₃, e₃, hk₃⟩ : runs P W (.ifLtN 180029 180011 .skip (.instr (.copyN 180013 180020))) c₂ 3 c₃,
    c₃.nreg 180013 = (if (P.sheared.vtx (a + b)).2 < (P.sheared.vtx (a + k)).2 then k else b) ∧
      c₃.nreg 180020 = k ∧ FrameB Btop c₂ c₃ := by
    by_cases ht : (P.sheared.vtx (a + b)).2 < (P.sheared.vtx (a + k)).2
    · have h1 := sig₂.2 ht
      refine ⟨_, _, auto .ifLtN_false _ (Exec.copyN e₂.wb_right 180013 180020), le_refl _,
        ?_, ?_, by grind⟩
      all_goals grind
    · have h1 : c₂.nreg 180029 = 0 := by grind
      exact ⟨_, _, auto .ifLtN_true _ (.skip e₂.wb_right), by omega,
        by grind, by grind, FrameB.refl _ _⟩
  refine ⟨_, _, e₁ ;; e₂ ;; e₃ ;; auto Exec.addN e₃.wb_right 180020 180020 180011, by omega, ?_, ?_, ?_⟩
  all_goals grind

/-- **The top-index scan**: register `180013` receives the index of the highest vertex among
`v_a, …, v_{a+m}` (at most `254 m + 256` steps). -/
theorem topS_exec
    (h23 : c.nreg 180023 = m + 1) (ham : a + m < P.n) :
    runs P W topS c (255 * m + 257) c', FrameB Btop c c' ∧
      c'.nreg 180013 ≤ m ∧
      ∀ i, i ≤ m → (P.sheared.vtx (a + i)).2 ≤ (P.sheared.vtx (a + c'.nreg 180013)).2 := by
  obtain ⟨c₁, k₁, e₁, hk₁, q13, q20, R₁⟩ : runsEq P W (block [.constN 180013 0, .constN 180020 1]) c 2 c₁,
    c₁.nreg 180013 = 0 ∧ c₁.nreg 180020 = 1 ∧ FrameB Btop c c₁ := by
    exec_block
    all_goals grind
  let I : Config → Prop := fun d => WordsBounded W d ∧ FrameB Btop c d ∧
    1 ≤ d.nreg 180020 ∧ d.nreg 180020 ≤ m + 1 ∧ d.nreg 180013 < d.nreg 180020 ∧
    ∀ i, i < d.nreg 180020 → (P.sheared.vtx (a + i)).2 ≤ (P.sheared.vtx (a + d.nreg 180013)).2
  obtain ⟨c₂, k₂, e₂, ⟨w₂, F₂, h₁⟩, hex, hk₂⟩ :=
    auto Exec.whileLtN_bounded (W := W) (a := 180020) I
      (fun d => m + 1 - d.nreg 180020) 253 _
      (by
        intro d ⟨wd, Fd, d1, d2, d3, d4⟩ hlt
        rw [show d.nreg 180023 = m + 1 by grind] at hlt
        obtain ⟨d', k', e', hk', F', q20'⟩ := auto topBody_exec hG hW d wd
          (by rw [(show ∀ d r, FrameB Btop c d → Btop r = false → d.nreg r = c.nreg r by grind) d _ Fd (by decide), h0]) _ rfl rfl
        refine ⟨d', k', e', ⟨e'.wb_right, Fd.trans F', by omega, by omega, ?_, ?_⟩, hk', by omega⟩
        all_goals grind)
      ⟨e₁.wb_right, R₁, by grind⟩
  rw [show c₂.nreg 180023 = m + 1 by grind] at hex
  refine ⟨c₂, _, e₁ ;; e₂, ?_, F₂, by grind⟩
  omega

module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamClus

/-!
# Lemma 3.6 (WP-H), RAM part 8: the abscissa of a chord endpoint

A chord endpoint is stored as a walk position `(w, h + 1)`.  Its abscissa is `-r` on the left
side of the box (`w = 1`, class `0`), `r` on the right side (`w = 3`, class `2`), and otherwise
(class `1`) the abscissa of a symbolic point of `Q`: the point of the chain edge of the tour edge
`w` at the height of `h`, or the top vertex (for the slit edges).

`xpS` computes the class (register `120122`) and the symbolic point (`120123 …`) from `w`
(`120120`) and `h` (`120121`).  Main result: `xpS_exec`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK WalkKey OracleQ

@[expose] public section

variable {n w h W v0 v2 K1 : ℕ}

/-- The class of the endpoint on walk edge `w`: `0` left box side, `2` right box side, `1`
otherwise. -/
def xpClass (w : ℕ) : ℕ := if w = 1 then 0 else if w = 3 then 2 else 1

attribute [grind =] xpClass

open Classical in
/-- The symbolic point with the abscissa of the endpoint `(w, h + 1)` (class `1`). -/
noncomputable def xpSym (C : Chain) (V : QV) (n w h : ℕ) : SymPt :=
  if 6 ≤ w ∧ w < 2 * V.m + 6 then .onEdge (eIdx n V.s (tci C (w - 6))) h else .vtx V.tv

/-- The vertex part. -/
def xpVtx : Stmt := block [.constN 120123 0, .copyN 120124 120022]

/-- The edge part: the chain edge of the tour edge `w - 6`, its edge of `Q`, and the height. -/
def xpEdge : Stmt :=
  block [.subN 120127 120120 120028, .addN 120127 120127 120021] ;;
    modSub 120127 120019 ;;
      .ifLtN 120127 120016 (.instr (.copyN 120126 120127))
          (block [.subN 120126 120019 120011, .subN 120126 120126 120127]) ;;
        .instr (.addN 120126 120126 120015) ;;
          modSub 120126 120010 ;;
            block [.constN 120123 1, .copyN 120124 120126, .copyN 120125 120121]

/-- **The class and symbolic point of the endpoint** `(w, h + 1)`. -/
def xpS : Stmt :=
  ifEq 120120 120011 (.instr (.constN 120122 0))
    (.instr (.constN 120126 3) ;;
      ifEq 120120 120126 (.instr (.constN 120122 2))
        (.instr (.constN 120122 1) ;;
          .ifLtN 120120 120028 xpVtx (.ifLtN 120120 120029 xpEdge xpVtx)))

/-- The registers written by `xpS`. -/
def BX (r : ℕ) : Bool := decide (120122 ≤ r ∧ r ≤ 120127)

attribute [grind =] BX

theorem wr_xpS : wr BX xpS = true := by decide

theorem xpSym_lt {C : Chain} {V : QV} (hn : 0 < n) (htv : V.tv < n) (hh : h < n) :
    (xpSym C V n w h).Lt n := by
  unfold xpSym
  split_ifs
  · exact ⟨Nat.mod_lt _ hn, hh⟩
  · exact htv

theorem xpVtx_exec {P : Polygon} (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runsEq P W xpVtx c 2 c', c'.nreg 120123 = 0 ∧ c'.nreg 120124 = c.nreg 120022 ∧
      keeps c' c [120123, 120124] := by
  exec_block
  all_goals grind

theorem xpEdge_exec {P : Polygon} (hW : 4 * P.n + 8 ≤ W) {C : Chain} {V : QV}
    (hv : QVOK P C V) (c : Config) (hw : WordsBounded W c) (hq : QConst P V c)
    (h6 : 6 ≤ c.nreg 120120) (hE : c.nreg 120120 < 2 * V.m + 6) :
    runs P W xpEdge c 20 c', c'.nreg 120123 = 1 ∧
      c'.nreg 120124 = eIdx P.n V.s (tci C (c.nreg 120120 - 6)) ∧
      c'.nreg 120125 = c.nreg 120121 ∧
      (agreesOn r c' c, r < 120123 ∨ 120127 < r) := by
  have_hmn
  have_hsS
  obtain ⟨w, hwdef⟩ : ∃ w, c.nreg 120120 = w := by grind
  rw [hwdef] at h6 hE ⊢
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, r₁⟩ : runsEq P W (block [.subN 120127 120120 120028, .addN 120127 120127 120021]) c 2 c₁,
    c₁.nreg 120127 = w - 6 + V.sS ∧ keeps c₁ c [120127] := by
    exec_block
    · config_simp; rw [hq.six, hq.sS, hwdef]; rw [hv.m] at hE; omega
    · refine_rfl
      · config_simp; rw [hq.six, hq.sS, hwdef]
      · upd_solve
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, r₂, -⟩ := auto modSub_exec (P := P) (r := 120127) (nr := 120019)
    _ c₁ e₁.wb_right (by rwd [v₁, r₁, hq.twoM, hv.m]; rw [hv.m] at hE; omega)
  rwd [v₁, r₁, hq.twoM, hv.m] at v₂
  have htj : c₂.nreg 120127 = tj C (w - 6) := by
    rw [v₂]; unfold tj; rw [← hv.sS, Nat.add_comm]
  have R₂ : keeps c₂ c [120127] := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, r₃⟩ : runs P W (.ifLtN 120127 120016 (.instr (.copyN 120126 120127))
        (block [.subN 120126 120019 120011, .subN 120126 120126 120127])) c₂ 4 c₃,
    c₃.nreg 120126 = tci C (w - 6) ∧ keeps c₃ c₂ [120126] := by
    have_hm2_3
    · refine_auto
    · have w₂ := e₂.wb_right
      obtain ⟨c₃, k₃, e₃, hk₃, v₃, r₃⟩ : runsEq P W (block [.subN 120126 120019 120011, .subN 120126 120126 120127]) c₂ 2 c₃,
        c₃.nreg 120126 = 2 * C.m - 1 - tj C (w - 6) ∧
          keeps c₃ c₂ [120126] := by
        exec_block
        refine_rfl
        · config_simp
          rwd [R₂, R₂, hq.twoM, hq.one, htj, hv.m]
        · upd_solve
      refine ⟨c₃, _, auto .ifLtN_false, by omega, ?_, r₃⟩
      grind [tci]
  have hci := tci_lt C (w - 6)
  obtain ⟨c₄, e₄, v₄, r₄, -⟩ := add_exec (P := P) e₃.wb_right 120126 120126 120015 (by rwd [v₃, r₃, R₂, hq.s]; have := hv.s_lt; omega)
  rwd [v₃, r₃, R₂, hq.s] at v₄
  obtain ⟨c₅, k₅, e₅, hk₅, v₅, r₅, -⟩ := auto modSub_exec (P := P) (r := 120126) (nr := 120010)
    _ c₄ e₄.wb_right (by
      rwd [v₄, r₄, r₃, R₂, hq.n]
      have := hv.s_lt; omega)
  rwd [v₄, r₄, r₃, R₂, hq.n] at v₅
  obtain ⟨c₆, k₆, e₆, hk₆, v₆⟩ : runsEq P W (block [.constN 120123 1, .copyN 120124 120126, .copyN 120125 120121]) c₅ 3 c₆,
    (c₆.nreg 120123 = 1 ∧ c₆.nreg 120124 = c₅.nreg 120126 ∧ c₆.nreg 120125 = c₅.nreg 120121 ∧
        keeps c₆ c₅ [120123, 120124, 120125]) := by
    have w₅ := e₅.wb_right
    exec_block
    all_goals grind
  obtain ⟨x123, x124⟩ := v₆
  refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by omega, x123, ?_, ?_, by grind⟩
  all_goals grind

open Classical in
/-- **The class and symbolic point of the endpoint** `(w, h + 1)` (`w` in `120120`, `h` in
`120121`). -/
theorem xpS_exec {P : Polygon} (hW : 4 * P.n + 8 ≤ W) {C : Chain} {V : QV}
    (hv : QVOK P C V) (c : Config) (hw : WordsBounded W c) (hq : QConst P V c) :
    runs P W xpS c 40 c', FrameB BX c c' ∧
      c'.nreg 120122 = xpClass (c.nreg 120120) ∧
      (xpClass (c.nreg 120120) = 1 →
        c'.SymPtIn 120123 (xpSym C V P.n (c.nreg 120120) (c.nreg 120121))) := by
  suffices H : ∃ c' k, Exec P W xpS c c' k ∧ k ≤ 40 ∧
      c'.nreg 120122 = xpClass (c.nreg 120120) ∧
      (xpClass (c.nreg 120120) = 1 →
        c'.SymPtIn 120123 (xpSym C V P.n (c.nreg 120120) (c.nreg 120121))) by
    obtain ⟨c', k, ex, hk, h1, h2⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex wr_xpS, h1, h2⟩
  obtain ⟨w, hwdef⟩ : ∃ w, c.nreg 120120 = w := by grind
  rw [hwdef]
  by_cases h1 : w = 1
  · obtain ⟨c₁, e₁, v₁, -⟩ := auto const_exec (P := P) hw 120122 0
    refine ⟨c₁, _, ifEq_eq_exec (by rw [hwdef, hq.one, h1]) e₁, by omega, ?_, ?_⟩
    all_goals grind
  obtain ⟨c₁, e₁, v₁⟩ := auto const_exec (P := P) hw 120126 3
  by_cases h3 : w = 3
  · obtain ⟨c₂, e₂, v₂, -⟩ := auto const_exec (P := P) e₁.wb_right 120122 2
    obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec (a := 120120) (b := 120011)
      (S := .instr (.constN 120122 0))
      (by rw [hwdef, hq.one]; omega)
      (e₁ ;; ifEq_eq_exec (a := 120120) (b := 120126)
        (T := .instr (.constN 120122 1) ;; _)
        (by grind) e₂)
    refine ⟨c₂, k', ex', by omega, ?_, ?_⟩
    all_goals grind
  rw [show xpClass w = 1 by grind]
  obtain ⟨c₂, e₂, v₂, r₂⟩ := auto const_exec (P := P) e₁.wb_right 120122 1
  have hq₂ : QConst P V c₂ := auto hq.congr
  have x120 : c₂.nreg 120120 = w := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, s₃⟩ : runs P W (.ifLtN 120120 120028 xpVtx (.ifLtN 120120 120029 xpEdge xpVtx)) c₂ 23 c₃,
    c₃.nreg 120122 = 1 ∧ c₃.SymPtIn 120123 (xpSym C V P.n w (c.nreg 120121)) := by
    have vtxcase : ¬ (6 ≤ w ∧ w < 2 * V.m + 6) → ∀ d, WordsBounded W d →
        d.nreg 120122 = 1 → d.nreg 120022 = V.tv → runsEq P W xpVtx d 2 d',
          d'.nreg 120122 = 1 ∧ d'.SymPtIn 120123 (xpSym C V P.n w (c.nreg 120121)) := by
      intro hn d hd h22 htv
      obtain ⟨d'⟩ := auto xpVtx_exec (P := P) d
      grind [Config.SymPtIn, xpSym]
    by_cases h6 : w < 6
    · obtain ⟨d', k, ex, hk, a, b⟩ := auto vtxcase _ c₂ e₂.wb_right v₂ hq₂.tv
      exact ⟨d', _, .ifLtN_true (by rw [x120, hq₂.six]; omega) ex, by omega, a, b⟩
    by_cases hE : w < 2 * V.m + 6
    · obtain ⟨d', k, ex, hk⟩ := auto xpEdge_exec hW hv c₂ e₂.wb_right
      refine ⟨d', _, .ifLtN_false (by rw [x120, hq₂.six]; omega)
        (.ifLtN_true (by rw [x120, hq₂.tEnd]; omega) ex), by omega,
        by grind, ?_⟩
      grind [Config.SymPtIn, xpSym]
    · obtain ⟨d', k, ex, hk, a, b⟩ := auto vtxcase _ c₂ e₂.wb_right v₂ hq₂.tv
      exact ⟨d', _, .ifLtN_false (by rw [x120, hq₂.six]; omega)
        (.ifLtN_false (by rw [x120, hq₂.tEnd]; omega) ex), by omega, a, b⟩
  obtain ⟨k₄, ex₄, hk₄⟩ := auto ifEq_ne_exec (a := 120120) (b := 120126)
    (S := .instr (.constN 120122 2))
    _
    (e₂ ;; e₃)
  obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec (b := 120011)
    (S := .instr (.constN 120122 0)) (by rw [hwdef, hq.one]; omega) (e₁ ;; ex₄)
  exact ⟨c₃, k', ex', by omega, v₃, fun _ => s₃⟩

/-! ## Comparisons of an endpoint -/

/-- Decide by the class: `v0` for class `0`, `S1` for class `1`, `v2` for class `2` (bit in
`120128`). -/
def clsDec (v0 v2 : ℕ) (S1 : Stmt) : Stmt :=
  .ifLtN 120122 120011 (.instr (.constN 120128 v0))
    (.ifLtN 120122 120048 S1 (.instr (.constN 120128 v2)))

/-- The endpoint is ahead of the origin (rightwards): `z.1 < x`. -/
def gtZ1 : Stmt :=
  .ifLtN 120025 120048
    (sgnS 0 (.regs 120025) (.regs 120123) (.vtx 120022) ;; .instr (.copyN 120128 10010))
    (.instr (.copyN 120128 120024))

/-- The endpoint is ahead of the origin (leftwards): `x < z.1`. -/
def ltZ1 : Stmt :=
  .ifLtN 120025 120048
    (sgnS 0 (.regs 120123) (.regs 120025) (.vtx 120022) ;; .instr (.copyN 120128 10010))
    (.instr (.subN 120128 120011 120024))

/-- The endpoint comes before the hit `120051` (rightwards): `x < x_D`. -/
def ltD1 : Stmt :=
  sgnS 0 (.regs 120123) (.edge 120051 120023) (.vtx 120022) ;; .instr (.copyN 120128 10010)

/-- The endpoint comes before the hit `120051` (leftwards): `x_D < x`. -/
def gtD1 : Stmt :=
  sgnS 0 (.edge 120051 120023) (.regs 120123) (.vtx 120022) ;; .instr (.copyN 120128 10010)

/-- **`z.1 < x`** for the endpoint `(w, h + 1)`. -/
def gtZS : Stmt := xpS ;; clsDec 0 1 gtZ1
/-- **`x < z.1`** for the endpoint `(w, h + 1)`. -/
def ltZS : Stmt := xpS ;; clsDec 1 0 ltZ1
/-- **`x < x_D`** for the endpoint `(w, h + 1)`. -/
def ltDS : Stmt := xpS ;; clsDec 1 0 ltD1
/-- **`x_D < x`** for the endpoint `(w, h + 1)`. -/
def gtDS : Stmt := xpS ;; clsDec 0 1 gtD1

/-- The registers written by the comparisons. -/
def BX2 (r : ℕ) : Bool := Bk r || decide (120122 ≤ r ∧ r ≤ 120128)

attribute [grind =] BX2

theorem wr_gtZS : wr BX2 gtZS = true := by decide
theorem wr_ltZS : wr BX2 ltZS = true := by decide
theorem wr_ltDS : wr BX2 ltDS = true := by decide
theorem wr_gtDS : wr BX2 gtDS = true := by decide

section Sem
variable (P : Polygon) (C : Chain) (V : QV)

/-- The abscissa of the class-`1` endpoint `(w, h + 1)`. -/
noncomputable def xpX (w h : ℕ) : ℝ := ((xpSym C V P.n w h).eval P.sheared).1

/-- **`z.1 < x`** in the sense of the program (the box sides are `∓∞`; a box origin is on the
side the ray comes from). -/
def EndGtZ (w h : ℕ) : Prop :=
  xpClass w = 2 ∨ (xpClass w = 1 ∧
    match V.zo with
    | none => V.σb = 1
    | some z => z.1 < xpX P C V w h)

/-- **`x < z.1`** in the sense of the program. -/
def EndLtZ (w h : ℕ) : Prop :=
  xpClass w = 0 ∨ (xpClass w = 1 ∧
    match V.zo with
    | none => V.σb ≠ 1
    | some z => xpX P C V w h < z.1)

/-- **`x < x_D`** in the sense of the program (`x_D` the point of edge `eD`). -/
def EndLtD (eD w h : ℕ) : Prop :=
  xpClass w = 0 ∨ (xpClass w = 1 ∧ xpX P C V w h < xe P.sheared eD V.hz)

/-- **`x_D < x`** in the sense of the program. -/
def EndGtD (eD w h : ℕ) : Prop :=
  xpClass w = 2 ∨ (xpClass w = 1 ∧ xe P.sheared eD V.hz < xpX P C V w h)

end Sem

/-! ### Execution of the comparisons -/

theorem xpClass_le (w : ℕ) : xpClass w ≤ 2 := by grind

/-- **Deciding by the class.** -/
theorem clsDec_exec {P : Polygon} (hW : 3 ≤ W) (hv0 : v0 ≤ 1) (hv2 : v2 ≤ 1)
    {S1 : Stmt} {R1 : Prop} (c : Config) (hw : WordsBounded W c) (hone : c.nreg 120011 = 1)
    (htwo : c.nreg 120048 = 2) (hcl : c.nreg 120122 ≤ 2)
    (hS1 : c.nreg 120122 = 1 → runs P W S1 c K1 c', c'.nreg 120128 ≤ 1 ∧
      (c'.nreg 120128 = 1 ↔ R1)) :
    runs P W (clsDec v0 v2 S1) c (K1 + 5) c', c'.nreg 120128 ≤ 1 ∧
      (c'.nreg 120128 = 1 ↔ (c.nreg 120122 = 0 ∧ v0 = 1) ∨ (c.nreg 120122 = 1 ∧ R1) ∨
        (c.nreg 120122 = 2 ∧ v2 = 1)) := by
  unfold clsDec
  by_cases h0 : c.nreg 120122 < 1
  · obtain ⟨c₁, e₁, v₁, -⟩ := auto const_exec (P := P) hw 120128 v0
    refine ⟨c₁, _, auto .ifLtN_true, by omega, by omega, ?_⟩
    omega
  by_cases h1 : c.nreg 120122 < 2
  · obtain ⟨c₁, k₁, e₁, hk₁, b₁, v₁⟩ := auto hS1
    refine ⟨c₁, _, auto .ifLtN_false _ (auto .ifLtN_true),
      by omega, b₁, ?_⟩
    grind
  · obtain ⟨c₁, e₁, v₁, -⟩ := auto const_exec (P := P) hw 120128 v2
    refine ⟨c₁, _, auto .ifLtN_false _ (auto .ifLtN_false),
      by omega, by omega, ?_⟩
    omega

/-- The class-`1` point and the constants after `xpS`. -/
theorem after_xp {P : Polygon} (hW : 4 * P.n + 8 ≤ W) {C : Chain} {V : QV}
    (hv : QVOK P C V) (c : Config) (hw : WordsBounded W c) (hq : QConst P V c) :
    runs P W xpS c 40 c₁, FrameB BX c c₁ ∧ QConst P V c₁ ∧
      c₁.nreg 120122 = xpClass (c.nreg 120120) ∧
      (xpClass (c.nreg 120120) = 1 →
        c₁.SymPtIn 120123 (xpSym C V P.n (c.nreg 120120) (c.nreg 120121))) := by
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, v₁, s₁⟩ := xpS_exec hW hv c hw hq
  exact ⟨c₁, k₁, e₁, hk₁, f₁, auto hq.frame, v₁, s₁⟩

set_option hygiene false

local macro "obtain_c₁_8" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, f₁, hq₁, v₁, s₁⟩ := after_xp hW hv c hw hq))

local macro "obtain_c₃_3" : tactic => `(tactic| (
    obtain ⟨c₃, e₃, v₃, -⟩ := copy_exec e₂.wb_right 120128 10010
    refine ⟨c₃, _, .ifLtN_true (by rw [hq₁.two]; omega) (e₂ ;; e₃), by omega,
      by omega, ?_⟩))

local macro "obtain_c₃_4" : tactic => `(tactic| (
    obtain ⟨c₃, e₃, v₃, -⟩ := copy_exec e₂.wb_right 120128 10010
    refine ⟨c₃, _, e₂ ;; e₃, by omega, by omega, ?_⟩
    rw [v₃, g₂]))

/-- **`z.1 < x`.** -/
theorem gtZS_exec {P : Polygon} (hG : P.GoodEnv) (hW : 4 * P.n + 8 ≤ W) {C : Chain}
    {V : QV} (hv : QVOK P C V) (htv : V.tv < P.n) (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hh : c.nreg 120121 < P.n) :
    runs P W gtZS c 300 c', FrameB BX2 c c' ∧ c'.nreg 120128 ≤ 1 ∧
      (c'.nreg 120128 = 1 ↔ EndGtZ P C V (c.nreg 120120) (c.nreg 120121)) := by
  obtain_c₁_8
  obtain ⟨c₂, k₂, e₂, hk₂, b₂, v₂⟩ := auto clsDec_exec (v0 := 0) (v2 := 1) (S1 := gtZ1)
    (K1 := 250) (R1 := match V.zo with
      | none => V.σb = 1
      | some z => z.1 < xpX P C V (c.nreg 120120) (c.nreg 120121)) _ _
    _ c₁ e₁.wb_right hq₁.one hq₁.two _ (by
      intro hc1
      rw [v₁] at hc1
      rcases hq₁.org with ⟨hk2, hzo⟩ | ⟨hk2, p, hp, hpin, hzo⟩
      · obtain ⟨c₂, e₂, v₂, -⟩ := copy_exec (P := P) e₁.wb_right 120128 120024
        refine ⟨c₂, _, .ifLtN_false (by rw [hk2, hq₁.two]; omega) e₂, by omega, ?_, ?_⟩
        · rw [v₂, hq₁.σb]; exact hv.σb_le
        · rw [v₂, hq₁.σb, hzo]
      · obtain ⟨c₂, k₂, e₂, hk₂, -, b₂⟩ := sgnS_exec hG (by omega) 0 (by norm_num)
          (.regs 120025) (.regs 120123) (.vtx 120022) c₁ e₁.wb_right (by decide) (by decide)
          (by decide) hpin (s₁ hc1) rfl hp (auto xpSym_lt (C := C) (w := c.nreg 120120)) (by rwa [hq₁.tv])
        obtain_c₃_3
        grind [xpX, SignTest])
  refine ⟨c₂, _, e₁ ;; e₂, by omega, exec_frameB (e₁ ;; e₂) wr_gtZS, b₂, ?_⟩
  grind [EndGtZ]

/-- **`x < z.1`.** -/
theorem ltZS_exec {P : Polygon} (hG : P.GoodEnv) (hW : 4 * P.n + 8 ≤ W) {C : Chain}
    {V : QV} (hv : QVOK P C V) (htv : V.tv < P.n) (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hh : c.nreg 120121 < P.n) :
    runs P W ltZS c 300 c', FrameB BX2 c c' ∧ c'.nreg 120128 ≤ 1 ∧
      (c'.nreg 120128 = 1 ↔ EndLtZ P C V (c.nreg 120120) (c.nreg 120121)) := by
  obtain_c₁_8
  obtain ⟨c₂, k₂, e₂, hk₂, b₂, v₂⟩ := auto clsDec_exec (v0 := 1) (v2 := 0) (S1 := ltZ1)
    (K1 := 250) (R1 := match V.zo with
      | none => V.σb ≠ 1
      | some z => xpX P C V (c.nreg 120120) (c.nreg 120121) < z.1) _ _
    _ c₁ e₁.wb_right hq₁.one hq₁.two _ (by
      intro hc1
      rw [v₁] at hc1
      rcases hq₁.org with ⟨hk2, hzo⟩ | ⟨hk2, p, hp, hpin, hzo⟩
      · obtain ⟨c₂, e₂, v₂, -⟩ : ∃ c₂, Exec P W (.instr (.subN 120128 120011 120024)) c₁ c₂ 1 ∧
            c₂.nreg 120128 = c₁.nreg 120011 - c₁.nreg 120024 ∧ True :=
          ⟨_, Exec.subN e₁.wb_right _ _ _, by config_simp, trivial⟩
        have hσ := hv.σb_le
        refine ⟨c₂, _, .ifLtN_false (by rw [hk2, hq₁.two]; omega) e₂, by omega, ?_, ?_⟩
        · rw [v₂, hq₁.one]; omega
        · rw [v₂, hq₁.one, hq₁.σb, hzo]; omega
      · obtain ⟨c₂, k₂, e₂, hk₂, -, b₂⟩ := sgnS_exec hG (by omega) 0 (by norm_num)
          (.regs 120123) (.regs 120025) (.vtx 120022) c₁ e₁.wb_right (by decide) (by decide)
          (by decide) (s₁ hc1) hpin rfl (auto xpSym_lt (C := C) (w := c.nreg 120120)) hp (by rwa [hq₁.tv])
        obtain_c₃_3
        grind [xpX, SignTest])
  refine ⟨c₂, _, e₁ ;; e₂, by omega, exec_frameB (e₁ ;; e₂) wr_ltZS, b₂, ?_⟩
  grind [EndLtZ]

/-- **`x < x_D`.** -/
theorem ltDS_exec {P : Polygon} (hG : P.GoodEnv) (hW : 4 * P.n + 8 ≤ W) {C : Chain}
    {V : QV} (hv : QVOK P C V) (htv : V.tv < P.n) (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hh : c.nreg 120121 < P.n) (heD : c.nreg 120051 < P.n) :
    runs P W ltDS c 300 c', FrameB BX2 c c' ∧ c'.nreg 120128 ≤ 1 ∧
      (c'.nreg 120128 = 1 ↔ EndLtD P C V (c.nreg 120051) (c.nreg 120120) (c.nreg 120121)) := by
  obtain_c₁_8
  have x51 : c₁.nreg 120051 = c.nreg 120051 := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, b₂, v₂⟩ := auto clsDec_exec (v0 := 1) (v2 := 0) (S1 := ltD1)
    (K1 := 250) (R1 := xpX P C V (c.nreg 120120) (c.nreg 120121) <
      xe P.sheared (c.nreg 120051) V.hz) _ _
    _ c₁ e₁.wb_right hq₁.one hq₁.two _ (by
      intro hc1
      rw [v₁] at hc1
      obtain ⟨c₂, k₂, e₂, hk₂, -, b₂, g₂⟩ := sgnS_exec hG (by omega) 0 (by norm_num)
        (.regs 120123) (.edge 120051 120023) (.vtx 120022) c₁ e₁.wb_right (by decide) (by decide)
        (by decide) (s₁ hc1) rfl rfl (auto xpSym_lt (C := C) (w := c.nreg 120120)) (show (SymPt.onEdge _ _).Lt P.n from
          ⟨by omega, by rw [hq₁.hz]; exact hv.hz_lt⟩) (by rwa [hq₁.tv])
      obtain_c₃_4
      simp only [SignTest, SymPt.eval, xpX, xe, x51, hq₁.hz])
  refine ⟨c₂, _, e₁ ;; e₂, by omega, exec_frameB (e₁ ;; e₂) wr_ltDS, b₂, ?_⟩
  grind [EndLtD]

/-- **`x_D < x`.** -/
theorem gtDS_exec {P : Polygon} (hG : P.GoodEnv) (hW : 4 * P.n + 8 ≤ W) {C : Chain}
    {V : QV} (hv : QVOK P C V) (htv : V.tv < P.n) (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hh : c.nreg 120121 < P.n) (heD : c.nreg 120051 < P.n) :
    runs P W gtDS c 300 c', FrameB BX2 c c' ∧ c'.nreg 120128 ≤ 1 ∧
      (c'.nreg 120128 = 1 ↔ EndGtD P C V (c.nreg 120051) (c.nreg 120120) (c.nreg 120121)) := by
  obtain_c₁_8
  have x51 : c₁.nreg 120051 = c.nreg 120051 := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, b₂, v₂⟩ := auto clsDec_exec (v0 := 0) (v2 := 1) (S1 := gtD1)
    (K1 := 250) (R1 := xe P.sheared (c.nreg 120051) V.hz <
      xpX P C V (c.nreg 120120) (c.nreg 120121)) _ _
    _ c₁ e₁.wb_right hq₁.one hq₁.two _ (by
      intro hc1
      rw [v₁] at hc1
      obtain ⟨c₂, k₂, e₂, hk₂, -, b₂, g₂⟩ := sgnS_exec hG (by omega) 0 (by norm_num)
        (.edge 120051 120023) (.regs 120123) (.vtx 120022) c₁ e₁.wb_right (by decide) (by decide)
        (by decide) rfl (s₁ hc1) rfl (show (SymPt.onEdge _ _).Lt P.n from
          ⟨by omega, by rw [hq₁.hz]; exact hv.hz_lt⟩) (auto xpSym_lt (C := C) (w := c.nreg 120120)) (by rwa [hq₁.tv])
      obtain_c₃_4
      simp only [SignTest, SymPt.eval, xpX, xe, x51, hq₁.hz])
  refine ⟨c₂, _, e₁ ;; e₂, by omega, exec_frameB (e₁ ;; e₂) wr_gtDS, b₂, ?_⟩
  grind [EndGtD]

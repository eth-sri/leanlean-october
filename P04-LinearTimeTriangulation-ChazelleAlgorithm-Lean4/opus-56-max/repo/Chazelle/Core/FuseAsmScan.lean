module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmDedup

/-!
# WP-F fusion assembly, part 7: the deduplicating scan

`dsLoop` scans the sorted items at `B'` (`K` of them, each an index of a stored triple at `T`) and
appends the triple of item `j` at the allocator iff `j = 0` or it differs from the triple of item
`j - 1` (`ddp`).  Registers (band `bFuse`): `70220` index, `70221` cursor, `70222` item,
`70223` previous item, `70224 … 70226` its triple, `70227` scratch, `70228` flag, `70229`
address, `70230` bound `K`; constants `70105 = 1`, `70108 = 0`, base `70216 = T`.
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The program -/

variable {P : Polygon} {W T x p a n B K j LB : ℕ} {m₀ : ℕ → ℕ}

/-- Raise the flag if the two registers differ. -/
def neqS (a b : ℕ) : Stmt :=
  .ifLtN a b (.instr (.constN 70228 1)) .skip ;; .ifLtN b a (.instr (.constN 70228 1)) .skip

/-- Load the item and its triple; clear the flag. -/
def dsLoad : Stmt := block [.loadN 70222 70221, .addN 70229 70222 70222,
  .addN 70229 70229 70222, .addN 70229 70229 70216, .loadN 70224 70229,
  .addN 70229 70229 70105, .loadN 70225 70229, .addN 70229 70229 70105, .loadN 70226 70229,
  .constN 70228 0]

/-- Compare with the triple of the previous item. -/
def dsPrev : Stmt :=
  block [.addN 70229 70223 70223, .addN 70229 70229 70223, .addN 70229 70229 70216,
      .loadN 70227 70229] ;;
    neqS 70224 70227 ;; block [.addN 70229 70229 70105, .loadN 70227 70229] ;;
      neqS 70225 70227 ;; block [.addN 70229 70229 70105, .loadN 70227 70229] ;;
        neqS 70226 70227

/-- The flag: the first item, or a new triple. -/
def dsFlag : Stmt := .ifLtN 70220 70105 (.instr (.constN 70228 1)) dsPrev

/-- Append the triple. -/
def dsCopy : Stmt := block [.storeN ALLOC 70224, .addN ALLOC ALLOC 70105, .storeN ALLOC 70225,
  .addN ALLOC ALLOC 70105, .storeN ALLOC 70226, .addN ALLOC ALLOC 70105,
  .addN 70219 70219 70105]

/-- One item. -/
def dsBody : Stmt :=
  dsLoad ;; dsFlag ;; .ifLtN 70108 70228 dsCopy .skip ;;
    block [.copyN 70223 70222, .addN 70221 70221 70105, .addN 70220 70220 70105]

/-- The scan. -/
def dsLoop : Stmt := .whileLtN 70220 70230 dsBody

/-! ## Pieces -/

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem neqS_exec (hW : 1 ≤ W)
    (a b : ℕ) (ha : a ≠ 70228) (hb : b ≠ 70228) :
    runs P W (neqS a b) c 6 c',
      c'.nreg 70228 = (if c.nreg a ≠ c.nreg b then 1 else c.nreg 70228) ∧
      keeps c' c [70228] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  have step : ∀ (x y) c, WordsBounded W c → x ≠ 70228 → y ≠ 70228 →
      runs P W (.ifLtN x y (.instr (.constN 70228 1)) .skip) c 3 c',
        c'.nreg 70228 = (if c.nreg x < c.nreg y then 1 else c.nreg 70228) ∧
        keeps c' c [70228] ∧ c'.nmem = c.nmem ∧ sameRest c' c := fun x y c hw _ _ => by
    by_cases h : c.nreg x < c.nreg y
    · exact ⟨_, _, .ifLtN_true h (Exec.constN hw 70228 1 hW), by omega, by grind, by grind, rfl, rfl,
        rfl, rfl⟩
    · exact ⟨c, _, .ifLtN_false h (.skip hw), by omega, by grind, by omega, rfl, rfl,
        rfl, rfl⟩
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto step a b c
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := step b a c₁ e₁.wb_right hb ha
  refine ⟨c₂, _, e₁ ;; e₂, by omega, ?_, by grind⟩
  grind

theorem dsLoad_exec
    (hT : c.nreg 70216 = T) (h05 : c.nreg 70105 = 1) (hx : c.nmem (c.nreg 70221) = x)
    (hxW : T + 3 * x + 2 ≤ W) :
    runsEq P W dsLoad c 10 c', c'.nreg 70222 = x ∧
      c'.nreg 70224 = c.nmem (T + 3 * x) ∧ c'.nreg 70225 = c.nmem (T + 3 * x + 1) ∧
      c'.nreg 70226 = c.nmem (T + 3 * x + 2) ∧ c'.nreg 70228 = 0 ∧
      keeps c' c [70222, 70224, 70225, 70226, 70228, 70229] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block <;> grind

theorem dsPrev_exec (hW : 1 ≤ W)
 (hT : c.nreg 70216 = T) (h05 : c.nreg 70105 = 1) (hp : c.nreg 70223 = p)
    (hpW : T + 3 * p + 2 ≤ W) (h28 : c.nreg 70228 = 0) :
    runs P W dsPrev c 30 c', c'.nreg 70228 = (if (c.nreg 70224, c.nreg 70225, c.nreg 70226) ≠
        (c.nmem (T + 3 * p), c.nmem (T + 3 * p + 1), c.nmem (T + 3 * p + 2)) then 1 else 0) ∧
      keeps c' c [70227, 70228, 70229] ∧ c'.nmem = c.nmem ∧
      sameRest c' c := by
  -- first component
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.addN 70229 70223 70223, .addN 70229 70229 70223, .addN 70229 70229 70216,
        .loadN 70227 70229]) c 4 c₁,
    c₁.nreg 70227 = c.nmem (T + 3 * p) ∧
      c₁.nreg 70229 = T + 3 * p ∧ keeps c₁ c [70227, 70229] ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  obtain ⟨c₂, k₂, e₂, hk₂⟩ :=
    auto neqS_exec (P := P) c₁ e₁.wb_right hW 70224 70227
  -- second component
  have load : ∀ d v, WordsBounded W d → d.nreg 70229 = v → d.nreg 70105 = 1 →
      v + 1 ≤ W → runsEq P W (block [.addN 70229 70229 70105, .loadN 70227 70229]) d 2 d',
        d'.nreg 70227 = d.nmem (v + 1) ∧ d'.nreg 70229 = v + 1 ∧
        keeps d' d [70227, 70229] ∧ d'.nmem = d.nmem ∧
        sameRest d' d := by
    intro d v hwd hv h1 hvW
    exec_block
    all_goals grind
  have g2 : keeps c₂ c [70227, 70228, 70229] := by grind
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto load c₂ (T + 3 * p) e₂.wb_right
  obtain ⟨c₄, k₄, e₄, hk₄⟩ :=
    auto neqS_exec (P := P) c₃ e₃.wb_right hW 70225 70227
  have g4 : keeps c₄ c [70227, 70228, 70229] := by grind
  obtain ⟨c₅, k₅, e₅, hk₅, w27, w29, r₅, m₅⟩ := auto load c₄ (T + 3 * p + 1)
    e₄.wb_right
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, r₆, m₆⟩ :=
    auto neqS_exec (P := P) c₅ e₅.wb_right hW 70226 70227
  refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by omega, ?_, fun r a b d => by rw [r₆ r b, r₅ r a d, auto g4 r], ?_, ?_,
    ?_, ?_⟩
  all_goals grind

theorem dsCopy_exec
    (hA : c.nreg ALLOC = a) (h05 : c.nreg 70105 = 1) (ha : a + 3 ≤ W)
    (h19 : c.nreg 70219 = n) (hn : n + 1 ≤ W) :
    runsEq P W dsCopy c 7 c', c'.nreg ALLOC = a + 3 ∧
      (∀ x, (x < a ∨ a + 3 ≤ x) → c'.nmem x = c.nmem x) ∧
      c'.nmem a = c.nreg 70224 ∧ c'.nmem (a + 1) = c.nreg 70225 ∧ c'.nmem (a + 2) = c.nreg 70226 ∧
      c'.nreg 70219 = n + 1 ∧ keeps c' c [ALLOC, 70219] ∧
      sameRest c' c := by
  unfold dsCopy
  have hA' : c.nreg 9999 = a := hA
  exec_block
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, hA', h05, h19, ALLOC]; omega)
  refine ⟨rfl, ?_, by grind, ?_, ?_, ?_, ?_, fun r a1 a2 => ?_, rfl, rfl, rfl⟩
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, hA', h05, h19, ALLOC])
  · grind

end

/-! ## The loop -/

/-- The triples of the sorted items. -/
def stl (m₀ : ℕ → ℕ) (T B K : ℕ) : List (ℕ × ℕ × ℕ) := (SortL.seg m₀ B K).map (trip m₀ T)

theorem stl_getD (hj : j < K) :
    (stl m₀ T B K).getD j (0, 0, 0) = trip m₀ T (m₀ (B + j)) := by
  simp [stl, SortL.seg, List.getD_eq_getElem?_getD, hj]

/-- The invariant of the scan. -/
structure DSI (W K T B LB : ℕ) (m₀ : ℕ → ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  j_le : c.nreg 70220 ≤ K
  cur : c.nreg 70221 = B + c.nreg 70220
  prev : 0 < c.nreg 70220 → c.nreg 70223 = m₀ (B + (c.nreg 70220 - 1))
  alloc : c.nreg ALLOC = LB + 3 * (ddp (stl m₀ T B K) (0, 0, 0) (c.nreg 70220)).length
  list : ChordListAt c.nmem LB (ddp (stl m₀ T B K) (0, 0, 0) (c.nreg 70220))
  cnt : c.nreg 70219 = (ddp (stl m₀ T B K) (0, 0, 0) (c.nreg 70220)).length
  low : ∀ a, a < LB → c.nmem a = m₀ a
  regs : ∀ r, (r < 70219 ∨ 70229 < r) → r ≠ ALLOC → c.nreg r = c₀.nreg r
  rr : c.rreg = c₀.rreg
  rm : c.rmem = c₀.rmem
  out : c.output = c₀.output

theorem ddp_length_le {α : Type*} [DecidableEq α] (l : List α) (d : α) (n : ℕ) :
    (ddp l d n).length ≤ n := by
  grind [ddp]

set_option maxHeartbeats 8000000 in
theorem dsBody_step {c₀ c : Config}
    (hI : DSI W K T B LB m₀ c₀ c) (ht : c.nreg 70220 < K) (h05 : c₀.nreg 70105 = 1)
    (h08 : c₀.nreg 70108 = 0) (h16 : c₀.nreg 70216 = T)
    (hitems : ∀ j, j < K → m₀ (B + j) < K) (hTB : T + 3 * K ≤ LB) (hBL : B + K ≤ LB)
    (hW : LB + 3 * K + 3 ≤ W) :
    ∃ c' k, Exec P W dsBody c c' k ∧ DSI W K T B LB m₀ c₀ c' ∧ k ≤ 58 ∧ 3 ≤ k ∧
      c'.nreg 70220 = c.nreg 70220 + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, c.nreg 70220 = j := by grind
  rw [hj] at ht
  have hreg := hI.regs
  obtain ⟨x, hx⟩ : ∃ x, m₀ (B + j) = x := by grind
  have hxK : x < K := by grind
  obtain ⟨c₁, k₁, e₁, hk₁, v22, v24, v25, v26, v28, r₁, m₁, rr₁⟩ :=
    auto dsLoad_exec (P := P) c hI.wb (show c.nreg 70216 = T by grind) _ (x := x)
      (by grind [DSI.cur, DSI.low])
  have mT : ∀ k, k < 3 → c.nmem (T + 3 * x + k) = m₀ (T + 3 * x + k) := fun k hk =>
    auto hI.low
  have mT0 : c.nmem (T + 3 * x) = m₀ (T + 3 * x) := by simpa using auto mT 0
  -- flag
  obtain ⟨c₂, k₂, e₂, hk₂, v2, r₂, m₂, rr₂⟩ : runs P W dsFlag c₁ 32 c₂,
    (c₂.nreg 70228 = if keep (stl m₀ T B K) (0, 0, 0) j then 1 else 0) ∧
      keeps c₂ c₁ [70227, 70228, 70229] ∧ c₂.nmem = c₁.nmem ∧
      sameRest c₂ c₁ := by
    have q20 : c₁.nreg 70220 = j := by
      grind
    have q05 : c₁.nreg 70105 = 1 := by
      grind
    unfold dsFlag
    by_cases h0 : j = 0
    · refine ⟨_, _, auto .ifLtN_true _ (auto Exec.constN e₁.wb_right 70228 1), by omega, ?_, by grind, rfl, rfl, rfl, rfl⟩
      grind
    · obtain ⟨c₂, k₂, e₂, hk₂, f₂, r₂, m₂, rr₂, rm₂, o₂⟩ := dsPrev_exec (T := T)
        (p := m₀ (B + (j - 1))) c₁ e₁.wb_right (by omega)
        (by grind)
        q05 (by grind [DSI.prev]) (by grind) v28
      refine ⟨c₂, _, auto .ifLtN_false, by omega, ?_,
        by omega, m₂, rr₂, rm₂, o₂⟩
      rw [f₂, v24, v25, v26, m₁, mT0, auto mT 1, auto mT 2,
        auto hI.low, auto hI.low, auto hI.low]
      grind [trip, stl_getD]
  -- copy
  have g2 : agreesOn r c₂ c, (r < 70220 ∨ 70229 < r) := by grind
  have q28 : c₂.nreg 70108 = 0 := by grind
  have hAc : c₂.nreg ALLOC = LB + 3 * (ddp (stl m₀ T B K) (0, 0, 0) j).length := by
    grind [DSI.alloc]
  have hdl := ddp_length_le (stl m₀ T B K) (0, 0, 0) j
  have hlist := hI.list
  rw [hj] at hlist
  have h19 : c₂.nreg 70219 = (ddp (stl m₀ T B K) (0, 0, 0) j).length := by
    grind [DSI.cnt]
  obtain ⟨c₃, k₃, e₃, hk₃, a₃, m₃, l₃⟩ : runs P W (.ifLtN 70108 70228 dsCopy .skip) c₂ 9 c₃,
    c₃.nreg ALLOC = LB + 3 * (ddp (stl m₀ T B K) (0, 0, 0) (j + 1)).length ∧
      (∀ a, a < LB + 3 * (ddp (stl m₀ T B K) (0, 0, 0) j).length → c₃.nmem a = c.nmem a) ∧
      ChordListAt c₃.nmem LB (ddp (stl m₀ T B K) (0, 0, 0) (j + 1)) ∧
      c₃.nreg 70219 = (ddp (stl m₀ T B K) (0, 0, 0) (j + 1)).length ∧
      keeps c₃ c₂ [ALLOC, 70219] ∧
      sameRest c₃ c₂ := by
    rw [ddp_succ]
    by_cases hk : keep (stl m₀ T B K) (0, 0, 0) j = true
    · rw [ite_eq_left hk] at v2 ⊢
      obtain ⟨c₃, k₃, e₃, hk₃, a₃, mo, n0, n1, n2, n19, R₃, rr₃, rm₃, o₃⟩ := dsCopy_exec
        c₂ e₂.wb_right hAc (by grind) (by omega) h19 (by omega)
      refine ⟨c₃, _, auto .ifLtN_true, by omega, ?_, fun a ha => ?_, ?_,
        by grind, R₃, rr₃, rm₃, o₃⟩
      · grind
      · rw [mo a (Or.inl ha), m₂, m₁]
      · refine chordListAt_append (fun i hi => ?_) ?_ ?_ ?_
        · obtain ⟨b0⟩ := hlist i hi
          grind
        all_goals grind [trip, stl_getD]
    · rw [ite_eq_right hk] at v2 ⊢
      rw [List.append_nil]
      refine ⟨c₂, _, auto .ifLtN_false _ (.skip e₂.wb_right), by omega, hAc,
        by grind, ?_, h19, by omega, rfl, rfl, rfl⟩
      grind
  -- advance
  have q21 : c₃.nreg 70221 = B + j := by
    grind [DSI.cur]
  have q20 : c₃.nreg 70220 = j := by
    grind
  have q05 : c₃.nreg 70105 = 1 := by grind
  have w₃ := e₃.wb_right
  obtain ⟨c₄, k₄, e₄, hk₄, u23, u21, u20, r₄, m₄, rr₄⟩ : runsEq P W (block [.copyN 70223 70222, .addN 70221 70221 70105, .addN 70220 70220 70105]) c₃ 3 c₄,
    c₄.nreg 70223 = x ∧ c₄.nreg 70221 = B + (j + 1) ∧ c₄.nreg 70220 = j + 1 ∧
      keeps c₄ c₃ [70220, 70221, 70223] ∧ c₄.nmem = c₃.nmem ∧
      sameRest c₄ c₃ := by
    exec_block
    all_goals grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, ⟨e₄.wb_right, by omega, by omega, fun _ => by rw [u23, u20, Nat.add_sub_cancel, hx],
    by rwd [u20, ← a₃, r₄], by grind,
    by grind,
    fun a ha => by rwd [m₄, m₃, hI.low a ha],
    fun r hr ha => by rwd [r₄, (show ∀ r, (r < 70219 ∨ 70229 < r) → r ≠ ALLOC → c₃.nreg r = c.nreg r by grind) r hr ha, hreg r hr ha],
    by grind [DSI.rr], by grind [DSI.rm],
    by grind [DSI.out]⟩, by grind⟩

/-- **The scan.** -/
theorem dsLoop_exec {P : Polygon} {W K T B LB : ℕ} {m₀ : ℕ → ℕ} {c₀ : Config}
    (h05 : c₀.nreg 70105 = 1) (h08 : c₀.nreg 70108 = 0) (h16 : c₀.nreg 70216 = T)
    (h30 : c₀.nreg 70230 = K)
    (hitems : ∀ j, j < K → m₀ (B + j) < K) (hTB : T + 3 * K ≤ LB) (hBL : B + K ≤ LB)
    (hW : LB + 3 * K + 3 ≤ W) :
    ∀ (n : ℕ) (c : Config), DSI W K T B LB m₀ c₀ c → c.nreg 70220 + n = K →
      ∃ c' k, Exec P W dsLoop c c' k ∧ k ≤ 60 * n + 2 ∧ 3 * n ≤ k ∧ DSI W K T B LB m₀ c₀ c' ∧
        c'.nreg 70220 = K
  | 0, c, hI, hn => by
    have h30' : c.nreg 70230 = K := by grind [DSI.regs]
    exact_c_11
  | n + 1, c, hI, hn => by
    have h30' : c.nreg 70230 = K := by grind [DSI.regs]
    obtain ⟨c', k, e, hI', hk⟩ := auto dsBody_step (P := P)
    obtain ⟨c'', k₂, e₂, hk₂, hk₂', hI'', hK⟩ := dsLoop_exec h05 h08 h16 h30 hitems hTB hBL hW n c' hI'
      (by omega)
    exact ⟨c'', k + 2 + k₂, auto .whileLtN_true, by omega, by omega, hI'', hK⟩

module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBCorner
public import Chazelle.Core.DownPhaseDrvBShot

/-!
# Down-phase base (D9), RAM: one walk edge of the far-end scan

The far-end scan of the chord of vertex `i = r212070` in direction code `d = r212086` visits walk
edges `w = (st + u) mod n` (`st = r212093`, `u = r212091`) and keeps the σ-nearest candidate
(`DrvB.Cand`) in `r212097` (walk edge), `r212098` (its edge `qE w` of `Q`), with the flag
`r212099`.  One visit:

* `edgeS`: `w`, `q = qE li n w` (`li = r212011`), `q + 1 mod n` (`r212094 … r212096`);
* `candS` + `candB`: the four height tests of `Strad` and the side test (bits `r212100 … r212104`),
  and the candidate bit `r212107`;
* `updS`: if candidate and (no best yet, or strictly nearer: bit `r212105`), the new best.

Constants `r212000 = 1`, `r212001 = 0`, `r212002 = 2`, `r212010 = n`.
-/

namespace Chazelle.Core.DrvB

open Machine Machine.Stmt Programs SignK WalkKey
open Brute (Src testS)
open DrvR (qE)

@[expose] public section

/-! ## The program -/

variable {Q : Polygon} {i q d q' n st u w r q1 bq : ℕ} {b0 b1 b2 b3 b4 b : Prop} {li : Bool}

/-- The walk edge `w = (st + u) mod n`. -/
def wS : Stmt :=
  .instr (.addN 212094 212093 212091) ;; .ifLtN 212094 212010 .skip (.instr (.subN 212094 212094 212010))

/-- Its edge `q = qE li n w` of `Q`. -/
def qS : Stmt :=
  .ifLtN 212001 212011 (.instr (.copyN 212095 212094))
    (.instr (.addN 212106 212094 212000) ;;
      .ifLtN 212106 212010 (block [.subN 212095 212010 212002, .subN 212095 212095 212094])
        (.instr (.subN 212095 212010 212000)))

/-- `q + 1 mod n`. -/
def q1S : Stmt :=
  .instr (.addN 212096 212095 212000) ;; .ifLtN 212096 212010 .skip (.instr (.constN 212096 0))

/-- The walk edge `w = (st + u) mod n`, its edge `q = qE li n w` of `Q` and `q + 1 mod n`. -/
def edgeS : Stmt := wS ;; qS ;; q1S

/-- The tests of a candidate: heights of the ends of edge `q` against `v_i`, and the side. -/
def candS : Stmt :=
  testS 1 (.v 212095) (.v 212070) (.v 212070) 212100 ;;
    testS 1 (.v 212070) (.v 212096) (.v 212070) 212101 ;;
      testS 1 (.v 212096) (.v 212070) (.v 212070) 212102 ;;
        testS 1 (.v 212070) (.v 212095) (.v 212070) 212103 ;;
          .ifLtN 212001 212086 (testS 0 (.e 212095 212070) (.v 212070) (.v 212070) 212104)
            (testS 0 (.v 212070) (.e 212095 212070) (.v 212070) 212104)

/-- The candidate bit `r212107 = ((b₀ ∧ b₁) ∨ (b₂ ∧ b₃)) ∧ b₄` by bit arithmetic (`x ∧ y = x + y - 1`,
`x ∨ y = s - (s - 1)` for `s = x + y`). -/
def candB : Stmt :=
  block [.addN 212108 212100 212101, .subN 212109 212108 212000, .addN 212108 212102 212103,
    .subN 212110 212108 212000, .addN 212111 212109 212110, .subN 212108 212111 212000,
    .subN 212112 212111 212108, .addN 212108 212112 212104, .subN 212107 212108 212000]

/-- The new best. -/
def setB : Stmt := block [.copyN 212097 212094, .copyN 212098 212095, .constN 212099 1]

/-- The nearness test against the best candidate. -/
def nearS : Stmt :=
  .ifLtN 212001 212086 (testS 0 (.e 212098 212070) (.e 212095 212070) (.v 212070) 212105)
    (testS 0 (.e 212095 212070) (.e 212098 212070) (.v 212070) 212105)

/-- The update of the best candidate. -/
def updS : Stmt :=
  .ifLtN 212001 212107 (.ifLtN 212001 212099 (nearS ;; .ifLtN 212001 212105 setB .skip) setB)
    .skip

/-- **One walk edge of the scan.** -/
def visitS : Stmt := edgeS ;; candS ;; candB ;; updS ;;
  .instr (.addN 212091 212091 212000)

/-- The registers `visitS` writes. -/
def Bvis (r : ℕ) : Bool := Bk r || decide (r = 212091) || decide (212094 ≤ r ∧ r ≤ 212112)

attribute [grind =] Bvis

theorem wr_candB : wr (fun r => decide (212107 ≤ r ∧ r ≤ 212112)) candB = true := by decide

/-! ## Mathematics of the bits -/

/-- **The candidate condition on the bits.** -/
theorem cand_iff_bits (hq : q < Q.n) (_hd : d ≤ 1)
    (h0 : b0 ↔ (Q.vtx q).2 < (Q.vtx i).2) (h1 : b1 ↔ (Q.vtx i).2 < (Q.vtx ((q + 1) % Q.n)).2)
    (h2 : b2 ↔ (Q.vtx ((q + 1) % Q.n)).2 < (Q.vtx i).2) (h3 : b3 ↔ (Q.vtx i).2 < (Q.vtx q).2)
    (h4 : b4 ↔ (if d = 0 then (Q.vtx i).1 < edgeXAt Q q i else edgeXAt Q q i < (Q.vtx i).1)) :
    (((b0 ∧ b1) ∨ (b2 ∧ b3)) ∧ b4) ↔ Cand Q i (sgnD d) q := by
  unfold Cand Strad
  rw [h0, h1, h2, h3, h4]
  unfold sgnD
  by_cases h : d = 0
  · simp only [h, ite_true, one_mul, sub_pos]; tauto
  · simp only [h, ite_false, neg_one_mul, neg_pos, sub_neg]; tauto

/-- The σ-order of two crossings on the bits. -/
theorem nearer_iff (_hd : d ≤ 1)
    (hb : b ↔ (if d = 0 then edgeXAt Q q i < edgeXAt Q q' i else edgeXAt Q q' i < edgeXAt Q q i)) :
    b ↔ sgnD d * edgeXAt Q q i < sgnD d * edgeXAt Q q' i := by
  rw [hb]; unfold sgnD
  by_cases h : d = 0
  · simp [h]
  · simp only [h, ite_false, neg_one_mul, neg_lt_neg_iff]

section exec

variable {P : Polygon} {W : ℕ}

set_option hygiene false

local macro "exact_c₁" : tactic => `(tactic| (
    exact ⟨c₁, _, e₁ ;; auto .ifLtN_true _ (.skip w₁), by omega, by rw [v₁, Nat.mod_eq_of_lt h], by grind⟩))

section
variable (c : Config) (hw : WordsBounded W c) (hn : c.nreg 212010 = n)
include hw hn

theorem wS_exec
    (hst : c.nreg 212093 = st) (hu : c.nreg 212091 = u) (hsn : st < n) (hun : u ≤ n)
    (hW : 2 * n ≤ W) :
    runs P W wS c 4 c', c'.nreg 212094 = (st + u) % n ∧
      FrameB (fun r => decide (r = 212094)) c c' := by
  have e₁ := auto Exec.addN (P := P) hw 212094 212093 212091
  have w₁ := e₁.wb_right
  set c₁ := { c with nreg := upd c.nreg 212094 (c.nreg 212093 + c.nreg 212091) }
  have v₁ : c₁.nreg 212094 = st + u := by grind
  have n₁ : c₁.nreg 212010 = n := by grind
  by_cases h : st + u < n
  · exact_c₁
  · refine ⟨_, _, e₁ ;; auto .ifLtN_false _ (Exec.subN w₁ 212094 212094 212010), by omega, ?_, by grind⟩
    simp only [Machine.upd_same]
    rwd [v₁, n₁, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

theorem qS_exec
    (_hn2 : 2 ≤ n) (hwr : c.nreg 212094 = w) (hwn : w < n)
    (hli : c.nreg 212011 = if li then 1 else 0)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) (c2 : c.nreg 212002 = 2) (hW : n + 1 ≤ W) :
    runs P W qS c 6 c', c'.nreg 212095 = qE li n w ∧
      FrameB (fun r => decide (r = 212095 ∨ r = 212106)) c c' := by
  cases li with
  | true =>
    have ex : Exec P W qS c _ (1 + 1) := auto .ifLtN_true _ (Exec.copyN hw 212095 212094)
    grind [qE]
  | false =>
    have e₁ := auto Exec.addN (P := P) hw 212106 212094 212000
    have w₁ := e₁.wb_right
    set c₁ := { c with nreg := upd c.nreg 212106 (c.nreg 212094 + c.nreg 212000) }
    have v₁ : c₁.nreg 212106 = w + 1 := by grind
    have n₁ : c₁.nreg 212010 = n := by grind
    by_cases h : w + 1 < n
    · obtain ⟨c₂, e₂, v₂⟩ : ∃ c₂, Exec P W (block [.subN 212095 212010 212002,
          .subN 212095 212095 212094]) c₁ c₂ 2 ∧ c₂.nreg 212095 = n - 2 - w := by
        have a₁ := Exec.subN (P := P) w₁ 212095 212010 212002
        have a₂ := Exec.subN (P := P) a₁.wb_right 212095 212095 212094
        refine ⟨_, Exec.block_cons a₁ (Exec.block_cons a₂ (Exec.block_nil a₂.wb_right)), ?_⟩
        grind
      have ex : Exec P W qS c c₂ _ :=
        auto .ifLtN_false _ (e₁ ;; auto .ifLtN_true)
      refine ⟨c₂, _, ex, by omega, ?_, auto exec_frameB⟩
      grind [qE]
    · have ex : Exec P W qS c _ _ :=
        auto .ifLtN_false _ (e₁ ;; auto .ifLtN_false _ (Exec.subN w₁ 212095 212010 212000))
      grind [qE]

theorem q1S_exec
    (hq : c.nreg 212095 = q) (hqn : q < n) (c0 : c.nreg 212000 = 1) (hW : n + 1 ≤ W) :
    runs P W q1S c 4 c', c'.nreg 212096 = (q + 1) % n ∧
      FrameB (fun r => decide (r = 212096)) c c' := by
  have e₁ := auto Exec.addN (P := P) hw 212096 212095 212000
  have w₁ := e₁.wb_right
  set c₁ := { c with nreg := upd c.nreg 212096 (c.nreg 212095 + c.nreg 212000) }
  have v₁ : c₁.nreg 212096 = q + 1 := by grind
  have n₁ : c₁.nreg 212010 = n := by grind
  by_cases h : q + 1 < n
  · exact_c₁
  · refine ⟨_, _, e₁ ;; auto .ifLtN_false _ (Exec.constN w₁ 212096 0 (Nat.zero_le _)), by omega, ?_, by grind⟩
    simp only [Machine.upd_same]
    rw [show q + 1 = n by omega, Nat.mod_self]

/-- **The walk edge and its edge of `Q`.** -/
theorem edgeS_exec
    (hn2 : 2 ≤ n) (hst : c.nreg 212093 = st) (hu : c.nreg 212091 = u)
    (hsn : st < n) (hun : u ≤ n) (hli : c.nreg 212011 = if li then 1 else 0)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) (c2 : c.nreg 212002 = 2)
    (hW : 2 * n + 2 ≤ W) :
    runs P W edgeS c 14 c', c'.nreg 212094 = (st + u) % n ∧
      c'.nreg 212095 = qE li n ((st + u) % n) ∧ c'.nreg 212096 = (qE li n ((st + u) % n) + 1) % n ∧
      FrameB (fun r => decide (r = 212094 ∨ r = 212095 ∨ r = 212096 ∨ r = 212106)) c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, f₁⟩ := auto wS_exec (P := P) c
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, f₂⟩ := auto qS_exec (P := P) c₁ e₁.wb_right (li := li)
    _ hn2 v₁ (auto Nat.mod_lt)
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto q1S_exec (P := P) c₂ e₂.wb_right
    _ v₂ (DownMath.qE_lt li (auto Nat.mod_lt))
  have ex : Exec P W edgeS c c₃ (k₁ + (k₂ + k₃)) := e₁ ;; e₂ ;; e₃
  grind

end

/-- The registers `candS` writes. -/
def Bcs (r : ℕ) : Bool := Bk r || decide (212100 ≤ r ∧ r ≤ 212104)

attribute [grind =] Bcs

theorem bvis_cs (r : ℕ) (h : Bcs r = true) : Bvis r = true := by
  grind

theorem bvis_of (h : r = 212091 ∨ (212094 ≤ r ∧ r ≤ 212112)) : Bvis r = true := by
  grind

set_option maxHeartbeats 4000000 in
/-- **The tests of a candidate.** -/
theorem candS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
 (hq : c.nreg 212095 = q) (hq1 : c.nreg 212096 = q1) (hi : c.nreg 212070 = i)
    (hd : c.nreg 212086 = d) (hd1 : d ≤ 1) (c1 : c.nreg 212001 = 0) (hqn : q < P.n)
    (hq1n : q1 < P.n) (hin : i < P.n) :
    runs P W candS c (5 * 245 + 2) c', FrameB Bcs c c' ∧
      (∀ r, 212100 ≤ r → r ≤ 212104 → c'.nreg r ≤ 1) ∧
      (c'.nreg 212100 = 1 ↔ (P.sheared.vtx q).2 < (P.sheared.vtx i).2) ∧
      (c'.nreg 212101 = 1 ↔ (P.sheared.vtx i).2 < (P.sheared.vtx q1).2) ∧
      (c'.nreg 212102 = 1 ↔ (P.sheared.vtx q1).2 < (P.sheared.vtx i).2) ∧
      (c'.nreg 212103 = 1 ↔ (P.sheared.vtx i).2 < (P.sheared.vtx q).2) ∧
      (c'.nreg 212104 = 1 ↔ if d = 0 then (P.sheared.vtx i).1 < edgeXAt P.sheared q i
        else edgeXAt P.sheared q i < (P.sheared.vtx i).1) := by
  have o95 : Src.Out (.v 212095) := auto Or.inr
  have o96 : Src.Out (.v 212096) := auto Or.inr
  have o70 : Src.Out (.v 212070) := auto Or.inr
  have oe : Src.Out (.e 212095 212070) := ⟨by omega, by omega⟩
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, b₁⟩ := auto Brute.testS_exec hG hW (op := 1) _
    o95 o70 o70 (d := 212100) c hw (by simp [Src.pt, SymPt.Lt, hq, hqn]) (by simp [Src.pt, SymPt.Lt, hi, hin])
    (by simp [Src.pt, SymPt.Lt, hi, hin])
  have k₁' : agreesOn r c₁ c, (r < 10000 ∨ 10500 ≤ r) → r ≠ 212100 :=
    by grind
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, b₂⟩ := auto Brute.testS_exec hG hW (op := 1) _
    o70 o96 o70 (d := 212101) c₁ e₁.wb_right
    (by simp [Src.pt, SymPt.Lt, k₁' 212070 (by norm_num) (by norm_num), hi, hin])
    (by simp [Src.pt, SymPt.Lt, k₁' 212096 (by norm_num) (by norm_num), hq1, hq1n])
    (by simp [Src.pt, SymPt.Lt, k₁' 212070 (by norm_num) (by norm_num), hi, hin])
  have k₂' : agreesOn r c₂ c₁, (r < 10000 ∨ 10500 ≤ r) → r ≠ 212101 :=
    by grind
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, b₃⟩ := auto Brute.testS_exec hG hW (op := 1) _
    o96 o70 o70 (d := 212102) c₂ e₂.wb_right
    (by simp [Src.pt, SymPt.Lt, k₂' 212096 (by norm_num) (by norm_num),
      k₁' 212096 (by norm_num) (by norm_num), hq1, hq1n])
    (by simp [Src.pt, SymPt.Lt, k₂' 212070 (by norm_num) (by norm_num),
      k₁' 212070 (by norm_num) (by norm_num), hi, hin])
    (by simp [Src.pt, SymPt.Lt, k₂' 212070 (by norm_num) (by norm_num),
      k₁' 212070 (by norm_num) (by norm_num), hi, hin])
  have k₃' : agreesOn r c₃ c₂, (r < 10000 ∨ 10500 ≤ r) → r ≠ 212102 :=
    by grind
  have r95 : c₃.nreg 212095 = q := by
    grind
  have r70 : c₃.nreg 212070 = i := by
    grind
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, b₄⟩ := auto Brute.testS_exec hG hW (op := 1) _
    o70 o95 o70 (d := 212103) c₃ e₃.wb_right (by simp [Src.pt, SymPt.Lt, r70, hin])
    (by simp [Src.pt, SymPt.Lt, r95, hqn]) (by simp [Src.pt, SymPt.Lt, r70, hin])
  have r95' : c₄.nreg 212095 = q := by grind
  have r70' : c₄.nreg 212070 = i := by grind
  have r86 : c₄.nreg 212086 = d := by
    grind
  have r01 : c₄.nreg 212001 = 0 := by
    grind
  -- the side test
  obtain ⟨c₅, k₅, e₅, hk₅, f₅, b₅, t₅⟩ : runs P W (.ifLtN 212001 212086 (testS 0 (.e 212095 212070) (.v 212070) (.v 212070) 212104)
        (testS 0 (.v 212070) (.e 212095 212070) (.v 212070) 212104)) c₄ 247 c₅,
    FrameB (Brute.Bt 212104) c₄ c₅ ∧ c₅.nreg 212104 ≤ 1 ∧
      (c₅.nreg 212104 = 1 ↔ if d = 0 then (P.sheared.vtx i).1 < edgeXAt P.sheared q i
        else edgeXAt P.sheared q i < (P.sheared.vtx i).1) := by
    by_cases h0 : d = 0
    · obtain ⟨c₅, k₅, e₅, hk₅, f₅, b₅, t₅⟩ := Brute.testS_exec hG hW (op := 0)
        (by norm_num) o70 oe o70 c₄ e₄.wb_right (by simp [Src.pt, SymPt.Lt, r70', hin])
        (by simp [Src.pt, SymPt.Lt, r95', r70', hqn, hin]) (by simp [Src.pt, SymPt.Lt, r70', hin])
      refine ⟨c₅, k₅ + 2, auto .ifLtN_false, by omega, f₅, b₅, ?_⟩
      grind [SignTest, SymPt.eval, Src.pt]
    · obtain ⟨c₅, k₅, e₅, hk₅, f₅, b₅, t₅⟩ := Brute.testS_exec hG hW (op := 0)
        (by norm_num) oe o70 o70 c₄ e₄.wb_right
        (by simp [Src.pt, SymPt.Lt, r95', r70', hqn, hin]) (by simp [Src.pt, SymPt.Lt, r70', hin])
        (by simp [Src.pt, SymPt.Lt, r70', hin])
      refine ⟨c₅, k₅ + 1, auto .ifLtN_true, by omega, f₅, b₅, ?_⟩
      grind [SignTest, SymPt.eval, Src.pt]
  have v100 : c₅.nreg 212100 = c₁.nreg 212100 := by
    grind
  have v101 : c₅.nreg 212101 = c₂.nreg 212101 := by
    grind
  have v102 : c₅.nreg 212102 = c₃.nreg 212102 := by
    grind
  have v103 : c₅.nreg 212103 = c₄.nreg 212103 := by grind
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, fbTrans (fbTrans (fbTrans (fbTrans (fbMono f₁ ((by grind)))
        (fbMono f₂ ((by grind)))) (fbMono f₃ ((by grind))))
        (fbMono f₄ ((by grind)))) (fbMono f₅ ((by grind))), ?_, ?_, ?_, ?_, ?_, t₅⟩
  all_goals grind [SignTest, SymPt.eval, Src.pt]

/-- **The candidate bit.** -/
theorem candB_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W) (c0 : c.nreg 212000 = 1)
    (h0 : c.nreg 212100 ≤ 1) (h1 : c.nreg 212101 ≤ 1) (h2 : c.nreg 212102 ≤ 1)
    (h3 : c.nreg 212103 ≤ 1) (h4 : c.nreg 212104 ≤ 1) :
    runsEq P W candB c 9 c', c'.nreg 212107 ≤ 1 ∧
      (c'.nreg 212107 = 1 ↔ ((c.nreg 212100 = 1 ∧ c.nreg 212101 = 1) ∨
        (c.nreg 212102 = 1 ∧ c.nreg 212103 = 1)) ∧ c.nreg 212104 = 1) ∧
      FrameB (fun r => decide (212107 ≤ r ∧ r ≤ 212112)) c c' := by
  obtain ⟨c', k, ex, hk, v1, v2⟩ : runsEq P W candB c 9 c',
    c'.nreg 212107 ≤ 1 ∧ (c'.nreg 212107 = 1 ↔ ((c.nreg 212100 = 1 ∧ c.nreg 212101 = 1) ∨
        (c.nreg 212102 = 1 ∧ c.nreg 212103 = 1)) ∧ c.nreg 212104 = 1) := by
    exec_block
    all_goals grind
  exact ⟨c', k, ex, hk, v1, v2, exec_frameB ex wr_candB⟩

theorem wr_setB : wr (fun r => decide (212097 ≤ r ∧ r ≤ 212099)) setB = true := by decide

/-- The new best. -/
theorem setB_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runsEq P W setB c 3 c', c'.nreg 212097 = c.nreg 212094 ∧
      c'.nreg 212098 = c.nreg 212095 ∧ c'.nreg 212099 = 1 ∧
      FrameB (fun r => decide (212097 ≤ r ∧ r ≤ 212099)) c c' := by
  obtain ⟨c', k, ex, hk, v1, v2, v3⟩ : runsEq P W setB c 3 c',
    c'.nreg 212097 = c.nreg 212094 ∧ c'.nreg 212098 = c.nreg 212095 ∧ c'.nreg 212099 = 1 := by
    exec_block
    all_goals grind
  exact ⟨c', k, ex, hk, v1, v2, v3, exec_frameB ex wr_setB⟩

/-- The registers `updS` writes. -/
def Bup (r : ℕ) : Bool := Bk r || decide (212097 ≤ r ∧ r ≤ 212105)

attribute [grind =] Bup

theorem bup_vis (r : ℕ) (h : Bup r = true) : Bvis r = true := by
  grind

section
variable (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
include hG hW

/-- **The update of the best candidate**: a candidate replaces the best if there is none or if it
is strictly nearer (in direction `sgnD d`). -/
theorem updS_exec (c : Config) (hw : WordsBounded W c)
 (hi : c.nreg 212070 = i) (hd : c.nreg 212086 = d) (hd1 : d ≤ 1)
    (hq : c.nreg 212095 = q) (hbq : c.nreg 212098 = bq) (c1 : c.nreg 212001 = 0)
    (hcb : c.nreg 212107 ≤ 1) (hh : c.nreg 212099 ≤ 1) (hin : i < P.n) (hqn : q < P.n)
    (hbqn : c.nreg 212099 = 1 → bq < P.n) :
    runs P W updS c 260 c', FrameB Bup c c' ∧
      ((c.nreg 212107 = 1 ∧ (c.nreg 212099 = 0 ∨
          sgnD d * edgeXAt P.sheared q i < sgnD d * edgeXAt P.sheared bq i)) →
        c'.nreg 212097 = c.nreg 212094 ∧ c'.nreg 212098 = q ∧ c'.nreg 212099 = 1) ∧
      (¬ (c.nreg 212107 = 1 ∧ (c.nreg 212099 = 0 ∨
          sgnD d * edgeXAt P.sheared q i < sgnD d * edgeXAt P.sheared bq i)) →
        c'.nreg 212097 = c.nreg 212097 ∧ c'.nreg 212098 = c.nreg 212098 ∧
          c'.nreg 212099 = c.nreg 212099) := by
  by_cases hc : c.nreg 212107 = 1
  · by_cases hh0 : c.nreg 212099 = 0
    · obtain ⟨c', k, e, hk⟩ := auto setB_exec (P := P) c
      have ex : Exec P W updS c c' _ :=
        auto .ifLtN_true _ (auto .ifLtN_false)
      grind
    · have oe : Src.Out (.e 212095 212070) := ⟨by omega, by omega⟩
      have ob : Src.Out (.e 212098 212070) := ⟨by omega, by omega⟩
      have o70 : Src.Out (.v 212070) := auto Or.inr
      -- the nearness test
      obtain ⟨c₁, k₁, e₁, hk₁⟩ : runs P W nearS c 247 c₁,
        FrameB (Brute.Bt 212105) c c₁ ∧ c₁.nreg 212105 ≤ 1 ∧
          (c₁.nreg 212105 = 1 ↔ sgnD d * edgeXAt P.sheared q i < sgnD d * edgeXAt P.sheared bq i) := by
        by_cases h0 : d = 0
        · obtain ⟨c₁, k₁, e₁, hk₁, f₁, b₁, t₁⟩ := auto Brute.testS_exec hG hW (op := 0)
            _ oe ob o70 (d := 212105) c hw (by simp [Src.pt, SymPt.Lt, hq, hi, hqn, hin])
            (by simp [Src.pt, SymPt.Lt, hbq, hi, hbqn (by omega), hin]) (by simp [Src.pt, SymPt.Lt, hi, hin])
          refine ⟨c₁, k₁ + 2, auto .ifLtN_false, by omega, f₁, b₁, ?_⟩
          rw [t₁, ← auto nearer_iff hd1
            (b := edgeXAt P.sheared q i < edgeXAt P.sheared bq i)]
          grind [SignTest, SymPt.eval, Src.pt]
        · obtain ⟨c₁, k₁, e₁, hk₁, f₁, b₁, t₁⟩ := auto Brute.testS_exec hG hW (op := 0)
            _ ob oe o70 (d := 212105) c hw (by simp [Src.pt, SymPt.Lt, hbq, hi, hbqn (by omega), hin])
            (by simp [Src.pt, SymPt.Lt, hq, hi, hqn, hin]) (by simp [Src.pt, SymPt.Lt, hi, hin])
          refine ⟨c₁, k₁ + 1, auto .ifLtN_true, by omega, f₁, b₁, ?_⟩
          rw [t₁, ← auto nearer_iff hd1
            (b := edgeXAt P.sheared bq i < edgeXAt P.sheared q i)]
          grind [SignTest, SymPt.eval, Src.pt]
      have c1' : c₁.nreg 212001 = 0 := by grind
      by_cases hn : c₁.nreg 212105 = 1
      · obtain ⟨c', k, e, hk⟩ := auto setB_exec (P := P) c₁ e₁.wb_right
        have ex : Exec P W updS c c' _ :=
          auto .ifLtN_true _ (auto .ifLtN_true _
            (e₁ ;; auto .ifLtN_true))
        grind
      · have ex : Exec P W updS c c₁ _ :=
          auto .ifLtN_true _ (auto .ifLtN_true _
            (e₁ ;; auto .ifLtN_false _ (.skip e₁.wb_right)))
        grind
  · have ex : Exec P W updS c c _ := auto .ifLtN_false _ (.skip hw)
    grind

/-- The cost bound of one visit. -/
def visK : ℕ := 1600

attribute [grind =] visK

set_option maxHeartbeats 4000000 in
/-- **One walk edge of the scan**: the edge `w = (st + u) mod n`; a candidate replaces the best if
there is none or if it is strictly nearer. -/
theorem visitS_exec (hW2 : 2 * P.n + 2 ≤ W) (c : Config)
    (hw : WordsBounded W c)
    (hn : c.nreg 212010 = P.n) (hst : c.nreg 212093 = st) (hu : c.nreg 212091 = u)
    (hsn : st < P.n) (hun : u < P.n) (hli : c.nreg 212011 = if li then 1 else 0)
    (hi : c.nreg 212070 = i) (hin : i < P.n) (hd : c.nreg 212086 = d) (hd1 : d ≤ 1)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) (c2 : c.nreg 212002 = 2)
    (hh : c.nreg 212099 ≤ 1) (hbqn : c.nreg 212099 = 1 → c.nreg 212098 < P.n) :
    runs P W visitS c visK c', FrameB Bvis c c' ∧ c'.nreg 212091 = u + 1 ∧
      (Cand P.sheared i (sgnD d) (qE li P.n ((st + u) % P.n)) ∧ (c.nreg 212099 = 0 ∨
          sgnD d * edgeXAt P.sheared (qE li P.n ((st + u) % P.n)) i <
            sgnD d * edgeXAt P.sheared (c.nreg 212098) i) →
        c'.nreg 212097 = (st + u) % P.n ∧ c'.nreg 212098 = qE li P.n ((st + u) % P.n) ∧
          c'.nreg 212099 = 1) ∧
      (¬ (Cand P.sheared i (sgnD d) (qE li P.n ((st + u) % P.n)) ∧ (c.nreg 212099 = 0 ∨
          sgnD d * edgeXAt P.sheared (qE li P.n ((st + u) % P.n)) i <
            sgnD d * edgeXAt P.sheared (c.nreg 212098) i)) →
        c'.nreg 212097 = c.nreg 212097 ∧ c'.nreg 212098 = c.nreg 212098 ∧
          c'.nreg 212099 = c.nreg 212099) := by
  have hn3 := hG.1.1
  set w := (st + u) % P.n with hwdef
  set q := qE li P.n w with hqdef
  have hqn : q < P.n := DownMath.qE_lt li (auto Nat.mod_lt)
  -- the edge
  obtain ⟨c₁, k₁, e₁, hk₁, v94, v95, v96, f₁⟩ := auto edgeS_exec (P := P) c hw hn _ hst hu hsn
    hun.le
  have g₁ : keeps c₁ c [212094, 212095, 212096, 212106] :=
    by grind
  -- the tests
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hb₂, t0, t1, t2, t3, t4⟩ := auto candS_exec hG hW c₁ e₁.wb_right
    v95 v96 _
    _ hd1
    _ hqn
    (auto Nat.mod_lt) hin
  have g₂ : agreesOn r c₂ c₁, (r < 10000 ∨ 10500 ≤ r) → (r < 212100 ∨ 212104 < r) :=
    fun r h h' => auto f₂.1 r
  -- the candidate bit
  obtain ⟨c₃, k₃, e₃, hk₃, hb₃, t₃, f₃⟩ := auto candB_exec (P := P) c₂ e₂.wb_right
  have g₃ : agreesOn r c₃ c₂, (r < 212107 ∨ 212112 < r) := fun r h =>
    auto f₃.1 r
  have hcand : c₃.nreg 212107 = 1 ↔ Cand P.sheared i (sgnD d) q := by
    rw [t₃]
    have_hQn
    exact auto cand_iff_bits
  -- registers kept from the start, and the edge registers
  have kc : agreesOn r c₃ c, (r < 10000 ∨ 10500 ≤ r) → (r < 212094 ∨ 212112 < r ∨ r = 212097 ∨ r = 212098 ∨
      r = 212099) := by
    intro r h h'
    rwd [g₃, g₂, g₁]
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, u1⟩ := auto updS_exec hG hW c₃ e₃.wb_right (bq := c.nreg 212098) _
    _ hd1 _
    _ _
    hb₃ _ hin hqn
  have g₄ := f₄.1
  -- the counter
  have u91 : c₄.nreg 212091 = u := by
    grind
  have u00 : c₄.nreg 212000 = 1 := by
    rwd [g₄, kc, c0]
  have e₅ := auto Exec.addN (P := P) e₄.wb_right 212091 212091 212000
  have f₅ : FrameB (fun r => decide (r = 212091)) c₄ _ := exec_frameB e₅ (by decide)
  refine ⟨_, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · refine fbTrans (fbTrans (fbTrans (fbTrans (fbMono f₁ ?_) (fbMono f₂ bvis_cs)) (fbMono f₃ ?_))
      (fbMono f₄ bup_vis)) (fbMono f₅ ?_) <;> intro r h <;> simp only [decide_eq_true_eq] at h <;>
      exact auto bvis_of
  all_goals grind

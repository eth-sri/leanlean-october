module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamLoc

/-!
# Lemma 3.6 (WP-H), RAM part 12: the stopping point and its walk positions

`tchS` chooses the stopping point of the ray: the first hit on the nodes of `D*` (chain edge in
`120052`), or the near end of the chord at the ray's height (walk edge in `120141`), whichever
comes first, or the side of the box.  The result is a **mode** (`120150`): `0` a point of the chain
edge in `120151` (at the ray's height), `1` a walk position on the walk edge in `120152`.

`posS` computes four walk edges `120160 … 120163` (height code `hz + 1`) covering all the walk
positions of the stopping point: the two tour edges of the chain edge (one step further when the
point is the end of the tour edge), and the two positions of the top vertex when the point is the
top vertex.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ

@[expose] public section

/-! ## The chain edge of a tour edge -/

variable {P : Polygon} {W rd x cc : ℕ}

/-- `120181 := tci (120180 - 6)` (scratch `120182`). -/
def tciS : Stmt :=
  block [.subN 120182 120180 120028, .addN 120182 120182 120021] ;;
    modSub 120182 120019 ;;
      .ifLtN 120182 120016 (.instr (.copyN 120181 120182))
        (block [.subN 120181 120019 120011, .subN 120181 120181 120182])

theorem tciS_exec (hW : 4 * P.n + 8 ≤ W) {C : Chain} {V : QV}
    (hv : QVOK P C V) (c : Config) (hw : WordsBounded W c) (hq : QConst P V c)
    (h6 : 6 ≤ c.nreg 120180) (hE : c.nreg 120180 < 2 * V.m + 6) :
    runs P W tciS c 9 c', c'.nreg 120181 = tci C (c.nreg 120180 - 6) ∧
      keeps c' c [120181, 120182] := by
  have_hmn
  have_hsS
  obtain ⟨w, hwdef⟩ : ∃ w, c.nreg 120180 = w := by grind
  rw [hwdef] at h6 hE ⊢
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, r₁⟩ : runsEq P W (block [.subN 120182 120180 120028, .addN 120182 120182 120021]) c 2 c₁,
    c₁.nreg 120182 = w - 6 + V.sS ∧ keeps c₁ c [120182] := by
    exec_block
    · config_simp; rw [hq.six, hq.sS, hwdef]; rw [hv.m] at hE; omega
    · refine_rfl
      · config_simp; rw [hq.six, hq.sS, hwdef]
      · upd_solve
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, r₂, -⟩ := auto modSub_exec (P := P) (r := 120182) (nr := 120019)
    _ c₁ e₁.wb_right (by rwd [v₁, r₁, hq.twoM, hv.m]; rw [hv.m] at hE; omega)
  rwd [v₁, r₁, hq.twoM, hv.m] at v₂
  have htj : c₂.nreg 120182 = tj C (w - 6) := by
    rw [v₂]; unfold tj; rw [← hv.sS, Nat.add_comm]
  have R₂ : keeps c₂ c [120182] := by grind
  have_hm2_3
  · refine ⟨_, _, e₁ ;; e₂ ;; auto .ifLtN_true _
      (Exec.copyN e₂.wb_right _ _), by omega, ?_, fun r h1 h2 => ?_⟩
    all_goals grind [tci]
  · have w₂ := e₂.wb_right
    obtain ⟨c₃, k₃, e₃, hk₃⟩ : runsEq P W (block [.subN 120181 120019 120011, .subN 120181 120181 120182]) c₂ 2 c₃,
      c₃.nreg 120181 = 2 * C.m - 1 - tj C (w - 6) ∧
        keeps c₃ c₂ [120181] := by
      exec_block
      refine_rfl
      · config_simp
        rwd [R₂, R₂, hq.twoM, hq.one, htj, hv.m]
      · upd_solve
    refine ⟨c₃, _, e₁ ;; e₂ ;; auto .ifLtN_false, by omega,
      ?_, by grind⟩
    grind [tci]

/-! ## The choice of the stopping point -/

/-- Use the hit on `D*`. -/
def useD : Stmt := block [.constN 120150 0, .copyN 120151 120052]

/-- Use the near end of the chord. -/
def useCh : Stmt :=
  .ifLtN 120141 120028 (.instr (.copyN 120152 120141))
    (.ifLtN 120141 120029
      (.instr (.copyN 120180 120141) ;; tciS ;; block [.constN 120150 0, .copyN 120151 120181])
      (ifEq 120141 120029
        (.instr (.subN 120180 120029 120011) ;; tciS ;; block [.constN 120150 0,
          .copyN 120151 120181])
        (.instr (.copyN 120152 120141))))

/-- **The choice of the stopping point.** -/
def tchS : Stmt :=
  .instr (.constN 120150 1) ;;
    .ifLtN 120024 120011 (.instr (.constN 120152 1)) (.instr (.constN 120152 3)) ;;
      .ifLtN 120012 120140
        (.ifLtN 120012 120050
          (block [.copyN 120120 120141, .copyN 120121 120023] ;;
            .ifLtN 120024 120011 gtDS ltDS ;; .ifLtN 120012 120128 useCh useD)
          useCh)
        (.ifLtN 120012 120050 useD .skip)

/-- The registers written by `tchS`. -/
def BT (r : ℕ) : Bool :=
  BX2 r || decide (120120 ≤ r ∧ r ≤ 120121) || decide (120150 ≤ r ∧ r ≤ 120152) ||
    decide (120180 ≤ r ∧ r ≤ 120182)

attribute [grind =] BT

theorem wr_tchS : wr BT tchS = true := by decide

section Sel
variable (C : Chain) (V : QV)

open Classical in
/-- The stopping point at the near end `w` of the chord: a point of a chain edge (mode `0`) or
the walk position itself (mode `1`). -/
noncomputable def chordSel (w : ℕ) : ℕ × ℕ :=
  if 6 ≤ w ∧ w < 2 * V.m + 6 then (0, tci C (w - 6))
  else if w = 2 * V.m + 6 then (0, tci C (2 * V.m - 1)) else (1, w)

/-- The stopping point on the side of the box. -/
def boxSel : ℕ × ℕ := (1, if V.σb = 1 then 3 else 1)

open Classical in
/-- **The stopping point**: the near end of the chord if it exists and comes before the hit on
`D*` (`cb`), else the hit on `D*`, else the side of the box. -/
noncomputable def selOf (bestD : Option ℕ) (found : Prop) (w : ℕ) (cb : Prop) : ℕ × ℕ :=
  if found ∧ (bestD = none ∨ cb) then chordSel C V w
  else match bestD with
    | some cD => (0, cD)
    | none => boxSel V

end Sel

/-- The selected stopping point held in the registers. -/
def SelIn (c : Config) (sel : ℕ × ℕ) : Prop :=
  c.nreg 120150 = sel.1 ∧ (sel.1 = 0 → c.nreg 120151 = sel.2) ∧ (sel.1 = 1 → c.nreg 120152 = sel.2)

theorem useD_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runsEq P W useD c 2 c', SelIn c' (0, c.nreg 120052) ∧
      keeps c' c [120150, 120151] := by
  exec_block
  all_goals grind [SelIn]

theorem useCh_exec (hW : 4 * P.n + 8 ≤ W) {C : Chain} {V : QV}
    (hv : QVOK P C V) (c : Config) (hw : WordsBounded W c) (hq : QConst P V c)
    (h150 : c.nreg 120150 = 1) :
    runs P W useCh c 20 c', SelIn c' (chordSel C V (c.nreg 120141)) ∧
      (agreesOn r c' c, (r < 120150 ∨ 120152 < r) → r < 120180 ∨ 120182 < r) := by
  have hm1 := C.one_le
  obtain ⟨w, hwdef⟩ : ∃ w, c.nreg 120141 = w := by grind
  rw [hwdef]
  unfold useCh
  by_cases h6 : w < 6
  · refine ⟨_, _, .ifLtN_true (by rw [hwdef, hq.six]; omega) (auto Exec.copyN), by omega,
      ⟨?_, ?_, ?_⟩, by grind⟩
    all_goals grind [chordSel]
  have mid : ∀ w', 6 ≤ w' → w' < 2 * V.m + 6 → ∀ d, WordsBounded W d →
      QConst P V d → d.nreg 120180 = w' →
      runs P W (tciS ;; block [.constN 120150 0, .copyN 120151 120181]) d 11 d',
        d'.nreg 120150 = 0 ∧ d'.nreg 120151 = tci C (w' - 6) ∧
        keeps d' d [120150, 120151, 120181, 120182] := by
    intro w' h1 h2 d hd hqd h180
    obtain ⟨d₁, k₁, e₁, hk₁, v₁, r₁⟩ := auto tciS_exec hW hv d
    rw [h180] at v₁
    have w₁ := e₁.wb_right
    obtain ⟨d₂, k₂, e₂, hk₂, v₂⟩ : runsEq P W (block [.constN 120150 0, .copyN 120151 120181]) d₁ 2 d₂,
      (d₂.nreg 120150 = 0 ∧ d₂.nreg 120151 = d₁.nreg 120181 ∧
          keeps d₂ d₁ [120150, 120151]) := by
      exec_block
      all_goals grind
    obtain ⟨a1, a2⟩ := v₂
    exact ⟨d₂, _, e₁ ;; e₂, by omega, a1, by omega, by grind⟩
  by_cases hE : w < 2 * V.m + 6
  · obtain ⟨c₁, e₁, v₁, r₁⟩ := copy_exec (P := P) hw 120180 120141
    rw [hwdef] at v₁
    obtain ⟨d', k, ex, hk⟩ := auto mid w _ hE c₁ e₁.wb_right
      (auto hq.congr)
    refine ⟨d', _, .ifLtN_false (by rw [hwdef, hq.six]; omega)
      (.ifLtN_true (by rw [hwdef, hq.tEnd]; omega) (e₁ ;; ex)), by omega, ⟨?_, ?_, ?_⟩,
      by grind⟩
    all_goals grind [chordSel]
  by_cases hT : w = 2 * V.m + 6
  · obtain ⟨c₁, e₁, v₁⟩ : ∃ c₁, Exec P W (.instr (.subN 120180 120029 120011)) c c₁ 1 ∧
        c₁.nreg 120180 = 2 * V.m + 5 ∧ keeps c₁ c [120180] :=
      ⟨_, auto Exec.subN, by config_simp; rw [hq.tEnd, hq.one]; omega, by grind⟩
    obtain ⟨d', k, ex, hk⟩ := auto mid (2 * V.m + 5) (by rw [hv.m]; omega) _ c₁
      e₁.wb_right
      (auto hq.congr) v₁.1
    have hq12 : c.nreg 120141 = c.nreg 120029 := by rw [hwdef, hq.tEnd, hT]
    refine ⟨d', _, .ifLtN_false (by rw [hwdef, hq.six]; omega)
      (auto .ifLtN_false _ (ifEq_eq_exec hq12 (e₁ ;; ex))), by omega,
      ⟨?_, ?_, ?_⟩, fun r h1 h2 => ?_⟩
    all_goals grind [chordSel]
  · obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec
      (S := .instr (.subN 120180 120029 120011) ;; tciS ;; block [.constN 120150 0,
        .copyN 120151 120181]) (show c.nreg 120141 ≠ c.nreg 120029 by rw [hwdef, hq.tEnd]; omega) (Exec.copyN hw 120152 120141 (P := P))
    refine ⟨_, _, .ifLtN_false (by rw [hwdef, hq.six]; omega)
      (.ifLtN_false (by rw [hwdef, hq.tEnd]; omega) ex'), by omega, ⟨?_, ?_, ?_⟩,
      by grind⟩
    all_goals grind [chordSel]

open Classical in
/-- **The choice of the stopping point.** -/
theorem tchS_exec (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W) {C : Chain}
    {V : QV} (hv : QVOK P C V) (htv : V.tv < P.n) (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hf : c.nreg 120140 ≤ 1) (hb : BestOK P.n V.s V.m c) :
    runs P W tchS c 340 c', FrameB BT c c' ∧
      SelIn c' (selOf C V (bestOf c) (c.nreg 120140 = 1) (c.nreg 120141)
        (if V.σb = 1 then EndLtD P C V (c.nreg 120051) (c.nreg 120141) V.hz
          else EndGtD P C V (c.nreg 120051) (c.nreg 120141) V.hz)) := by
  suffices H : ∃ c' k, Exec P W tchS c c' k ∧ k ≤ 340 ∧
      SelIn c' (selOf C V (bestOf c) (c.nreg 120140 = 1) (c.nreg 120141)
        (if V.σb = 1 then EndLtD P C V (c.nreg 120051) (c.nreg 120141) V.hz
          else EndGtD P C V (c.nreg 120051) (c.nreg 120141) V.hz)) by
    obtain ⟨c', k, ex, hk, hs⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex wr_tchS, hs⟩
  obtain ⟨c₁, e₁, v₁, r₁⟩ := auto const_exec (P := P) hw 120150 1
  -- the side of the box
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, v150, r₂⟩ : runs P W (.ifLtN 120024 120011
      (.instr (.constN 120152 1)) (.instr (.constN 120152 3))) c₁ 3 c₂,
    c₂.nreg 120152 = (boxSel V).2 ∧ c₂.nreg 120150 = 1 ∧
      keeps c₂ c [120152, 120150] := by
    have x24 := (r₁ _ (by decide)).trans hq.σb
    have x11 := (r₁ _ (by decide)).trans hq.one
    by_cases hσ : V.σb < 1
    · obtain ⟨c₂, e₂, v₂⟩ := const_exec e₁.wb_right 120152 1 (by omega)
      refine ⟨c₂, _, auto .ifLtN_true, by omega, ?_, ?_, ?_⟩
      all_goals grind [boxSel]
    · obtain ⟨c₂, e₂, v₂, r₂⟩ := const_exec e₁.wb_right 120152 3 (by omega)
      refine ⟨c₂, _, auto .ifLtN_false, by omega, ?_, ?_, ?_⟩
      · rw [v₂]; unfold boxSel; rw [ite_eq_left (by have := hv.σb_le; omega)]
      all_goals grind
  have hq₂ : QConst P V c₂ := auto hq.congr
  have w₂ := e₂.wb_right
  have x140 : c₂.nreg 120140 = c.nreg 120140 := by grind
  have x50 : c₂.nreg 120050 = c.nreg 120050 := by grind
  have x141 : c₂.nreg 120141 = c.nreg 120141 := by grind
  have x52 : c₂.nreg 120052 = c.nreg 120052 := by grind
  have hbo : bestOf c = if c.nreg 120050 = 1 then some (c.nreg 120052) else none := rfl
  set CB := (if V.σb = 1 then EndLtD P C V (c.nreg 120051) (c.nreg 120141) V.hz
    else EndGtD P C V (c.nreg 120051) (c.nreg 120141) V.hz) with hCB
  have hb1 := hb.1
  by_cases hF : c.nreg 120140 = 1
  · by_cases hD : c.nreg 120050 = 1
    · -- both: compare
      obtain ⟨c₃, k₃, e₃, hk₃, v₃⟩ : runsEq P W (block [.copyN 120120 120141,
          .copyN 120121 120023]) c₂ 2 c₃,
        (c₃.nreg 120120 = c.nreg 120141 ∧
            c₃.nreg 120121 = V.hz ∧ keeps c₃ c₂ [120120, 120121]) := by
        exec_block_rfl_2
      obtain ⟨x120, x121, r₃⟩ := v₃
      have hq₃ : QConst P V c₃ := auto hq₂.congr
      have heD : c₃.nreg 120051 < P.n := by
        rwd [r₃, r₂, (hb.2 hD).1]
        exact auto Nat.mod_lt
      have x51 : c₃.nreg 120051 = c.nreg 120051 := by
        grind
      obtain ⟨c₄, k₄, e₄, hk₄, f₄, b₄⟩ : runs P W (.ifLtN 120024 120011 gtDS ltDS) c₃ 302 c₄,
        FrameB BX2 c₃ c₄ ∧ c₄.nreg 120128 ≤ 1 ∧ (c₄.nreg 120128 = 1 ↔ CB) := by
        by_cases hσ : V.σb < 1
        · obtain ⟨c₄, k₄, e₄, hk₄, f₄, b₄, g₄⟩ := auto gtDS_exec hG _ hv htv c₃
            e₃.wb_right hq₃ (by rw [x121]; exact hv.hz_lt)
          rw [x51, x120, x121] at g₄
          refine ⟨c₄, _, .ifLtN_true (by rw [hq₃.σb, hq₃.one]; omega) e₄, by omega, f₄, b₄, ?_⟩
          grind
        · obtain ⟨c₄, k₄, e₄, hk₄, f₄, b₄, g₄⟩ := auto ltDS_exec hG _ hv htv c₃
            e₃.wb_right hq₃ (by rw [x121]; exact hv.hz_lt)
          rw [x51, x120, x121] at g₄
          refine ⟨c₄, _, .ifLtN_false (by rw [hq₃.σb, hq₃.one]; omega) e₄, by omega, f₄, b₄, ?_⟩
          rw [g₄, hCB, ite_eq_left (by have := hv.σb_le; omega)]
      have hq₄ := auto hq₃.frame
      have R₄ : agreesOn r c₄ c₂, BX2 r = false → r ≠ 120120 → r ≠ 120121 :=
        by grind
      by_cases hc : c₄.nreg 120128 = 1
      · obtain ⟨c₅, k₅, e₅, hk₅, s₅, -⟩ := auto useCh_exec _ hv c₄ e₄.wb_right
        rwd [R₄, x141] at s₅
        refine ⟨c₅, _, e₁ ;; e₂ ;; .ifLtN_true (by rw [hq₂.zero, x140]; omega)
          (.ifLtN_true (by rw [hq₂.zero, x50]; omega) (e₃ ;; e₄ ;;
            .ifLtN_true (by rw [hq₄.zero]; omega) e₅)), by omega, ?_⟩
        grind [selOf]
      · obtain ⟨c₅, k₅, e₅, hk₅, s₅, -⟩ := auto useD_exec (P := P) c₄ e₄.wb_right
        rwd [R₄, x52] at s₅
        refine ⟨c₅, _, e₁ ;; e₂ ;; .ifLtN_true (by rw [hq₂.zero, x140]; omega)
          (.ifLtN_true (by rw [hq₂.zero, x50]; omega) (e₃ ;; e₄ ;;
            auto .ifLtN_false)), by omega, ?_⟩
        grind [selOf]
    · -- only the chord
      obtain ⟨c₅, k₅, e₅, hk₅, s₅, -⟩ := auto useCh_exec _ hv c₂ w₂ hq₂ v150
      rw [x141] at s₅
      refine ⟨c₅, _, e₁ ;; e₂ ;; .ifLtN_true (by rw [hq₂.zero, x140]; omega)
        (auto .ifLtN_false), by omega, ?_⟩
      grind [selOf]
  · by_cases hD : c.nreg 120050 = 1
    · obtain ⟨c₅, k₅, e₅, hk₅, s₅, -⟩ := auto useD_exec (P := P) c₂
      refine ⟨c₅, _, e₁ ;; e₂ ;; auto .ifLtN_false _
        (.ifLtN_true (by rw [hq₂.zero, x50]; omega) e₅), by omega, ?_⟩
      grind [selOf]
    · refine ⟨c₂, _, e₁ ;; e₂ ;; auto .ifLtN_false _
        (auto .ifLtN_false _ (.skip w₂)), by omega, ?_⟩
      grind [boxSel, SelIn, selOf]

/-! ## The walk positions of the stopping point -/

section PosDef
variable (V : QV) (n : ℕ)

/-- The walk edge of the stopping point on the tour edge of chain edge `c` running forward. -/
def wAOf (c : ℕ) : ℕ :=
  (c + 2 * V.m - V.sS) % (2 * V.m) + 6 + (if V.hz = (V.s + c + 1) % n then 1 else 0)

/-- The walk edge of the stopping point on the tour edge of chain edge `c` running backward. -/
def wBOf (c : ℕ) : ℕ :=
  (2 * V.m - 1 - c + 2 * V.m - V.sS) % (2 * V.m) + 6 + (if V.hz = (V.s + c) % n then 1 else 0)

/-- **The four walk edges of the stopping point** (height code `hz + 1`). -/
def posOf (sel : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if sel.1 = 0 then
    (wAOf V n sel.2, wBOf V n sel.2, if V.hz = V.tv then 6 else wAOf V n sel.2,
      if V.hz = V.tv then 2 * V.m + 6 else wBOf V n sel.2)
  else (sel.2, sel.2, sel.2, sel.2)

end PosDef

/-- One end: the tour index in `120184`, then the walk edge in `rd`, one step further when the
height vertex is the end vertex `(s + c + δ) mod n`. -/
def endS (rd : ℕ) (δ : Bool) : Stmt :=
  modSub 120184 120019 ;;
    block ([.addN rd 120184 120028, .addN 120185 120015 120151] ++
        (if δ then [.addN 120185 120185 120011] else [])) ;;
      modSub 120185 120010 ;; ifEq 120023 120185 (.instr (.addN rd rd 120011)) .skip

/-- **The walk positions of the stopping point.** -/
def posS : Stmt :=
  .ifLtN 120150 120011
    (block [.addN 120184 120151 120019, .subN 120184 120184 120021] ;;
      endS 120160 true ;;
        block [.subN 120184 120019 120011, .subN 120184 120184 120151,
            .addN 120184 120184 120019, .subN 120184 120184 120021] ;;
          endS 120161 false ;;
            ifEq 120023 120022 (block [.copyN 120162 120028, .copyN 120163 120029])
              (block [.copyN 120162 120160, .copyN 120163 120161]))
    (block [.copyN 120160 120152, .copyN 120161 120152, .copyN 120162 120152, .copyN 120163 120152])

/-- The registers written by `posS`. -/
def BPo (r : ℕ) : Bool := decide (120160 ≤ r ∧ r ≤ 120163) || decide (120184 ≤ r ∧ r ≤ 120185)

attribute [grind =] BPo

theorem wr_posS : wr BPo posS = true := by decide

set_option hygiene false

local macro "have_hmn_3" : tactic => `(tactic| (
    have hmn : V.m < P.n := by
      rw [hv.m]; have := C.m_lt; rw [hv.CQ, show P.sheared.n = P.n from shear_n _ _] at this; omega))

section
variable (hW : 8 * P.n + 32 ≤ W)
include hW

theorem endS_exec {C : Chain} {V : QV}
    (hv : QVOK P C V) (c : Config) (hw : WordsBounded W c) (hq : QConst P V c)
    (hrd : rd = 120160 ∨ rd = 120161) (δ : Bool) (hx : c.nreg 120184 = x)
    (hx4 : x < 2 * (2 * V.m)) (hc : c.nreg 120151 = cc) (hcm : cc < V.m) :
    runs P W (endS rd δ) c 16 c',
      c'.nreg rd = x % (2 * V.m) + 6 + (if V.hz = (V.s + cc + (if δ then 1 else 0)) % P.n then 1 else 0) ∧
      keeps c' c [rd, 120184, 120185] := by
  have_hmn_3
  have hm1 : 1 ≤ V.m := by omega
  have hs := hv.s_lt
  unfold endS
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, r₁, -⟩ := auto modSub_exec (P := P) (r := 120184) (nr := 120019)
    _ c hw (by rw [hx, hq.twoM]; omega)
  rw [hx, hq.twoM] at v₁
  have_hq₁
  have hr1 : rd ≠ 120184 ∧ rd ≠ 120185 ∧ rd ≠ 120015 ∧ rd ≠ 120151 ∧ rd ≠ 120011 ∧
      rd ≠ 120028 ∧ rd ≠ 120010 ∧ rd ≠ 120023 := by
    omega
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, v₂', r₂⟩ : runs P W (block ([.addN rd 120184 120028,
      .addN 120185 120015 120151] ++ (if δ then [.addN 120185 120185 120011] else []))) c₁ 3 c₂,
    c₂.nreg rd = x % (2 * V.m) + 6 ∧
      c₂.nreg 120185 = V.s + cc + (if δ then 1 else 0) ∧
      keeps c₂ c₁ [rd, 120185] := by
    have hxm : x % (2 * V.m) < 2 * V.m := auto Nat.mod_lt
    have w₁ := e₁.wb_right
    clear hw
    have q6 := hq₁.six
    have qs := hq₁.s
    have q1 := hq₁.one
    cases δ
    · simp only [List.append_nil, Bool.false_eq_true, ite_false]
      exec_block
      all_goals grind
    · simp only [List.cons_append, List.nil_append, ite_true]
      exec_block
      all_goals grind
  have hq₂ : QConst P V c₂ := auto hq₁.congr
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, r₃, -⟩ := auto modSub_exec (P := P) (r := 120185) (nr := 120010)
    _ c₂ e₂.wb_right (by rw [v₂', hq₂.n]; grind)
  rw [v₂', hq₂.n] at v₃
  have x23 := (r₃ _ (by decide)).trans hq₂.hz
  have xrd : c₃.nreg rd = x % (2 * V.m) + 6 := by grind
  by_cases heq : V.hz = (V.s + cc + (if δ then 1 else 0)) % P.n
  · obtain ⟨c₄, e₄, v₄, r₄, -⟩ := add_exec (P := P) e₃.wb_right rd rd 120011 (by
      rw [xrd, (r₃ _ (by decide)).trans hq₂.one]
      have : x % (2 * V.m) < 2 * V.m := auto Nat.mod_lt
      omega)
    refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; auto ifEq_eq_exec, by omega, ?_,
      fun r h1 h2 h3 => ?_⟩
    · rw [v₄, xrd, (r₃ _ (by decide)).trans hq₂.one, ite_eq_left heq]
    · rw [r₄ r h1, r₃ r h3, r₂ r h1 h3, r₁ r h2]
  · have hq12 : c₃.nreg 120023 ≠ c₃.nreg 120185 := by omega
    obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec (S := .instr (.addN rd rd 120011)) hq12
      (.skip e₃.wb_right)
    refine ⟨c₃, _, e₁ ;; e₂ ;; e₃ ;; ex', by omega, ?_, by grind⟩
    all_goals grind

/-- **The walk positions of the stopping point.** -/
theorem posS_exec {C : Chain} {V : QV}
    (hv : QVOK P C V) (c : Config) (hw : WordsBounded W c) (hq : QConst P V c) {sel : ℕ × ℕ}
    (hs : SelIn c sel) (hsel : sel.1 = 0 ∨ sel.1 = 1) (hcm : sel.1 = 0 → sel.2 < V.m) :
    runs P W posS c 60 c', FrameB BPo c c' ∧
      (c'.nreg 120160, c'.nreg 120161, c'.nreg 120162, c'.nreg 120163) = posOf V P.n sel := by
  suffices H : ∃ c' k, Exec P W posS c c' k ∧ k ≤ 60 ∧
      (c'.nreg 120160, c'.nreg 120161, c'.nreg 120162, c'.nreg 120163) = posOf V P.n sel by
    obtain ⟨c', k, ex, hk, h⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex wr_posS, h⟩
  have hsS : V.sS ≤ 2 * V.m := by rw [hv.sS, hv.m]; exact C.sideS_lt C.sideBeta
  have hm1 : 1 ≤ V.m := by rw [hv.m]; exact C.one_le
  have_hmn_3
  rcases hsel with h0 | h1
  · obtain ⟨cc, hcc⟩ : ∃ cc, sel.2 = cc := by grind
    have hccm := hcm h0
    rw [hcc] at hccm
    have x151 : c.nreg 120151 = cc := by rw [hs.2.1 h0, hcc]
    have x150 : c.nreg 120150 = 0 := by rw [hs.1, h0]
    -- the forward tour edge
    obtain ⟨c₁, k₁, e₁, hk₁, v₁, r₁⟩ : runsEq P W (block [.addN 120184 120151 120019,
        .subN 120184 120184 120021]) c 2 c₁,
      c₁.nreg 120184 = cc + 2 * V.m - V.sS ∧
        keeps c₁ c [120184] := by
      exec_block
      · rw [x151, hq.twoM]; omega
      · refine ⟨rfl, ?_, by grind⟩
        config_simp; rw [x151, hq.twoM, hq.sS]
    have_hq₁
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto endS_exec hW hv c₁ e₁.wb_right hq₁ (Or.inl rfl) true
      v₁ _ _ hccm
    have hq₂ : QConst P V c₂ := auto hq₁.congr
    -- the backward tour edge
    obtain ⟨c₃, k₃, e₃, hk₃, v₃, r₃⟩ : runsEq P W (block [.subN 120184 120019 120011,
        .subN 120184 120184 120151, .addN 120184 120184 120019, .subN 120184 120184 120021]) c₂ 4 c₃,
      c₃.nreg 120184 = 2 * V.m - 1 - cc + 2 * V.m - V.sS ∧
        keeps c₃ c₂ [120184] := by
      have x151' : c₂.nreg 120151 = cc := by
        grind
      have q2 := hq₂.twoM
      have q1 := hq₂.one
      have q21 := hq₂.sS
      have w₂ := e₂.wb_right
      clear hw
      exec_block
      all_goals grind
    have hq₃ : QConst P V c₃ := auto hq₂.congr
    obtain ⟨c₄, k₄, e₄, hk₄, v₄, r₄⟩ := auto endS_exec hW hv c₃ e₃.wb_right hq₃ (Or.inr rfl) false
      v₃ _ _ hccm
    have hq₄ := hq₃.congr fun r h1 h2 => auto r₄ r
    have x160 : c₄.nreg 120160 = wAOf V P.n cc := by
      grind [wAOf]
    have x161 : c₄.nreg 120161 = wBOf V P.n cc := by grind [wBOf]
    have w₄ := e₄.wb_right
    by_cases htv : V.hz = V.tv
    · obtain ⟨c₅, k₅, e₅, hk₅, v₅⟩ : runsEq P W (block [.copyN 120162 120028,
          .copyN 120163 120029]) c₄ 2 c₅,
      (c₅.nreg 120160 = c₄.nreg 120160 ∧
            c₅.nreg 120161 = c₄.nreg 120161 ∧ c₅.nreg 120162 = 6 ∧
            c₅.nreg 120163 = 2 * V.m + 6) := by
        exec_block
        exact ⟨rfl, by config_simp, by config_simp, by exact hq₄.six,
          by exact hq₄.tEnd⟩
      obtain ⟨a0⟩ := v₅
      refine ⟨c₅, _, .ifLtN_true (by rw [x150, hq.one]; omega) (e₁ ;; e₂ ;; e₃ ;; e₄ ;;
        ifEq_eq_exec (by rw [hq₄.hz, hq₄.tv, htv]) e₅), by omega, ?_⟩
      grind [posOf]
    · obtain ⟨c₅, k₅, e₅, hk₅, v₅⟩ : runsEq P W (block [.copyN 120162 120160,
          .copyN 120163 120161]) c₄ 2 c₅,
      (c₅.nreg 120160 = c₄.nreg 120160 ∧
            c₅.nreg 120161 = c₄.nreg 120161 ∧ c₅.nreg 120162 = c₄.nreg 120160 ∧
            c₅.nreg 120163 = c₄.nreg 120161) := by
        exec_block
        grind
      obtain ⟨a0⟩ := v₅
      obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec (S := block [.copyN 120162 120028, .copyN 120163 120029])
        (show c₄.nreg 120023 ≠ c₄.nreg 120022 by rw [hq₄.hz, hq₄.tv]; omega) e₅
      refine ⟨c₅, _, .ifLtN_true (by rw [x150, hq.one]; omega) (e₁ ;; e₂ ;; e₃ ;; e₄ ;;
        ex'), by omega, ?_⟩
      grind [posOf]
  · have x152 := hs.2.2 h1
    obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.copyN 120160 120152,
        .copyN 120161 120152, .copyN 120162 120152, .copyN 120163 120152]) c 4 c₁,
      (c₁.nreg 120160 = sel.2 ∧ c₁.nreg 120161 = sel.2 ∧ c₁.nreg 120162 = sel.2 ∧
          c₁.nreg 120163 = sel.2) := by
      exec_block
      grind
    refine ⟨c₁, _, .ifLtN_false (by rw [show c.nreg 120150 = 1 by rw [hs.1, h1], hq.one]; omega) e₁, by omega, ?_⟩
    grind [posOf]

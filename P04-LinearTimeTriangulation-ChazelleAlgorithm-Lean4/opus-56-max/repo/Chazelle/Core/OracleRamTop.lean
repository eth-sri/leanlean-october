module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamMain

/-!
# Lemma 3.6 (WP-H), RAM part 15: the top test, the degenerate start, and the phases after loading

* `topS`: the ray above the top vertex misses the chain (answer `0`, done flag `120053`).
* `degS`: the ray starts along a chord: the answer is the far end of the chord (a point of the
  chain, class `1`: flag `1` and the edge of `Q` in `120124`; a side of the box: flag `0`).
* `restS`: the phases after loading: `topS`, then (if not done) the chord search, `degS`, and (if
  not done) `mainS`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK WalkKey
@[expose] public section

variable {P : Polygon} {W far w w' : ℕ} {C : Chain} {V : QV} {found deg f f' cb cb' : Prop}

/-- **The top test.** -/
def topS : Stmt :=
  sgnS 1 (.vtx 120022) (.vtx 120023) (.vtx 120022) ;;
    .ifLtN 120012 10010 (block [.constN 120005 0, .constN 120053 1]) (.instr (.constN 120053 0))

/-- **The answer of a degenerate start.** -/
def degS : Stmt :=
  .ifLtN 120012 120140
    (.ifLtN 120012 120143
      (block [.copyN 120120 120142, .copyN 120121 120023] ;;
        xpS ;;
          .ifLtN 120122 120011 (.instr (.constN 120005 0))
              (.ifLtN 120122 120048 (block [.constN 120005 1, .copyN 120006 120124])
                (.instr (.constN 120005 0))) ;;
            .instr (.constN 120053 1))
      .skip)
    .skip

/-- **The phases after loading.** -/
def restS : Stmt :=
  topS ;; .ifLtN 120053 120011
    (chordSearchS ;; chordPostS ;; degS ;; .ifLtN 120053 120011 mainS .skip) .skip

/-- The index read off a symbolic point (the edge of an edge point, the vertex of a vertex). -/
def symIdx : SymPt → ℕ
  | .vtx i => i
  | .onEdge e _ => e

/-- **The top test.** -/
theorem topS_exec (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W)
 (hv : QVOK P C V) (htv : V.tv < P.n) (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) :
    runs P W topS c 250 c',
      FrameB (fun r => Bk r || decide (r = 120005) || decide (r = 120053)) c c' ∧
      c'.nreg 120053 ≤ 1 ∧
      (c'.nreg 120053 = 1 ↔ (P.sheared.vtx V.tv).2 < (P.sheared.vtx V.hz).2) ∧
      (c'.nreg 120053 = 1 → c'.nreg 120005 = 0) := by
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, b₁, s₁⟩ := auto sgnS_exec hG _ 1 _
    (.vtx 120022) (.vtx 120023) (.vtx 120022) c hw _ _ _ rfl rfl rfl
    (show c.nreg 120022 < P.n by rw [hq.tv]; omega)
    (show c.nreg 120023 < P.n by rw [hq.hz]; exact hv.hz_lt)
    (show c.nreg 120022 < P.n by rw [hq.tv]; omega)
  simp only [SignTest, SymPt.eval, hq.tv, hq.hz] at s₁
  have hz₁ := (f₁.1 _ (by decide)).trans hq.zero
  have w₁ := e₁.wb_right
  suffices H : ∃ c' k, Exec P W (.ifLtN 120012 10010 (block [.constN 120005 0, .constN 120053 1])
      (.instr (.constN 120053 0))) c₁ c' k ∧ k ≤ 4 ∧
      FrameB (fun r => decide (r = 120005) || decide (r = 120053)) c₁ c' ∧ c'.nreg 120053 ≤ 1 ∧
      (c'.nreg 120053 = 1 ↔ c₁.nreg 10010 = 1) ∧ (c'.nreg 120053 = 1 → c'.nreg 120005 = 0) by
    obtain ⟨c', k, ex, hk, f, h1, h2, h3⟩ := H
    refine ⟨c', _, e₁ ;; ex, by omega, by grind, h1, by grind, h3⟩
  by_cases hb : c₁.nreg 10010 = 1
  · obtain ⟨c₂, k₂, e₂, hk₂, v₂⟩ : runsEq P W (block [.constN 120005 0, .constN 120053 1]) c₁ 2 c₂,
    c₂.nreg 120005 = 0 ∧ c₂.nreg 120053 = 1 := by
      exec_block
      all_goals grind
    refine ⟨c₂, _, auto .ifLtN_true, by omega,
      auto exec_frameB, by omega, by omega, fun _ => v₂.1⟩
  · have hb0 : c₁.nreg 10010 = 0 := by omega
    obtain ⟨c₂, e₂, v₂, -⟩ := auto const_exec (P := P) w₁ 120053 0
    refine ⟨c₂, _, auto .ifLtN_false, by omega,
      exec_frameB e₂ (by decide), by grind⟩

theorem symIdx_of_in {c : Config} {p : SymPt} (h : c.SymPtIn 120123 p) :
    c.nreg 120124 = symIdx p := by
  cases p with
  | vtx i => exact h.2
  | onEdge e h' => exact h.2.1

/-- The registers written by `degS`. -/
def BDg (r : ℕ) : Bool :=
  BX r || decide (120120 ≤ r ∧ r ≤ 120121) || decide (r = 120005) || decide (r = 120006) ||
    decide (r = 120053)

attribute [grind =] BDg

theorem wr_degS : wr BDg degS = true := by decide

/-- **The answer of a degenerate start.** -/
theorem degS_exec (hW : 8 * P.n + 32 ≤ W)
    (hv : QVOK P C V) (c : Config) (hw : WordsBounded W c) (hq : QConst P V c)
 (h140 : c.nreg 120140 ≤ 1) (h140' : c.nreg 120140 = 1 ↔ found)
    (h142 : found → c.nreg 120142 = far) (h143 : found → c.nreg 120143 ≤ 1)
    (h143' : found → (c.nreg 120143 = 1 ↔ deg)) :
    runs P W degS c 60 c', FrameB BDg c c' ∧
      (¬ (found ∧ deg) → ∀ r, c'.nreg r = c.nreg r) ∧
      (found ∧ deg → c'.nreg 120053 = 1 ∧
        (xpClass far = 1 → c'.nreg 120005 = 1 ∧ c'.nreg 120006 = symIdx (xpSym C V P.n far V.hz)) ∧
        (xpClass far ≠ 1 → c'.nreg 120005 = 0)) := by
  suffices H : ∃ c' k, Exec P W degS c c' k ∧ k ≤ 60 ∧
      (¬ (found ∧ deg) → ∀ r, c'.nreg r = c.nreg r) ∧
      (found ∧ deg → c'.nreg 120053 = 1 ∧
        (xpClass far = 1 → c'.nreg 120005 = 1 ∧ c'.nreg 120006 = symIdx (xpSym C V P.n far V.hz)) ∧
        (xpClass far ≠ 1 → c'.nreg 120005 = 0)) by
    obtain ⟨c', k, ex, hk, h1, h2⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex wr_degS, h1, h2⟩
  unfold degS
  by_cases hf : found
  swap
  · have : c.nreg 120140 = 0 := by grind
    exact ⟨c, _, auto .ifLtN_false _ (.skip hw), by grind⟩
  by_cases hd : deg
  swap
  · have : c.nreg 120143 = 0 := by grind
    exact ⟨c, _, .ifLtN_true (by rw [hq.zero, h140'.2 hf]; omega)
      (auto .ifLtN_false _ (.skip hw)), by grind⟩
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W (block [.copyN 120120 120142, .copyN 120121 120023]) c 2 c₁,
    (c₁.nreg 120120 = far ∧ c₁.nreg 120121 = V.hz ∧
        keeps c₁ c [120120, 120121]) := by
    exec_block
    exact ⟨rfl, by grind, by exact hq.hz,
      by grind⟩
  obtain ⟨x120, x121, r₁⟩ := v₁
  have_hq₁
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, v₂, s₂⟩ := auto xpS_exec _ hv c₁ e₁.wb_right
  rw [x120] at v₂
  rw [x120, x121] at s₂
  have hq₂ := auto hq₁.frame
  have w₂ := e₂.wb_right
  have hcl := xpClass_le far
  -- the answer
  obtain ⟨c₃, k₃, e₃, hk₃⟩ : runs P W (.ifLtN 120122 120011 (.instr (.constN 120005 0))
      (.ifLtN 120122 120048 (block [.constN 120005 1, .copyN 120006 120124])
        (.instr (.constN 120005 0)))) c₂ 5 c₃,
    (xpClass far = 1 → c₃.nreg 120005 = 1 ∧ c₃.nreg 120006 = symIdx (xpSym C V P.n far V.hz)) ∧
      (xpClass far ≠ 1 → c₃.nreg 120005 = 0) := by
    by_cases h0 : xpClass far = 0
    · obtain ⟨c₃, e₃, v₃, -⟩ := const_exec w₂ 120005 0 (by omega)
      exact ⟨c₃, _, .ifLtN_true (by rw [v₂, hq₂.one, h0]; omega) e₃, by omega,
        by omega, fun _ => v₃⟩
    by_cases h1 : xpClass far = 1
    · obtain ⟨c₃, k₃, e₃, hk₃, v₃⟩ : runsEq P W (block [.constN 120005 1,
          .copyN 120006 120124]) c₂ 2 c₃,
      c₃.nreg 120005 = 1 ∧
          c₃.nreg 120006 = c₂.nreg 120124 := by
        exec_block
        all_goals grind
      exact ⟨c₃, _, .ifLtN_false (by rw [v₂, hq₂.one, h1]; omega)
        (.ifLtN_true (by rw [v₂, hq₂.two, h1]; omega) e₃), by omega,
        fun _ => ⟨v₃.1, by grind [symIdx_of_in]⟩, by omega⟩
    · obtain ⟨c₃, e₃, v₃, -⟩ := const_exec w₂ 120005 0 (by omega)
      exact ⟨c₃, _, .ifLtN_false (by rw [v₂, hq₂.one]; omega)
        (.ifLtN_false (by rw [v₂, hq₂.two]; omega) e₃), by omega,
        by omega, fun _ => v₃⟩
  obtain ⟨c₄, e₄, v₄⟩ := auto const_exec (P := P) e₃.wb_right 120053 1
  refine ⟨c₄, _, .ifLtN_true (by rw [hq.zero, h140'.2 hf]; omega) (.ifLtN_true (by rw [hq.zero, show c.nreg 120143 = 1 by grind]; omega)
    (e₁ ;; e₂ ;; e₃ ;; e₄)), by omega, by grind, by grind⟩
  all_goals grind

/-- The registers written by `restS`. -/
def BRest (r : ℕ) : Bool :=
  Bk r || decide (r = 120005) || decide (r = 120053) || BCS r || BCP r || BDg r || BMain r

attribute [grind =] BRest

open Classical in
theorem selOf_congr {bD : Option ℕ}
    (hf : f ↔ f') (hw : f → w = w') (hcb : f → (cb ↔ cb')) :
    selOf C V bD f w cb = selOf C V bD f' w' cb' := by
  unfold selOf
  grind

/-- The partition point of the chord search. -/
def PartC (P : Polygon) (C : Chain) (V : QV) (m : ℕ → ℕ) (t : ℕ) : Prop :=
  t ≤ V.K ∧ (∀ j, j < t → chPr P C V m (chAt m V j) = true) ∧
    (t < V.K → chPr P C V m (chAt m V t) = false)

open Classical in
/-- The four walk positions of the main phase, for the partition point `t` and the hit `bD`. -/
noncomputable def mainPos (P : Polygon) (C : Chain) (V : QV) (m : ℕ → ℕ) (t : ℕ)
    (bD : Option ℕ) : ℕ × ℕ × ℕ × ℕ :=
  posOf V P.n (selOf C V bD (FoundC V m t) (nearC V m t) (CBof P C V bD (nearC V m t)))

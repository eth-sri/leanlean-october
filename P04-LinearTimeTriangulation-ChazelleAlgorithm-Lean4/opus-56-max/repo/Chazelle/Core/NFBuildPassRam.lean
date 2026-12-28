module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildPassProg

/-!
# WP-C (BuildNF), RAM part 9: executions of the pieces of the main pass (stack part)

`curS_exec`, `topS_exec`, `chordS_exec`, `stepS_exec`: register values and memory writes of the
pieces `curS`, `topS`, `chordS`, `stepS` of the main pass.
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {B B' : ℕ → Bool} {c₁ c₂ c₃ c c' : Config} {s : Stmt} {k dst x CT : ℕ}

/-- Decide the conditions of nested `if`s by `omega`. -/
macro "ifs_omega" : tactic =>
  `(tactic| repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]))


/-! ## Write sets allowing natural stores -/

/-- `wrOK` with natural stores allowed. -/
def wrOKM (B : ℕ → Bool) : Instr → Bool
  | .storeN _ _ => true
  | i => wrOK B i

/-- Every instruction satisfies `wrOKM B`. -/
def wrM (B : ℕ → Bool) : Stmt → Bool
  | .skip => true
  | .instr i => wrOKM B i
  | .seq s t => wrM B s && wrM B t
  | .ifLtN _ _ t e => wrM B t && wrM B e
  | .ifLtR _ _ t e => wrM B t && wrM B e
  | .whileLtN _ _ b => wrM B b
  | .whileLtR _ _ b => wrM B b

/-- Registers outside `B`, the real memory and the output agree (the natural memory may change). -/
def FrameM (B : ℕ → Bool) (c c' : Config) : Prop :=
  (agreesOn r c' c, B r = false) ∧ (∀ r, B r = false → c'.rreg r = c.rreg r) ∧
    c'.rmem = c.rmem ∧ c'.output = c.output

attribute [grind =] FrameM

theorem FrameM.refl (B : ℕ → Bool) (c : Config) : FrameM B c c :=
  by grind

theorem FrameM.trans (h₁ : FrameM B c₁ c₂)
    (h₂ : FrameM B c₂ c₃) : FrameM B c₁ c₃ :=
  (by grind)

theorem FrameM.mono (h : FrameM B c c')
    (hB : ∀ r, B r = true → B' r = true) : FrameM B' c c' :=
  by grind

theorem FrameB.toM (h : FrameB B c c') : FrameM B c c' :=
  by grind

/-- **Frame of a statement with natural stores.** -/
theorem exec_frameM {P : Polygon} {W : ℕ}
    (h : Exec P W s c c' k) (hs : wrM B s = true) : FrameM B c c' := by
  induction h with
  | skip _ => grind
  | @instr ins c c' _ he _ _ =>
    simp only [wrM] at hs
    cases ins <;> simp only [wrOKM, wrOK, Bool.false_eq_true] at hs <;>
      simp only [Instr.effect, Option.some.injEq] at he <;>
      (try split at he) <;> (try simp only [Option.some.injEq, reduceCtorEq] at he) <;> subst he <;>
      refine (by grind) <;>
      first_rfl
  | seq _ _ ih₁ ih₂ =>
    grind [wrM]
  | ifLtN_true _ _ ih =>
    grind [wrM]
  | ifLtN_false _ _ ih =>
    grind [wrM]
  | ifLtR_true _ _ ih =>
    grind [wrM]
  | ifLtR_false _ _ ih =>
    grind [wrM]
  | whileLtN_false _ _ => grind
  | whileLtN_true _ _ _ ih₁ ih₂ => exact (ih₁ hs).trans (ih₂ hs)
  | whileLtR_false _ _ => grind
  | whileLtR_true _ _ _ ih₁ ih₂ => exact (ih₁ hs).trans (ih₂ hs)

/-- A write set without stores allows stores. -/
theorem wrM_of_wr (h : wr B s = true) : wrM B s = true := by
  induction s with
  | skip => rfl
  | instr i => simp only [wr] at h; simp only [wrM]; cases i <;> simp_all [wrOK, wrOKM]
  | seq s t ihs iht =>
    grind [wrM, wr]
  | ifLtN a b s t ihs iht =>
    grind [wrM, wr]
  | ifLtR a b s t ihs iht =>
    grind [wrM, wr]
  | whileLtN a b s ih => simp only [wr] at h; grind [wrM]
  | whileLtR a b s ih => simp only [wr] at h; grind [wrM]

theorem wrM_mono (hB : ∀ r, B r = true → B' r = true)
    (h : wrM B s = true) : wrM B' s = true := by
  induction s with
  | skip => rfl
  | instr i => simp only [wrM] at h ⊢; cases i <;> simp_all [wrOK, wrOKM]
  | seq s t ihs iht =>
    grind [wrM]
  | ifLtN a b s t ihs iht =>
    grind [wrM]
  | ifLtR a b s t ihs iht =>
    grind [wrM]
  | whileLtN a b s ih => grind [wrM]
  | whileLtR a b s ih => grind [wrM]

section exec

variable {P : Polygon} {W : ℕ}

theorem wr_curS : wr (fun r => decide (r = 43110 ∨ r = 43111 ∨ r = 42110 ∨ r = 42111 ∨
    r = 42112 ∨ r = 43113 ∨ r = 43114)) curS = true := by decide

/-- **The current code.** -/
theorem curS_exec (d : Config) (hw : WordsBounded W d) {c T : ℕ} (hc : d.nmem (d.nreg 43103) = c)
    (hT : d.nreg 42000 = T) (h1 : d.nreg 42102 = 1) (h1' : d.nreg 43011 = 1)
    (hTW : T + 4 * c + 3 ≤ W) (hxW : d.nmem (T + 4 * c + 3) + 1 ≤ W) :
    runsEq P W curS d 12 d',
      d'.nreg 42110 = d.nmem (T + 4 * c) ∧ d'.nreg 42111 = d.nmem (T + 4 * c + 1) ∧
      d'.nreg 42112 = d.nmem (T + 4 * c + 2) ∧ d'.nreg 43113 = d.nmem (T + 4 * c + 3) ∧
      d'.nreg 43114 = d.nmem (T + 4 * c + 3) + 1 ∧
      FrameB (fun r => decide (r = 43110 ∨ r = 43111 ∨ r = 42110 ∨ r = 42111 ∨
        r = 42112 ∨ r = 43113 ∨ r = 43114)) d d' := by
  have x₀ := Exec.loadN (P := P) hw 43110 43103
  set d₀ := { d with nreg := upd d.nreg 43110 (d.nmem (d.nreg 43103)) } with hd₀
  obtain ⟨d₁, k₁, x₁, hk₁, e₁, g₁, p₁, fr₁, m₁, -, -, -, a₁⟩ := auto loadRec_exec (P := P) d₀ x₀.wb_right
    (src := 43110) (ad := 43111) (o := 42110) (c := c) (T := T)
  have w₁ := x₁.wb_right
  suffices H : ∃ d' k, Exec P W curS d d' k ∧ k = 12 ∧
      d'.nreg 42110 = d.nmem (T + 4 * c) ∧ d'.nreg 42111 = d.nmem (T + 4 * c + 1) ∧
      d'.nreg 42112 = d.nmem (T + 4 * c + 2) ∧ d'.nreg 43113 = d.nmem (T + 4 * c + 3) ∧
      d'.nreg 43114 = d.nmem (T + 4 * c + 3) + 1 by
    obtain ⟨d', k, x, hk, v1, v2, v3, v4, v5⟩ := H
    exact ⟨d', k, x, hk, v1, v2, v3, v4, v5, exec_frameB x wr_curS⟩
  obtain ⟨d₂, k₂, x₂, hk₂, v₂⟩ : runsEq P W (block [.addN 43111 43111 42102, .loadN 43113 43111, .addN 43114 43113 43011]) d₁ 3 d₂,
    d₂.nreg 43113 = d.nmem (T + 4 * c + 3) ∧
      d₂.nreg 43114 = d.nmem (T + 4 * c + 3) + 1 ∧
      keeps d₂ d₁ [43111, 43113, 43114] := by
    exec_block
    all_goals grind
  obtain ⟨b3, b4, g₂⟩ := v₂
  refine ⟨d₂, _, x₀ ;; x₁ ;; x₂, by omega, ?_, ?_, ?_, b3, b4⟩
  all_goals grind


theorem wr_topS (dst : ℕ) : wr (fun r => decide (r = dst ∨ r = 43116)) (topS dst) = true := by
  simp [topS, wr, block, wrOK]

/-- **The region index of the label.** -/
theorem topS_exec (d : Config) (hw : WordsBounded W d) (h0 : d.nreg 43010 = 0)
    (h1 : d.nreg 43011 = 1) (hSW : d.nreg 44006 + d.nreg 43101 ≤ W) :
    runs P W (topS dst) d 5 d',
      d'.nreg dst = (if d.nreg 43101 = 0 then 0 else d.nmem (d.nreg 44006 + d.nreg 43101 - 1)) ∧
      FrameB (fun r => decide (r = dst ∨ r = 43116)) d d' := by
  suffices H : ∃ d' k, Exec P W (topS dst) d d' k ∧ k ≤ 5 ∧
      d'.nreg dst = (if d.nreg 43101 = 0 then 0 else d.nmem (d.nreg 44006 + d.nreg 43101 - 1)) by
    obtain ⟨d', k, x, hk, hv⟩ := H
    exact ⟨d', k, x, hk, hv, exec_frameB x (wr_topS dst)⟩
  unfold topS
  by_cases hs : d.nreg 43101 = 0
  · refine spec_ifLtN_false (by omega) (spec_instr (auto Exec.constN) fun _ => ⟨by omega, ?_⟩)
    simp [hs]
  · refine_spec_ifLtN_true
    all_goals grind

/-- Five consecutive words written at `b`. -/
def wr5 (m : ℕ → ℕ) (b v0 v1 v2 v3 v4 : ℕ) (a : ℕ) : ℕ :=
  if a = b then v0 else if a = b + 1 then v1 else if a = b + 2 then v2 else if a = b + 3 then v3
  else if a = b + 4 then v4 else m a

theorem wr_chordS : wrM (fun r => decide (43130 ≤ r ∧ r < 43135)) chordS = true := by decide

/-- **The chord record** of `x = r43113` at `CT + 5 x`. -/
theorem chordS_exec (d : Config) (hw : WordsBounded W d) {B : ℕ} (hx : d.nreg 43113 = x)
    (hB : d.nreg 43001 = B) (hCT : d.nreg 44001 = CT) (h1 : d.nreg 43011 = 1)
    (hBW : B + 3 * x + 2 ≤ W) (hCW : CT + 5 * x + 4 ≤ W) :
    runs P W chordS d 25 d',
      d'.nmem = wr5 d.nmem (CT + 5 * x) (d.nmem (B + 3 * x)) (d.nmem (B + 3 * x + 1))
        (d.nmem (B + 3 * x + 2))
        (if d.nreg 42112 < 1 then d.nreg 43115 else d.nreg 43114)
        (if d.nreg 42112 < 1 then d.nreg 43114 else d.nreg 43115) ∧
      FrameM (fun r => decide (43130 ≤ r ∧ r < 43135)) d d' := by
  suffices H : runs P W chordS d 25 d',
    d'.nmem = wr5 d.nmem (CT + 5 * x) (d.nmem (B + 3 * x)) (d.nmem (B + 3 * x + 1))
        (d.nmem (B + 3 * x + 2))
        (if d.nreg 42112 < 1 then d.nreg 43115 else d.nreg 43114)
        (if d.nreg 42112 < 1 then d.nreg 43114 else d.nreg 43115) by
    grind [wr_chordS, exec_frameM]
  refine spec_seq ?_
  exec_block
  all_goals first
    | (config_simp; simp (config := { failIfUnchanged := false }) only [hx, hB, hCT, h1]; omega)
    | skip
  by_cases hp : d.nreg 42112 < 1
  · refine_spec_ifLtN_true_3
    all_goals grind [wr5]
  · refine_spec_ifLtN_false
    all_goals grind [wr5]


/-- The registers of the stack step. -/
def Bstep (r : ℕ) : Bool := decide (43130 ≤ r ∧ r < 43135) || decide (r = 43116 ∨ r = 43101)

attribute [grind =] Bstep

theorem wr_stepS : wrM Bstep stepS = true := by decide

/-- The memory after a push. -/
def pushMem (d : Config) (x B CT ST : ℕ) : ℕ → ℕ :=
  upd (wr5 d.nmem (CT + 5 * x) (d.nmem (B + 3 * x)) (d.nmem (B + 3 * x + 1))
    (d.nmem (B + 3 * x + 2))
    (if d.nreg 42112 < 1 then d.nreg 43115 else d.nreg 43114)
    (if d.nreg 42112 < 1 then d.nreg 43114 else d.nreg 43115)) (ST + d.nreg 43101) (d.nreg 43114)

/-- **The stack step**: pop if the label is `x + 1`, else chord record and push. -/
theorem stepS_exec (d : Config) (hw : WordsBounded W d) {B ST : ℕ} (hx : d.nreg 43113 = x)
    (hB : d.nreg 43001 = B) (hCT : d.nreg 44001 = CT) (hST : d.nreg 44006 = ST)
    (h1 : d.nreg 43011 = 1) (hBW : B + 3 * x + 2 ≤ W) (hCW : CT + 5 * x + 4 ≤ W)
    (hSW : ST + d.nreg 43101 ≤ W) (hsW : d.nreg 43101 + 1 ≤ W) :
    runs P W stepS d 32 d', FrameM Bstep d d' ∧
      (d.nreg 43115 = d.nreg 43114 → d'.nreg 43101 = d.nreg 43101 - 1 ∧ d'.nmem = d.nmem) ∧
      (d.nreg 43115 ≠ d.nreg 43114 → d'.nreg 43101 = d.nreg 43101 + 1 ∧
        d'.nmem = pushMem d x B CT ST) := by
  have push : runs P W pushS d 28 d', d'.nreg 43101 = d.nreg 43101 + 1 ∧
      d'.nmem = pushMem d x B CT ST := by
    obtain ⟨d₁, k₁, x₁, hk₁⟩ := auto chordS_exec (P := P) d
    have w₁ := x₁.wb_right
    refine spec_seq ⟨d₁, k₁, x₁, ?_⟩
    exec_block
    all_goals grind [pushMem]
  unfold stepS
  by_cases a1 : d.nreg 43115 < d.nreg 43114
  · obtain ⟨d', k, x', hk⟩ := push
    refine ⟨d', k + 1, .ifLtN_true a1 x', by omega, exec_frameM (.ifLtN_true a1 x') wr_stepS,
      by grind⟩
  by_cases a2 : d.nreg 43114 < d.nreg 43115
  · obtain ⟨d', k, x', hk⟩ := push
    have X := Exec.ifLtN_false (t := pushS) a1 (Exec.ifLtN_true (e := popS) a2 x')
    refine ⟨d', _, X, by omega, exec_frameM X wr_stepS, by grind⟩
  · have X := Exec.ifLtN_false (t := pushS) a1 (Exec.ifLtN_false (t := pushS) a2 (Exec.subN (P := P) hw 43101 43101 43011))
    refine ⟨_, _, X, by omega, exec_frameM X wr_stepS, fun _ => ⟨?_, rfl⟩,
      fun h => auto absurd⟩
    simp [h1]

module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimSecRam
public import Chazelle.Core.NFLocateSpec

/-!
# Sweep RAM primitives (WP-D2), part 5: the calling convention, walk directions, turn tests

## Calling convention of the primitives

A primitive is `.seq pHead core`: `pHead` reads the chain descriptor whose address is in register
`50200`; the other inputs are in `50201 … 50209`, the outputs in `50210 …`.  A primitive writes
only the bands `bSign` and `bLocate` (registers `10000 … 10599`, `50000 … 50199` and
`50210 … 50999`: `Bprim`), no memory, and does not move the allocator.  Its contract
(`prim_meets`) has the precondition `PrimPre Inp` (good environment, the word bound
`hostWords n ≤ W`, a well-formed chain descriptor below the allocator, the input condition
`Inp`) and the postcondition `PrimPost Out` (the output condition `Out` for **every** chain the
descriptor describes, i.e. for the chain, `NFLoc.chain_eq_of_desc`).

## Primitives of this file (design-merge-v2 §9.6 item 2)

* `dirAt`: the direction code `WalkKey.dirCode (chainModel C) e` of a walk edge (the procedure
  of `NFLoc.chainDir` on the chain environment, which it restores).
* `turnNext`: the sign code (`sgnCode`) of `sideCross (W.vtx (p + 1) - W.vtx p) (σ, 0)`;
  `turnPrev`: that of `sideCross (σ, 0) (W.vtx (p - 1) - W.vtx p)` (indices modulo `n`,
  `σ = dirOf (register 50203)`), the turning conditions of `Sweep.genuine_of_after` and
  `Sweep.genuine_of_before`.
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK WalkKey NFLoc
open Chazelle.Chain (sideCcw sideCross sideDot sideLeft sideLeftOf)

@[expose] public section

/-! ## The calling convention -/

variable {K W e p : ℕ} {P : Polygon}

/-- The registers a primitive may write. -/
def Bprim (r : ℕ) : Bool :=
  decide (10000 ≤ r ∧ r < 10600) || decide (50000 ≤ r ∧ r < 50200) ||
    decide (50210 ≤ r ∧ r < 51000)

/-- The bands of the primitives. -/
def primBands : Finset ℕ := {bSign, bLocate}

attribute [grind =] Bprim primBands

/-- **The precondition of a primitive**: good environment, word bound, a well-formed chain
descriptor below the allocator at the address in `50200`, and the input condition. -/
def PrimPre (Inp : Polygon → ℕ → Chain → Config → Prop) (P : Polygon) (W : ℕ) (c : Config) :
    Prop :=
  P.GoodEnv ∧ hostWords P.n ≤ W ∧ ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 50200) ∧
    ∃ H C, ChainDescAt c.nmem (c.nreg 50200) P.sheared H C ∧ Inp P W C c

/-- **The postcondition of a primitive**: the output condition for the chain of the
descriptor. -/
def PrimPost (Out : Polygon → Chain → Config → Config → Prop) (P : Polygon) (c c' : Config) :
    Prop :=
  ∀ H C, ChainDescAt c.nmem (c.nreg 50200) P.sheared H C → Out P C c c'

/-- The input registers survive `pHead`. -/
theorem pHead_inputs {c c' : Config} (h : FrameB Bhead c c') :
    agreesOn r c' c, 50200 ≤ r → r < 50210 := by grind

/-- **From an execution lemma of the core to the contract of the primitive.** -/
theorem prim_meets {core : Stmt} {B : ℕ → Bool}
    {Inp : Polygon → ℕ → Chain → Config → Prop} {Out : Polygon → Chain → Config → Config → Prop}
    (hB : ∀ r, B r = true → Bprim r = true) (hwr : wr B (pHead ;; core) = true)
    (hcore : ∀ (P : Polygon) (W : ℕ) (H : Host) (C : Chain) (c₀ c : Config),
      ChainDescAt c₀.nmem (c₀.nreg 50200) P.sheared H C →
      CEnv P W H C c → Inp P W C c₀ → (agreesOn r c c₀, 50200 ≤ r → r < 50210) →
      runs P W core c K c', Out P C c₀ c') :
    Meets (pHead ;; core) primBands (PrimPre Inp) (PrimPost Out) (fun _ _ => K + 800) := by
  intro P W c hw ⟨hG, hW, hwf, H, C, hC, hin⟩ hroom
  obtain ⟨hX5, hwf'⟩ := hwf
  obtain ⟨hlen, hHwf, haW, hs⟩ := hwf' H C hC
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, hE₁⟩ := auto pHead_exec hG hW c hw rfl
  obtain ⟨c₂, k₂, e₂, hk₂, hout⟩ := hcore P W H C c c₁ hC hE₁ hin (pHead_inputs f₁)
  refine ⟨c₂, _, e₁ ;; e₂, by grind, fun H' C' hC' => ?_, auto frame_of_frameB (exec_frameB (e₁ ;; e₂) hwr)⟩
  rw [← chain_eq_of_desc hC hC']
  omega

/-! ## The direction of a walk edge -/

/-- The direction procedure of `NFLoc.chainDir` without its header (edge in `50002`). -/
def dirCore : Stmt :=
  .ifLtN 50002 50081 smallDir
    (block [.subN 50056 50002 50081, .subN 50057 50056 50053] ;;
      .ifLtN 50057 50053 chGeneral (setDir 1))

/-- Restore the chain environment (the constant `1` and the host count). -/
def envRestore : Stmt := .instr (.constN 50032 1) ;; cntStmt ;; .instr (.copyN 50087 50063)

/-- **The direction code of the walk edge in `50002`** into `10502`. -/
def dirAt : Stmt := dirCore ;; envRestore

/-- The registers `dirCore` may write: those of `NFLoc`'s direction procedure except the
descriptor registers of the chain environment. -/
def Bdc (r : ℕ) : Bool :=
  Bdir r && !([50052, 50053, 50054, 50055, 50060, 50081, 50082, 50083, 50084, 50085].contains r)

attribute [grind =] Bdc

theorem wr_dirCore : wr Bdc dirCore = true := by decide

theorem wr_dirAt : wr Bdir dirAt = true := by decide

/-- **The direction code of a walk edge** (at most `82 |H| + 640` steps). -/
theorem dirAt_exec {H : Host} {C : Chain} (c : Config)
    (hE : CEnv P W H C c) (h02 : c.nreg 50002 = e) (he : e < 2 * C.m + 7) :
    runs P W dirAt c (82 * H.length + 640) c', FrameB Bdir c c' ∧
      CEnv P W H C c' ∧ c'.nreg 10502 = dirCode C.model e := by
  have hw := hE.wb
  have hW := hE.hW
  have_hQn
  have hNlen := hE.n_eq
  have hmN := C.m_lt
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runs P W dirCore c (70 * H.length + 600) c₁,
    c₁.nreg 10502 = dirCode C.model e := by
    by_cases hsm : e < 6
    · obtain ⟨c₂, k₂, e₂, hk₂, d₂⟩ := smallDir_exec c hw (by omega) hE.r32 hE.r82
        hE.r83 hE.r84 hE.r85 (by omega)
      refine ⟨c₂, _, .ifLtN_true (by rw [h02, hE.r81]; omega) e₂, by omega, ?_⟩
      rw [d₂, h02, chain_dirCode_small C hsm]
    obtain ⟨c₂, k₂, e₂, hk₂, q56, q57, r₂⟩ : runsEq P W (block [.subN 50056 50002 50081, .subN 50057 50056 50053]) c 2 c₂,
      c₂.nreg 50056 = e - 6 ∧ c₂.nreg 50057 = e - 6 - C.m ∧
        keeps c₂ c [50056, 50057] := by
      exec_block
      refine ⟨rfl, by config_simp; rw [h02, hE.r81], by config_simp; rw [h02, hE.r81, hE.r53],
        by grind⟩
    have p53 : c₂.nreg 50053 = C.m := by rwd [r₂, hE.r53]
    by_cases hg : e - 6 - C.m < C.m
    · obtain ⟨c₃, k₃, e₃, hk₃, sp₁, sp₂, hsp₁, hsp₂, d₃⟩ := auto chGeneral_exec hE.hG hW c₂ e₂.wb_right
        (by rw [(auto exec_frameB e₂ (B := Bl [50056, 50057])).2.2.1]; exact hE.hH) hE.wf hE.aW hE.NW hE.hs _ C.topIdx_le _
        (by rwd [r₂, hE.r32]) _
        (by rwd [r₂, hE.r52]) p53
        (by rwd [r₂, hE.r54]) rfl q56
      refine ⟨c₃, _, .ifLtN_false (by rw [h02, hE.r81]; omega)
        (e₂ ;; auto .ifLtN_true), by omega, ?_⟩
      rw_d₃
      have hS : (if c₂.nreg 50055 = 1 then C.topIdx else 2 * C.m - C.topIdx) =
          C.sideS C.sideBeta := by
        rwd [r₂]
        unfold Chain.sideS
        by_cases hb : C.sideBeta = true
        · rw [ite_eq_left (hE.r55.2 hb), ite_eq_left hb]
        · rw [ite_eq_right (mt hE.r55.1 hb), ite_eq_right hb]
      rw_hS
      rw [chain_vertex_host C hE.hP _ (by rw [hQn]; omega),
        chain_vertex_host C hE.hP _ (by rw [hQn]; omega)]
    · refine ⟨{ c₂ with nreg := upd c₂.nreg 10502 1 }, _, .ifLtN_false (by rw [h02, hE.r81]; omega)
        (e₂ ;; auto .ifLtN_false _ (auto Exec.constN e₂.wb_right)), by omega, ?_⟩
      simp only [upd_same]
      rw [show e = 2 * C.m + 6 by omega, chain_dirCode_last]
  have f₁ := exec_frameB e₁ wr_dirCore
  have e₂ := auto Exec.constN (P := P) e₁.wb_right 50032 1
  set c₂ := { c₁ with nreg := upd c₁.nreg 50032 1 } with hc₂
  have k₂ : agreesOn r c₂ c, Bdc r = false → r ≠ 50032 := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, n63, E₃⟩ := auto cnt_exec (P := P) (n := P.n) c₂ e₂.wb_right
    (by rw [show c₂.nmem = c.nmem by grind]; exact hE.hH) _
    hE.aW (by have := hE.NW; omega)
  have e₄ := Exec.copyN (P := P) e₃.wb_right 50087 50063
  set c₄ := { c₃ with nreg := upd c₃.nreg 50087 (c₃.nreg 50063) } with hc₄
  have r₄ : keeps c₄ c₃ [50087] := by grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄) wr_dirAt, ?_, ?_⟩
  · refine hE.keep e₄.wb_right (by grind)
      fun r hr => ?_
    simp_envRegs
    rcases_hr_2
    · rwd [r₄, f₃.1, hc₂]; simp [hE.r32]
    · grind
    · grind
    · grind
    · grind
    · grind
    · rwd [r₄, E₃.h61, hE.host.h61]
    · rwd [r₄, E₃.h67, hE.host.h67]
    · rwd [r₄, E₃.h68, hE.host.h68]
    · rwd [r₄, E₃.h69, hE.host.h69]
    · grind
    · rwd [r₄, f₃.1, k₂]
    · rwd [r₄, f₃.1, k₂]
    · rwd [r₄, f₃.1, k₂]
    · rwd [r₄, f₃.1, k₂]
    · rw [hc₄]; simp [n63, hE.r87]
  grind

/-! ## Turning tests -/

/-- The sign code of a real number: `1` positive, `2` negative, `0` zero. -/
noncomputable def sgnCode (x : ℝ) : ℕ := if 0 < x then 1 else if x < 0 then 2 else 0

/-- The sign code the machine computes from a direction code `d` and a direction register `σ`. -/
def turnCode (d σ : ℕ) : ℕ :=
  if d = 0 then 0 else if σ = 1 then (if d = 2 then 1 else 2) else (if d = 2 then 2 else 1)

attribute [grind =] turnCode

/-- The output of the turning tests: `50210 := turnCode (10502) (50203)`. -/
def turnOut : Stmt :=
  .ifLtN 10502 50032 (.instr (.constN 50210 0))
    (.ifLtN 50203 50032
      (.ifLtN 50032 10502 (.instr (.constN 50210 2)) (.instr (.constN 50210 1)))
      (.ifLtN 50032 50203
        (.ifLtN 50032 10502 (.instr (.constN 50210 2)) (.instr (.constN 50210 1)))
        (.ifLtN 50032 10502 (.instr (.constN 50210 1)) (.instr (.constN 50210 2)))))

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, e, hk, h1, h3⟩ := auto fin 2))

theorem turnOut_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
    (h32 : c.nreg 50032 = 1) (hd : c.nreg 10502 ≤ 2) :
    runs P W turnOut c 9 c', c'.nreg 50210 = turnCode (c.nreg 10502)
      (c.nreg 50203) ∧ keeps c' c [50210] := by
  unfold turnOut
  have fin : ∀ v, v ≤ 2 → v = turnCode (c.nreg 10502) (c.nreg 50203) →
      runsEq P W (.instr (.constN 50210 v)) c 1 c',
        c'.nreg 50210 = turnCode (c.nreg 10502) (c.nreg 50203) ∧
        keeps c' c [50210] := fun v hv hvt =>
    ⟨_, 1, auto Exec.constN, rfl, by grind⟩
  by_cases h0 : c.nreg 10502 < c.nreg 50032
  · obtain ⟨c', k, e, hk, h1, h2⟩ := auto fin 0
    exact ⟨c', _, .ifLtN_true h0 e, by omega, h1, h2⟩
  rw [h32] at h0
  have g0 : ¬ c.nreg 10502 < c.nreg 50032 := by omega
  by_cases hs : c.nreg 50203 < c.nreg 50032
  · by_cases h2 : c.nreg 50032 < c.nreg 10502
    · rw [h32] at h2
      obtain_c_11
      exact ⟨c', _, .ifLtN_false g0 (auto .ifLtN_true _ (auto .ifLtN_true)),
        by omega, h1, h3⟩
    · rw [h32] at h2
      obtain_c_4
      exact ⟨c', _, .ifLtN_false g0 (auto .ifLtN_true _ (auto .ifLtN_false)),
        by omega, h1, h3⟩
  have gs : ¬ c.nreg 50203 < c.nreg 50032 := by omega
  by_cases hs2 : 1 < c.nreg 50203
  · by_cases h2 : 1 < c.nreg 10502
    · obtain_c_11
      exact ⟨c', _, .ifLtN_false g0 (.ifLtN_false gs (auto .ifLtN_true _
        (auto .ifLtN_true))), by omega, h1, h3⟩
    · obtain_c_4
      exact ⟨c', _, .ifLtN_false g0 (.ifLtN_false gs (auto .ifLtN_true _
        (auto .ifLtN_false))), by omega, h1, h3⟩
  · by_cases h2 : 1 < c.nreg 10502
    · obtain_c_4
      exact ⟨c', _, .ifLtN_false g0 (.ifLtN_false gs (auto .ifLtN_false _
        (auto .ifLtN_true))), by omega, h1, h3⟩
    · obtain_c_11
      exact ⟨c', _, .ifLtN_false g0 (.ifLtN_false gs (auto .ifLtN_false _
        (auto .ifLtN_false))), by omega, h1, h3⟩

section
variable (M : Model)

theorem dirCode_le_two (e : ℕ) : dirCode M e ≤ 2 := by
  unfold dirCode; grind

/-- **The turning sign after a vertex**: `sideCross (b - v) (s, 0)` for the walk edge `v → b`. -/
theorem sgnCode_turnNext (p σ : ℕ) :
    sgnCode (sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((dirOf σ, 0))) =
      turnCode (dirCode M p) σ := by
  rw [show sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((dirOf σ, 0) : Point) =
      -(dirOf σ * ((M.W.vtx ((p + 1) % M.W.n)).2 - (M.W.vtx p).2)) by
      unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; ring]
  unfold sgnCode turnCode dirCode Model.wa Model.wb dirOf
  split_ifs <;> first | rfl | omega | (exfalso; linarith)

/-- **The turning sign before a vertex**: `sideCross (s, 0) (a - v)` for the walk edge
`a → v`. -/
theorem sgnCode_turnPrev (hp : p < M.W.n) (σ : ℕ) :
    sgnCode (sideCross ((dirOf σ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p)) =
      turnCode (dirCode M ((p + M.W.n - 1) % M.W.n)) σ := by
  rw [← sgnCode_turnNext M _ σ, show ((p + M.W.n - 1) % M.W.n + 1) % M.W.n = p by
      rcases Nat.eq_zero_or_pos p with rfl | h0
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (show M.W.n - 1 < M.W.n by omega),
          auto Nat.sub_add_cancel, Nat.mod_self]
      · rw [show p + M.W.n - 1 = (p - 1) + M.W.n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show p - 1 < M.W.n by omega), Nat.sub_add_cancel h0,
          Nat.mod_eq_of_lt hp]]
  congr 1
  unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; ring

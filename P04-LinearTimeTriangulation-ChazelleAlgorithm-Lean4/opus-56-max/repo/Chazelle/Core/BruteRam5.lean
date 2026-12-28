module

public import Chazelle.Auto
public import Chazelle.Core.BruteRam4

/-!
# WP-K on the RAM, part 5: the far edge and the emission of a chord

`farS d` turns the result of the scan into `farEdge C k (sig d)` (register `180082`);
`writeS d` stores the triple `(a + k, lp, rp)` at the next address (`180024`) and counts it
(`180019`); `emitS d = scanS d ; farS d ; writeS d` (`emitS_exec`).
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {x M W b k d A len p : ℕ} {P : Polygon} {C : Chain}

/-- `x mod 2m` for `x < 4m`, by one comparison. -/
def modS : Stmt := .ifLtN 180083 180012 (.instr (.copyN 180082 180083))
  (.instr (.subN 180082 180083 180012))

theorem mod_small (hx : x < 2 * M) : x % M = if x < M then x else x - M := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

theorem modS_exec (c : Config) (hw : WordsBounded W c)
    (hM : 0 < M) (h12 : c.nreg 180012 = M) (hx : c.nreg 180083 < 2 * M) :
    runs P W modS c 3 c', c'.nreg 180082 = c.nreg 180083 % M ∧
      FrameB (fun r => decide (r = 180082)) c c' := by
  have fr : ∀ v, FrameB (fun r => decide (r = 180082)) c
      { c with nreg := upd c.nreg 180082 v } := by grind
  rw [mod_small hx]
  by_cases h : c.nreg 180083 < M
  · exact ⟨_, _, auto .ifLtN_true _ (Exec.copyN hw 180082 180083), by omega,
      by grind, fr _⟩
  · exact ⟨_, _, auto .ifLtN_false _ (Exec.subN hw 180082 180083 180012),
      by omega, by grind, fr _⟩

/-- The forward tour position of the chain edge `best`. -/
def fwdS : Stmt := block [.addN 180083 180052 180012, .subN 180083 180083 180015] ;; modS

/-- The backward tour position. -/
def bwdS : Stmt := block [.subN 180083 180012 180011, .subN 180083 180083 180052,
  .addN 180083 180083 180012, .subN 180083 180083 180015] ;; modS

/-- The far walk edge. -/
def farS (d : ℕ) : Stmt :=
  .ifLtN 180051 180011 (.instr (.constN 180082 (if d = 0 then 3 else 1)))
    (block [.addN 180055 180000 180052, .addN 180080 180055 180011] ;;
      testS 2 (.v 180055) (.v 180080) (.v 180035) 180081 ;;
        .ifLtN 180081 180011 bwdS fwdS ;; .instr (.addN 180082 180082 180027))

/-- The registers the far edge reads (beyond `SI`). -/
def FI (C : Chain) (c : Config) : Prop :=
  c.nreg 180012 = 2 * C.m ∧ c.nreg 180015 = tS C ∧ c.nreg 180027 = 6

theorem FI.keep {c c' : Config} (h : FI C c) (F : FrameB Bsc c c') : FI C c' :=
  ⟨by rwd [F.1, h.1], by rwd [F.1, h.2.1], by rwd [F.1, h.2.2]⟩

set_option hygiene false

local macro "obtain_c₂_6" : tactic => `(tactic| (
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto modS_exec (P := P) c₁ e₁.wb_right (M := 2 * C.m)
    refine ⟨c₂, _, e₁ ;; e₂, by omega, by grind,
      auto (auto sc_of_one _ R₁).trans⟩))

section
variable (c : Config) (hw : WordsBounded W c) (hF : FI C c)
include hw hF

theorem fwdS_exec
    (hb : c.nreg 180052 = b) (hbm : b < C.m) (hW : 4 * C.m ≤ W) :
    runs P W fwdS c 5 c', c'.nreg 180082 = fwdIdx C.m (tS C) b ∧
      FrameB Bsc c c' := by
  obtain ⟨h12, h15, -⟩ := hF
  obtain ⟨c₁, k₁, e₁, hk₁, q83, R₁⟩ : runsEq P W (block [.addN 180083 180052 180012, .subN 180083 180083 180015]) c 2 c₁,
    c₁.nreg 180083 = b + 2 * C.m - tS C ∧ FrameB (fun r => decide (r = 180083)) c c₁ := by
    exec_block
    all_goals grind
  obtain_c₂_6

theorem bwdS_exec
    (h11 : c.nreg 180011 = 1) (hb : c.nreg 180052 = b) (hbm : b < C.m)
    (hW : 4 * C.m ≤ W) :
    runs P W bwdS c 7 c', c'.nreg 180082 = bwdIdx C.m (tS C) b ∧
      FrameB Bsc c c' := by
  obtain ⟨h12, h15, -⟩ := hF
  obtain ⟨c₁, k₁, e₁, hk₁, q83, R₁⟩ : runsEq P W (block [.subN 180083 180012 180011, .subN 180083 180083 180052,
        .addN 180083 180083 180012, .subN 180083 180083 180015]) c 4 c₁,
    c₁.nreg 180083 = 2 * C.m - 1 - b + 2 * C.m - tS C ∧
      FrameB (fun r => decide (r = 180083)) c c₁ := by
    exec_block
    all_goals grind
  obtain_c₂_6

end

theorem farEdge_some {σ : ℝ} (h : scan C k σ C.m = some b) :
    farEdge C k σ = (if 0 < det (C.vertex b) (C.vertex (b + 1)) (C.vertex k) then
      fwdIdx C.m (tS C) b else bwdIdx C.m (tS C) b) + 6 := by
  grind [farEdge]

theorem farS_exec (hG : P.GoodEnv) (hW : P.n + 8 ≤ W) (hW4 : 4 * P.n ≤ W)
 (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (hd : d ≤ 1)
    (hk : k ≤ C.m) (c : Config) (hw : WordsBounded W c) (hS : SI C (C.s + k) c) (hF : FI C c)
    (hE : Enc (c.nreg 180051) (c.nreg 180052) (scan C k (sig d) C.m)) :
    runs P W (farS d) c 270 c', FrameB Bsc c c' ∧
      c'.nreg 180082 = farEdge C k (sig d) := by
  obtain ⟨h0, h1, h11, h35⟩ := hS
  rcases hsc : scan C k (sig d) C.m with _ | b
  · rw [hsc] at hE
    simp only [Enc] at hE
    refine ⟨_, _, auto .ifLtN_true _ (auto Exec.constN hw 180082 (if d = 0 then 3 else 1)), by omega,
      by grind, ?_⟩
    all_goals grind [sig, farEdge]
  · rw [hsc] at hE
    obtain ⟨hf⟩ := hE
    have hbm := (scan_some hsc).1
    obtain ⟨c₁, k₁, e₁, hk₁, q55, q80, R₁⟩ : runsEq P W (block [.addN 180055 180000 180052, .addN 180080 180055 180011]) c 2 c₁,
      c₁.nreg 180055 = C.s + b ∧ c₁.nreg 180080 = C.s + b + 1 ∧
        FrameB (fun r => decide (r = 180055 ∨ r = 180080)) c c₁ := by
      exec_block
      all_goals grind
    have G₁ := auto sc_of_two _ _ R₁
    obtain ⟨c₂, k₂, e₂, hk₂, F₂, b81, t81⟩ := auto testV_exec hG _ (op := 2)
      _ (r₃ := 180035) (d := 180081) _
      _ _ c₁ e₁.wb_right q55 q80
      (by rwd [G₁.1, h35])
    simp only [SignTest] at t81
    rwd [vtxQ, show C.s + b + 1 = C.s + (b + 1) by ring,
      vtxQ, vtxQ] at t81
    have G₂ := G₁.trans (auto sc_of_bt _ F₂)
    have F₂' := hF.keep G₂
    have k11 : c₂.nreg 180011 = 1 := by grind
    obtain ⟨c₃, k₃, e₃, hk₃, q82, G₃⟩ : runs P W (.ifLtN 180081 180011 bwdS fwdS) c₂ 9 c₃,
      c₃.nreg 180082 = (if 0 < det (C.vertex b) (C.vertex (b + 1)) (C.vertex k) then
          fwdIdx C.m (tS C) b else bwdIdx C.m (tS C) b) ∧ FrameB Bsc c₂ c₃ := by
      by_cases hdt : 0 < det (C.vertex b) (C.vertex (b + 1)) (C.vertex k)
      · obtain ⟨c', k', e', hk', q', G'⟩ := fwdS_exec c₂ e₂.wb_right F₂' (by grind) hbm (by omega)
        exact ⟨c', _, auto .ifLtN_false, by omega,
          by grind, G'⟩
      · have h0' : c₂.nreg 180081 = 0 := by grind
        obtain ⟨c', k', e', hk', q', G'⟩ := bwdS_exec c₂ e₂.wb_right F₂' k11 (by grind) hbm (by omega)
        exact ⟨c', _, auto .ifLtN_true, by omega,
          by grind, G'⟩
    have F₃' := F₂'.keep G₃
    refine ⟨_, _, auto .ifLtN_false _ (e₁ ;; e₂ ;; e₃ ;; Exec.addN e₃.wb_right 180082 180082 180027 (by
        rw [q82, F₃'.2.2]
        have h1 := (fwdIdx_spec hbm).1
        have h2 := (bwdIdx_spec hbm).1
        grind)),
      by omega, (G₂.trans G₃).trans ⟨fun r hr => ?_, fun r _ => rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [show r ≠ 180082 by
          grind]
    · rw [farEdge_some hsc]
      simp only [Config.nreg_mk, Machine.upd_same]
      rw [q82, F₃'.2.2]

/-! ## Writing the triple -/

/-- Store the triple of direction `d`. -/
def writeS (d : ℕ) : Stmt :=
  putS 180024 180035 ;; putS 180024 (if d = 0 then 180044 else 180082) ;;
    putS 180024 (if d = 0 then 180082 else 180044) ;; .instr (.addN 180019 180019 180011)

/-- The write set of an emission. -/
def Bem (r : ℕ) : Bool := Bsc r || decide (r = 180024 ∨ r = 180019)

attribute [grind =] Bem

theorem writeS_exec (c : Config) (hw : WordsBounded W c)
    (h24 : c.nreg 180024 = A) (h19 : c.nreg 180019 = len) (h11 : c.nreg 180011 = 1)
    (hA : A + 3 ≤ W) (hl : len + 1 ≤ W) :
    runsEq P W (writeS d) c 7 c', c'.nreg 180024 = A + 3 ∧
      c'.nreg 180019 = len + 1 ∧
      c'.nmem = upd (upd (upd c.nmem A (c.nreg 180035)) (A + 1)
        (c.nreg (if d = 0 then 180044 else 180082))) (A + 2)
        (c.nreg (if d = 0 then 180082 else 180044)) ∧
      keeps c' c [180024, 180019] ∧ sameRest c' c := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto putS_exec (P := P) c hw (p := 180024)
    (v := 180035)
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto putS_exec (P := P) c₁ e₁.wb_right
    (p := 180024) (v := if d = 0 then 180044 else 180082)
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto putS_exec (P := P) c₂ e₂.wb_right
    (p := 180024) (v := if d = 0 then 180082 else 180044)
  refine ⟨_, _, e₁ ;; e₂ ;; e₃ ;; auto Exec.addN e₃.wb_right 180019 180019 180011, by omega, ?_, ?_, ?_, by grind⟩
  all_goals grind

/-- **Emit the chord of `v_k` in direction `d`.** -/
def emitS (d : ℕ) : Stmt := scanS d ;; farS d ;; writeS d

theorem emitS_exec (hG : P.GoodEnv) (hW : P.n + 8 ≤ W) (hW4 : 4 * P.n ≤ W)
 (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (hd : d ≤ 1)
    (hk : k ≤ C.m) (c : Config) (hw : WordsBounded W c) (hS : SI C (C.s + k) c) (hF : FI C c)
 (h24 : c.nreg 180024 = A) (h19 : c.nreg 180019 = len) (h44 : c.nreg 180044 = p)
    (hA : A + 3 ≤ W) (hl : len + 1 ≤ W) :
    ∃ c' k', Exec P W (emitS d) c c' k' ∧ k' ≤ 1602 * C.m + 282 ∧ 7 ≤ k' ∧ c'.nreg 180024 = A + 3 ∧
      c'.nreg 180019 = len + 1 ∧
      c'.nmem = upd (upd (upd c.nmem A (C.s + k)) (A + 1)
        (if d = 0 then p else farEdge C k (sig d))) (A + 2)
        (if d = 0 then farEdge C k (sig d) else p) ∧
      (agreesOn r c' c, Bem r = false) ∧ (∀ r, Bsc r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, E₁⟩ := scanS_exec (d := d) hG hW hC hsn hk c hw hS
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, q82⟩ := farS_exec hG hW hW4 hC hsn hd hk c₁
    e₁.wb_right (hS.keep F₁) (hF.keep F₁) E₁
  have G := F₁.trans F₂
  obtain ⟨c₃, k₃, e₃, hk₃, p24, p19, m₃⟩ := auto writeS_exec (P := P) (d := d) c₂
    e₂.wb_right _
    _ (by rwd [G.1, hS.2.2.1]) hA hl
  have k35 : c₂.nreg 180035 = C.s + k := by rwd [G.1, hS.2.2.2]
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, by omega, p24, p19, ?_, by grind⟩
  all_goals grind

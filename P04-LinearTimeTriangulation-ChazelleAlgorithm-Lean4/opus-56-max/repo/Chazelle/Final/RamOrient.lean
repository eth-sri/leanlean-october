module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Final.Transfer
public import Chazelle.Final.RamPieceTri
public import Chazelle.Final.RamSplit

/-!
# The orientation sign on the RAM

`orientStmt` computes `orient Q` for the geometry polygon `Q` related to the input `P` by a shear
(`Chazelle.Core.ShearRel`) into the real register `100`, in time linear in `n`: it finds a
`(y, x)`-lexicographically smallest vertex `k` of `P` (which is one of `Q`, `YlexAgree`) and sets
`rreg 100 := 1` if the corner determinant `det v_{k-1} v_k v_{k+1}` is positive (the same for `P`
and `Q`, `det_shearPt`), `-1` otherwise (`orient_eq_of_ylexMin`).

Registers written: natural `230 … 236`, real `100` and `230 … 243`.
-/

namespace Chazelle.Final

open Machine Machine.Stmt Programs
open Chazelle.EarClip (detInto detInto_exec)
open Chazelle.Mountain (ylexLT ylexLE orient)
open Chazelle.Core (shear shear_vtx det_shearPt ShearRel YlexAgree)

@[expose] public section

/-- One step of the minimum scan: `if ylexLT (vtx i) (vtx best) then best := i; i := i + 1`. -/
def orMinBody : Stmt :=
  block [.readX 230 232, .readY 231 232, .readX 232 231, .readY 233 231] ;;
    ylexTest 230 231 232 233 (.instr (.copyN 231 232)) .skip ;; .instr (.addN 232 232 233)

/-- The minimum scan over `i = 1 … n - 1`. -/
def orMinLoop : Stmt := .whileLtN 232 230 orMinBody

/-- `prev := (best + n - 1) % n`, `next := (best + 1) % n`, the corner determinant into
`rreg 240`, and the sign into `rreg 100`. -/
def orSign : Stmt :=
  block [.constN 235 0] ;;
    .ifLtN 235 231 (.instr (.subN 234 231 233)) (.instr (.subN 234 230 233)) ;;
      block [.addN 236 231 233] ;;
        .ifLtN 236 230 .skip (.instr (.constN 236 0)) ;;
          block [.readX 234 234, .readY 235 234, .readX 236 231, .readY 237 231,
              .readX 238 236, .readY 239 236] ;;
            detInto 240 241 242 234 235 236 237 238 239 ;;
              block [.constR 100 (-1), .constR 243 0] ;;
                .ifLtR 243 240 (.instr (.constR 100 1)) .skip

/-- **The orientation program.** -/
def orientStmt : Stmt :=
  block [.inputSize 230, .constN 231 0, .constN 232 1, .constN 233 1] ;;
    orMinLoop ;; orSign

section Orient

variable {P : Polygon} {W : ℕ}

/-- The invariant of the minimum scan. -/
def OrInv (P : Polygon) (W : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ 1 ≤ c.nreg 232 ∧ c.nreg 232 ≤ P.n ∧ c.nreg 231 < c.nreg 232 ∧
    c.nreg 230 = P.n ∧ c.nreg 233 = 1 ∧
    (∀ i < c.nreg 232, ¬ ylexLT (P.vtx i) (P.vtx (c.nreg 231))) ∧
    (agreesOn r c c₀, (r < 231 ∨ 232 < r)) ∧
    (∀ r, (r < 230 ∨ 233 < r) → c.rreg r = c₀.rreg r) ∧
    c.nmem = c₀.nmem ∧ c.rmem = c₀.rmem ∧ c.output = c₀.output

/-- One iteration of the minimum scan preserves `OrInv`. -/
theorem orMinBody_inv {c₀ c : Config} (hI : OrInv P W c₀ c) (ht : c.nreg 232 < c.nreg 230) :
    ∃ c' k, Exec P W orMinBody c c' k ∧ OrInv P W c₀ c' ∧ k ≤ 12 ∧
      P.n - c'.nreg 232 < P.n - c.nreg 232 := by
  classical
  obtain ⟨hw, h1, hle, hlt, h230, h233, hmin, hfn, hfr⟩ := hI
  rw [h230] at ht
  refine spec_seq ?_
  exec_block
  refine spec_name fun c₁ hc₁ => ?_
  have e1 : c₁.nreg = c.nreg := by grind
  have ex : (c₁.rreg 230, c₁.rreg 231) = P.vtx (c.nreg 232) := by rw [hc₁]; config_simp
  have ey : (c₁.rreg 232, c₁.rreg 233) = P.vtx (c.nreg 231) := by rw [hc₁]; config_simp
  have hupd : runs P W (ylexTest 230 231 232 233 (.instr (.copyN 231 232)) .skip) c₁ (1 + 6) c₂,
    (c₂.nreg 231 = if ylexLT (P.vtx (c.nreg 232)) (P.vtx (c.nreg 231))
        then c.nreg 232 else c.nreg 231) ∧ keeps c₂ c [231] ∧
        c₂.rreg = c₁.rreg ∧ c₂.nmem = c₁.nmem ∧ c₂.rmem = c₁.rmem ∧ c₂.output = c₁.output := by
    refine ylexTest_exec c₁ (fun h => ?_) fun h => ?_
    · refine ⟨_, 1, auto Exec.copyN _ 231 232, le_rfl, ?_, by grind, rfl, rfl, rfl, rfl⟩
      all_goals grind
    · refine ⟨c₁, 0, auto Exec.skip, by omega, ?_, by grind, rfl, rfl, rfl, rfl⟩
      grind
  refine spec_seq (spec_use hupd ?_)
  rintro c₂ k₂ hk₂ hw₂ ⟨h231, hfn₂, hfr₂, hnm₂⟩
  have e232 : c₂.nreg 232 = c.nreg 232 := by grind
  have e233 : c₂.nreg 233 = 1 := by grind
  refine spec_instr (Exec.addN hw₂ 232 232 233 (by rw [e232, e233]; have := hw.1 230; omega))
    fun hw₃ => ?_
  refine ⟨⟨hw₃, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_⟩,
    by omega, ?_⟩
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind [ylexLT]
  · config_simp
    rwd [Machine.upd_other, hfn₂]
    exact hfn r hr
  · rw [hfr₂, hc₁]; grind
  all_goals grind

set_option hygiene false

local macro "refine_rfl_4" : tactic => `(tactic| (
    refine ⟨by omega, ?_, by grind, rfl, rfl, rfl, rfl⟩
    config_simp))

/-- **Spec of the orientation program**: with `Q` simple and related to `P` by a shear, cost
`≤ 14 n + 45`, and `rreg 100 = orient Q`; only the natural registers `230 … 236` and the real
registers `100`, `230 … 243` change. -/
theorem orientStmt_exec {Q : Polygon} (hPQ : ShearRel P Q) (hQ : Q.Simple) (c : Config)
    (hc : WordsBounded W c) (hW : P.n ≤ W) :
    runs P W orientStmt c (14 * P.n + 45) c', c'.rreg 100 = orient Q ∧
      (agreesOn r c' c, (r < 230 ∨ 236 < r)) ∧
      (∀ r, r ≠ 100 → (r < 230 ∨ 243 < r) → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨ε, -, hQe, hag⟩ := hPQ
  have hn3 := hQ.1
  have hQn : Q.n = P.n := by grind [shear, Polygon.n]
  refine spec_seq ?_
  exec_block
  · omega
  · omega
  · omega
  · omega
  refine spec_name fun c₁ hc₁ => ?_
  have hI₀ : OrInv P W c₁ c₁ := by
    refine ⟨by grind, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, by omega,
      by grind, rfl, rfl, rfl⟩
    · rw [hc₁]; simp
    · rw [hc₁]; grind
    · rw [hc₁]; simp
    · rw [hc₁]; simp
    · rw [hc₁]; simp
    · rw [hc₁] at hi ⊢; config_simp at hi; config_simp
      have : i = 0 := by omega
      subst this
      exact Chazelle.Mountain.ylexLT_irrefl _
  obtain ⟨c₂, k₂, ex₂, ⟨hw₂, -, hle₂, hlt₂, h230₂, h233₂, hmin₂, hfn₂, hfr₂, hnm₂⟩,
    hexit₂, hk₂⟩ := Exec.whileLtN_bounded (OrInv P W c₁) (fun d => P.n - d.nreg 232) 12
      (fun _ h => h.1) (fun d hd ht => orMinBody_inv hd ht) hI₀
  refine_spec_seq_5
  rw [h230₂] at hexit₂
  set k := c₂.nreg 231 with hk
  have hkn : k < P.n := by omega
  refine spec_seq ?_
  exec_block
  · omega
  refine spec_name fun c₃ hc₃ => ?_
  have r3 : keeps c₃ c₂ [235] := by
    intro r hr; rw [hc₃]; grind
  have hprev : runs P W (.ifLtN 235 231 (.instr (.subN 234 231 233))
      (.instr (.subN 234 230 233))) c₃ 3 c₄,
    c₄.nreg 234 = (k + P.n - 1) % P.n ∧ keeps c₄ c₃ [234] ∧
      c₄.rreg = c₃.rreg ∧ c₄.nmem = c₃.nmem ∧ c₄.rmem = c₃.rmem ∧ c₄.output = c₃.output := by
    have e235 : c₃.nreg 235 = 0 := by rw [hc₃]; config_simp
    by_cases hk0 : 0 < k
    · refine spec_ifLtN_true (by grind)
        (spec_instr (auto Exec.subN _ 234 231 233) fun _ => ?_)
      refine_rfl_4
      rwd [r3, r3, h233₂, ← hk,
        show k + P.n - 1 = (k - 1) + P.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
    · refine spec_ifLtN_false (by grind)
        (spec_instr (auto Exec.subN _ 234 230 233) fun _ => ?_)
      refine_rfl_4
      rwd [r3, r3, h233₂, h230₂,
        show k = 0 by omega, Nat.zero_add, Nat.mod_eq_of_lt]
  refine spec_seq (spec_use hprev ?_)
  rintro c₄ k₄ hk₄ hw₄ ⟨h234, hfn₄, hfr₄, hnm₄⟩
  refine spec_seq ?_
  exec_block
  · grind
  refine spec_name fun c₅ hc₅ => ?_
  have hnext : runs P W (.ifLtN 236 230 .skip (.instr (.constN 236 0))) c₅ 3 c₆,
    c₆.nreg 236 = (k + 1) % P.n ∧ keeps c₆ c₅ [236] ∧
      c₆.rreg = c₅.rreg ∧ c₆.nmem = c₅.nmem ∧ c₆.rmem = c₅.rmem ∧ c₆.output = c₅.output := by
    have e236 : c₅.nreg 236 = k + 1 := by
      rw [hc₅]; grind
    have e230 : c₅.nreg 230 = P.n := by
      rw [hc₅]; grind
    by_cases hk1 : k + 1 < P.n
    · refine spec_ifLtN_true (by omega) (spec_skip (by grind) ?_)
      exact ⟨by omega, by rw [e236, Nat.mod_eq_of_lt hk1], by omega, rfl, rfl, rfl, rfl⟩
    · refine spec_ifLtN_false (by omega)
        (spec_instr (auto Exec.constN _ 236 0 (Nat.zero_le _)) fun _ => ?_)
      refine_rfl_4
      rw [show k + 1 = P.n by omega, Nat.mod_self]
  refine spec_seq (spec_use hnext ?_)
  rintro c₆ k₆ hk₆ hw₆ ⟨h236, hfn₆, hfr₆, hnm₆⟩
  have e234₆ : c₆.nreg 234 = (k + P.n - 1) % P.n := by
    rwd [hfn₆, hc₅]; grind
  have e231₆ : c₆.nreg 231 = k := by
    rwd [hfn₆, hc₅]; grind
  refine spec_seq ?_
  exec_block
  refine spec_name fun c₇ hc₇ => ?_
  refine spec_seq (spec_use (auto detInto_exec 240 241 242 234 235 236 237 238 239
    _ _ _
    _ c₇) ?_)
  rintro c₈ k₈ hk₈ hw₈ ⟨hdet, hfr₈, hn₈, hnm₈⟩
  have hdetv : c₈.rreg 240 = det (P.vtx ((k + P.n - 1) % P.n)) (P.vtx k)
      (P.vtx ((k + 1) % P.n)) := by
    rw [hdet, hc₇]; grind
  refine spec_seq ?_
  exec_block
  refine spec_name fun c₉ hc₉ => ?_
  have e243 : c₉.rreg 243 = 0 := by rw [hc₉]; grind
  have e240 : c₉.rreg 240 = c₈.rreg 240 := by rw [hc₉]; config_simp
  -- the orientation of `Q`
  have hkQ : k < Q.n := by omega
  have hdetQ : det (Q.vtx ((k + Q.n - 1) % Q.n)) (Q.vtx k) (Q.vtx ((k + 1) % Q.n)) =
      det (P.vtx ((k + P.n - 1) % P.n)) (P.vtx k) (P.vtx ((k + 1) % P.n)) := by
    rw [hQn, hQe, shear_vtx, shear_vtx, shear_vtx, det_shearPt]
  have hor := auto orient_eq_of_ylexMin hQ hkQ (by
      intro i hi
      have h1 : ¬ ylexLT (Q.vtx i) (Q.vtx k) := fun h =>
        auto (show ∀ i < P.n, ¬ ylexLT (P.vtx i) (P.vtx k) by grind) i _ ((auto hag i k).2 h)
      grind [ylexLT, ylexLE]) (σ := if 0 < det (P.vtx ((k + P.n - 1) % P.n))
    (P.vtx k) (P.vtx ((k + 1) % P.n)) then 1 else -1)
  have hfr_all : ∀ r, r ≠ 100 → (r < 230 ∨ 243 < r) → c₉.rreg r = c.rreg r := by
    intro r h100 hr
    rw [hc₉]; config_simp
    rwd [Machine.upd_other, auto Machine.upd_other,
      hfr₈, hc₇]
    config_simp
    rwd [Machine.upd_other, Machine.upd_other,
      Machine.upd_other, Machine.upd_other,
      Machine.upd_other, Machine.upd_other, hfr₆, hc₅]
    rw [hfr₄, hc₃]
    rwd [hfr₂, hc₁]
  have hfn_all : agreesOn r c₉ c, (r < 230 ∨ 236 < r) := by
    intro r hr
    rw [hc₉]; rw [hn₈, hc₇]; rwd [hfn₆, hc₅]; config_simp
    rwd [Machine.upd_other, auto (show ∀ r, r ≠ 234 → r ≠ 235 → c₄.nreg r = c₂.nreg r by grind) r, hfn₂, hc₁]
    config_simp
    rwd [Machine.upd_other, Machine.upd_other,
      Machine.upd_other, Machine.upd_other]
  have hk₂' : k₂ ≤ 14 * P.n := by
    have e : c₁.nreg 232 = 1 := by rw [hc₁]; config_simp
    omega
  by_cases hpos : 0 < det (P.vtx ((k + P.n - 1) % P.n)) (P.vtx k) (P.vtx ((k + 1) % P.n))
  · refine spec_ifLtR_true (by grind)
      (spec_instr (auto Exec.constR _ 100 1) fun _ => ?_)
    grind
  · refine spec_ifLtR_false (by grind) (spec_skip (by grind) ?_)
    refine ⟨by omega, ?_, hfn_all, hfr_all, by
        grind, by
        grind, by
        grind⟩
    rw [hor, ite_eq_right hpos, hc₉]; grind

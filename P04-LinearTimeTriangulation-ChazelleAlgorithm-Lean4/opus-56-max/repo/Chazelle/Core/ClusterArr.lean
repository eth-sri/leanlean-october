module

public import Chazelle.Auto
public import Chazelle.Core.ClusterTables

/-!
# WP-I, part 26: three generic array loops

For `i < n`:
* `affStmt`: `OUT[i] := a + i`;
* `shStmt`: `OUT[i] := a + IN[i]`;
* `eqStmt`: `OUT[i] := 1` if `IN[i] = i`, else `0`.

Registers: `130550` (`OUT`), `130551` (`IN`), `130552` (`n`), `130553` (`a`); scratch `130554`
(the counter), `130555`, `130556`.  They read `130001 = 1` and `130009 = 0`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {c : Config} {bO n a bI : ℕ}

/-- The scratch registers of the array loops. -/
def ArrRG (r : ℕ) : Prop := 130554 ≤ r ∧ r ≤ 130556

attribute [grind =] ArrRG

/-- `OUT[i] := a + i`. -/
def affBody : Stmt := block [.addN 130555 130553 130554, .addN 130556 130550 130554,
  .storeN 130556 130555, .addN 130554 130554 130001]

/-- **Affine fill.** -/
def affStmt : Stmt := .instr (.constN 130554 0) ;; .whileLtN 130554 130552 affBody

/-- `OUT[i] := a + IN[i]`. -/
def shBody : Stmt := block [.addN 130555 130551 130554, .loadN 130555 130555,
  .addN 130555 130553 130555, .addN 130556 130550 130554, .storeN 130556 130555,
  .addN 130554 130554 130001]

/-- **Shifted copy.** -/
def shStmt : Stmt := .instr (.constN 130554 0) ;; .whileLtN 130554 130552 shBody

/-- `OUT[i] := [IN[i] = i]`. -/
def eqBody : Stmt := block [.addN 130555 130551 130554, .loadN 130555 130555,
    .addN 130556 130550 130554, .storeN 130556 130009] ;;
  .ifLtN 130555 130554 .skip (.ifLtN 130554 130555 .skip (.instr (.storeN 130556 130001))) ;;
    .instr (.addN 130554 130554 130001)

/-- **Equality flags.** -/
def eqStmt : Stmt := .instr (.constN 130554 0) ;; .whileLtN 130554 130552 eqBody

section proofs

variable {P : Polygon} {W : ℕ}

/-- The common frame of the three loops. -/
theorem arr_start (hw : WordsBounded W c) :
    Exec P W (.instr (.constN 130554 0)) c { c with nreg := upd c.nreg 130554 0 } 1 ∧
    PFr ArrRG (fun a => bO + 0 ≤ a ∧ a < bO + n) c { c with nreg := upd c.nreg 130554 0 } := by
  refine ⟨auto Exec.constN hw 130554 0, PFr.nreg (PFr.refl c) fun r hr => ?_⟩
  simp only [Machine.upd_apply]; unfold ArrRG at hr; split_ifs <;> omega

set_option hygiene false

local macro "refine_c_3" : tactic => `(tactic| (
    refine ⟨c', 1 + k, e0 ;; e, by omega, hw', auto (hf1.trans hf').mono,
      (by grind)⟩))

local macro "obtain_e0" : tactic => `(tactic| (
    obtain ⟨e0, hf1⟩ := arr_start (P := P) (bO := bO) (n := n) hw))

local macro "have_hf12" : tactic => `(tactic| (
    have hf12 := hf1.trans hf2
    have r0 := hf12.1
    have rO := (r0 130550 (by unfold ArrRG; omega)).trans hO
    have rI := (r0 130551 (by unfold ArrRG; omega)).trans hI))

section
variable (hw : WordsBounded W c) (hone : c.nreg 130001 = 1)
include hw hone

/-- **Affine fill**: `OUT[i] = a + i` for `i < n`. -/
theorem affStmt_exec
    (hO : c.nreg 130550 = bO) (hn : c.nreg 130552 = n) (ha : c.nreg 130553 = a)
    (hwO : bO + n ≤ W) (hwa : a + n ≤ W) :
    runs P W affStmt c (6 * n + 3) c', WordsBounded W c' ∧
      PFr ArrRG (fun x => bO ≤ x ∧ x < bO + n) c c' ∧ ∀ i, i < n → c'.nmem (bO + i) = a + i := by
  obtain_e0
  obtain ⟨c', k, e, hk, hw', -, hf', hI⟩ := auto mapLoop (P := P) (ri := 130554)
    (rn := 130552) (body := affBody) (Rg := ArrRG)
    _ (n := n) (B := 4) (fun i => a + i)
    e0.wb_right _
    _ (Nat.zero_le _)
    fun j c2 _ hjn hw2 hi2 hf2 => by
      have r0 := (hf1.trans hf2).1
      exec_block
      all_goals grind
  refine_c_3

/-- **Shifted copy**: `OUT[i] = a + IN[i]` for `i < n`. -/
theorem shStmt_exec
    (hO : c.nreg 130550 = bO) (hI : c.nreg 130551 = bI)
    (hn : c.nreg 130552 = n) (ha : c.nreg 130553 = a)
    (hwO : bO + n ≤ W) (hwI : bI + n ≤ W) (hd : bO + n ≤ bI ∨ bI + n ≤ bO)
    (hwa : ∀ i, i < n → a + c.nmem (bI + i) ≤ W) :
    runs P W shStmt c (8 * n + 3) c', WordsBounded W c' ∧
      PFr ArrRG (fun x => bO ≤ x ∧ x < bO + n) c c' ∧
      ∀ i, i < n → c'.nmem (bO + i) = a + c.nmem (bI + i) := by
  obtain_e0
  obtain ⟨c', k, e, hk, hw', -, hf', hI'⟩ := auto mapLoop (P := P) (ri := 130554)
    (rn := 130552) (body := shBody) (Rg := ArrRG)
    _ (n := n) (B := 6)
    (fun i => a + c.nmem (bI + i)) e0.wb_right _
    _ (Nat.zero_le _)
    fun j c2 _ hjn hw2 hi2 hf2 => by
      have_hf12
      have mI : c2.nmem (bI + j) = c.nmem (bI + j) := auto hf12.2.2.2.2
      exec_block
      all_goals grind
  refine_c_3

/-- **Equality flags**: `OUT[i] = 1` if `IN[i] = i`, else `0`, for `i < n`. -/
theorem eqStmt_exec
    (hzero : c.nreg 130009 = 0) (hO : c.nreg 130550 = bO)
    (hI : c.nreg 130551 = bI) (hn : c.nreg 130552 = n)
    (hwO : bO + n ≤ W) (hwI : bI + n ≤ W) (hd : bO + n ≤ bI ∨ bI + n ≤ bO) :
    runs P W eqStmt c (12 * n + 3) c', WordsBounded W c' ∧
      PFr ArrRG (fun x => bO ≤ x ∧ x < bO + n) c c' ∧
      ∀ i, i < n → c'.nmem (bO + i) = if c.nmem (bI + i) = i then 1 else 0 := by
  obtain_e0
  obtain ⟨c', k, e, hk, hw', -, hf', hI'⟩ := auto mapLoop (ri := 130554)
    (rn := 130552) (Rg := ArrRG)
    _ (n := n)
    (fun i => if c.nmem (bI + i) = i then 1 else 0) e0.wb_right _
    _ (Nat.zero_le _)
    fun j c2 _ hjn hw2 hi2 hf2 => by
      have_hf12
      have r0' := (r0 130009 (by unfold ArrRG; omega)).trans hzero
      have r1 := (r0 130001 (by unfold ArrRG; omega)).trans hone
      have mI : c2.nmem (bI + j) = c.nmem (bI + j) := auto hf12.2.2.2.2
      obtain ⟨c3, k3, e3, hk3, hw3, h3v, h3a, h3i, h3r, hrr3, hrm3, ho3, hm3⟩ : runsEq P W (block [.addN 130555 130551 130554, .loadN 130555 130555,
            .addN 130556 130550 130554, .storeN 130556 130009]) c2 4 c3,
        WordsBounded W c3 ∧ c3.nreg 130555 = c.nmem (bI + j) ∧ c3.nreg 130556 = bO + j ∧
          c3.nreg 130554 = j ∧ (agreesOn r c3 c2, ¬ ArrRG r) ∧
          c3.rreg = c2.rreg ∧ c3.rmem = c2.rmem ∧ c3.output = c2.output ∧
          c3.nmem = upd c2.nmem (bO + j) 0 := by
        exec_block
        all_goals grind
      have hfin : ∀ c4 k4, Exec P W (.ifLtN 130555 130554 .skip
          (.ifLtN 130554 130555 .skip (.instr (.storeN 130556 130001)))) c3 c4 k4 →
          c4.nreg = c3.nreg → c4.rreg = c3.rreg → c4.rmem = c3.rmem → c4.output = c3.output →
          c4.nmem = upd c2.nmem (bO + j) (if c.nmem (bI + j) = j then 1 else 0) → k4 ≤ 5 →
          runs P W eqBody c2 10 c', c'.nreg 130554 = j + 1 ∧
            (agreesOn r c' c2, ¬ ArrRG r) ∧ c'.rreg = c2.rreg ∧
            c'.rmem = c2.rmem ∧ c'.output = c2.output ∧
            c'.nmem = upd c2.nmem (bO + j) (if c.nmem (bI + j) = j then 1 else 0) := by
        intro c4 k4 e4 hr4 hrr4 hrm4 ho4 hm4 hk4
        refine ⟨_, k3 + (k4 + 1), e3 ;; e4 ;; auto Exec.addN e4.wb_right 130554 130554 130001, by omega, by grind,
          fun r hr => ?_, hrr4.trans hrr3, hrm4.trans hrm3, ho4.trans ho3, by omega⟩
        simp only [Machine.upd_apply]
        rw [auto ite_eq_right, hr4, h3r r hr]
      by_cases h1 : c3.nreg 130555 < c3.nreg 130554
      · refine hfin c3 (0 + 1) (.ifLtN_true h1 (.skip hw3)) rfl rfl rfl rfl ?_ (by omega)
        grind
      · by_cases h2 : c3.nreg 130554 < c3.nreg 130555
        · refine hfin c3 (0 + 1 + 2) (.ifLtN_false h1 (.ifLtN_true h2 (.skip hw3))) rfl rfl rfl
            rfl ?_ (by omega)
          grind
        · refine hfin _ (1 + 2 + 2) (.ifLtN_false h1 (.ifLtN_false h2 (Exec.storeN hw3 130556 130001))) rfl rfl rfl rfl ?_
            (by omega)
          show upd c3.nmem (c3.nreg 130556) (c3.nreg 130001) = _
          rwd [hm3, h3a, show c3.nreg 130001 = 1 by grind, ite_eq_left]
          grind
  refine_c_3

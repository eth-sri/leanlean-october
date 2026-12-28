module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Leaf
public import Chazelle.Core.GradeCtx

/-!
# WP-J, part 25: Lemma 4.1 on the RAM

`l41S sM`: the prologue (constants, table reads, `Gλ`, the whole host), the greedy cover of
`[a, a + L]` into grade chains (`coverS`), their level array (`l0S`), the merge tree (`treeS`),
and the output (the NF of the single node).  `l41_exec`: the contract of `Lemma41Spec` for one
merge program `sM` meeting `MergeMeets` with monotone `F, G, H`, with the explicit step bound
`l41Big` (the cost bridge to `lemma41Nat` is separate).
-/

namespace Chazelle.Core.L41

open Machine Machine.Stmt Programs Chazelle

@[expose] public section

variable {r B : ℕ} {c : Config}

/-- `decide` for literal goals (fast, no context scan), `omega` otherwise. -/
macro "l41dec" : tactic => `(tactic| first | decide | omega)

/-- `160066 := 160015` (the base of the leaves' level array). -/
def baseB : Stmt := block [.copyN 160066 160015]

/-- The output: the NF of the single node. -/
def epiB : Stmt := block [.addN 160031 160066 160024, .loadN 160004 160031]

/-- The prologue: constants, table reads, `Gλ`, the host. -/
def l41A : Stmt := proC ;; proL ;; clogS ;; mulS ;; proH

/-- The leaves: the cover, the base of the level array, the level array. -/
def l41B : Stmt := coverS ;; baseB ;; l0S

/-- **Lemma 4.1 on the RAM.** -/
def l41S (sM : Stmt) : Stmt := l41A ;; l41B ;; treeS sM ;; epiB

/-- The chord bound of the leaves. -/
noncomputable def leafKb (lam a L : ℕ) : ℕ :=
  (((leafShp lam (a + L) a).filter (leafP (gradeGran (lam - 1)))).map kb).sum

attribute [grind =] leafKb

/-- **The step bound of Lemma 4.1** (before the cost bridge). -/
noncomputable def l41Big (κ F G H : ℕ → ℕ) (lam a L : ℕ) : ℕ :=
  40 * lam ^ 2 + 169 * lam + 84 + 11 * (cover lam (a + L) a).length +
    Nat.clog 2 (cover lam (a + L) a).length *
      (lvBound κ F G H (gradeGran lam) (gradeGran (lam - 1)) (cover lam (a + L) a).length L
        (leafKb lam a L) + 2)

theorem bandOf_not_l41 (h : bandOf r ∉ l41Bands) :
    (r < 160000 ∨ 170000 ≤ r) ∧ bandOf r ∉ mergeBands ∪ oracleBands := by
  grind

theorem okModel_chain {P : Polygon} (hG : P.GoodEnv) (C : Chain) (hC : C.P = P.sheared) :
    OkModel P C.model := by
  have_hQn
  have hn : 1 ≤ P.n := by have := hG.1.1; omega
  refine ⟨Host.whole P.n, C, by simp [HostOk, Host.whole], by rw [hQn]; exact hostRegular_whole hn,
    ?_, ?_, rfl⟩
  · rw [hC]; have := auto poly_whole P.sheared; grind
  · rw [hC]; exact (shearInvariance P.epsOf P).1 hG.1

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

theorem baseB_exec :
    runsEq P W baseB c 1 c', WordsBounded W c' ∧
      c'.nreg 160066 = c.nreg 160015 ∧ keeps c' c [160066] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  grind

theorem epiB_exec (h66 : c.nreg 160066 = B)
    (h24 : c.nreg 160024 = 1) (hW : B + 1 ≤ W) :
    runsEq P W epiB c 2 c', WordsBounded W c' ∧
      c'.nreg 160004 = c.nmem (B + 1) ∧
      keeps c' c [160004, 160031] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals grind

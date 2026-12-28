module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseBaseList
public import Chazelle.Core.SortRam

/-!
# Down phase, A1 (RAM, part 1): the program and the pieces of the chord pass

`dropStmt` (band `bDown`, registers `200000 + i`):
* inputs `200000` descriptor `D` (word `D + 1`: the `LeftInside` bit), `200001` chord list `B`,
  `200002` its length `K`, `200003` event list `SE`;
* outputs `200004` new chord list `B' = ALLOC`, `200005` its length `K'`, `200006` new event list
  `SE' = B' + 5K`; the code table lies at `X = B' + 3K`; the allocator ends at `B' + 7K`.

Scratch: `200100 = 1`, `200101 = 0`, `200102 = n`, `200103` the normalised `LeftInside` bit,
`200104 = n - 1`, `200105 = 2`, `200106` the raw bit; pass 1: `200110` chord, `200111` read
cursor, `200112 … 200114` the triple, `200115` flag, `200116` start vertex, `200117` table
cursor, `200118` kept count, `200119` write cursor, `200120` code; `200121 = X`, `200122 = SE'`;
pass 2: `200130` event, `200131` read cursor, `200132` code, `200133` table word, `200134` write
cursor, `200135` address, `200136 = 2K`.

This file: the program, the memory of pass 1 (`mem1`), and the pieces of one chord.
Design: `docs/design-downphase-nf.md` §3.4.
-/

namespace Chazelle.Core.DownBase

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The program -/

variable {m₀ m : ℕ → ℕ} {li : Bool} {n B' X i a p w x j : ℕ} {L : List (ℕ × ℕ × ℕ)}

/-- Constants, allocation, pass-1 cursors. -/
def dSetup : Stmt := block [.constN 200100 1, .constN 200101 0, .constN 200105 2,
  .inputSize 200102, .subN 200104 200102 200100, .addN 200116 200000 200100,
  .loadN 200106 200116, .constN 200103 0, .addN 200136 200002 200002, .copyN 200004 9999,
  .copyN 200121 9999, .addN 200121 200121 200002, .addN 200121 200121 200002,
  .addN 200121 200121 200002, .addN 200122 200121 200136, .addN 9999 200122 200136,
  .copyN 200006 200122, .constN 200110 0, .copyN 200111 200001, .copyN 200117 200121,
  .constN 200118 0, .copyN 200119 200004]

/-- The normalised bit: `1` iff the raw bit is `1`. -/
def dBit : Stmt :=
  .ifLtN 200106 200105 (.ifLtN 200101 200106 (.instr (.constN 200103 1)) .skip) .skip

/-- Load the triple; clear the flag. -/
def dLoad : Stmt := block [.loadN 200112 200111, .addN 200111 200111 200100,
  .loadN 200113 200111, .addN 200111 200111 200100, .loadN 200114 200111,
  .addN 200111 200111 200100, .constN 200115 0]

/-- Raise the flag if the height vertex starts the walk edge in register `p`. -/
def dTest (p : ℕ) : Stmt :=
  .ifLtN 200101 200103 (.instr (.copyN 200116 p)) (.instr (.subN 200116 200104 p)) ;;
    .ifLtN 200112 200116 .skip (.ifLtN 200116 200112 .skip (.instr (.constN 200115 1)))

/-- A kept chord: append the triple, table entries `2j + 1`, `2j + 2`. -/
def dKeep : Stmt := block [.storeN 200119 200112, .addN 200119 200119 200100,
  .storeN 200119 200113, .addN 200119 200119 200100, .storeN 200119 200114,
  .addN 200119 200119 200100, .addN 200120 200118 200118, .addN 200120 200120 200100,
  .storeN 200117 200120, .addN 200117 200117 200100, .addN 200120 200120 200100,
  .storeN 200117 200120, .addN 200117 200117 200100, .addN 200118 200118 200100]

/-- A dropped chord: table entries `0, 0`. -/
def dDrop : Stmt := block [.storeN 200117 200101, .addN 200117 200117 200100,
  .storeN 200117 200101, .addN 200117 200117 200100]

/-- One chord. -/
def dBody1 : Stmt :=
  dLoad ;; dTest 200113 ;; dTest 200114 ;;
    .ifLtN 200101 200115 dKeep dDrop ;; .instr (.addN 200110 200110 200100)

/-- The chord pass. -/
def dLoop1 : Stmt := .whileLtN 200110 200002 dBody1

/-- Between the passes. -/
def dMid : Stmt := block [.copyN 200005 200118, .constN 200130 0, .copyN 200131 200003,
  .copyN 200134 200122]

/-- One event. -/
def dBody2 : Stmt :=
  block [.loadN 200132 200131, .addN 200131 200131 200100, .addN 200135 200121 200132,
      .loadN 200133 200135] ;;
    .ifLtN 200101 200133 (block [.subN 200133 200133 200100, .storeN 200134 200133,
      .addN 200134 200134 200100]) .skip ;; .instr (.addN 200130 200130 200100)

/-- The event pass. -/
def dLoop2 : Stmt := .whileLtN 200130 200136 dBody2

/-- **The procedure of `DropAugSpec`.** -/
def dropStmt : Stmt := dSetup ;; dBit ;; dLoop1 ;; dMid ;; dLoop2

/-! ## The memory of the chord pass -/

/-- Word `q` of a triple list. -/
def tw (L' : List (ℕ × ℕ × ℕ)) (q : ℕ) : ℕ :=
  if q % 3 = 0 then (L'.getD (q / 3) (0, 0, 0)).1
  else if q % 3 = 1 then (L'.getD (q / 3) (0, 0, 0)).2.1 else (L'.getD (q / 3) (0, 0, 0)).2.2

/-- The code table: new code plus one, or `0` for a dropped chord. -/
def tbl (li : Bool) (n : ℕ) (L : List (ℕ × ℕ × ℕ)) (q : ℕ) : ℕ :=
  if keptC li n L q then newCode li n L q + 1 else 0

/-- The memory after `i` chords. -/
def mem1 (m₀ : ℕ → ℕ) (li : Bool) (n : ℕ) (L : List (ℕ × ℕ × ℕ)) (B' X i a : ℕ) : ℕ :=
  if B' ≤ a ∧ a < B' + 3 * rankF (keepX li n) L i then tw (keepL li n L) (a - B')
  else if X ≤ a ∧ a < X + 2 * i then tbl li n L (a - X) else m₀ a

theorem rankF_le (f : ℕ × ℕ × ℕ → Bool) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : rankF f L i ≤ i := by
  grind [rankF]

/-- The memory step of a kept chord. -/
theorem mem1_keep
    (hm : ∀ a, m a = mem1 m₀ li n L B' X i a) (hi : i < L.length) (hBX : B' + 3 * L.length ≤ X)
    (hk : keepX li n (L.getD i (0, 0, 0)) = true) (a : ℕ) :
    (if a = X + 2 * i + 1 then 2 * rankF (keepX li n) L i + 2
      else if a = X + 2 * i then 2 * rankF (keepX li n) L i + 1
      else if a = B' + 3 * rankF (keepX li n) L i + 2 then (L.getD i (0, 0, 0)).2.2
      else if a = B' + 3 * rankF (keepX li n) L i + 1 then (L.getD i (0, 0, 0)).2.1
      else if a = B' + 3 * rankF (keepX li n) L i then (L.getD i (0, 0, 0)).1 else m a) =
      mem1 m₀ li n L B' X (i + 1) a := by
  have hr := rankF_succ (keepX li n) (0, 0, 0) hi
  rw [ite_eq_left hk] at hr
  have hle := rankF_le (keepX li n) L i
  set j := rankF (keepX li n) L i with hj
  have hg := getD_keepL hi hk
  rw [hm a]
  unfold mem1
  rw [hr]
  grind [newCode, tw, tbl]

/-- The memory step of a dropped chord. -/
theorem mem1_drop
    (hm : ∀ a, m a = mem1 m₀ li n L B' X i a) (hi : i < L.length) (hBX : B' + 3 * L.length ≤ X)
    (hk : keepX li n (L.getD i (0, 0, 0)) = false) (a : ℕ) :
    (if a = X + 2 * i + 1 then 0 else if a = X + 2 * i then 0 else m a) =
      mem1 m₀ li n L B' X (i + 1) a := by
  have hr := rankF_succ (keepX li n) (0, 0, 0) hi
  grind [mem1, tbl, rankF_le]

/-! ## The pieces of one chord -/

section exec

variable {P : Polygon} {W : ℕ}

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem dLoad_exec (h111 : c.nreg 200111 = a)
    (h100 : c.nreg 200100 = 1) (haW : a + 3 ≤ W) :
    runsEq P W dLoad c 7 c', c'.nreg 200112 = c.nmem a ∧
      c'.nreg 200113 = c.nmem (a + 1) ∧ c'.nreg 200114 = c.nmem (a + 2) ∧
      c'.nreg 200111 = a + 3 ∧ c'.nreg 200115 = 0 ∧
      keeps c' c [200111, 200112, 200113, 200114, 200115] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals grind

/-- The equality test of the flag. -/
theorem dEq_exec (hW : 1 ≤ W) :
    runs P W (.ifLtN 200112 200116 .skip (.ifLtN 200116 200112 .skip
        (.instr (.constN 200115 1)))) c 5 c',
      c'.nreg 200115 = (if c.nreg 200112 = c.nreg 200116 then 1 else c.nreg 200115) ∧
      keeps c' c [200115] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  by_cases h1 : c.nreg 200112 < c.nreg 200116
  · exact ⟨c, _, .ifLtN_true h1 (.skip hw), by omega, by grind,
      by omega, rfl, rfl, rfl, rfl⟩
  by_cases h2 : c.nreg 200116 < c.nreg 200112
  · exact ⟨c, _, .ifLtN_false h1 (.ifLtN_true h2 (.skip hw)), by omega,
      by grind, by omega, rfl, rfl, rfl, rfl⟩
  exact ⟨_, _, .ifLtN_false h1 (.ifLtN_false h2 (Exec.constN hw 200115 1 hW)), by omega, by grind, by grind, rfl, rfl, rfl, rfl⟩

/-- **The start-vertex test.** -/
theorem dTest_exec (hW : 1 ≤ W)
    (_hp1 : p ≠ 200116) (h101 : c.nreg 200101 = 0)
    (hbit : c.nreg 200103 = if li then 1 else 0) (h104 : c.nreg 200104 = n - 1) :
    runs P W (dTest p) c 8 c',
      c'.nreg 200115 = (if c.nreg 200112 = wStart li n (c.nreg p) then 1 else c.nreg 200115) ∧
      keeps c' c [200115, 200116] ∧ c'.nmem = c.nmem ∧
      sameRest c' c := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runs P W (.ifLtN 200101 200103 (.instr (.copyN 200116 p)) (.instr (.subN 200116 200104 p))) c 3 c₁,
    c₁.nreg 200116 = wStart li n (c.nreg p) ∧
      keeps c₁ c [200116] ∧ c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    cases li
    · exact ⟨_, _, auto .ifLtN_false _ (Exec.subN hw 200116 200104 p), by omega,
        by grind [wStart], by grind, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, _, auto .ifLtN_true _ (Exec.copyN hw 200116 p), by omega,
        by simp [wStart], by grind, rfl, rfl, rfl, rfl⟩
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := dEq_exec (P := P) c₁ e₁.wb_right hW
  refine ⟨c₂, _, e₁ ;; e₂, by omega, ?_, by grind⟩
  grind

/-- **A kept chord.** -/
theorem dKeep_exec (h119 : c.nreg 200119 = w)
    (h117 : c.nreg 200117 = x) (h118 : c.nreg 200118 = j) (h100 : c.nreg 200100 = 1)
    (hwW : w + 3 ≤ W) (hxW : x + 2 ≤ W) (hjW : 2 * j + 2 ≤ W) :
    runsEq P W dKeep c 14 c', c'.nreg 200119 = w + 3 ∧
      c'.nreg 200117 = x + 2 ∧ c'.nreg 200118 = j + 1 ∧
      keeps c' c [200117, 200118, 200119, 200120] ∧
      (∀ a, c'.nmem a = if a = x + 1 then 2 * j + 2 else if a = x then 2 * j + 1
        else if a = w + 2 then c.nreg 200114 else if a = w + 1 then c.nreg 200113
        else if a = w then c.nreg 200112 else c.nmem a) ∧
      sameRest c' c := by
  exec_block
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h119, h117, h118, h100]; omega)
  refine ⟨rfl, ?_, ?_, ?_, by grind, fun a => ?_, rfl, rfl, rfl⟩
  all_goals grind

/-- **A dropped chord.** -/
theorem dDrop_exec (h117 : c.nreg 200117 = x)
    (h100 : c.nreg 200100 = 1) (h101 : c.nreg 200101 = 0) (hxW : x + 2 ≤ W) :
    runsEq P W dDrop c 4 c', c'.nreg 200117 = x + 2 ∧
      keeps c' c [200117] ∧
      (∀ a, c'.nmem a = if a = x + 1 then 0 else if a = x then 0 else c.nmem a) ∧
      sameRest c' c := by
  exec_block
  all_goals grind

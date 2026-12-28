module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Node
public import Chazelle.Core.Lemma41Ram5

/-!
# WP-J, part 14: the straight-line pieces of one merge step

One merge step of a level reads two consecutive entries `[d₁, f₁], [d₂, f₂]` of the level array at
the pointer `160065`, reserves five words for the descriptor of the union (`preB`), writes it
(`descS`), loads the merge registers (`setupB`), merges, and appends a cell `[TD, NF, prev]` at the
allocator linking back to the previous cell (`postB`).

Registers: `160035`/`160090` `d₁`/`f₁`, `160036`/`160091` `d₂`/`f₂`, `160037` `TD`, `160092` the new
cell, `160093` scratch, `160062` index, `160063` last cell, `160064` count of the next level,
`160065` pointer; `160033` `γ₀`, `160034` target, `160000` the context handle; constants
`160024 = 1`, `160080 = 2`, `160081 = 5`, `160083 = 3`, `160084 = 4`.
-/

namespace Chazelle.Core.L41

open Machine Machine.Stmt Programs

@[expose] public section

variable {c : Config} {ptr A E TD f prev i j : ℕ}

/-- Load the two entries; reserve the descriptor of the union. -/
def preB : Stmt := block [.loadN 160035 160065,
  .addN 160093 160065 160024, .loadN 160090 160093,
  .addN 160093 160093 160024, .loadN 160036 160093,
  .addN 160093 160093 160024, .loadN 160091 160093,
  .copyN 160037 9999, .addN 9999 9999 160081]

/-- The merge registers. -/
def setupB : Stmt := block [.copyN 100000 160035, .copyN 100001 160036, .copyN 100002 160037,
  .copyN 100003 160090, .copyN 100004 160091, .copyN 100005 160033, .copyN 100006 160034,
  .copyN 100007 160084, .copyN 100009 160000]

/-- The new cell `[TD, NF, prev]` and the advance. -/
def postB : Stmt := block [.copyN 160092 9999, .storeN 160092 160037,
  .addN 160093 160092 160024, .storeN 160093 100008,
  .addN 160093 160093 160024, .storeN 160093 160063,
  .copyN 160063 160092, .addN 9999 9999 160083,
  .addN 160065 160065 160084, .addN 160062 160062 160080, .addN 160064 160064 160024]

theorem rd_merge (c : Config) (i : ℕ) : rd c bMerge i = c.nreg (100000 + i) := rfl

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

theorem preB_exec
    (h65 : c.nreg 160065 = ptr) (h24 : c.nreg 160024 = 1) (h81 : c.nreg 160081 = 5)
    (hA : c.nreg ALLOC = A) (hW : ptr + 3 ≤ W) (hWA : A + 5 ≤ W) :
    runsEq P W preB c 9 c', WordsBounded W c' ∧
      c'.nreg 160035 = c.nmem ptr ∧ c'.nreg 160090 = c.nmem (ptr + 1) ∧
      c'.nreg 160036 = c.nmem (ptr + 2) ∧ c'.nreg 160091 = c.nmem (ptr + 3) ∧
      c'.nreg 160037 = A ∧ c'.nreg ALLOC = A + 5 ∧
      keeps c' c [160035, 160036, 160037, 160090, 160091, 160093, ALLOC] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [h65, h24, h81, hA]); omega)
  refine ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, fun r a1 a2 a3 a4 a5 a6 a7 => ?_, rfl, rfl, rfl, rfl⟩
  · config_simp; grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · simp only
    repeat (rw [auto Machine.upd_other])

theorem setupB_exec :
    runsEq P W setupB c 9 c', WordsBounded W c' ∧
      rd c' bMerge 0 = c.nreg 160035 ∧ rd c' bMerge 1 = c.nreg 160036 ∧
      rd c' bMerge 2 = c.nreg 160037 ∧ rd c' bMerge 3 = c.nreg 160090 ∧
      rd c' bMerge 4 = c.nreg 160091 ∧ rd c' bMerge 5 = c.nreg 160033 ∧
      rd c' bMerge 6 = c.nreg 160034 ∧ rd c' bMerge 7 = c.nreg 160084 ∧
      rd c' bMerge 9 = c.nreg 160000 ∧
      (agreesOn r c' c, (r < 100000 ∨ 100009 < r)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold setupB
  simp only [rd_merge, Nat.reduceAdd]
  exec_block
  refine ⟨rfl, ‹_›, by config_simp, by config_simp, by config_simp, by config_simp,
    by config_simp, by config_simp, by config_simp, by config_simp, by config_simp,
    fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only
  repeat (rw [auto Machine.upd_other])

theorem postB_exec
    (hA : c.nreg ALLOC = E) (h37 : c.nreg 160037 = TD) (h8 : c.nreg 100008 = f)
    (h63 : c.nreg 160063 = prev) (h65 : c.nreg 160065 = ptr) (h62 : c.nreg 160062 = i)
    (h64 : c.nreg 160064 = j)
    (h24 : c.nreg 160024 = 1) (h80 : c.nreg 160080 = 2) (h83 : c.nreg 160083 = 3)
    (h84 : c.nreg 160084 = 4) (hW : E + 3 ≤ W) (hWp : ptr + 4 ≤ W) (hWi : i + 2 ≤ W)
    (hWj : j + 1 ≤ W) :
    runsEq P W postB c 11 c', WordsBounded W c' ∧
      c'.nmem E = TD ∧ c'.nmem (E + 1) = f ∧ c'.nmem (E + 2) = prev ∧
      (∀ a, (a < E ∨ E + 3 ≤ a) → c'.nmem a = c.nmem a) ∧
      c'.nreg ALLOC = E + 3 ∧ c'.nreg 160063 = E ∧ c'.nreg 160065 = ptr + 4 ∧
      c'.nreg 160062 = i + 2 ∧ c'.nreg 160064 = j + 1 ∧
      keeps c' c [160092, 160093, 160063, 160065, 160062, 160064, ALLOC] ∧
      sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [hA, h65, h62, h64, h24, h80, h83, h84]); omega)
  refine ⟨rfl, ‹_›, by grind, by grind, by grind, by grind, by grind, ?_, ?_, ?_, ?_,
    by grind, rfl, rfl, rfl⟩
  all_goals grind

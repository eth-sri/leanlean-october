module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Of

/-!
# WP-J up phase, part 1: the halving table

`halfS`: at the allocator `D`, write `m (D + x) = x / 2` for `x ≤ n + 1` (two cells per step,
the allocator bumped by two per step, so its growth stays below the step count) (`halfS_exec`).

Registers (band `bUp = 17`): `170001` `n`, `170003` the base `D`, `170040` the index `t`,
`170041` the half `y`, `170042` the bound `n + 1`, `170043` scratch; constants `170020 = 1`,
`170021 = 2`.
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {c : Config} {D t y Al n : ℕ}

/-- One step: two cells `D + t`, `D + t + 1` hold `y`. -/
def halfBody : Stmt := block [.addN 170043 170003 170040, .storeN 170043 170041,
  .addN 170043 170043 170020, .storeN 170043 170041, .addN 170040 170040 170021,
  .addN 170041 170041 170020, .addN 9999 9999 170021]

/-- **The halving table.** -/
def halfS : Stmt := block [.copyN 170003 9999, .constN 170040 0, .constN 170041 0,
  .addN 170042 170001 170020] ;; .whileLtN 170040 170042 halfBody

/-- The registers written by `halfS` (besides the allocator). -/
def HalfRG (r : ℕ) : Prop := r = 170003 ∨ (170040 ≤ r ∧ r ≤ 170043)

/-- The registers written by `halfBody` (besides the allocator). -/
def HalfBRG (r : ℕ) : Prop := r = 170040 ∨ r = 170041 ∨ r = 170043

attribute [grind =] HalfRG HalfBRG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

theorem halfBody_exec
    (h03 : c.nreg 170003 = D) (h40 : c.nreg 170040 = t) (h41 : c.nreg 170041 = y)
    (hA : c.nreg ALLOC = Al) (h20 : c.nreg 170020 = 1) (h21 : c.nreg 170021 = 2)
    (hW : D + t + 2 ≤ W) (hWy : y + 1 ≤ W) (hWA : Al + 2 ≤ W) :
    runsEq P W halfBody c 7 c', WordsBounded W c' ∧
      c'.nreg 170040 = t + 2 ∧ c'.nreg 170041 = y + 1 ∧ c'.nreg ALLOC = Al + 2 ∧
      c'.nmem (D + t) = y ∧ c'.nmem (D + t + 1) = y ∧
      (∀ a, a ≠ D + t → a ≠ D + t + 1 → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ HalfBRG r → r ≠ ALLOC) ∧
      sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals grind

/-- **The halving table on the RAM.** -/
theorem halfS_exec
    (hA : c.nreg ALLOC = D) (h01 : c.nreg 170001 = n) (h20 : c.nreg 170020 = 1)
    (h21 : c.nreg 170021 = 2) (hW : D + n + 4 ≤ W) :
    ∃ c' k, Exec P W halfS c c' k ∧ k ≤ 9 * n + 24 ∧ WordsBounded W c' ∧
      c'.nreg 170003 = D ∧ D + n + 1 ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ D + n + 3 ∧
      c'.nreg ALLOC ≤ D + k ∧
      (∀ x, x ≤ n → c'.nmem (D + x) = x / 2) ∧
      sameBelow D c'.nmem c.nmem ∧
      (agreesOn r c' c, ¬ HalfRG r → r ≠ ALLOC) ∧
      sameRest c' c := by
  have_hAl
  obtain ⟨c1, k1, e1, hk1, hw1, i03, i40, i41, i42, fr1, hm1, hrr1, hrm1, ho1⟩ : runsEq P W (block [.copyN 170003 9999, .constN 170040 0, .constN 170041 0, .addN 170042 170001 170020]) c 4 c1,
    WordsBounded W c1 ∧ c1.nreg 170003 = D ∧ c1.nreg 170040 = 0 ∧
      c1.nreg 170041 = 0 ∧ c1.nreg 170042 = n + 1 ∧ (agreesOn r c1 c, ¬ HalfRG r) ∧
      c1.nmem = c.nmem ∧ sameRest c1 c := by
    exec_block
    all_goals grind
  let I : Config → Prop := fun c' => WordsBounded W c' ∧ ∃ k, 2 * k ≤ n + 2 ∧
    c'.nreg 170040 = 2 * k ∧ c'.nreg 170041 = k ∧ c'.nreg 170042 = n + 1 ∧
    c'.nreg 170003 = D ∧ c'.nreg ALLOC = D + 2 * k ∧
    (∀ x, x < 2 * k → c'.nmem (D + x) = x / 2) ∧ sameBelow D c'.nmem c.nmem ∧
    (agreesOn r c' c, ¬ HalfRG r → r ≠ ALLOC) ∧
    c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output
  obtain ⟨c', k, e, ⟨hw', t, ht, h40', h41', h42', h03', hA', hent, hlow, fr', hrr', hrm', ho'⟩,
      htest, hk⟩ :=
    auto whileLtN_potential_lb' (W := W) (b := 170042) I
      (fun c' => 9 * (n + 2 - c'.nreg 170040)) (fun c' => c'.nreg ALLOC) _
      (fun c2 ⟨hw2, t, ht, h40, h41, h42, h03, hA2, hent, hlow, fr2, hrr2, hrm2, ho2⟩ htest => by
        rw [h40, h42] at htest
        obtain ⟨c3, k3, e3, hk3, hw3, q40, q41, qA⟩ :=
          auto halfBody_exec (P := P)
        refine ⟨c3, k3, e3, ⟨hw3, t + 1, by omega, by omega, q41,
          by grind⟩, ?_, ?_⟩
        all_goals grind)
      ⟨hw1, 0, by omega, i40, i41, i42, i03,
        by grind,
        by omega, by grind, by grind, hrr1, hrm1, ho1⟩
  rw [h40', h42'] at htest
  have hA1 : c1.nreg ALLOC = D := by grind
  refine ⟨c', k1 + k, e1 ;; e, ?_, hw', h03', by omega, by omega, by omega,
    by grind, hlow, fr', hrr', hrm', ho'⟩
  omega

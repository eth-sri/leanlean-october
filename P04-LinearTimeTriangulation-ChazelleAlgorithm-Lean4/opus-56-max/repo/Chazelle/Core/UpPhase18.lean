module

public import Chazelle.Auto
public import Chazelle.Core.UpPhase17

/-!
# WP-J up phase, part 18: one grade

`gradeB = chainsL; rowS; recA; copyL; recB; gamS` and `gradeB_exec`: from the grade invariant
`GradeInv` at grade `g ≤ p` to the invariant at grade `g + 1`, at cost `gradeC n g`.
-/

namespace Chazelle.Core.Up

open Machine Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {n g r : ℕ}

/-- **One grade.** -/
def gradeB (sB sL sG sP : Stmt) : Stmt :=
  chainsL sB sL sG sP ;; rowS ;; recA ;; copyL ;; recB ;; gamS

/-- **The grade invariant** at the head of grade `g`: the registers of the grade and the grade
record `h` with grades `< g` (the row of grade `g - 1` at `R`), the setup record `S` and the
halving table `D`. -/
def GradeInv (O : OracleIface) (P : Polygon) (c : Config) (g h hp R S D : ℕ) : Prop :=
  URegs c P.n hp h g (gradeCount P.n g) (gradeGran g) (gradeCount P.n (g - 1)) R ∧
    c.nreg 170000 = S ∧ c.nreg 170002 = topGrade P.n ∧ c.nreg 170003 = D ∧
    c.nreg 170006 = topGrade P.n + 1 ∧ c.nreg 170009 = (P.n - 2) / 2 ^ g ∧
    c.nreg 170015 = 0 ∧ c.nreg 170016 = 0 ∧ c.nreg 170035 = 0 ∧ c.nreg 170036 = 1 ∧
    Robust (c.nreg ALLOC) c.nmem fun m => UpTab O P m h hp (c.nreg ALLOC) ∧ m h = g ∧
      (1 ≤ g → m (m (h + 2) + (g - 1)) = R) ∧ m (h + 1) = S ∧ m (h + 3) = D

/-- The cost bound of grade `g`. -/
noncomputable def gradeC (κB κL : ℕ) (κG : ℕ → ℕ) (κO n g : ℕ) : ℕ :=
  gradeCount n g * (stepB κB κL κG κO g + 19) + 17 * g + 100

/-- The registers kept by a grade (besides the grade registers it updates). -/
def GK (r : ℕ) : Prop :=
  ((OutB (bandOf r) ∨ r = 230000) ∧ r ≠ ALLOC) ∨ r = 170000 ∨ r = 170001 ∨ r = 170002 ∨
    r = 170003 ∨ r = 170004 ∨ r = 170006 ∨ (170020 ≤ r ∧ r ≤ 170029) ∨ r = 170037 ∨
    (170080 ≤ r ∧ r < 180000)

attribute [grind =] GK

section proofs

variable {O : OracleIface} {P : Polygon} {W : ℕ}

theorem two_pow_le_of_le_top (hn : 2 ≤ n) (hg : g ≤ topGrade n) : 2 ^ g ≤ 2 * n := by
  have h1 : 2 ^ g ≤ 2 ^ topGrade n := auto Nat.pow_le_pow_right
  rcases Nat.lt_or_ge 1 (n - 1) with h | h
  · have h2 := auto Nat.pow_pred_clog_lt_self (b := 2)
    have h3 : 1 ≤ Nat.clog 2 (n - 1) := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (n - 1)) with h0 | h0
      · have := auto Nat.le_pow_clog (b := 2) _ (n - 1); grind
      omega
    have e : 2 ^ Nat.clog 2 (n - 1) = 2 * 2 ^ (Nat.clog 2 (n - 1)).pred := by
      rw [← pow_succ', show (Nat.clog 2 (n - 1)).pred + 1 = Nat.clog 2 (n - 1) by rw [Nat.pred_eq_sub_one]; omega]
    grind
  · have : topGrade n = 0 := by
      unfold topGrade; rw [show n - 1 = 1 by omega]; simp
    grind

theorem GK.kept (h : GK r) : Kept r ∧ r ≠ 170015 ∧ r ≠ 170016 ∧ r ≠ 170017 ∧
    r ≠ 170018 ∧ r ≠ 170035 ∧ r ≠ 170036 := by
  rcases h with ⟨h1⟩ | h
  · grind
  · refine ⟨by grind, by omega⟩

theorem GK.ne_alloc {r : ℕ} (h : GK r) : r ≠ ALLOC := h.kept.1.ne_alloc

theorem GK.range (h : GK r) : r < 10000 ∨ r = 230000 ∨ 250000 ≤ r ∨
    (170000 ≤ r ∧ r ≤ 170004) ∨ r = 170006 ∨ (170020 ≤ r ∧ r ≤ 170029) ∨ r = 170037 ∨
    (170080 ≤ r ∧ r < 180000) := by
  grind

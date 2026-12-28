module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildPassRam
public import Chazelle.Core.SortRam

/-!
# Down-phase driver (RAM side): small loop library

* `forLoop`: a counted loop `while i < N do body` whose body raises the counter register by one
  and keeps an invariant `Inv j c` indexed by the counter value, with a fixed cost bound per
  iteration;
* `forLoopSum`: the same with a per-iteration cost `f j`, total `Σ (f j + 2) + 2`;
* `frameM_of`: the frame of a statement with a syntactic write set (`NFBuildPassRam.wrM`).
-/

namespace Chazelle.Core.DrvR

open Machine Programs

@[expose] public section

section loops

variable {ir nr j : ℕ} {body : Stmt} {c : Config}

variable {P : Polygon} {W : ℕ}

section
variable (Inv : ℕ → Config → Prop)

/-- **A counted loop with a fixed cost per iteration.** -/
theorem forLoop (Kb N : ℕ)
    (hI : ∀ j c, Inv j c → WordsBounded W c ∧ c.nreg ir = j ∧ c.nreg nr = N)
    (hbody : ∀ j c, j < N → Inv j c → ∃ c' k, Exec P W body c c' k ∧ Inv (j + 1) c' ∧ k ≤ Kb)
 (hc : Inv j c) (hj : j ≤ N) :
    ∃ c' k, Exec P W (.whileLtN ir nr body) c c' k ∧ Inv N c' ∧ k ≤ (Kb + 2) * (N - j) + 2 := by
  induction hn : N - j generalizing j c with
  | zero =>
    have_hjN
    exact ⟨c, 2, auto .whileLtN_false, hc, by omega⟩
  | succ t ih =>
    obtain_hw_2
    refine ⟨c', k₁ + 2 + k₂, auto .whileLtN_true, hI', ?_⟩
    grind

/-- **A counted loop with a cost `f j` for the iteration at counter value `j`.** -/
theorem forLoopSum (f : ℕ → ℕ) (N : ℕ)
    (hI : ∀ j c, Inv j c → WordsBounded W c ∧ c.nreg ir = j ∧ c.nreg nr = N)
    (hbody : ∀ j c, j < N → Inv j c →
      ∃ c' k, Exec P W body c c' k ∧ Inv (j + 1) c' ∧ k ≤ f j)
 (hc : Inv j c) (hj : j ≤ N) :
    ∃ c' k, Exec P W (.whileLtN ir nr body) c c' k ∧ Inv N c' ∧
      k ≤ (∑ i ∈ Finset.Ico j N, (f i + 2)) + 2 := by
  induction hn : N - j generalizing j c with
  | zero =>
    have_hjN
    exact ⟨c, 2, auto .whileLtN_false, hc, by simp⟩
  | succ t ih =>
    obtain_hw_2
    refine ⟨c', k₁ + 2 + k₂, auto .whileLtN_true, hI', ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    omega

module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Cover
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# WP-J, part 27: at most two pieces per grade

The greedy cover climbs through strictly increasing grades and then descends through strictly
decreasing ones, so every grade occurs at most twice: for a nonnegative weight `f` of the grades,
`Σ_{pieces} f(g) ≤ 2 Σ_{g < λ} f(g)` (`cover_weight_le`).
-/

namespace Chazelle.Core.L41

open Finset

@[expose] public section

variable {lam b x : ℕ}

section
variable (f : ℕ → ℕ)

/-- The descending phase. -/
theorem cover_weight_desc (h : ℕ) : ∀ x, h ≤ lam → 2 ^ h ∣ x →
    b - x < 2 ^ h → ((cover lam b x).map fun q => f q.1).sum ≤ ∑ g ∈ range h, f g := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro x hl hd hb
    by_cases hx : x < b
    · rw [cover_of_lt hx, List.map_cons, List.sum_cons]
      set g := nextG lam b x with hg
      have_hs
      have hsub : ∑ k ∈ range (g + 1), f k ≤ ∑ k ∈ range h, f k :=
        auto Finset.sum_le_sum_of_subset
      rw [Finset.sum_range_succ] at hsub
      grind
    grind [cover]

/-- The ascending phase. -/
theorem cover_weight_asc (hl : 1 ≤ lam) (x : ℕ) : ∀ h, h < lam →
    2 ^ h ∣ x → b - x ≤ 2 ^ lam → ((cover lam b x).map fun q => f q.1).sum ≤
      ∑ g ∈ Ico h lam, f g + ∑ g ∈ range lam, f g := by
  induction x using cover_ind with
  | h x ih =>
    intro h hh hd hb
    by_cases hx : x < b
    · rw [cover_of_lt hx, List.map_cons, List.sum_cons]
      set_g
      have hd' := Nat.dvd_add hs.1 dvd_rfl
      have hle : ∑ k ∈ range (g + 1), f k ≤ ∑ k ∈ range lam, f k :=
        auto Finset.sum_le_sum_of_subset
      rw [Finset.sum_range_succ] at hle
      dsimp only
      by_cases hA : b < x + 2 ^ (g + 1)
      · have := auto cover_weight_desc (lam := lam) (b := b) f g (x + 2 ^ g)
        omega
      · push Not at hA
        by_cases hB : g + 1 ≤ lam - 1
        · have hnd : ¬ 2 ^ (g + 1) ∣ x := fun hc => auto not_gradeOK_succ
          obtain_k
          have hI : ∑ k ∈ Ico g lam, f k = f g + ∑ k ∈ Ico (g + 1) lam, f k :=
            auto Finset.sum_eq_sum_Ico_succ_bot
          have hI2 : ∑ k ∈ Ico g lam, f k ≤ ∑ k ∈ Ico h lam, f k :=
            Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by
              by_contra hc
              exact hnd ((Nat.pow_dvd_pow 2 (by omega)).trans hd)))
          omega
        · have hge : g = lam - 1 := by omega
          have e2 : 2 ^ lam = 2 * 2 ^ g := by
            grind
          rw [pow_succ] at hA
          by_cases hC : b - (x + 2 ^ g) < 2 ^ g
          · omega
          · have heq : x + 2 ^ g + 2 ^ g = b := by omega
            rw [auto cover_of_lt, show nextG lam b (x + 2 ^ g) = g by
                have h1 := auto le_nextG _ (show GradeOK b (x + 2 ^ g) g by grind)
                have h2 := nextG_le lam b (x + 2 ^ g)
                omega, auto cover_of_ge]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hI : f g ≤ ∑ k ∈ Ico h lam, f k := by
              have := auto Finset.single_le_sum (f := f) _
                (show g ∈ Ico h lam by simp only [Finset.mem_Ico]; omega)
              omega
            omega
    grind [cover]

/-- **At most two pieces per grade.** -/
theorem cover_weight_le (hl : 1 ≤ lam) (hb : b - x ≤ 2 ^ lam) :
    ((cover lam b x).map fun q => f q.1).sum ≤ 2 * ∑ g ∈ range lam, f g := by
  have := auto cover_weight_asc f hl x 0 _ (by simp)
  have hI : ∑ g ∈ Ico 0 lam, f g = ∑ g ∈ range lam, f g := by rw [Finset.range_eq_Ico]
  omega

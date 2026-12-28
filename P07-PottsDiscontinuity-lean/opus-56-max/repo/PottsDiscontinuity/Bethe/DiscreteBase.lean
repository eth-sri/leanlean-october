module

public import Mathlib
public import PottsDiscontinuity.Bethe.DiscreteCore

/-!
# The discrete Bethe equations at `Δ = -∞`

At the inverse parameter `ε=0`, the phase is `Θ(x,y)=y-x`.  This file proves
the explicit solution and uniqueness of the resulting finite system.
-/

@[expose] public section

open scoped BigOperators

namespace PottsDiscontinuity.Bethe

/-- A symmetric vector has total sum zero. -/
theorem sum_eq_zero_of_mem_R_n_sym {n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ R_n_sym n) : (∑ j : Fin n, p j) = 0 := by
  have hs : (∑ j : Fin n, p j) = -(∑ j : Fin n, p j) := by
    calc
      (∑ j : Fin n, p j) = ∑ j : Fin n, p _ :=
        (Equiv.sum_comp Fin.revPerm _).symm
      _ = ∑ j : Fin n, -p j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hp j
      _ = -(∑ j : Fin n, p j) := by simp
  linarith

/-- The limiting Bethe equations obtained by setting `Θ(x,y)=y-x`. -/
def DiscreteBetheEquationAtInfinity (N n : ℕ) (p : Fin n → ℝ) : Prop :=
  ∀ j, N * p j =
    2 * Real.pi * discreteBetheIndex n j - ∑ k : Fin n, (p k - p j)

/-- Explicit solution at `Δ=-∞`: `p_j=2πI_j/(N-n)`. -/
noncomputable def discreteBaseSolution (N n : ℕ) : Fin n → ℝ :=
  fun j => 2 * Real.pi * discreteBetheIndex n j / (N - n : ℕ)

private theorem baseDenom_pos {N n : ℕ} (hN : 0 < N) (hn : 2 * n ≤ N) :
    0 < ((N - n : ℕ) : ℝ) := by
  have hlt : n < N := by omega
  simp_all

private theorem baseDenom_ge_n {N n : ℕ} (hn : 2 * n ≤ N) :
    n ≤ ((N - n : ℕ) : ℝ) := by
  exact_mod_cast (by omega)

private theorem discreteBetheIndex_abs_bound (n : ℕ) (j : Fin n) :
    |discreteBetheIndex n j| ≤ (n - 1) / 2 := by
  have hj1 : j.val + 1 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  grind [discreteBetheIndex]

/-- The explicit limiting solution belongs to the ordered symmetric configuration space. -/
theorem discreteBaseSolution_mem_S_n {N n : ℕ} (hN : 0 < N) (hn : 2 * n ≤ N) :
    discreteBaseSolution N n ∈ S_n n := by
  have hD  := baseDenom_pos hN hn
  have hDge  := baseDenom_ge_n hn
  constructor
  · intro j
    have hI := discreteBetheIndex_abs_bound n j
    have hI2 : 2 * |discreteBetheIndex n j| < (N - n : ℕ) := by
      nlinarith
    have hnum : 2 * Real.pi * |discreteBetheIndex n j| <
        Real.pi * (N - n : ℕ) := by
      nlinarith [mul_lt_mul_of_pos_left hI2 Real.pi_pos]
    have habs :
        |2 * Real.pi * discreteBetheIndex n j / (N - n : ℕ)| =
          (2 * Real.pi * |discreteBetheIndex n j|) / (N - n : ℕ) := by
      grind [abs_of_pos, Real.pi]
    have hlt :
        |2 * Real.pi * discreteBetheIndex n j / (N - n : ℕ)| < Real.pi := by
      simp_all [div_lt_iff₀]
    grind [discreteBaseSolution]
  constructor
  · intro i j hij
    have hI : discreteBetheIndex n i < discreteBetheIndex n j := by
      simp_all [discreteBetheIndex]
    dsimp [discreteBaseSolution]
    gcongr
  change ∀ j, discreteBaseSolution N n _ =
    -discreteBaseSolution N n j
  grind [discreteBaseSolution, discreteBetheIndex_rev]

/-- The explicit vector is a solution of the limiting equations. -/
theorem discreteBaseSolution_solves_at_infinity {N n : ℕ}
    (hN : 0 < N) (hn : 2 * n ≤ N) :
    DiscreteBetheEquationAtInfinity N n (discreteBaseSolution N n) := by
  have hDpos := baseDenom_pos hN hn
  have hpsum := sum_eq_zero_of_mem_R_n_sym (by
      change ∀ j, discreteBaseSolution N n _ = -discreteBaseSolution N n j
      grind [discreteBaseSolution, discreteBetheIndex_rev])
  have hNdecomp : N = (N - n : ℕ) + (n : ℝ) := by
    have hnat : N - n + n = N := by omega
    exact_mod_cast hnat.symm
  have hgap (j : Fin n) :
      (∑ k : Fin n, (discreteBaseSolution N n k - discreteBaseSolution N n j)) =
        -n * discreteBaseSolution N n j := by
    simp_all
  intro j
  grind [discreteBaseSolution]

end PottsDiscontinuity.Bethe

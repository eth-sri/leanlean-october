module

public import Mathlib
public import PottsDiscontinuity.Bethe.DiscreteCore
public import PottsDiscontinuity.BetheAnsatz.Defs

/-! # Corollary 3.4: transfer the discrete Bethe data to Theorem 3.1 -/

@[expose] public section

open Complex

namespace PottsDiscontinuity.SixVertex

/-- The centered quantum number in (BE_Δ) contributes the phase `(-1)^(n-1)` in (BE). -/
theorem cor34_discreteBethe_phase (n : ℕ) (j : Fin n) :
    Complex.exp (I * (2 * Real.pi *
      Bethe.discreteBetheIndex n j : ℝ)) = (-1) ^ (n - 1) := by
  have hindex :
      2 * Real.pi * Bethe.discreteBetheIndex n j =
        (2 * j.val - (n - 1)) * Real.pi := by
    unfold Bethe.discreteBetheIndex
    ring
  have harg : I * (2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ) =
      j.val * (2 * Real.pi * I) +
        (n - 1 : ℕ) * (-(Real.pi * I)) := by
    rw [hindex]
    push_cast [Nat.cast_sub (Nat.zero_lt_of_lt j.isLt)]
    ring
  have hperiod : Complex.exp (j.val * (2 * Real.pi * I)) = 1 := by
    simp
  grind [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_add]

/-- Every solution of the discrete equations with centered indices satisfies the Bethe
equations used by Theorem 3.1. -/
theorem cor34_discreteBetheEquation_to_betheEquations
    {Δ : ℝ} {N n : ℕ} (p : Fin n → ℝ)
    (hBE : Bethe.DiscreteBetheEquation Δ N n p) :
    BetheAnsatz.BetheEquations N Δ p := by
  intro j
  have hphase := cor34_discreteBethe_phase n j
  calc
    Complex.exp _ =
        Complex.exp (I * (N * p j : ℝ)) := by
          push_cast
          ring
    _ = Complex.exp _ := by
          rw [hBE j]
    _ = Complex.exp (I * (2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ)) *
        Complex.exp (- (I * (∑ k : Fin n, Bethe.theta Δ _ _))) := by
          rw [show I *
              (2 * Real.pi * Bethe.discreteBetheIndex n j -
                ∑ k : Fin n, Bethe.theta Δ _ _ : ℝ) =
                I * (2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ) +
                  - (I * (∑ k : Fin n, Bethe.theta Δ _ _)) by
                    push_cast
                    ring,
            Complex.exp_add]
    _ = (-1) ^ (n - 1) *
        Complex.exp _ := by
          grind

/-- For even particle number, symmetry and strict ordering exclude a zero momentum. -/
theorem cor34_even_S_n_roots_nonzero {n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ Bethe.S_n n) (hn : Even n) (j : Fin n) : p j ≠ 0 := by
  intro hj
  have hrev : j.rev = j := hp.2.1.injective (by rw [hp.2.2 j, hj, neg_zero])
  grind

end PottsDiscontinuity.SixVertex

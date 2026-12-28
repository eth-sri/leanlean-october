module

public import Erdos821.P3High.Assignments
public import Erdos821.S2Gpar.GhostAnalyticParameters

/-! Assembly of the high-rank equality contribution: conditional rows from the literal
ghost/edge choices, the analytic ghost parameters, and the empty boundary mass. -/

public section

open Filter

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding permuteActive

/-- The scalar absorption into `L ^ (Ch * (N + 1))`. -/
theorem scalar_absorb (ℓ CG Cv Ca IBM X : ℝ) (N) (hℓ : 2 ≤ ℓ) (hCG : 0 ≤ CG)
    (hCGle : CG ≤ ℓ ^ Cv) (hIBM0 : 0 ≤ IBM) (hIBM : IBM ≤ 2) (hX : 0 ≤ X) :
    CG ^ (N + 1) * (ℓ ^ Ca) ^ N * IBM * X ≤
      ℓ ^ ((Cv + max Ca 0 + 1) * (N + 1 : ℕ)) * X := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  apply mul_le_mul_of_nonneg_right _ hX
  have h2 : (ℓ ^ Ca) ^ N ≤ (ℓ ^ max Ca 0) ^ (N + 1) :=
    calc _ ≤ _ :=
          pow_le_pow_left₀ (Real.rpow_nonneg hℓ0.le _)
            (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_left _ _)) _
      _ ≤ _ := pow_le_pow_right₀ (Real.one_le_rpow hℓ1 (le_max_right _ _)) (Nat.le_succ N)
  rw [show ℓ ^ ((Cv + max Ca 0 + 1) * (N + 1 : ℕ)) = (ℓ ^ Cv) ^ (N + 1) * (ℓ ^ max Ca 0) ^ (N + 1) * ℓ ^ (N + 1) by
      rw [Real.rpow_mul hℓ0.le, Real.rpow_natCast, Real.rpow_add hℓ0, Real.rpow_add hℓ0,
        Real.rpow_one, mul_pow, mul_pow]]
  calc _
      ≤ _ := by
        apply mul_le_mul (mul_le_mul (pow_le_pow_left₀ hCG hCGle _) h2 (by positivity) (by positivity)) (calc IBM ≤ 2 := hIBM
              _ ≤ ℓ := hℓ
              _ = _ := (pow_one ℓ).symm
              _ ≤ _ := pow_le_pow_right₀ hℓ1 (by omega)) hIBM0
        positivity

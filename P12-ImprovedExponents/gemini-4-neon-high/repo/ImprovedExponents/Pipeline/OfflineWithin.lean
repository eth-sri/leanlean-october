module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.RealParameters
public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Program

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Light Light.Sec4

def OfflineWithinT (t : ℕ → ℕ → ℕ → ℕ) (ε γ q : ℝ) : Prop :=
  ∃ A : ℝ, ∀ N D₀ w : ℕ, 1 ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
    (t N D₀ w : ℝ) + 400 ≤ A * (preBound31 γ N D₀ + (w : ℝ) * queryBound31 q D₀)

section bounds
variable {N D₀ : ℕ}

theorem le_of_le_rpow {ε : ℝ} (hN : 1 ≤ N) (hε : ε ≤ 1) (h : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) : D₀ ≤ N :=
  Nat.cast_le.1 <| h.trans <|
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hε).trans_eq (Real.rpow_one _)

theorem rpow_le_sq {ε γ : ℝ} (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hεγ : ε * γ ≤ 1)
    (h : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) : (D₀ : ℝ) ^ γ ≤ (N : ℝ) ^ 2 := by
  have h1 := Real.rpow_le_rpow (by positivity) h hγ
  rw [← Real.rpow_mul (by positivity)] at h1
  exact h1.trans <| (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith : ε * γ ≤ 2)).trans_eq (by norm_cast)

theorem one_le_preBound31 {γ : ℝ} (hD : 1 ≤ D₀) (h : (D₀ : ℝ) ^ γ ≤ (N : ℝ) ^ 2) :
    1 ≤ preBound31 γ N D₀ := by
  have hlog := Real.log_nonneg (by exact_mod_cast hD : (1 : ℝ) ≤ D₀)
  rw [preBound31, le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hD) _), one_mul]
  exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))

theorem one_le_queryBound31 {q : ℝ} (hD : 1 ≤ D₀) (hq : 0 ≤ q) : 1 ≤ queryBound31 q D₀ :=
  have hDR : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hDR hq) (by linarith [Real.log_nonneg hDR])

theorem le_preBound31 {γ γ' : ℝ} (hD : 1 ≤ D₀) (hγ : γ ≤ γ') :
    (N : ℝ) ^ 2 * Real.log (D₀ : ℝ) ^ 2 / (D₀ : ℝ) ^ γ' ≤ preBound31 γ N D₀ := by
  have hDR : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hlog := Real.log_nonneg hDR
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog (by linarith) 2) (by positivity))
    (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hDR hγ)

theorem le_queryBound31 {q q' : ℝ} (hD : 1 ≤ D₀) (hq : q' ≤ q) :
    (D₀ : ℝ) ^ q' * Real.log (D₀ : ℝ) ≤ queryBound31 q D₀ := by
  have hDR : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hDR hq)
    (by linarith) (Real.log_nonneg hDR) (by positivity)

end bounds
end ImprovedExponents

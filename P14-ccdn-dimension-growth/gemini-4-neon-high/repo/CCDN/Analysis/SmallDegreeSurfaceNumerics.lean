/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CCDN
noncomputable section

theorem surface_inverse_sqrt_le_nine_twentieths {d : ℕ} (hd : 5 ≤ d) :
    1 / Real.sqrt (d : ℝ) ≤ (9 / 20 : ℝ) := by
  have hs : (20 / 9 : ℝ) ≤ Real.sqrt d := Real.le_sqrt_of_sq_le <| by
    have : (5 : ℝ) ≤ d := by exact_mod_cast hd
    norm_num; linarith
  simpa only [one_div] using by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20 / 9) hs; norm_num at this; exact this

theorem logarithm_add_one_pow_le_rpow (k : ℕ) {ε B : ℝ}
    (hε : 0 < ε) (hB : 1 ≤ B) :
    (Real.log B + 1) ^ k ≤
      ((k.factorial : ℝ) / ε ^ k * Real.exp ε) * B ^ ε := by
  have hh := Real.pow_div_factorial_le_exp (ε * (Real.log B + 1)) (mul_nonneg hε.le (by linarith [Real.log_nonneg hB])) k
  have he : Real.exp (ε * (Real.log B + 1)) = Real.exp ε * B ^ ε := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]; congr 1; ring
  rw [he, mul_pow, div_le_iff₀ (by positivity)] at hh
  rw [show ((k.factorial : ℝ) / ε ^ k * Real.exp ε) * B ^ ε = (Real.exp ε * B ^ ε * k.factorial) / ε ^ k by ring,
    le_div_iff₀ (pow_pos hε k)]; linarith

theorem surface_nonlinear_polylog_weight {d : ℕ} (hd : 5 ≤ d) (k : ℕ)
    {B : ℝ} (hB : 1 ≤ B) :
    B ^ (1 / Real.sqrt (d : ℝ) + 1 / 2) * (Real.log B + 1) ^ k ≤
      ((k.factorial : ℝ) / (1 / 20 : ℝ) ^ k * Real.exp (1 / 20)) * B := by
  refine (mul_le_mul_of_nonneg_left (logarithm_add_one_pow_le_rpow k (by norm_num : (0 : ℝ) < 1 / 20) hB) (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.rpow_add (by linarith)]
  gcongr
  simpa using Real.rpow_le_rpow_of_exponent_le hB
    (show 1 / Real.sqrt (d : ℝ) + 1 / 2 + 1 / 20 ≤ (1 : ℝ) by linarith [surface_inverse_sqrt_le_nine_twentieths hd])

end
end CCDN

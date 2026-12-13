/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CCDN.AuxiliaryPolynomial.HypersurfaceRankArchimedean
import CCDN.AuxiliaryPolynomial.HypersurfaceRankProfile

@[expose] public section
namespace CCDN
noncomputable section

def hypersurfaceRankLogError (r : ℕ) : ℝ :=
  (r : ℝ) * Real.log 2 + Real.log (r.factorial : ℝ) + r * Real.log (r + 1 : ℝ)

theorem hypersurface_rank_log_error {r d M s : ℕ} (hrpos : 0 < r) (hd : 0 < d)
    (hM : 2 * d ≤ M)
    (hr : s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M) :
    |Real.log s - (Real.log d + (r : ℝ) * Real.log M)| ≤ hypersurfaceRankLogError r := by
  have hdM : d ≤ M := by omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hd hdM) (hypersurface_rank_ge_degree_parameter hrpos hd hdM hr)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le hd hdM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast lt_of_lt_of_le hd hdM
  have hdMR : 2 * (d : ℝ) ≤ M := by exact_mod_cast hM
  have hfac : (0 : ℝ) < r.factorial := by positivity
  obtain ⟨hl, hu⟩ := hypersurface_rank_power_bounds hdM hr
  have hl' : (d : ℝ) * ((M : ℝ) / 2) ^ r / (r.factorial : ℝ) ≤ s :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) r) hd0.le) hfac.le).trans hl
  have hu' : (s : ℝ) ≤ (d : ℝ) * (((r : ℝ) + 1) * M) ^ r / (r.factorial : ℝ) :=
    hu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hM1 (Nat.cast_nonneg r)]) r) hd0.le) hfac.le)
  have hlow := Real.log_le_log (by positivity : (0 : ℝ) < (d : ℝ) * ((M : ℝ) / 2) ^ r / r.factorial) hl'
  rw [Real.log_div (by positivity) hfac.ne', Real.log_mul hd0.ne' (by positivity),
    Real.log_pow, Real.log_div hM0.ne' (by norm_num)] at hlow
  have hhigh := Real.log_le_log hs0 hu'
  rw [Real.log_div (by positivity) hfac.ne', Real.log_mul hd0.ne' (by positivity),
    Real.log_pow, Real.log_mul (by positivity) hM0.ne'] at hhigh
  have hlogfac : 0 ≤ Real.log (r.factorial : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos r)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogr : 0 ≤ Real.log (r + 1 : ℝ) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  unfold hypersurfaceRankLogError
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (Nat.cast_nonneg r) hlog2, mul_nonneg (Nat.cast_nonneg r) hlogr],
    by nlinarith [mul_nonneg (Nat.cast_nonneg r) hlog2, mul_nonneg (Nat.cast_nonneg r) hlogr]⟩

end
end CCDN

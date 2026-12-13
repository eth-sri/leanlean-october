module

public import ThreeSumApsp.Programs.Sec3.Theorem21b.MinPlus.BitSearch
public import ThreeSumApsp.Util.Asymptotics.LogU

@[expose] public section

namespace Light.Sec3.MinPlusFromNeg

open ThreeSumApsp

theorem mpRounds_le {U : ℕ} (hU : 1 ≤ U) {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (mpRounds U : ℝ) ≤ 8 * logU u := by
  have hlog : (Nat.log 2 (4 * U) : ℝ) * Real.log 2 ≤ Real.log (4 * U) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_four] at hlog
  have hUu : Real.log U ≤ logU u :=
    (Real.log_le_log (by positivity) hu).trans (log_le_logU (by linarith [show (1 : ℝ) ≤ U by exact_mod_cast hU]))
  have h2u := log_two_le_logU u
  have := mul_le_mul_of_nonneg_left Real.one_half_lt_log_two.le (Nat.cast_nonneg (Nat.log 2 (4 * U)))
  simp only [mpRounds]; push_cast; linarith [Real.one_half_lt_log_two]

end Light.Sec3.MinPlusFromNeg

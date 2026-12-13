module

public import ImprovedExponents.AllEdges.Pairs.Host
public import ImprovedExponents.AllEdges.Chain

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp

noncomputable def CA : ℝ := 2000

theorem CA_nonneg : 0 ≤ CA := by unfold CA; norm_num

theorem pairsFromAllEdges : PairsFromAllEdges CA := by
  refine fun T h => isHost_pairsAE.solvedIn h fun Tn hTn n U u hn hU hu => ?_
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hb : (aeLevels U : ℝ) ≤ 3 * (1 + logU u) := by
    have hlog : (Nat.log 2 (3 * U) : ℝ) * Real.log 2 ≤ Real.log (3 * U) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have h3 : Real.log 3 ≤ 2 * Real.log 2 := by
      rw [← Real.log_four]; exact Real.log_le_log (by norm_num) (by norm_num)
    have hUu : Real.log U ≤ logU u :=
      (Real.log_le_log (by positivity) hu).trans (log_le_logU (by linarith))
    have hhalf := Real.one_half_lt_log_two; have h2u := log_two_le_logU u
    simp only [aeLevels]; push_cast
    rcases le_or_gt (Nat.log 2 (3 * U)) 1 with hL | hL
    · have : (Nat.log 2 (3 * U) : ℝ) ≤ 1 := by exact_mod_cast hL
      linarith
    · have : (2 : ℝ) ≤ Nat.log 2 (3 * U) := by exact_mod_cast hL
      nlinarith
  have hL0 : (0 : ℝ) ≤ logU u := (logU_pos u).le
  have hTn' := hTn n (9 * U) (9 * u) hn (by omega) (by push_cast; linarith)
  have hT0 : (0 : ℝ) ≤ T n (9 * u) := (Nat.cast_nonneg _).trans hTn'
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have hprod := mul_le_mul (show 2 * (aeLevels U : ℝ) + 3 ≤ 9 * (1 + logU u) by linarith)
    (show (Tn n (9 * U) : ℝ) + 108 * (n : ℝ) ^ 2 + 60 ≤ 168 * (T n (9 * u) + (n : ℝ) ^ 2) by
      linarith)
    (by positivity) (by positivity)
  have hstart : 350 * (T n (9 * u) + (n : ℝ) ^ 2) ≤
      350 * ((1 + logU u) * (T n (9 * u) + (n : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by linarith)) (by norm_num)
  simp only [pairsTimeAE, CA]; push_cast; rw [← sq (n : ℝ)]; nlinarith

end ImprovedExponents.AllEdges

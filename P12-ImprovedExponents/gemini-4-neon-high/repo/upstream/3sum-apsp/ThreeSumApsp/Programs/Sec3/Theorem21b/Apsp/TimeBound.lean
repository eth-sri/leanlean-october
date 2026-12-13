module

public import ThreeSumApsp.Programs.LightModel
public import ThreeSumApsp.Programs.Sec3.Theorem21b.Apsp.Host

public section

namespace Light.Sec3

open ThreeSumApsp

theorem claim_apspFromMinPlus : Claim.ApspFromMinPlus lightModel := by
  refine ⟨3, 135, by norm_num, fun T hT => isHost_ap.solvedIn hT fun Tn hTn n U u hn hU hu => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hτ : (Tn n (3 * (n * U)) : ℝ) ≤ T n (3 * ((n : ℝ) * u)) :=
    hTn n (3 * (n * U)) _ hn (by have := Nat.mul_pos hn hU; omega)
      (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ n)])
  have hlog : 0 ≤ logU (3 * ((n : ℝ) * u)) := Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  have hτ0 : 0 ≤ T n (3 * ((n : ℝ) * u)) := le_trans (by positivity) hτ
  have hc0 : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by positivity
  have hns : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hs1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsℓ : 0 ≤ (n : ℝ) ^ 2 * logU (3 * ((n : ℝ) * u)) := by positivity
  simp only [apTime]; push_cast; rw [← sq (n : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_left (show (Tn n (3 * (n * U)) : ℝ) + 23 * (n : ℝ) ^ 2 + 29 ≤
    T n (3 * ((n : ℝ) * u)) + 135 * ((n : ℝ) ^ 2 * (1 + logU (3 * ((n : ℝ) * u)))) by linarith) hc0]

end Light.Sec3

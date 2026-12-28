module

public import OAI.NumberTheory.DirichletL.Eisenstein.LocalCutoffs

@[expose] public noncomputable section

namespace OAI

open Filter Finset Set

namespace CompletedGauss

theorem two_pow_clog_le_double (n) (hn : 1≤n) : 2^Nat.clog 2 n≤2*n := by
  by_cases h : n=1
  · simp [h]
  have hn1 : 1<n := by omega
  have hp := Nat.pow_pred_clog_lt_self (by norm_num : 1<2) hn1
  have he : (Nat.clog 2 n).pred+1=Nat.clog 2 n := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by norm_num) hn1)
  grind

def completedRamifiedStep  := (3:ℝ)^(1/3:ℝ)

theorem completedRamifiedStep_gt_one : 1<completedRamifiedStep := Real.one_lt_rpow (by norm_num) (by norm_num)

theorem cusp_coefficient_normalization (m n b : ℝ) (hn : 0<n) (hb : 0<b) :
    3 ^(m/6)*Real.sqrt b/Real.sqrt (3 ^m*n*b^3)=
      1/(3 ^(m/3)*Real.sqrt n*b) := by
  rw [Real.sqrt_mul (mul_nonneg (by positivity) hn.le),Real.sqrt_mul (by positivity),show Real.sqrt ((3:ℝ)^m)=(3:ℝ)^(m/6)*(3:ℝ)^(m/3) by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by norm_num),←Real.rpow_add (by norm_num)]
      congr 1
      ring,show Real.sqrt (b^3)=b*Real.sqrt b by rw [show b^3=b^2*b by ring,Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb.le]]
  have hr1 : (3:ℝ)^(m/6)≠0 := by positivity
  grind

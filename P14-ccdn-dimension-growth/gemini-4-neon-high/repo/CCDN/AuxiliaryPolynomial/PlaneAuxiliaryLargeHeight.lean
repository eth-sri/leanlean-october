/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CCDN.Algebra.HomogeneousRankDichotomy
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryDegree
import CCDN.ForMathlib.Log

@[expose] public section
namespace CCDN
noncomputable section
open Real

theorem plane_auxiliary_large_height_log_bound {s d M : ℕ} {B L H T K : ℝ}
    (hd : 0 < d) (hMlarge : 32 * d ≤ M)
    (hr : 2 * s + d ^ 2 = d * (2 * M + 3))
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hH : 1 ≤ H) (hT : 0 ≤ T)
    (hheight : 4 * d * Real.log B ≤ Real.log H)
    (hposition : Real.log H ≤ Real.log L + T * (d : ℝ) ^ 2)
    (hcomparison : (s : ℝ) ^ 2 / 2 *
        (Real.log s - 4 * Real.log d - Real.log (1 + Real.log H / (d : ℝ) ^ 2) - K) ≤
      Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((2 + M).choose M) +
        s * M * Real.log B - (((2 + M).choose M : ℝ) - s) * Real.log L) :
    Real.log M ≤ K + 6 + Real.log 2 + Real.log 4 + T + 3 * Real.log d := by
  have hdM : d ≤ M := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMlargeR : 32 * (d : ℝ) ≤ M := by exact_mod_cast hMlarge
  have hMs := plane_rank_ge_degree_parameter hd hdM hr
  have hsR : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hd hdM) hMs
  have he : 2 * (s : ℝ) + (d : ℝ) ^ 2 = d * (2 * M + 3) := by exact_mod_cast hr
  have hslo : (d : ℝ) * M ≤ 2 * s := by nlinarith only [he, hd1, hMlargeR]
  have hshi : (s : ℝ) ≤ d * (M + 1) := by nlinarith only [he, hd1, hdR]
  have hslarge : 16 * (d : ℝ) ^ 2 ≤ s := by nlinarith only [hslo, hMlargeR, hdR]
  have harch := plane_rank_archimedean_error hd hdM hr
  have hbasic : Real.log s - 4 * Real.log d - Real.log (1 + Real.log H / (d : ℝ) ^ 2) - K ≤
      5 + 2 * M / s * Real.log B - 2 * (((2 + M).choose M : ℝ) - s) / (s : ℝ) ^ 2 * Real.log L := calc
    _ ≤ (Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((2 + M).choose M) +
          s * M * Real.log B - (((2 + M).choose M : ℝ) - s) * Real.log L) / ((s : ℝ) ^ 2 / 2) :=
        (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hcomparison)
    _ ≤ (5 * (s : ℝ) ^ 2 / 2 + s * M * Real.log B -
          (((2 + M).choose M : ℝ) - s) * Real.log L) / ((s : ℝ) ^ 2 / 2) := by gcongr
    _ = _ := by field_simp
  have hbox : 2 * (M : ℝ) / s * Real.log B ≤ 5 / 8 * (Real.log H / (d : ℝ) ^ 2) := by
    have h1 : 2 * (M : ℝ) / s ≤ (5 / 2 : ℝ) / d := (div_le_iff₀ hsR).mpr (by field_simp; nlinarith only [he, hd1, hMlargeR])
    have h2 : (5 / 2 : ℝ) / d * Real.log B ≤ 5 / 8 * (Real.log H / (d : ℝ) ^ 2) := by
      field_simp; nlinarith only [hheight, hdR]
    exact (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hB)).trans h2
  have hcoef : 7 / 8 * (Real.log H / (d : ℝ) ^ 2) - 7 / 8 * T ≤
      2 * (((2 + M).choose M : ℝ) - s) / (s : ℝ) ^ 2 * Real.log L := by
    have hdim : 2 * ((2 + M).choose M : ℝ) = ((M : ℝ) + 2) * (M + 1) := by exact_mod_cast ternary_homogeneous_dimension M
    have hsq : (s : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 * ((2 + M).choose M) := by
      nlinarith only [pow_le_pow_left₀ hsR.le hshi 2, hdim, mul_nonneg (sq_nonneg (d : ℝ)) (show 0 ≤ (M : ℝ) + 1 by positivity)]
    have hrat : 1 / (d : ℝ) ^ 2 - 2 / s ≤ 2 * (((2 + M).choose M : ℝ) - s) / (s : ℝ) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by field_simp; nlinarith only [hsq, hsR])
    have hrem : 2 / (s : ℝ) ≤ (1 / 8 : ℝ) / (d : ℝ) ^ 2 :=
      (div_le_iff₀ hsR).mpr (by field_simp; nlinarith only [hslarge])
    have hcr : (7 / 8 : ℝ) / (d : ℝ) ^ 2 ≤ 2 * (((2 + M).choose M : ℝ) - s) / (s : ℝ) ^ 2 := by
      have hid : (7 / 8 : ℝ) / (d : ℝ) ^ 2 = 1 / (d : ℝ) ^ 2 - (1 / 8 : ℝ) / (d : ℝ) ^ 2 := by ring
      linarith only [hrat, hrem, hid]
    have h2 : 7 / 8 * (Real.log H / (d : ℝ) ^ 2) - 7 / 8 * T ≤ (7 / 8 : ℝ) / (d : ℝ) ^ 2 * Real.log L := by
      field_simp; nlinarith only [hposition]
    exact h2.trans (mul_le_mul_of_nonneg_right hcr (Real.log_nonneg hL))
  have hlogs : Real.log d + Real.log M - Real.log 2 ≤ Real.log s := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < d * M / 2) (show (d : ℝ) * M / 2 ≤ s by linarith only [hslo])
    rwa [Real.log_div (by positivity) (by norm_num), Real.log_mul hdR.ne' hMR.ne'] at h
  have hlogA := Real.log_one_add_sub_div_four_le (by have := Real.log_nonneg hH; positivity : 0 ≤ Real.log H / (d : ℝ) ^ 2)
  linarith only [hbasic, hbox, hcoef, hlogs, hlogA, hT]

lemma plane_large_degree_bound_of_log_bound {d M : ℕ} {T K : ℝ}
    (hd : 0 < d) (hM : 0 < M)
    (hlog : Real.log M ≤ K + 6 + Real.log 2 + Real.log 4 + T + 3 * Real.log d) :
    (M : ℝ) ≤ 8 * Real.exp (K + 6 + T) * (d : ℝ) ^ 3 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine Real.natCast_le_of_log_le_log hM (by positivity) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow,
    show Real.log 8 = Real.log 2 + Real.log 4 by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
  convert hlog using 1; push_cast; ring

end
end CCDN

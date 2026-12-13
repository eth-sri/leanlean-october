/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.Algebra.HomogeneousRankDichotomy
import CCDN.ForMathlib.Log

@[expose] public section
namespace CCDN
noncomputable section
open Real

lemma plane_rank_ge_degree_parameter {s d M : ℕ} (hd : 0 < d) (hdM : d ≤ M)
    (hr : 2 * s + d ^ 2 = d * (2 * M + 3)) : M ≤ s := by
  have := Nat.mul_le_mul_left (d - 1) hdM; have := Nat.sub_add_cancel hd; nlinarith

lemma plane_rank_archimedean_error {s d M : ℕ} (hd : 0 < d) (hdM : d ≤ M)
    (hr : 2 * s + d ^ 2 = d * (2 * M + 3)) :
    Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((2 + M).choose M) ≤
      5 * (s : ℝ) ^ 2 / 2 := by
  have hMs := plane_rank_ge_degree_parameter hd hdM hr
  have hsR : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hd hdM) hMs
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hMsR : (M : ℝ) ≤ s := by exact_mod_cast hMs
  have hl := (Real.log_le_sub_one_of_pos hsR).trans (by linarith : (s : ℝ) - 1 ≤ s)
  have hf : Real.log (s.factorial : ℝ) ≤ (s : ℝ) * Real.log s := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow s : (s.factorial : ℝ) ≤ (s : ℝ) ^ s)
  have hdim : 2 * ((2 + M).choose M : ℝ) = ((M : ℝ) + 2) * (M + 1) := by exact_mod_cast ternary_homogeneous_dimension M
  have hlog : Real.log ((2 + M).choose M) ≤ 4 * s := by
    have h := Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : M ≤ 2 + M)) (by nlinarith : ((2 + M).choose M : ℝ) ≤ ((M : ℝ) + 2) ^ 2)
    rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
    nlinarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M + 2)]
  nlinarith [mul_le_mul_of_nonneg_left hl hsR.le, mul_le_mul_of_nonneg_left hlog hsR.le]

theorem plane_auxiliary_log_degree_bound {s d M : ℕ} {B L A K : ℝ}
    (hd : 0 < d) (hdM : d ≤ M) (hr : 2 * s + d ^ 2 = d * (2 * M + 3))
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hML : Real.log B ≤ M)
    (hheight : Real.log L ≤ 4 * d * Real.log B)
    (hcomparison : (s : ℝ) ^ 2 / 2 * (Real.log s - 4 * Real.log d - Real.log A - K) ≤
      Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((2 + M).choose M) +
        s * M * Real.log B - (((2 + M).choose M : ℝ) - s) * Real.log L) :
    Real.log M ≤ K + 23 + Real.log 2 + 3 * Real.log d + Real.log A +
      2 / d * Real.log B - Real.log L / (d : ℝ) ^ 2 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hMR : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le hd hdM
  have hdMR : (d : ℝ) ≤ M := by exact_mod_cast hdM
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsR : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hd hdM) (plane_rank_ge_degree_parameter hd hdM hr)
  have he : 2 * (s : ℝ) + (d : ℝ) ^ 2 = d * (2 * M + 3) := by exact_mod_cast hr
  have hslo : (d : ℝ) * M ≤ 2 * s := by nlinarith only [he, hdMR, hd1]
  have hshi : (s : ℝ) ≤ d * (M + 1) := by nlinarith only [he, hd1, sq_nonneg ((d : ℝ) - 1)]
  have hdim : 2 * ((2 + M).choose M : ℝ) = ((M : ℝ) + 2) * (M + 1) := by exact_mod_cast ternary_homogeneous_dimension M
  have hsq : (s : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 * ((2 + M).choose M) := by
    nlinarith only [pow_le_pow_left₀ hsR.le hshi 2, hdim, mul_nonneg (sq_nonneg (d : ℝ)) (show 0 ≤ (M : ℝ) + 1 by positivity)]
  have harch := plane_rank_archimedean_error hd hdM hr
  have hbasic : Real.log s - 4 * Real.log d - Real.log A - K ≤
      5 + 2 * M / s * Real.log B - 2 * (((2 + M).choose M : ℝ) - s) / (s : ℝ) ^ 2 * Real.log L := calc
    _ ≤ (Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((2 + M).choose M) +
          s * M * Real.log B - (((2 + M).choose M : ℝ) - s) * Real.log L) / ((s : ℝ) ^ 2 / 2) :=
        (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hcomparison)
    _ ≤ (5 * (s : ℝ) ^ 2 / 2 + s * M * Real.log B - (((2 + M).choose M : ℝ) - s) * Real.log L) / ((s : ℝ) ^ 2 / 2) := by gcongr
    _ = _ := by field_simp
  have hbox : 2 * (M : ℝ) / s * Real.log B ≤ 2 / d * Real.log B + 2 := by
    have hrat : 2 * (M : ℝ) / s ≤ 2 / d + 2 / M := (div_le_iff₀ hsR).mpr (by field_simp; nlinarith only [he, hdMR, hd1])
    have hrem : 2 / (M : ℝ) * Real.log B ≤ 2 := by rw [div_mul_eq_mul_div]; exact (div_le_iff₀ hMR).mpr (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hrat (Real.log_nonneg hB), hrem]
  have hcoef : Real.log L / (d : ℝ) ^ 2 - 16 ≤ 2 * (((2 + M).choose M : ℝ) - s) / (s : ℝ) ^ 2 * Real.log L := by
    have hrat : 1 / (d : ℝ) ^ 2 - 2 / s ≤ 2 * (((2 + M).choose M : ℝ) - s) / (s : ℝ) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by field_simp; nlinarith only [hsq, hsR])
    have hrem : 2 / (s : ℝ) * Real.log L ≤ 16 := by
      rw [div_mul_eq_mul_div]; exact (div_le_iff₀ hsR).mpr (by nlinarith only [hheight, hslo, mul_le_mul_of_nonneg_left hML hdR.le])
    have hh := mul_le_mul_of_nonneg_right hrat (Real.log_nonneg hL)
    simp only [sub_mul, one_div, inv_mul_eq_div] at hh; linarith only [hh, hrem]
  have hlogs : Real.log d + Real.log M - Real.log 2 ≤ Real.log s := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < d * M / 2) (show (d : ℝ) * M / 2 ≤ s by linarith only [hslo])
    rwa [Real.log_div (by positivity) (by norm_num), Real.log_mul hdR.ne' hMR.ne'] at h
  linarith only [hbasic, hbox, hcoef, hlogs]

lemma plane_degree_bound_of_log_bound {d M : ℕ} {B L A K : ℝ}
    (hd : 0 < d) (hM : 0 < M) (hB : 0 < B) (hL : 0 < L) (hA : 0 < A)
    (hlog : Real.log M ≤ K + 23 + Real.log 2 + 3 * Real.log d + Real.log A +
      2 / d * Real.log B - Real.log L / (d : ℝ) ^ 2) :
    (M : ℝ) ≤ 2 * Real.exp (K + 23) * (d : ℝ) ^ 3 * A * B ^ (2 / (d : ℝ)) / L ^ (1 / (d : ℝ) ^ 2) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine Real.natCast_le_of_log_le_log hM (by positivity) ?_
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hA.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_rpow hB, Real.log_rpow hL]
  convert hlog using 1; push_cast; ring

end
end CCDN

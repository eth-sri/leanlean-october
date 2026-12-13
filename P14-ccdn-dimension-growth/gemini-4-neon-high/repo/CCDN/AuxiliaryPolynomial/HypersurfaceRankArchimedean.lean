/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.AuxiliaryPolynomial.HypersurfaceRankProfile

@[expose] public section
namespace CCDN
noncomputable section

lemma hypersurface_rank_ge_degree_parameter {r d M s : ℕ}
    (hrpos : 0 < r) (hd : 0 < d) (hdM : d ≤ M)
    (hr : s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M) : M ≤ s := by
  have hc : M - d + 1 ≤ (r + (M - d)).choose r := calc
    _ = (M - d + 1).choose (M - d) := (Nat.choose_succ_self_right _).symm
    _ ≤ (r + (M - d)).choose (M - d) := Nat.choose_le_choose _ (by omega)
    _ = _ := Nat.choose_symm_add.symm
  have hl := (Nat.mul_le_mul_left d hc).trans (hypersurface_rank_binomial_bounds hdM hr).1
  nlinarith [Nat.mul_le_mul_right (M - d) hd, Nat.sub_add_cancel hdM]

lemma log_le_dimension_root {r : ℕ} (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    Real.log s ≤ (r : ℝ) * s ^ (1 / (r : ℝ)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hh := Real.log_le_self (Real.rpow_nonneg hs.le (1 / (r : ℝ)))
  rw [Real.log_rpow hs] at hh
  have hm := mul_le_mul_of_nonneg_left hh hr0.le
  rwa [show (r : ℝ) * ((1 / (r : ℝ)) * Real.log s) = Real.log s by field_simp] at hm

def hypersurfaceArchimedeanError (r : ℕ) : ℝ := ((r + 2 : ℝ) * r + (r + 1 : ℝ)) / 2

theorem hypersurface_rank_archimedean_error {r d M s : ℕ}
    (hrpos : 0 < r) (hd : 0 < d) (hdM : d ≤ M)
    (hr : s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M) :
    Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((r + 1 + M).choose M : ℝ) ≤
      hypersurfaceArchimedeanError r * (s : ℝ) ^ (1 + 1 / (r : ℝ)) := by
  have hMs := hypersurface_rank_ge_degree_parameter hrpos hd hdM hr
  have hs : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le hd hdM) hMs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hMsR : (M : ℝ) ≤ s := by exact_mod_cast hMs
  have hf : Real.log (s.factorial : ℝ) ≤ (s : ℝ) * Real.log s := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.factorial_le_pow s : (s.factorial : ℝ) ≤ (s : ℝ) ^ s)
  have hdim_le : ((r + 1 + M).choose M : ℝ) ≤ (2 * (s : ℝ)) ^ (r + 1) := by
    have h1 : (r + 1 + M).choose M ≤ (M + 1) ^ (r + 1) := by
      rw [← Nat.choose_symm_add (a := r + 1) (b := M), Nat.add_comm (r + 1) M]
      exact Nat.choose_add_le_add_one_pow M (r + 1)
    exact (by exact_mod_cast h1 : ((r + 1 + M).choose M : ℝ) ≤ ((M : ℝ) + 1) ^ (r + 1)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hlog : Real.log ((r + 1 + M).choose M : ℝ) ≤ (r + 1 : ℝ) * (Real.log 2 + Real.log s) := by
    have hh := Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : M ≤ r + 1 + M)) hdim_le
    rw [Real.log_pow, Real.log_mul (by norm_num) hs0.ne'] at hh
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hlroot := log_le_dimension_root hrpos hs0
  have hl2 : Real.log 2 ≤ (s : ℝ) ^ (1 / (r : ℝ)) :=
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)] : Real.log 2 ≤ 1).trans
      (Real.one_le_rpow hs1 (by positivity))
  have hdim : Real.log ((r + 1 + M).choose M : ℝ) ≤ (r + 1 : ℝ) * ((r + 1 : ℝ) * (s : ℝ) ^ (1 / (r : ℝ))) := by
    nlinarith only [hlog, mul_le_mul_of_nonneg_left (add_le_add hl2 hlroot) (show 0 ≤ (r + 1 : ℝ) by positivity)]
  rw [Real.rpow_add hs0, Real.rpow_one]
  unfold hypersurfaceArchimedeanError
  nlinarith only [hf, mul_le_mul_of_nonneg_left hlroot hs0.le,
    mul_le_mul_of_nonneg_left hdim (show 0 ≤ (s : ℝ) / 2 by positivity)]

end
end CCDN

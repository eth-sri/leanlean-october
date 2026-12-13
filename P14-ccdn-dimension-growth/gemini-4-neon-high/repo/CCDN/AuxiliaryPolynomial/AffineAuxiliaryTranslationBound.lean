/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.PrimeScaledAffineMinimum
import CCDN.AuxiliaryPolynomial.HypersurfacePositionHeight
import CCDN.ForMathlib.Log

@[expose] public section
namespace CCDN
noncomputable section

theorem affineMinimumAuxiliaryBound_translation {n d : ℕ} (hd : 0 < d)
    {A B L b : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hL : 1 ≤ L) (hb : 0 ≤ b) :
    affineMinimumAuxiliaryBound n d A (B + d) L b ≤
      (2 * Real.exp ((n : ℝ) + 2)) * affineMinimumAuxiliaryBound n d A B L b := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hLlog := Real.log_nonneg hL
  have hBlog := Real.log_nonneg hB
  have hBplog := Real.log_nonneg (show 1 ≤ B + d by linarith)
  have hlogd : Real.log ((d : ℝ) + 1) ≤ d := Real.log_add_one_le_self d.cast_nonneg
  have hlogBd : Real.log (B + d) ≤ Real.log B + Real.log ((d : ℝ) + 1) := by
    have := Real.log_le_log (by positivity : 0 < B + d) (show B + d ≤ B * ((d : ℝ) + 1) by nlinarith)
    rwa [Real.log_mul (by linarith) (by positivity)] at this
  have hmin : min (Real.log L + d * Real.log (B + d) + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) ≤
      2 * min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) := by
    have hnum : Real.log L + d * Real.log (B + d) + (d : ℝ) ^ 2 ≤
        2 * (Real.log L + d * Real.log B + (d : ℝ) ^ 2) := by
      nlinarith only [hLlog, hBlog, mul_le_mul_of_nonneg_left hlogBd hd0.le, mul_le_mul_of_nonneg_left hlogd hd0.le]
    rcases le_total (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans hnum
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (d : ℝ)])
  have hpow : (B + d) ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) ≤
      Real.exp ((n : ℝ) + 2) * B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) := by
    have hfac : ((d : ℝ) + 1) ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) ≤ Real.exp ((n : ℝ) + 2) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, ← div_eq_mul_one_div]
      refine (div_le_iff₀ (by positivity)).mpr ?_
      simpa only [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = n + 2 by ring] using
        log_nat_add_one_le_root (r := n + 1) (by omega) hd
    calc _ ≤ (((d : ℝ) + 1) * B) ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ = ((d : ℝ) + 1) ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) * B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) :=
          Real.mul_rpow (by positivity) (by linarith)
      _ ≤ _ := by gcongr
  have hlow : (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log (B + d) + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) ≤
      2 * Real.exp ((n : ℝ) + 2) * ((d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ))) := by
    have hd14 : (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * d ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) := by
      calc _ = (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) := by rw [← Real.rpow_add hd0]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    have h2 : (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log (B + d) + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) ≤
        2 * ((d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ))) := by
      have hdlow : 0 ≤ (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) := by positivity
      nlinarith only [hd14, hBlog, hdlow, mul_le_mul_of_nonneg_left hlogBd hdlow, mul_le_mul_of_nonneg_left hlogd hdlow]
    have hE : 1 ≤ Real.exp ((n : ℝ) + 2) := Real.one_le_exp (by positivity)
    exact h2.trans (by
      have : 0 ≤ (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) := by positivity
      nlinarith only [hE, this])
  have hK : 0 ≤ max (affineHeightTransferConstant n) (Real.exp 1) * A :=
    mul_nonneg ((Real.exp_pos 1).le.trans (le_max_right _ _)) hA
  have hmain := mul_le_mul_of_nonneg_left
    (mul_le_mul hmin hpow (by positivity) (by positivity))
    (show 0 ≤ max (affineHeightTransferConstant n) (Real.exp 1) * A * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) /
      L ^ (1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))) by positivity)
  have hsum : max (affineHeightTransferConstant n) (Real.exp 1) * A * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) *
      min (Real.log L + d * Real.log (B + d) + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) *
      (B + d) ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) /
        L ^ (1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))) +
      (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log (B + d) + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) ≤
      2 * Real.exp ((n : ℝ) + 2) *
        (max (affineHeightTransferConstant n) (Real.exp 1) * A * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) *
          min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) *
          B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) /
            L ^ (1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))) +
          (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ))) := by
    convert add_le_add hmain hlow using 1 <;> ring
  unfold affineMinimumAuxiliaryBound
  convert mul_le_mul_of_nonneg_left hsum (hypersurfaceAbsoluteAuxiliaryConstant_pos n).le using 1; ring

end
end CCDN

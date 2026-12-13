/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.IntegerPlaneHeight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CCDN.ForMathlib.Log

/-! Logarithmic height bounds for bounded-parameter plane sections. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma integerPlaneHeight_one_le (m d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 1 ≤ H) :
    1 ≤ integerPlaneHeight m d H (2 * (d : ℝ) ^ 3) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 1 ≤ 2 * (d : ℝ) ^ 3 := by nlinarith [one_le_pow₀ hdR (n := 3)]
  unfold integerPlaneHeight
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hH)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA (by linarith))))

def hypersurfaceHeightConstant (m : ℕ) : ℝ := 28 * (m + 12)

lemma hypersurfaceHeightConstant_one_le (m : ℕ) : 1 ≤ hypersurfaceHeightConstant m := by
  unfold hypersurfaceHeightConstant; linarith [Nat.cast_nonneg (α := ℝ) m]

lemma integerPlaneHeight_scaled_log_le (m d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 1 ≤ H) :
    Real.log (integerPlaneHeight m d H (2 * (d : ℝ) ^ 3)) +
        (27 * (d : ℝ) ^ 4) * (1 + Real.log (integerPlaneHeight m d H (2 * (d : ℝ) ^ 3)) / (d : ℝ) ^ 2) ≤
      (27 * (d : ℝ) ^ 4) * (hypersurfaceHeightConstant m * (1 + Real.log H / (d : ℝ) ^ 2)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hH0 : 0 < H := by linarith
  have hlog := Real.log_nonneg hH
  have hc : Real.log (integerPlaneHeight m d H (2 * (d : ℝ) ^ 3)) ≤ Real.log H + (m : ℝ) * d + 11 * (d : ℝ) ^ 2 := by
    have hl1 : Real.log ((d : ℝ) + 1) ≤ d := Real.log_add_one_le_self hd0.le
    have hl2 : Real.log (1 + 2 * (d : ℝ)) ≤ 2 * d := by rw [add_comm]; exact Real.log_add_one_le_self (by positivity)
    have hA : Real.log (2 * (d : ℝ) ^ 3 * (1 + 2 * d)) ≤ 7 * d := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num; linarith [Real.log_le_self hd0.le, Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
    unfold integerPlaneHeight
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hH0.ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    calc _ ≤ (2 * ((d : ℝ) + 1)) * d + ((m : ℝ) * d + Real.log H + d * (7 * d)) := by gcongr
      _ ≤ _ := by nlinarith
  have hd2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by nlinarith [sq_nonneg ((d : ℝ) ^ 2 - 1)]
  have hd3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) ^ 3 by positivity) (sub_nonneg.mpr hd1)]
  have hmul := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 + 27 * (d : ℝ) ^ 2 by positivity)
  have hm : (m : ℝ) * d ≤ m * (d : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg m)
  have hm3 : (m : ℝ) * (d : ℝ) ^ 3 ≤ m * (d : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hd3 (Nat.cast_nonneg m)
  have hlog2 : Real.log H ≤ (d : ℝ) ^ 2 * Real.log H := le_mul_of_one_le_left hlog (one_le_pow₀ hd1)
  have hconst : 28 ≤ hypersurfaceHeightConstant m := by unfold hypersurfaceHeightConstant; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show ∀ S : ℝ, S + 27 * (d : ℝ) ^ 4 * (1 + S / (d : ℝ) ^ 2) = (1 + 27 * (d : ℝ) ^ 2) * S + 27 * (d : ℝ) ^ 4 from
      fun S => by field_simp; ring,
    show 27 * (d : ℝ) ^ 4 * (hypersurfaceHeightConstant m * (1 + Real.log H / (d : ℝ) ^ 2)) =
      27 * hypersurfaceHeightConstant m * (d : ℝ) ^ 4 + 27 * hypersurfaceHeightConstant m * (d : ℝ) ^ 2 * Real.log H by field_simp]
  have hmid : (1 + 27 * (d : ℝ) ^ 2) * (Real.log H + (m : ℝ) * d + 11 * (d : ℝ) ^ 2) + 27 * (d : ℝ) ^ 4 ≤
      28 * (d : ℝ) ^ 2 * Real.log H + hypersurfaceHeightConstant m * (d : ℝ) ^ 4 := by
    unfold hypersurfaceHeightConstant; nlinarith
  have hlast : 28 * (d : ℝ) ^ 2 * Real.log H + hypersurfaceHeightConstant m * (d : ℝ) ^ 4 ≤
      27 * hypersurfaceHeightConstant m * (d : ℝ) ^ 4 + 27 * hypersurfaceHeightConstant m * (d : ℝ) ^ 2 * Real.log H := by
    nlinarith [mul_le_mul_of_nonneg_right hconst (mul_nonneg (sq_nonneg (d : ℝ)) hlog),
      mul_nonneg (show 0 ≤ hypersurfaceHeightConstant m by linarith) (show 0 ≤ (d : ℝ) ^ 4 by positivity)]
  linarith

end
end CCDN

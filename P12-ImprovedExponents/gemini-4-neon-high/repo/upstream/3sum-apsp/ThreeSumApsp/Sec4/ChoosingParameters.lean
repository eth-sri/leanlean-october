/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperStatements
public import ThreeSumApsp.Util.Basic
public import ThreeSumApsp.Util.Choose
public import ThreeSumApsp.Util.Log
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public section

namespace ThreeSumApsp

theorem entropy_eq_binEntropy : entropy = Real.binEntropy := funext fun _ => by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, entropy, Real.negMulLog, Real.negMulLog]; ring

theorem entropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ entropy x := by
  rw [entropy_eq_binEntropy]; exact Real.binEntropy_nonneg hx0 hx1

theorem log_four_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
theorem cast_D_eq (m : ℕ) : (D m : ℝ) = (4 : ℝ) ^ m := by simp [D]
theorem cast_D_pos (m : ℕ) : (0 : ℝ) < (D m : ℝ) := by rw [cast_D_eq]; positivity
theorem one_le_cast_D (m : ℕ) : (1 : ℝ) ≤ (D m : ℝ) := by rw [cast_D_eq]; exact one_le_pow₀ (by norm_num)
theorem log_cast_D (m : ℕ) : Real.log (D m : ℝ) = (m : ℝ) * Real.log 4 := by rw [cast_D_eq, Real.log_pow]
theorem cast_le_log_cast_D (m : ℕ) : (m : ℝ) ≤ Real.log (D m : ℝ) := by
  rw [log_cast_D]; exact le_mul_of_one_le_right (Nat.cast_nonneg m) Real.one_le_log_four

theorem cast_D_rpow (m : ℕ) (x : ℝ) : (D m : ℝ) ^ x = Real.exp (x * ((m : ℝ) * Real.log 4)) := by
  rw [Real.rpow_def_of_pos (cast_D_pos m), log_cast_D]; ring_nf

theorem rhoC_lt_one {c : ℝ} (hc : 10 < c) : rhoC c < 1 := (div_lt_one (by linarith)).2 (by linarith)

theorem qOf_nonneg (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) : 0 ≤ qOf θ :=
  div_nonneg (add_nonneg (entropy_nonneg hθ0.le (by linarith))
    (mul_nonneg hθ0.le (Real.log_nonneg (by norm_num)))) log_four_pos.le

theorem exp_entropy_eq_D_rpow_qOf (θ : ℝ) (m : ℕ) :
    Real.exp ((m : ℝ) * (entropy θ + θ * Real.log 9)) = (D m : ℝ) ^ qOf θ := by
  rw [cast_D_rpow]; congr 1; have := log_four_pos.ne'; unfold qOf; field_simp

end ThreeSumApsp

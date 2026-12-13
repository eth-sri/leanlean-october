/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Projection.DegreePreservingProjectionBox
public import CCDN.Statements
import CCDN.ForMathlib.Log

/-! Absorb the degree-dependent projection box factor into a dimension-only constant. -/

@[expose] public section
namespace CCDN
noncomputable section

def projectionLogConstant (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 + 3 * n

lemma projectionLogConstant_nonneg (n : ℕ) : 0 ≤ projectionLogConstant n := by
  unfold projectionLogConstant; positivity

lemma projectionBoxFactor_log_le (n : ℕ) {d : ℕ} (hd : 0 < d) :
    Real.log (projectionBoxFactor n d) ≤ projectionLogConstant n * d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hln := Real.log_add_one_le_self (Nat.cast_nonneg (α := ℝ) n)
  have hld := Real.log_add_one_le_self d.cast_nonneg
  unfold projectionBoxFactor projectionLogConstant
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (add_le_add hln hld) (show 0 ≤ 2 * (n : ℝ) by positivity)
  have hh₂ := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ 2 * (n : ℝ) ^ 2 + n by positivity)
  norm_num only [Nat.cast_ofNat]; nlinarith

theorem projection_curveBound_scale (n : ℕ) {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 1 ≤ B) :
    curveBound d (projectionBoxFactor n d * B) ≤
      (Real.exp (projectionLogConstant n) * (projectionLogConstant n + 1)) * curveBound d B := by
  let A := projectionBoxFactor n d; let C := projectionLogConstant n
  have hA := projectionBoxFactor_one_le n d; have hC := projectionLogConstant_nonneg n
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hlogB := Real.log_nonneg hB
  have hlog := projectionBoxFactor_log_le n hd
  have hpow : A ^ (1 / (d : ℝ)) ≤ Real.exp C := by
    rw [Real.rpow_def_of_pos hA0, Real.exp_le_exp, ← div_eq_mul_one_div]
    exact (div_le_iff₀ hd0).mpr hlog
  have hlog₂ : Real.log A + Real.log B + d ≤ (C + 1) * (Real.log B + d) := by nlinarith [mul_nonneg hC hlogB]
  unfold curveBound
  rw [Real.mul_rpow hA0.le hB0.le, Real.log_mul hA0.ne' hB0.ne']
  exact (show (d : ℝ) ^ 3 * (A ^ (1 / (d : ℝ)) * B ^ (1 / (d : ℝ))) * (Real.log A + Real.log B + d) ≤
    (d : ℝ) ^ 3 * (Real.exp C * B ^ (1 / (d : ℝ))) * ((C + 1) * (Real.log B + d)) by
      have : 0 ≤ Real.log A := Real.log_nonneg hA; gcongr).trans_eq (by ring)

end
end CCDN

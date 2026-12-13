/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.ClosedFormHeight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix Real

theorem closedForm_minor_log_height
    (d r : ℕ) (hd : 1 ≤ d) (hr : r ≤ 2 * d ^ 2)
    (f : ℤ[X][X]) (H : ℝ) (hH : 1 ≤ H)
    (hf : BivariateCoefficientBound f H) (houter : f.natDegree ≤ d)
    (hinner : ∀ i, (f.coeff i).natDegree ≤ d)
    (a : Fin r → ℕ × ℕ) (c : Fin r → ClosedFormColumns d)
    (hD : ((closedFormCoefficientMatrix d f).submatrix a c).det ≠ 0) :
    Real.log |((((closedFormCoefficientMatrix d f).submatrix a c).det : ℤ) : ℝ)| ≤
      (27 * (d : ℝ) ^ 4) * (1 + Real.log H / (d : ℝ) ^ 2) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr' : (r : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hr
  have hH0 : 0 < H := by linarith
  have hlog : 0 ≤ Real.log H := Real.log_nonneg hH
  have hl := Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hD))
    (closedForm_integer_minor_bound d r f H hH0.le hf houter hinner a c)
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (by positivity : (2 * (d : ℝ) * H) ≠ 0)),
    Real.log_pow, Real.log_mul (by positivity) hH0.ne', Real.log_mul (by norm_num) hd0.ne'] at hl
  have hfac : Real.log (r.factorial : ℝ) ≤ (r : ℝ) ^ 2 := by
    by_cases h : r = 0
    · simp [h]
    have hl' := Real.log_le_log (by positivity : (0 : ℝ) < r.factorial) (by exact_mod_cast Nat.factorial_le_pow r : (r.factorial : ℝ) ≤ (r : ℝ) ^ r)
    rw [Real.log_pow] at hl'
    exact hl'.trans (by nlinarith [Real.log_le_self hr0])
  have hterm : (r : ℝ) * (Real.log 2 + Real.log d + Real.log H) ≤ 2 * (d : ℝ) ^ 2 * (2 + d + Real.log H) :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2), Real.log_le_self hd0.le]) hr0).trans
      (mul_le_mul_of_nonneg_right hr' (by positivity))
  have hrsq : (r : ℝ) ^ 2 ≤ (2 * (d : ℝ) ^ 2) ^ 2 := by nlinarith
  have hd2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by nlinarith [sq_nonneg ((d : ℝ) ^ 2 - 1)]
  have hd3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by nlinarith [mul_nonneg (by positivity : 0 ≤ (d : ℝ) ^ 3) (sub_nonneg.mpr hd1)]
  rw [show (27 * (d : ℝ) ^ 4) * (1 + Real.log H / (d : ℝ) ^ 2) = 27 * (d : ℝ) ^ 4 + 27 * (d : ℝ) ^ 2 * Real.log H by field_simp]
  nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) hlog]

end
end CCDN

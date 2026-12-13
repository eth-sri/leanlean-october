/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CCDN.AuxiliaryPolynomial.RatioEstimates

@[expose] public section
namespace CCDN
noncomputable section

lemma auxiliary_large_height_bracket_bound {r d M X a k u b l h T : ℝ}
    (hr : 0 ≤ r) (hd : 1 ≤ d) (hM : 8 * d * (r + 1) ≤ M) (hX : 0 < X)
    (halow : X * (M - d) / ((r + 1) * M) ≤ a)
    (haup : a ≤ X * (M + r) / ((r + 1) * M))
    (hk : 0 ≤ k) (hklow : 1 / (d * (r + 1)) - 1 / M ≤ k)
    (hb : 0 ≤ b) (hl : 0 ≤ l) (hT : 0 ≤ T)
    (hheight : 2 * d * (r + 1) * b ≤ h) (hposition : h ≤ l + T * d * X)
    (hcomparison : a * u ≤ b - k * l) :
    u ≤ T - h / (8 * d * X) := by
  have hd0 : 0 < d := by linarith
  have hM2 : 2 * d ≤ M := by nlinarith [mul_nonneg hd0.le hr]
  have hM0 : 0 < M := by linarith
  obtain ⟨ha, hrecip⟩ := auxiliary_reciprocal_bound hr hd hM2 hX halow
  have hquot := auxiliary_kernel_quotient_bound hr hd hM0 hX ha hk haup hklow
  have hrecip' : 1 / a ≤ 5 * (r + 1) / (4 * X) := hrecip.trans (by
    field_simp; nlinarith [mul_nonneg hd0.le hr, mul_nonneg hr (sub_nonneg.mpr hM)])
  have hquot' : 3 / (4 * d * X) ≤ k / a := (by field_simp; nlinarith [mul_nonneg hd0.le hr] :
    3 / (4 * d * X) ≤ 1 / (d * X) - (2 * r + 1) / (X * M)).trans hquot
  have hu : u ≤ b / a - (k / a) * l := by
    convert (le_div_iff₀ ha).mpr (by nlinarith [hcomparison] : u * a ≤ b - k * l) using 1; ring
  have hb' : b / a ≤ (5 * (r + 1) / (4 * X)) * b := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using mul_le_mul_of_nonneg_right hrecip' hb
  have hl' := mul_le_mul_of_nonneg_right hquot' hl
  have hu' : u ≤ (10 * d * (r + 1) * b - 6 * l) / (8 * d * X) := by
    rw [show (10 * d * (r + 1) * b - 6 * l) / (8 * d * X) =
      (5 * (r + 1) / (4 * X)) * b - (3 / (4 * d * X)) * l by field_simp; ring]
    linarith
  have hden : 0 < 8 * d * X := by positivity
  have hmul := (le_div_iff₀ hden).mp hu'
  refine le_of_mul_le_mul_right ?_ hden
  rw [show (T - h / (8 * d * X)) * (8 * d * X) = T * (8 * d * X) - h by field_simp]
  nlinarith [mul_nonneg (mul_nonneg hT hd0.le) hX.le]

lemma log_one_add_le_linear_add_log {x c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c) :
    Real.log (1 + x) ≤ x / c + Real.log c := by
  have hc0 : 0 < c := by linarith
  have hh := Real.log_le_sub_one_of_pos (show 0 < (1 + x) / c by positivity)
  rw [Real.log_div (by positivity) hc0.ne', show (1 + x) / c = 1 / c + x / c by ring] at hh
  linarith [(div_le_one hc0).mpr hc]

end
end CCDN

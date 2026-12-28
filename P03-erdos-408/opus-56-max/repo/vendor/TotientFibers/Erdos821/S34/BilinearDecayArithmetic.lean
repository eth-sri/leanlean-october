module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public noncomputable section

namespace Erdos821.S34Core

variable (U V r : ℝ)

def bilinearDecay  :=
  1 / V + 1 / r + Real.log (2 * r) / U + r * Real.log (2 * r) / (U * V)

theorem bilinear_scale_sqrt_bound (H)
    (hU : 0 < U) (hV : 0 < V) (hr : 1 ≤ r) (hH : 0 ≤ H) :
    Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) ≤
      4 * H * Real.sqrt (bilinearDecay U V r) := by
  let F := U + (1 + V / r) * (U + r * Real.log (2 * r))
  have hlog : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  have hUV : 0 < U * V := mul_pos hU hV
  rw [show Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) * Real.sqrt F = 2 * H * Real.sqrt (F / (U * V)) by
      rw [← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity), show 2 * H / U * (2 * H / V) * F = (2 * H) ^ 2 * (F / (U * V)) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show F / (U * V) ≤ 4 * bilinearDecay U V r by
          rw [show F / (U * V) = 2 / V + 1 / r + Real.log (2 * r) / U + r * Real.log (2 * r) / (U * V) by grind, show 2 / V = 2 * (1 / V) by ring]
          unfold bilinearDecay
          have h1 : 0 ≤ 1 / r := by positivity
          have h3 : 0 ≤ r * Real.log (2 * r) / (U * V) := by positivity
          have h4 : 0 ≤ 1 / V := by positivity
          linarith [div_nonneg hlog hU.le])) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by norm_num)]; norm_num; ring

theorem bilinear_decay_minor_bound (Q S Y)
    (hU : 0 < U) (hV : 0 < V) (hr : 1 ≤ r) (hQ : 0 < Q) (hS : 0 < S)
    (hrQ : Q < r) (hrS : r ≤ U * V / S)
    (hlog : Real.log (2 * r) ≤ Y) :
    bilinearDecay U V r ≤ 1 / V + 1 / Q + Y / U + Y / S := by
  unfold bilinearDecay
  apply add_le_add
  · exact add_le_add (add_le_add (le_refl _) (one_div_le_one_div_of_le hQ hrQ.le))
      (div_le_div_of_nonneg_right hlog hU.le)
  · calc
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hrS hlog (Real.log_nonneg (by linarith)) (by positivity)) (mul_pos hU hV).le
      _ = _ := by field_simp

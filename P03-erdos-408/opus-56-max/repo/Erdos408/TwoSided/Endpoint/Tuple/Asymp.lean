module

public import Erdos408.Extraction.TypeII.Asymp

/-!
# Growth facts for the tuple part

The comparisons of scales used in S13–S18 of `blueprint/two_sided_correlation.md` §§6.3–6.6,
with `L = log x`, `T = log L` and the slot margin `x^ε = exp(c L / T²⁰)`:

* `eventually_mul_rpow_mul_exp_le_exp`: `D L^C exp(L^a) ≤ exp(L^b)` for `0 ≤ a < b`;
* `eventually_mul_exp_rpow_le_margin`: `D exp(L^a) ≤ x^ε` for `0 ≤ a < 1`;
* `eventually_mul_exp_div_le_margin`: `D exp(L/T²²) ≤ x^ε`.
-/

public section

namespace Erdos408.TwoSided.TupleHigh

open Filter

/-- Eventually `D L^C exp(L^a) ≤ exp(L^b)`, for `0 ≤ a < b`. -/
theorem eventually_mul_rpow_mul_exp_le_exp {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (C D : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      D * Real.log x ^ C * Real.exp (Real.log x ^ a) ≤ Real.exp (Real.log x ^ b) := by
  have hb := lt_of_le_of_lt ha hab
  filter_upwards [Real.tendsto_log_atTop.eventually
      (TypeII.eventually_mul_log_rpow_le (4 * C) 1 _ hb),
    ((tendsto_rpow_atTop (sub_pos.2 hab)).comp Real.tendsto_log_atTop).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop hb).comp Real.tendsto_log_atTop).eventually_ge_atTop
      (4 * |Real.log D|),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x h₁ h₂ h₃ hL
  simp only [Function.comp_apply, Real.rpow_one] at h₁ h₂ h₃
  set L := Real.log x
  rcases le_or_gt D 0 with hD | hD
  · have : D * L ^ C * Real.exp (L ^ a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hD (by positivity))
        (by positivity)
    linarith [Real.exp_pos (L ^ b)]
  -- `log D + C log L + L^a ≤ L^b`
  have hLa : L ^ a ≤ L ^ b / 2 := by
    have : L ^ b = L ^ a * L ^ (b - a) := by rw [← Real.rpow_add hL]; ring_nf
    have : 0 ≤ L ^ a := by positivity
    nlinarith
  have hlogD : Real.log D ≤ L ^ b / 4 := by
    grind
  calc _
      = Real.exp (Real.log D + C * Real.log L + L ^ a) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hD, Real.rpow_def_of_pos hL]
        ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- Eventually `D exp(L^a) ≤ exp(c L / T²⁰)`, for `0 ≤ a < 1` and `c > 0`. -/
theorem eventually_mul_exp_rpow_le_margin {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) {c }
    (hc : 0 < c) (D) :
    ∀ᶠ x : ℝ in atTop,
      D * Real.exp (Real.log x ^ a) ≤
        Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (TypeII.eventually_mul_log_rpow_le
      ((|Real.log D| + 1) / c) 20 _ (sub_pos.2 ha₁)),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with x h₁ hL
  have hL1 : 1 ≤ Real.log x := le_trans (Real.one_le_exp (by norm_num)) hL
  have hL0 : 0 < Real.log x := by linarith
  set L := Real.log x
  have hT1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    gcongr
  rcases le_or_gt D 0 with hD | hD
  · have : D * Real.exp (L ^ a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD (by positivity)
    linarith [Real.exp_pos (c * L / Real.log L ^ 20)]
  have hLa : 1 ≤ L ^ a := Real.one_le_rpow hL1 ha
  -- `T²⁰ (|log D| + 1) L^a ≤ c L`
  have h₂ : (|Real.log D| + 1) * Real.log L ^ 20 ≤ c * L ^ (1 - a) := by
    calc _
        = _ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (show (|Real.log D| + 1) / c * Real.log L ^ 20 ≤ L ^ (1 - a) by
          rw [← Real.rpow_natCast]
          exact_mod_cast h₁) hc.le
  have hLL : L ^ (1 - a) * L ^ a = L := by rw [← Real.rpow_add hL0]; simp
  calc _ = Real.exp (Real.log D + L ^ a) := by
        rw [Real.exp_add, Real.exp_log hD]
    _ ≤ _ := Real.exp_le_exp.2 (by
        rw [le_div_iff₀ (by positivity)]
        have hlD : Real.log D ≤ |Real.log D| := le_abs_self _
        have : (Real.log D + L ^ a) * Real.log L ^ 20 ≤
            (|Real.log D| + 1) * L ^ a * Real.log L ^ 20 := by
          gcongr
          nlinarith [mul_nonneg (abs_nonneg (Real.log D)) (sub_nonneg.2 hLa)]
        nlinarith)

/-- Eventually `D exp(L / T²²) ≤ exp(c L / T²⁰)`, for `c > 0`. -/
theorem eventually_mul_exp_div_le_margin {c } (hc : 0 < c) (D) :
    ∀ᶠ x : ℝ in atTop,
      D * Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤
        Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (TypeII.eventually_mul_log_rpow_le
      |Real.log D| 22 _ one_pos),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (Real.sqrt (2 / c) + 1),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x h₁ hT hL0
  simp only [Function.comp_apply, Real.rpow_one] at h₁ hT
  set L := Real.log x
  set T := Real.log L
  have hT1 : 1 ≤ T := le_trans (by linarith [Real.sqrt_nonneg (2 / c)]) hT
  rcases le_or_gt D 0 with hD | hD
  · have : D * Real.exp (L / T ^ 22) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD (by positivity)
    linarith [Real.exp_pos (c * L / T ^ 20)]
  -- `c T² ≥ 2`
  have hcT : 2 ≤ c * T ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (2 / c) ≤ T by linarith) 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ hc] at h
    linarith
  calc _ = _ := by
        rw [Real.exp_add, Real.exp_log hD]
    _ ≤ _ := Real.exp_le_exp.2 (show Real.log D + L / T ^ 22 ≤ c * L / T ^ 20 by
        have e₂ : c * L / T ^ 20 = c * T ^ 2 * (L / T ^ 22) := by
          field_simp
        have hpos : 0 ≤ L / T ^ 22 := by positivity
        have hD' : Real.log D ≤ L / T ^ 22 := by
          rw [le_div_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (by
              rw [← Real.rpow_natCast]
              exact_mod_cast h₁)
        nlinarith)

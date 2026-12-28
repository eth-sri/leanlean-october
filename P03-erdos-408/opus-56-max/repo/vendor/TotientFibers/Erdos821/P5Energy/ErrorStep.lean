module

public import Erdos821.P5Energy.Schur

/-! Replacing the additive kernel `K((n-v)/H)` by the dilation kernel `K(v log(n/v)/H)`
on the range `Y/2 ≤ v ≤ 5Y/2`: support, Lipschitz error, counting and integration. -/

@[expose] public noncomputable section

open MeasureTheory

namespace Erdos821.P5Energy

open Blueprint.Analytic

theorem kernelRadius_lt : 1 / (8 * Real.pi) < 1 / 4 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]

theorem localKernel_eq_zero_of_far (x) (hx : 1 / 4 ≤ |x|) : localKernel x = 0 :=
  localKernel_eq_zero_of_radius x (kernelRadius_lt.le.trans hx)

theorem localKernel_continuous : Continuous localKernel := localKernel_contDiff.continuous

/-- Both kernels vanish when `|n - v| > H` on the working range. -/
theorem kernels_vanish_far {Y H n v } (hY : 0 < Y) (hH : 0 < H) (hHY : H ≤ Y / 10)
    (hv1 : Y / 2 ≤ v) (hn1 : Y ≤ n) (hn2 : n ≤ 2 * Y) (hfar : H < |n - v|) :
    localKernel ((n - v) / H) = 0 ∧ localKernel (v * Real.log (n / v) / H) = 0 := by
  have hv : 0 < v := by linarith
  have hn : 0 < n := by linarith
  constructor
  · apply localKernel_eq_zero_of_far
    rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
    linarith
  · apply localKernel_eq_zero_of_far
    rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
    rcases lt_abs.mp hfar with h | h
    · have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn hv)
      rw [show 1 - (n / v)⁻¹ = (n - v) / n by field_simp] at hlog
      have h1 : v * ((n - v) / n) ≤ v * Real.log (n / v) := mul_le_mul_of_nonneg_left hlog hv.le
      have h2 : 1 / 4 * H ≤ v * ((n - v) / n) := by
        rw [mul_div_assoc', le_div_iff₀ hn]
        nlinarith
      grind
    · have h1 : v * Real.log (n / v) ≤ v * (n / v - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hn hv)) hv.le
      have h2 : v * (n / v - 1) = n - v := by field_simp
      grind

theorem kernel_diff_le {L } (hL : LipschitzWith L localKernel) {Y H n v }
    (hY : 0 < Y) (hH : 0 < H) (hHY : H ≤ Y / 10)
    (hv1 : Y / 2 ≤ v) (hn1 : Y ≤ n) (hn2 : n ≤ 2 * Y) :
    |localKernel ((n - v) / H) - localKernel (v * Real.log (n / v) / H)| ≤ L * (H / Y) := by
  by_cases hnear : |n - v| ≤ H
  · have harg := show |v * Real.log (n / v) - (n - v)| ≤ H ^ 2 / Y by
      have hv : 0 < v := (show 0 < v by linarith)
      have hnpos : 0 < n := hY.trans_le hn1
      have hH : 0 ≤ H := by grind
      let z : ℝ := (n - v) / v
      have h1pz : 1 + z = n / v := by
        grind
      have hmain : v * |Real.log (1 + z) - z| ≤ H ^ 2 / Y := by
        calc _ ≤ _ := mul_le_mul_of_nonneg_left (show |Real.log (1 + z) - z| ≤ z ^ 2 / (1 + z) by
            have hz : -1 < z := (by
                  have htmp : 0 < 1 + z := by rw [h1pz]; positivity
                  linarith)
            have hpos : 0 < 1 + z := by linarith
            have hup := Real.log_le_sub_one_of_pos hpos
            have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
            rw [Real.log_inv, show (1 + z)⁻¹ - 1 = -z / (1 + z) by
                field_simp
                ring] at hinv
            have hlo : z / (1 + z) ≤ Real.log (1 + z) := by
              grind
            have hl : -(z ^ 2 / (1 + z)) ≤ Real.log (1 + z) - z := by
              have heq : z / (1 + z) - z = -(z ^ 2 / (1 + z)) := by field_simp; ring
              linarith
            grind) hv.le
          _ = (n - v) ^ 2 / n := by grind
          _ ≤ _ := div_le_div_of_nonneg_right (show (n - v) ^ 2 ≤ H ^ 2 by
              rw [← sq_abs]
              gcongr) hnpos.le
          _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg H) hY hn1
      have hdiff : v * Real.log (n / v) - (n - v) = v * (Real.log (1 + z) - z) := by
        grind
      grind
    have hlip := hL.dist_le_mul ((n - v) / H) (v * Real.log (n / v) / H)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (by
        rw [← sub_div, abs_div, abs_of_pos hH, div_le_iff₀ hH, abs_sub_comm]
        grind) L.2)
  · obtain ⟨h1, h2⟩ := kernels_vanish_far hY hH hHY hv1 hn1 hn2 (lt_of_not_ge hnear)
    rw [h1, h2, sub_zero, abs_zero]
    positivity

section
variable (H : ℝ) (n : ℕ)

/-- Indicator of `|n - v| ≤ H`. -/
def chi : ℝ → ℝ := Set.indicator (Set.Icc (n - H) (n + H)) 1

section
variable (v : ℝ)

theorem chi_apply :
    chi H n v = if |(n : ℝ) - v| ≤ H then 1 else 0 := by
  unfold chi
  rw [Set.indicator_apply]
  have : v ∈ Set.Icc (n - H) (n + H) ↔ |n - v| ≤ H := by
    grind
  simp only [this, Pi.one_apply]

theorem chi_nonneg : 0 ≤ chi H n v := by
  rw [chi_apply]; positivity

theorem chi_sq : chi H n v ^ 2 = chi H n v := by
  rw [chi_apply]; simp

end

theorem integrable_chi : Integrable (chi H n) := by
  unfold chi
  exact (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc

end

theorem localLogConvolution_continuousOn (s) (a) (H) :
    ContinuousOn (localLogConvolution s a H) (Set.Ioi 0) := by
  unfold localLogConvolution
  apply continuousOn_finsetSum
  intro n hn
  unfold localLogConvolutionTerm
  apply ContinuousOn.mul continuousOn_const
  apply Complex.continuous_ofReal.comp_continuousOn
  apply localKernel_continuous.comp_continuousOn
  apply ContinuousOn.div_const
  apply ContinuousOn.mul continuousOn_id
  by_cases hn0 : (n : ℝ) = 0
  · simp only [hn0, zero_div]; exact continuousOn_const
  · apply ContinuousOn.log
    · exact continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx)
    grind

module

public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.Correlations.Tails.PinWickBound

public section

namespace DOZZ.Proofs

/-- A bounded exponential slope has an explicit parameter error envelope. -/
theorem exp_parameter_increment (b d : ℝ) {a t u : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ a) (htu : |t-u| ≤ 1) :
    |Real.exp (b*t+d) - Real.exp (b*u+d)| ≤
      a * Real.exp (a*(|t|+1)+|d|) * |t-u| := by
  have hδ : |b * (u-t)| ≤ a * |t-u| := by
    rw [abs_mul, abs_sub_comm u t]
    gcongr
  have ht : b*t+d ≤ a*|t|+|d| := by
    have hbt : b*t ≤ a*|t| := (le_abs_self _).trans (by
      rw [abs_mul]; gcongr)
    grind
  rw [show Real.exp _ - Real.exp _ =
      Real.exp (b*t+d) * (1-Real.exp (b*(u-t))) by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm 1]
  exact ((mul_le_mul (Real.exp_le_exp.mpr ht) (exp_sub_one_bound _)
(abs_nonneg _) (Real.exp_nonneg _)).trans (mul_le_mul_of_nonneg_left (mul_le_mul hδ (Real.exp_le_exp.mpr (hδ.trans (mul_le_of_le_one_right ha htu) : |b * (u-t)| ≤ a))
(Real.exp_nonneg _) (by positivity)) (Real.exp_nonneg _))).trans_eq (by
          rw [show a*(|t|+1)+|d| =  a*|t|+|d| +a by ring]
          simp only [Real.exp_add]
          ring)

end DOZZ.Proofs

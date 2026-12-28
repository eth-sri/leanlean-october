module

public import DOZZ.Correlations.Tails.OffCenterWickCopy
public import DOZZ.Correlations.Tails.RandomScalarLimit
public import DOZZ.Correlations.Symmetry.CorrelatedScalarLimit

@[expose] public noncomputable section

namespace DOZZ.Proofs

/-- A global exponential increment bound, valid without a smallness restriction. -/
theorem exp_sub_one_bound (t : ℝ) :
    |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_nonneg t)
    grind [Real.exp_neg, Real.exp_ne_zero]
  · have ht'  := lt_of_not_ge ht
    rw [abs_of_neg ht', abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht'.le))]
    have h := Real.add_one_le_exp t
    have he : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

/-- Size of the random coefficient multiplying the distance from the insertion center. -/
def pinCorrectionEnvelope (z : ℂ) (γ N Nbar : ℝ) : ℝ :=
  |γ| / (2 * Real.log ‖z‖) * |Nbar - N| + γ ^ 2

/-- The correction exponent has a uniform linear bound on the unit insertion disk. -/
theorem pin_correction_exponent_bound {z x : ℂ} (γ N Nbar : ℝ) (hz : 2 ≤ ‖z‖) (hx : ‖x‖ ≤ 1) :
    |γ * localPinCoefficient z x * (Nbar - N) -
      γ ^ 2 * (Real.log ‖z + x‖ - Real.log ‖z‖)| ≤
      pinCorrectionEnvelope z γ N Nbar * ‖x‖ := by
  have hc := local_pin_coefficient_bound hz hx
  have hp := offCenter_pin_potential_bound hz hx
  calc
    _ ≤ |γ| * |localPinCoefficient z x| * |Nbar - N| +
        γ ^ 2 * |Real.log ‖z + x‖ - Real.log ‖z‖| := (abs_sub _ _).trans_eq (by simp)
    _ ≤ |γ| * (‖x‖ / (2 * Real.log ‖z‖)) * |Nbar - N| + γ ^ 2 * ‖x‖ := by
      gcongr
    _ = _ := by unfold pinCorrectionEnvelope; ring

end DOZZ.Proofs

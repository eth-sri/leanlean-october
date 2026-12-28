module

public import Erdos821.P4Probe.Probability

public section

namespace Erdos821.P4Probe

lemma weighted_error_sum_bound {ι } [Fintype ι]
    (w a b : ι → ℝ) (unit error : ι → ℂ) (ε)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ i, ‖unit i‖ ≤ 1) (hε : 0 ≤ ε)
    (he : ∀ i, ‖error i‖ ≤ ε * Real.sqrt (a i) * Real.sqrt (b i)) :
    ‖∑ i, (w i : ℂ) * unit i * error i‖ ≤
      ε * Real.sqrt (∑ i, w i * a i) * Real.sqrt (∑ i, w i * b i) := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (he i) (mul_nonneg (hw i) (norm_nonneg _))
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu i) (hw i)) (by positivity)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (weighted_sqrt_cauchy w a b hw ha hb) hε
    _ = _ := (mul_assoc ..).symm

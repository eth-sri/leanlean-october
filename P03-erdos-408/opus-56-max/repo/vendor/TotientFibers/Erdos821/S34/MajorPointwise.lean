module

public import Erdos821.S34.ProbabilityPairing

public section

namespace Erdos821.S34Core

theorem product_reproduction_error (a b A B : ℂ) (ε)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hA : ‖A - a‖ ≤ ε) (hB : ‖B - b‖ ≤ ε) : ‖A * B - a * b‖ ≤ 3 * ε := by
  rw [show A * B - a * b = (A - a) * b + A * (B - b) by ring]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = ‖A - a‖ * ‖b‖ + ‖A‖ * ‖B - b‖ := by simp
    _ ≤ _ := add_le_add
      (mul_le_mul hA hb (norm_nonneg _) hε)
      (mul_le_mul (show ‖A‖ ≤ 1 + ε by
          have hn : ‖A‖ ≤ ‖A - a‖ + ‖a‖ := by
            simpa  using norm_add_le (A - a) a
          linarith) hB (norm_nonneg _) (by linarith))
    _ ≤ _ := by nlinarith

theorem finite_character_reproduction_error {γ : Type} [Fintype γ]
    (coeff a b A B : γ → ℂ) (ε) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : ∀ c, ‖a c‖ ≤ 1) (hb : ∀ c, ‖b c‖ ≤ 1)
    (hA : ∀ c, ‖A c - a c‖ ≤ ε) (hB : ∀ c, ‖B c - b c‖ ≤ ε) :
    ‖ ∑ c, coeff c * A c * B c - ∑ c, coeff c * a c * b c‖ ≤
      3 * ε * ∑ c, ‖coeff c‖ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      rw [show coeff c * A c * B c - coeff c * a c * b c = coeff c * (A c * B c - a c * b c) by ring, norm_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (product_reproduction_error _ _ _ _ ε hε hε1 (ha c) (hb c) (hA c) (hB c)) (norm_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

theorem kernel_multiplier_freeze {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (K : α → ℂ) (H : β → ℂ) (M phase : α → β → ℂ) (M₀)
    (E CA CB) (hE : 0 ≤ E) (hCA : 0 ≤ CA)
    (hK : ∑ x, w x * ‖K x‖ ≤ CA) (hH : ∑ y, v y * ‖H y‖ ≤ CB)
    (hphase : ∀ x y, ‖phase x y‖ ≤ 1)
    (hM : ∀ x y, K x ≠ 0 → H y ≠ 0 → ‖M x y - M₀‖ ≤ E) :
    ‖∑ x, ∑ y, (w x : ℂ) * v y * K x * H y *
        (M x y - M₀) * phase x y‖ ≤ E * CA * CB := by
  calc
    _ ≤ _ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ ∑ x, ∑ y, E * (w x * ‖K x‖) * (v y * ‖H y‖) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases hk : K x = 0
      · simp [hk]
      by_cases hh : H y = 0
      · simp [hh]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw x), abs_of_nonneg (hv y)]
      have hn : 0 ≤ w x * v y * ‖K x‖ * ‖H y‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw x) (hv y)) (norm_nonneg _)) (norm_nonneg _)
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left (hM x y hk hh) hn) (hphase x y) (norm_nonneg _) (mul_nonneg hn hE)]
    _ = _ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hK hE) hH
      (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) (norm_nonneg _)) (mul_nonneg hE hCA)

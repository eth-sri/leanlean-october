module

public import Erdos821.S34.FrameBridge

public section

open scoped Classical

namespace Erdos821.S34Core

noncomputable section

theorem frame_reproduction {α κ γ : Type} [Fintype α] [Fintype γ]
    [DecidableEq κ] (w) (c : α → κ) (χ)
    (ξ δ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hχ : ∀ a x, ‖χ a x‖ ≤ 1) (X) (b)
    (hret : ξ ≤ frameCellMass w c (c X))
    (hdiag : (∑ D, if c D = c X then
      (w D : ℂ) * star (χ b D) * χ b D else 0) = (frameCellMass w c (c X) : ℂ))
    (hgram : ∀ a : γ, a ≠ b →
      ‖∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0‖ ≤ δ) :
    ‖frameCellApply w c χ ξ (χ b) X - χ b X‖ ≤ (Fintype.card γ : ℝ) * δ / ξ := by
  let ν := frameCellMass w c (c X)
  let F := fun a => (ν : ℂ)⁻¹ * χ a X *
    ∑ D, if c D = c X then w D * star (χ a D) * χ b D else 0
  have hν := hξ.trans_le hret
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  rw [show frameCellApply w c χ ξ (χ b) X - χ b X = ∑ a ∈ Finset.univ.erase b, F a by
      rw [show frameCellApply w c χ ξ (χ b) X = ∑ a, (frameCellMass w c (c X) : ℂ)⁻¹ * χ a X * ∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0 by
          unfold frameCellApply
          calc
            _ = ∑ D, ∑ a, (frameCellMass w c (c X) : ℂ)⁻¹ * χ a X *
                if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0 := by
              apply Finset.sum_congr rfl
              intro D _
              by_cases hD : c D = c X
              · simp only [frameCellKernel, hD, hret, and_self, ite_true,
                  Finset.mul_sum, Finset.sum_mul]
                grind
              · simp [frameCellKernel, hD]
            _ = _ := by
              rw [Finset.sum_comm]
              simp only [Finset.mul_sum]]
      change ∑ a, F a - χ b X = _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), show F b = χ b X by grind, add_sub_cancel_right]]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.univ.erase b, δ / ξ := by
      apply Finset.sum_le_sum
      intro a ha
      have hab := (Finset.mem_erase.mp ha).1
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
      calc
        _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_left (hχ a X) (inv_nonneg.mpr hν.le)) (hgram a hab)
          (norm_nonneg _) (by positivity)
        _ ≤ ξ⁻¹ * δ := by
          rw [mul_one]
          gcongr
        _ = _ := by ring
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right (show (Finset.univ.erase b).card ≤ (Fintype.card γ : ℝ) by simp) (div_nonneg hδ hξ.le)
        _ = _ := by ring

module

public import Erdos821.P4Probe.FinitePairing

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

lemma finite_schur {β } [Fintype β] (mass) (K : β → β → ℂ) (C)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hrow : ∀ a, ∑ b, ‖K a b‖ ≤ C)
    (hcol : ∀ b, ∑ a, mass a * ‖K a b‖ ≤ C * mass b) :
    NormBound mass K C := by
  apply normBound_of_full_pair
  intro f g
  let w : β × β → ℝ := fun z => mass z.1 * ‖K z.1 z.2‖
  have hNG : 0 ≤ ∑ b, mass b * ‖g b‖ ^ 2 :=
    Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  calc
    _ ≤ _ := (show ‖∑ a, ∑ b, mass a * star (f a) * K a b * g b‖ ≤ ∑ z : β × β, w z * Real.sqrt (‖f z.1‖ ^ 2) * Real.sqrt (‖g z.2‖ ^ 2) by
            rw [Fintype.sum_prod_type]
            simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
            calc
              _ ≤ _ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
              _ = _ := by
                apply Finset.sum_congr rfl
                intro a _
                apply Finset.sum_congr rfl
                intro b _
                simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (hm a), w]
                ring).trans (weighted_sqrt_cauchy w (fun z => ‖f z.1‖ ^ 2) (fun z => ‖g z.2‖ ^ 2)
                      (fun z => mul_nonneg (hm z.1) (norm_nonneg _)) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _))
    _ ≤ _ :=
      mul_le_mul (Real.sqrt_le_sqrt (show ∑ z : β × β, w z * ‖f z.1‖ ^ 2 ≤ C * ∑ a, mass a * ‖f a‖ ^ 2 by
          rw [Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro a _
          calc
            _ =
                mass a * ‖f a‖ ^ 2 * ∑ b, ‖K a b‖ := by
              rw [Finset.mul_sum]
              grind
            _ ≤ mass a * ‖f a‖ ^ 2 * C :=
              mul_le_mul_of_nonneg_left (hrow a) (mul_nonneg (hm a) (sq_nonneg _))
            _ = _ := by ring)) (Real.sqrt_le_sqrt (show ∑ z : β × β, w z * ‖g z.2‖ ^ 2 ≤ C * ∑ b, mass b * ‖g b‖ ^ 2 by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          dsimp [w]
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro b _
          calc
            _ =
                _ := by rw [Finset.sum_mul]
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (hcol b) (sq_nonneg _)
            _ = _ := by ring)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hC]
      grind

module

public import Erdos821.S34.Probability

public section

namespace Erdos821.S34Core

theorem weighted_l1_le_l2 {α } [Fintype α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hprob : ∑ x, w x = 1) (f : α → ℂ) :
    ∑ x, w x * ‖f x‖ ≤ Real.sqrt (∑ x, w x * ‖f x‖ ^ 2) := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * ‖f x‖) (f := w) (g := fun x => w x * ‖f x‖ ^ 2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  rw [hprob, one_mul] at hc
  nlinarith [Real.sqrt_nonneg (∑ x, w x * ‖f x‖ ^ 2), Real.sq_sqrt (by nlinarith)]

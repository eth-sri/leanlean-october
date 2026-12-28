module

public import Erdos821.S34.Core
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

public section

namespace Erdos821.S34.Proofs

theorem norm_weighted_sum_sq {α } [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (f : α → ℂ) :
    ‖∑ x, (w x : ℂ) * f x‖ ^ 2 ≤ (∑ x, w x) * ∑ x, w x * ‖f x‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) (by
      calc
        _ ≤ _ := norm_sum_le _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x _
          simp [abs_of_nonneg (hw x)]) 2).trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun x => w x * ‖f x‖) (f := w) (g := fun x => w x * ‖f x‖ ^ 2)
        (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
        (fun x _ => le_of_eq (by ring)))

theorem finite_collapse_l2 {α β } [Fintype α] [DecidableEq β]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P : α → β) (f : α → ℂ)
    (s) (R) (hR : 0 ≤ R)
    (hρ : ∀ n ∈ s, (∑ x, if P x = n then w x else 0) ≤ R) :
    ∑ n ∈ s, ‖∑ x, if P x = n then (w x : ℂ) * f x else 0‖ ^ 2 ≤
      R * ∑ x, w x * ‖f x‖ ^ 2 := by
  have hcs (n : β) :
      ‖∑ x, if P x = n then w x * f x else 0‖ ^ 2 ≤
        (∑ x, if P x = n then w x else 0) *
          ∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0 := by
    simpa [apply_ite, ite_mul] using norm_weighted_sum_sq (fun x => if P x = n then w x else 0)
          (fun x => by grind) f
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      exact (hcs n).trans (mul_le_mul_of_nonneg_right (hρ n hn)
        (Finset.sum_nonneg (fun x _ => by
          split_ifs
          · exact mul_nonneg (hw x) (sq_nonneg _)
          · exact le_rfl)))
    _ = _ :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : P x ∈ s
        · simp [hx]
        · simp [hx, mul_nonneg (hw x) (sq_nonneg _)]) hR

variable (G : Core.PrimeGroups)

theorem mass_nonneg (g) : 0 ≤ Core.mass G g := Finset.sum_nonneg fun _ _ => by positivity

theorem tupleWeight_nonneg (k) (z) :
    0 ≤ Core.tupleWeight G k z := Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun j _ => by
        have h := mass_nonneg G g
        unfold Core.mu
        positivity

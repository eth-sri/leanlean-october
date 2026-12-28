module

public import Erdos821.S34.EventPairing

public section

open scoped Classical

attribute [local instance] Classical.propDecidable

namespace Erdos821.S34Core

noncomputable section

theorem finite_comparison_of_pointwise {α β : Type} [Fintype α] [Fintype β]
    (w) (v) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1)
    (EA : α → Prop) (EB : β → Prop) (raw comparison : α → β → ℂ)
    (E) (hE : 0 ≤ E) (hraw : ∀ x y, ‖raw x y‖ ≤ 1)
    (hzero : ∀ x y, EA x ∨ EB y → comparison x y = 0)
    (hpoint : ∀ x y, ¬ EA x → ¬ EB y → ‖raw x y - comparison x y‖ ≤ E)
    (f) (g) :
    ‖∑ x, ∑ y, (w x : ℂ) * v y * star (f y) * g x *
        (raw x y - comparison x y)‖ ≤
      (Real.sqrt ((∑ x, if EA x then w x else 0) + ∑ y, if EB y then v y else 0) + E) *
        weightedFrameNorm w g * weightedFrameNorm v f := by
  let R := fun x y => if EA x ∨ EB y then 0 else raw x y - comparison x y
  have hR (x : α) (y : β) : ‖R x y‖ ≤ E := by
    dsimp [R]
    split_ifs with he
    · simpa  using hE
    grind
  have hgood := show ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ ≤ E * Real.sqrt (∑ x, w x * ‖g x‖ ^ 2) * Real.sqrt (∑ y, v y * ‖f y‖ ^ 2) by
      calc
        _ ≤ _ := by
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
        _ ≤ ∑ x, ∑ y, E * (w x * ‖g x‖) * (v y * ‖f y‖) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hw x), abs_of_nonneg (hv y)]
          have h := mul_le_mul_of_nonneg_left (hR x y)
            (mul_nonneg (mul_nonneg (mul_nonneg (hw x) (hv y)) (norm_nonneg (f y))) (norm_nonneg (g x)))
          linarith
        _ = E * (∑ x, w x * ‖g x‖) * ∑ y, v y * ‖f y‖ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm
        _ ≤ _ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (weighted_l1_le_l2 w hw hwprob g) hE) (weighted_l1_le_l2 v hv hvprob f)
            (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) (norm_nonneg _)) (by positivity)
  change ‖∑ x, ∑ y, w x * v y * star (f y) * g x * R x y‖ ≤
    E * weightedFrameNorm w g * weightedFrameNorm v f at hgood
  rw [show ∑ x, ∑ y, w x * v y * star (f y) * g x * (raw x y - comparison x y) = (∑ x, ∑ y, if EA x ∨ EB y then w x * v y * star (f y) * g x * raw x y else 0) + ∑ x, ∑ y, w x * v y * star (f y) * g x * R x y by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_add_distrib]
      grind]
  linarith [(norm_add_le _ _).trans (add_le_add (independent_event_pairing w v hw hv hwprob hvprob EA EB f g raw hraw) hgood)]

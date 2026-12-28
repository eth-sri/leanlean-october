module

public import Erdos821.S2.EdgeTasks
public import Mathlib.Algebra.Order.Star.Real

/-! Contractions in the finite-support formulation of the clean norm. -/

public section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {α : Type*}

theorem normBound_mul_endpoints {mass } {K : α → α → ℂ}
    {C : ℝ} (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C) (hK : NormBound mass K C)
    (u v : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    NormBound mass (fun a b => u a * K a b * v b) C := by
  intro s t f g
  have h := hK s t (fun a => star (u a) * f a) (fun b => v b * g b)
  simp only [star_mul, star_star] at h
  rw [show ∑ a ∈ s, ∑ b ∈ t, mass a * (star (f a) * u a) * K a b * (v b * g b) = ∑ a ∈ s, ∑ b ∈ t, mass a * star (f a) * (u a * K a b * v b) * g b by ring] at h
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (hm a)
        apply pow_le_pow_left₀ (norm_nonneg _) _
        simpa  using
          mul_le_mul_of_nonneg_right (hu a) (norm_nonneg (f a)))) hC)
    (Real.sqrt_le_sqrt (by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ (hm b)
        apply pow_le_pow_left₀ (norm_nonneg _) _
        simpa  using
          mul_le_mul_of_nonneg_right (hv b) (norm_nonneg (g b)))) (Real.sqrt_nonneg _)
    (mul_nonneg hC (Real.sqrt_nonneg _)))

theorem normBound_iff_univ [Fintype α] (mass)
    (K) (C) : NormBound mass K C ↔
      ∀ f g : α → ℂ,
        ‖∑ a, ∑ b, mass a * star (f a) * K a b * g b‖ ≤
          C * Real.sqrt (∑ a, mass a * ‖f a‖ ^ 2) *
            Real.sqrt (∑ b, mass b * ‖g b‖ ^ 2) := by
  classical
  constructor
  · intro h f g
    exact h Finset.univ Finset.univ f g
  · intro h s t f g
    have hh := h (fun a => if a ∈ s then f a else 0)
      (fun b => if b ∈ t then g b else 0)
    simpa [apply_ite, ite_pow, mul_ite, ite_mul, Finset.sum_ite_mem] using hh

theorem sum_fibre_forms_bound {β } [Fintype α] [Fintype β]
    (mass) (K : β → α → α → ℂ) (C)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hK : ∀ j, NormBound mass (K j) C) (f g : β → α → ℂ) :
    ‖∑ j, ∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ ≤
      C * Real.sqrt (∑ j, ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ j, ∑ b, mass b * ‖g j b‖ ^ 2) := by
  have hf (j : β) : 0 ≤ ∑ a, mass a * ‖f j a‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _))
  have hg (j : β) : 0 ≤ ∑ b, mass b * ‖g j b‖ ^ 2 :=
    Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  calc
    _ ≤ _ :=
      norm_sum_le _ _
    _ ≤ ∑ j, C * Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact hK j Finset.univ Finset.univ (f j) (g j)
    _ = C * ∑ j, Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg) hC

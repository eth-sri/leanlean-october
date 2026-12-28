module

public import Erdos821.P3Clean.Sandwich

/-! Recover a conditioned bilinear form from an entrywise matrix factorization. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {α β : Type*}

section
variable [Fintype α] (B : β → α → ℂ)

def finiteLinearMap (f : α → ℂ) (y)  :=
  ∑ a, B y a * f a

theorem finiteLinearMap_form_entry (mass : β → ℝ) (H : β → β → ℂ)
    (f g) (y z) :
    (mass y : ℂ) * star (finiteLinearMap B f y) * H y z * finiteLinearMap B g z =
      ∑ a, ∑ b, star (f a) * ((mass y : ℂ) * star (B y a) * H y z * B z b) * g b := by
  simp only [finiteLinearMap, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  grind

end

variable {δ : Type*} [Fintype α] [Fintype β] [Fintype δ] (mass : α → ℝ) (targetMass : β → ℝ) (K : α → α → ℂ) (H : δ → β → β → ℂ) (B : δ → β → α → ℂ)

theorem matrixSandwich_form
    (hentry : ∀ a b, mass a * K a b =
      ∑ d, ∑ y, ∑ z, targetMass y * star (B d y a) * H d y z * B d z b)
    (f g) :
    ∑ a, ∑ b, mass a * star (f a) * K a b * g b =
      ∑ d, ∑ y, ∑ z, targetMass y *
        star (finiteLinearMap (B d) f y) * H d y z * finiteLinearMap (B d) g z := by
  have he (a b : α) : mass a * star (f a) * K a b * g b =
      ∑ d, ∑ y, ∑ z, star (f a) *
        (targetMass y * star (B d y a) * H d y z * B d z b) * g b := by
    calc
      _ = star (f a) * (mass a * K a b) * g b := by ring
      _ = _ := by rw [hentry]; simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [he, finiteLinearMap_form_entry]
  calc
    _ =
        ∑ a, ∑ d, ∑ y, ∑ z, ∑ b, star (f a) *
          (targetMass y * star (B d y a) * H d y z * B d z b) * g b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]

theorem normBound_matrixSandwich (C S)
    (hm : ∀ y, 0 ≤ targetMass y) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hH : ∀ d, NormBound targetMass (H d) C)
    (hB : ∀ f, ∑ d, ∑ y, targetMass y * ‖finiteLinearMap (B d) f y‖ ^ 2 ≤
      S * ∑ a, mass a * ‖f a‖ ^ 2)
    (hentry : ∀ a b, mass a * K a b =
      ∑ d, ∑ y, ∑ z, targetMass y * star (B d y a) * H d y z * B d z b) :
    NormBound mass K (C * S) := by
        apply (normBound_iff_univ _ _ _).mpr
        intro f g
        rw [matrixSandwich_form mass targetMass K H B hentry]
        have h := sum_fibre_forms_bound targetMass H C hm hC hH
          (fun d => (fun d => finiteLinearMap (B d)) d f) (fun d => (fun d => finiteLinearMap (B d)) d g)
        have hbound := h.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB f)) hC)
          (Real.sqrt_le_sqrt (hB g)) (Real.sqrt_nonneg _)
          (mul_nonneg hC (Real.sqrt_nonneg _)))
        rw [Real.sqrt_mul hS, Real.sqrt_mul hS] at hbound
        grind

module

public import OAI.NumberTheory.DirichletL.Mellin.CompactScale

@[expose] public noncomputable section

namespace OAI.ConcreteCompactWeight

noncomputable def positiveExtension (y)  :=
  1 + (y - 1) * Real.smoothTransition (2 * y - 1)

theorem positiveExtension_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) positiveExtension := by
  unfold positiveExtension
  fun_prop

variable (y : ℝ)

theorem positiveExtension_pos : 0 < positiveExtension y := by
  unfold positiveExtension
  by_cases hhalf : y ≤ 1 / 2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · by_cases hone : 1 ≤ y
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      linarith
    · nlinarith [Real.smoothTransition.le_one (2 * y - 1)]

theorem positiveExtension_eq (hy : 1 ≤ y) :
    positiveExtension y = y := by
  unfold positiveExtension
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

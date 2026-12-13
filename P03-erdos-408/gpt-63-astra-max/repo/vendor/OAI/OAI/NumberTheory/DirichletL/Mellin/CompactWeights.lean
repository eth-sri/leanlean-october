module

public import OAI.NumberTheory.DirichletL.Hecke.FiniteEulerFactors

@[expose] public noncomputable section

namespace OAI.ConcreteCompactWeight
open scoped Topology Classical LSeries.notation ArithmeticFunction.Moebius

noncomputable def positiveExtension (y : ℝ) : ℝ :=
  1 + (y - 1) * Real.smoothTransition (2 * y - 1)

theorem positiveExtension_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) positiveExtension := by
  unfold positiveExtension
  fun_prop

theorem positiveExtension_pos (y : ℝ) : 0 < positiveExtension y := by
  unfold positiveExtension
  by_cases hhalf : y ≤ 1 / 2
  · rw [Real.smoothTransition.zero_of_nonpos <| by linarith]
    norm_num
  · by_cases hone : 1 ≤ y
    · rw [Real.smoothTransition.one_of_one_le <| by linarith]
      linarith
    · have hle := Real.smoothTransition.le_one <| 2 * y - 1
      nlinarith

theorem positiveExtension_eq (y : ℝ) (hy : 1 ≤ y) :
    positiveExtension y = y := by
  unfold positiveExtension
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * y - 1)]
  ring

end OAI.ConcreteCompactWeight

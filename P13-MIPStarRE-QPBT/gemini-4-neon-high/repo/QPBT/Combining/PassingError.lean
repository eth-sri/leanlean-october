module

public import QPBT.Games.ErrorFunctions

@[expose] public section

namespace MIPStarRE.QPBT

noncomputable def directPassingErrorEnvelope (x y : ℝ) : ℝ := 3 * (Real.sqrt x + y)

theorem directPassingErrorEnvelope_pos (x y : ℝ) (hy : 0 < y) :
    0 < directPassingErrorEnvelope x y := by
  dsimp [directPassingErrorEnvelope]; nlinarith [Real.sqrt_nonneg x]

theorem seven_branch_capped_error_le_directPassingErrorEnvelope
    (Q L r : ℝ) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hr : 0 ≤ r) :
    min 1 ((Q + 16 * L + 4 * Real.sqrt (Q + 2 * L) + 5 * r) / 9) ≤
      directPassingErrorEnvelope (Q + L) r := by
  have hroot : Real.sqrt (Q + 2 * L) ≤ 2 * Real.sqrt (Q + L) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Q + L), Real.sq_sqrt (by linarith : 0 ≤ Q + 2 * L),
      Real.sqrt_nonneg (Q + L), Real.sqrt_nonneg (Q + 2 * L)]
  have hdiv : (Q + 16 * L + 4 * Real.sqrt (Q + 2 * L) + 5 * r) / 9 ≤
      2 * (Q + L) + Real.sqrt (Q + L) + r := by nlinarith [Real.sqrt_nonneg (Q + L)]
  refine (min_le_min_left 1 hdiv).trans ?_
  dsimp [directPassingErrorEnvelope]
  by_cases h1 : Q + L ≤ 1
  · have : Real.sqrt (Q + L) ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
    exact (min_le_right _ _).trans (by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Q + L), Real.sqrt_nonneg (Q + L)])
  · have : 1 ≤ Real.sqrt (Q + L) := by simpa using Real.sqrt_le_sqrt (le_of_not_ge h1)
    exact (min_le_left _ _).trans (by nlinarith)

end MIPStarRE.QPBT

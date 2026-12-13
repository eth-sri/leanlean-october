module
public import AdjacentWindow

@[expose] public section

set_option autoImplicit false
namespace Montgomery.RationalMoment

/-- All endpoints and length-window budgets for the second two-term branch. -/
theorem adjacent_window_second (s : ℝ) (hl : (5/7:ℝ) ≤ s) (hr : s ≤ (113/153:ℝ)) :
    AdjacentWindow s (4/(9*s-1)) (12*(1-s)/(9*s-1)) ((21*s-13)/((9*s-1)*(2*s-1))) := by
  set D : ℝ := 9*s - 1
  set E : ℝ := 2*s - 1
  have hD : 0 < D := by linarith
  have hE : 0 < E := by linarith
  have hprod : 0 ≤ (s - 5/7) * (113/153 - s) := mul_nonneg (by linarith) (by linarith)
  constructor
  all_goals field_simp; try dsimp only [D, E]
  all_goals first
    | (ring; done)
    | nlinarith [sq_nonneg (s - 5/7), sq_nonneg (113/153 - s), hprod]

end Montgomery.RationalMoment

module
public import DensityWindowBudgets

@[expose] public section

set_option autoImplicit false
namespace Montgomery.RationalMoment

/-- All endpoints and length-window budgets for the first two-term branch. -/
theorem two_term_window_first (s : ℝ) (hl : (12/17:ℝ) ≤ s) (hr : s ≤ (5/7:ℝ)) :
    TwoTermWindow s (2/(8*s-3)) (6*(1-s)/(8*s-3)) ((14*s-9)/((8*s-3)*(2*s-1))) := by
  set D : ℝ := 8*s - 3
  set E : ℝ := 2*s - 1
  have hD : 0 < D := by linarith
  have hE : 0 < E := by linarith
  have hprod : 0 ≤ (s - 12/17) * (5/7 - s) := mul_nonneg (by linarith) (by linarith)
  constructor
  all_goals field_simp; try dsimp only [D, E]
  all_goals first
    | (ring; done)
    | nlinarith [sq_nonneg (s - 12/17), sq_nonneg (5/7 - s), hprod]

end Montgomery.RationalMoment

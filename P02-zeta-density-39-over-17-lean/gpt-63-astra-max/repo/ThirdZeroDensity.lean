module
public import ThirdLargeValues

@[expose] public section
open MathCollab.Density
namespace Montgomery.RationalMoment

/-- Optimize the same analytic window, successively attaining each of
its three supporting lines. Multiplying through by `a` keeps all tests linear. -/
private theorem lower_curve {σ ε n d : ℝ} (hl : 12/17 ≤ σ) (hu : σ ≤ 3/4) (he : 0 < ε)
    (hn : 0 < n) (hd : 0 < d)
    (h : ∀ a : ℝ, 0 < a → 3*a*d = n → a < 1 ∧ 2 ≤ a*(8*σ-3) ∧
      4 ≤ a*(9*σ-1) ∧ 85 ≤ a*(153*σ+7)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(n*(1-σ)/d+ε) := by
  let a := n/(3*d)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨ha',h₁,h₂,h₃⟩ := h a ha (by unfold a; field_simp)
  have hlo : 2/3 ≤ a := by linarith [mul_le_mul_of_nonneg_left hu ha.le]
  have hp : n*(1-σ)/d = 3*a*(1-σ) := by unfold a; field_simp
  exact RightDetector.middle_density (by linarith) (by linarith) hlo ha' hp he
    (third_lower_large_values ⟨hl,hu,hlo,ha',hp,h₁,h₂,h₃⟩)

local macro "lower_segment " hl:term:max hu:term:max : tactic => `(tactic|
  (refine lower_curve (by linarith) (by linarith) (by assumption) (by norm_num) (by linarith) ?_
   intro a ha hid
   have := mul_le_mul_of_nonneg_left $hl ha.le
   have := mul_le_mul_of_nonneg_left $hu ha.le
   refine ⟨?_,?_,?_,?_⟩ <;> linarith))

theorem two_term_density_first {σ ε : ℝ}
    (hσ : 12/17 ≤ σ) (hσ' : σ ≤ 5/7) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(6*(1-σ)/(8*σ-3)+ε) := by
  lower_segment hσ hσ'

theorem adjacent_density_second {σ ε : ℝ}
    (hσ : 5/7 ≤ σ) (hσ' : σ ≤ 113/153) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(12*(1-σ)/(9*σ-1)+ε) := by
  lower_segment hσ hσ'

theorem third_density_segment {σ ε : ℝ}
    (hσ : 113/153 ≤ σ) (hσ' : σ ≤ 3/4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(255*(1-σ)/(153*σ+7)+ε) := by
  lower_segment hσ hσ'
end Montgomery.RationalMoment

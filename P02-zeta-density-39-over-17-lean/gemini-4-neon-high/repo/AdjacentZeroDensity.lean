module
public import AdjacentLargeValues
public import AdjacentWindowParameters
public import TwoTermZeroDensity

@[expose] public section

open MathCollab.Density
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment

theorem adjacent_density {σ a p α ε : ℝ} (hw : AdjacentWindow σ a p α) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(p+ε) :=
  rational_window_density hw.sigma_low (by linarith [hw.a_low]) hw.a_high (by linarith [hw.p_low])
    hw.typeII (fun hδ hδ' => adjacent_full_window_large_values hw hδ hδ') hε

theorem adjacent_density_second {σ ε : ℝ} (hσ : 5/7 ≤ σ) (hσ' : σ ≤ 113/153) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(12*(1-σ)/(9*σ-1)+ε) :=
  adjacent_density (adjacent_window_second σ hσ hσ') hε

end Montgomery.RationalMoment

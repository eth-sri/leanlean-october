module
public import ThirdLargeValues
public import ThirdWindowParameters
public import TwoTermZeroDensity

@[expose] public section

open MathCollab.Density
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment

theorem third_density {σ a p α ε : ℝ} (hw : ThirdWindow σ a p α) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(p+ε) :=
  rational_window_density hw.sigma_low hw.a_low hw.a_high hw.p_low
    hw.typeII (fun hδ hδ' => third_full_window_large_values hw hδ hδ') hε

theorem third_density_segment {σ ε : ℝ} (hσ : 113/153 ≤ σ) (hσ' : σ ≤ 3/4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(255*(1-σ)/(153*σ+7)+ε) :=
  third_density (third_window_parameters σ hσ hσ') hε

end Montgomery.RationalMoment

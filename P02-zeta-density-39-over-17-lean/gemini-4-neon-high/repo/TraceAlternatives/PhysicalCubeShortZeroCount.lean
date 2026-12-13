module
public import LaterPairs.PhysicalSharpShortZeroCount
public import TraceAlternatives.CubePolynomialCountWindows

@[expose] public section

open Filter
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector.Physical

theorem smoothShortZeroCount_cube_bound {σ a η : ℝ}
    (hw : PhysicalDetectorWindow σ a) (hc : CubeCountWindow σ a) (hη : 0 < η)
    (hηa : η ≤ (1-3*a/2)/2) (δ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (smoothShortZeroCount η σ a δ T:ℝ) ≤ C*T^(3*a*(1-σ)+73*η) := by
  obtain ⟨C,hC,hquad⟩ := cube_polynomial_count_window_loss hc hη hηa
  simpa only [show (72:ℝ)+1 = 73 by norm_num] using
    smoothShortZeroCount_of_poly_bound (Kloss := 72) hw hη hC le_rfl hquad δ

end Montgomery.RationalMoment.RightDetector.Physical

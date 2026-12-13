module
public import LaterPairs.PhysicalDetectorParameters
public import RetunedInitialDetector

@[expose] public section

open Real Complex MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector
open MathCollab.Density.Stronger MathCollab.Density

theorem detector_eventually_small_physical {σ a δ ε : ℝ}
    (hw : PhysicalDetectorWindow σ a) (hδ : δ ≤ 1/8) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      ‖smoothedDetector ρ (detectorX δ T) (1 / detectorY a T)‖ < ε :=
  detector_eventually_small_of_scale hw.sigma_low hδ hε (smoothingExponent_pos_physical hw)
    (smoothingExponent_lt_one_physical hw) fun hT hβ => detector_error_scale_physical (η := 1/96) hw hδ hT hβ

theorem detectorTail_eventually_large_physical {σ a δ : ℝ}
    (hw : PhysicalDetectorWindow σ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      (1/2 : ℝ) ≤ ‖detectorTail ρ (detectorX δ T) (detectorY a T)‖ :=
  detectorTail_eventually_large_of_small hw.sigma_low hδ (smoothingExponent_pos_physical hw)
    (detector_eventually_small_physical hw hδ' (by norm_num))

end Montgomery.RationalMoment.RightDetector

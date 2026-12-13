module
public import LaterPairs.PhysicalInitialDetector
public import RetunedSmoothDetector

@[expose] public section

open Real Complex MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector.Physical
open MathCollab.Density.Stronger

theorem smoothDetector_eventually_large {σ a δ : ℝ}
    (hw : PhysicalDetectorWindow σ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      ∃ j ∈ smoothScaleIndices (detectorY a T*(Real.log T)^2),
        detectorX δ T/2 < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (detectorY a T) j‖ :=
  smoothDetector_eventually_large_of_tail (by linarith [hw.sigma_low]) hδ'
    (smoothingExponent_pos_physical hw) (smoothingExponent_lt_one_physical hw)
    (detectorTail_eventually_large_physical hw hδ hδ')

end Montgomery.RationalMoment.RightDetector.Physical

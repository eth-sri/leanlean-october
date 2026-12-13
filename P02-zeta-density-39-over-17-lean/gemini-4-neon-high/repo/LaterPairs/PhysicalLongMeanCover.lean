module
public import LaterPairs.PhysicalShortPoweredFamily
public import RetunedLongMeanCover

@[expose] public section

open Real Complex Filter MeasureTheory
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector.Physical
open MathCollab.Density.Stronger MathCollab.Density

theorem smooth_long_mean_or_short_powered_cover {σ a δ η : ℝ}
    (hw : PhysicalDetectorWindow σ a) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hη : 0 < η)
    (A : ℕ) (hA : 3 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      ((detectorY a T)^((σ-1/2)/2) ≤
        48*C*Real.sqrt (detectorX δ T)*Real.log T*weightedCriticalMean A ρ.im) ∨
      (∃ q ∈ smoothPoweredIndices a δ T,
        (smoothPoweredFamilyScale q : ℝ)^σ*T^(-2*η) ≤
          ‖detectingPolynomial (smoothPoweredFamilyScale q)
            (smoothPoweredFamilyCoefficient η a δ T q) ρ.im‖) :=
  smooth_long_mean_or_short_powered_cover_of_cover hw.sigma_low hδ' (smoothingExponent_lt_one_physical hw) A hA
    (smooth_long_or_short_powered_cover hw hδ hδ' hη)

end Montgomery.RationalMoment.RightDetector.Physical

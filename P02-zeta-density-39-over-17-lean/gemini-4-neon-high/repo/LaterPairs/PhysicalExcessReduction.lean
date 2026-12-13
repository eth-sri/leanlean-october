module
public import LaterPairs.PhysicalLongMultiplicity
public import ActualLongTailReduction
public import TwoPowerTailTransfer
public import MathCollab.Density.Stronger.LongScalarBudget

@[expose] public section

open Real Complex Filter MeasureTheory Set
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector.Physical
open MathCollab.Density.Stronger MathCollab.Density

theorem criticalMeanThreshold_eventually {C σ a δ : ℝ}
    (hC : 0 < C) (hw : PhysicalDetectorWindow σ a)
    (hδ : δ ≤ 1/8) :
    ∀ᶠ T : ℝ in atTop,
      1 ≤ criticalMeanThreshold C σ a δ T ∧
        48*Real.pi*T^(-125:ℝ) ≤ criticalMeanThreshold C σ a δ T :=
  criticalMeanThreshold_eventually_of hC (by linarith [hw.threshold])

theorem smoothLongZeroCount_excess_reduction {σ a δ η : ℝ}
    (hw : PhysicalDetectorWindow σ a)
    (hδ : 0 < δ) (hδcap : δ ≤ 1/8) (hη : 0 < η) :
    ∃ C D : ℝ,0 < C ∧ 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      (smoothLongZeroCount η σ a δ T:ℝ)*criticalMeanThreshold C σ a δ T ≤
        D*Real.log T*(∫ t in Icc 0 (3*T),
          criticalExcess (criticalMeanThreshold C σ a δ T/(4*Real.pi)) t) :=
  smoothLongZeroCount_excess_reduction_of hw.sigma_low.le (by linarith [hw.threshold])
    (smoothLongZeroFinset_eventually_detects_mean hw hδ hδcap hη)

end Montgomery.RationalMoment.RightDetector.Physical

module
public import PairPhysicalExcess
public import DetectorPowerRange
public import LaterPairs.PhysicalPairLongZeroCount

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set
namespace Montgomery.RationalMoment.RightDetector
open MathCollab.Density.Stronger MathCollab.Density TaoTrudgianYang2025

theorem smoothLongZeroCount_pair_tail {k l σ a δ η q ε : ℝ}
    (hpair : ExponentPair k l) (hk : 0 < k) (_hlog : 2+4*l/k ≤ 7)
    (hw : QuadraticWindow σ a) (hsigma : 7/9 ≤ σ)
    (hδ : 0 < δ) (hδcap : δ ≤ 1/8) (hη : 0 < η) (hε : 0 < ε)
    (hq : 1/8 < q) (hmargin : q+δ/2 < (3*a/4)*(σ-1/2))
    (hfirst : 1-6*q ≤ 3*a*(1-σ)+ε/2)
    (hsecond : 1+l/k-(4+(2+4*l)/k)*q ≤ 3*a*(1-σ)+ε/2) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (smoothLongZeroCount η σ a δ T:ℝ) ≤ C*T^(3*a*(1-σ)+ε) :=
  Physical.smoothLongZeroCount_pair_tail_of_raw hpair hk hε hq hmargin hfirst hsecond
    (smoothLongZeroCount_excess_reduction hw hsigma hδ hδcap hη)

end Montgomery.RationalMoment.RightDetector

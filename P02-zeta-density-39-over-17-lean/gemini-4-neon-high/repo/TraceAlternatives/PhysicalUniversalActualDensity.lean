module
public import LaterPairs.PhysicalSharpActualDensity
public import TraceAlternatives.PhysicalUniversalShortZeroCount

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector.Physical
open MathCollab.Density.Stronger MathCollab.Density TaoTrudgianYang2025

theorem density_of_pair_universal_window {k l σ a ε : ℝ}
    (hpair : ExponentPair k l) (hk : 0 < k)
    (hw : PhysicalDetectorWindow σ a) (hc : UniversalCountWindow σ a)
    (hfirst : 1-6*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ))
    (hsecond : 1+l/k-(4+(2+4*l)/k)*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ))
    (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ T : ℝ,2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(3*a*(1-σ)+ε) :=
  density_of_pair_physical_short hpair hk hw hfirst hsecond hε (by norm_num : (0:ℝ) < 1/1800)
    (by norm_num) (by norm_num)
    fun _ δ hη hηs hηa => smoothShortZeroCount_universal_bound hw hc hη hηs hηa δ
end Montgomery.RationalMoment.RightDetector.Physical

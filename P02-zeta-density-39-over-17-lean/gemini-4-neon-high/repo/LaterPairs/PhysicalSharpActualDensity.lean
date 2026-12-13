module
public import LaterPairs.PhysicalPairLongZeroCount
public import LaterPairs.PhysicalSharpShortZeroCount
public import PairActualDensity

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set
namespace Montgomery.RationalMoment.RightDetector.Physical
open MathCollab.Density.Stronger MathCollab.Density TaoTrudgianYang2025

theorem density_of_pair_physical_short {k l σ a ε Kloss ηcap : ℝ}
    (hpair : ExponentPair k l) (hk : 0 < k)
    (hw : PhysicalDetectorWindow σ a)
    (hfirst : 1-6*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ))
    (hsecond : 1+l/k-(4+(2+4*l)/k)*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ))
    (hε : 0 < ε) (hηcap : 0 < ηcap) (hKloss : 0 ≤ Kloss) (hKbound : Kloss ≤ 1000)
    (hshort_fn : ∀ η δ : ℝ, 0 < η → η ≤ ηcap → η ≤ (1-3*a/2)/2 →
      ∃ Cs : ℝ, 0 < Cs ∧ ∀ᶠ T : ℝ in atTop,
        (smoothShortZeroCount η σ a δ T:ℝ) ≤ Cs*T^(3*a*(1-σ)+Kloss*η)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(3*a*(1-σ)+ε) :=
  density_of_pair_short_and_long hpair hk (by linarith [hw.a_low]) hw.a_high hw.sigma_low hw.sigma_high
    hw.threshold hfirst hsecond hε hηcap hKloss hKbound
    (fun η δ hη hηc hηa _ => hshort_fn η δ hη hηc hηa)
    (fun δ η q hδ hδcap hη hq hm h1 h2 =>
      smoothLongZeroCount_pair_tail_general hpair hk hw hδ hδcap hη (by positivity) hq hm h1 h2)

theorem density_of_pair_sharp_window {k l σ a ε : ℝ}
    (hpair : ExponentPair k l) (hk : 0 < k)
    (hw : PhysicalDetectorWindow σ a) (hc : SharpCountWindow σ a)
    (hfirst : 1-6*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ))
    (hsecond : 1+l/k-(4+(2+4*l)/k)*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ))
    (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ T : ℝ,2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(3*a*(1-σ)+ε) :=
  density_of_pair_physical_short hpair hk hw hfirst hsecond hε one_pos (by norm_num) (by norm_num)
    fun _ δ hη _ hηa => smoothShortZeroCount_sharp_bound hw hc hη hηa δ
end Montgomery.RationalMoment.RightDetector.Physical

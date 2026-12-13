module
public import ExtendedHB.Detector.Moments
public import LaterPairs.PhysicalDetectorParameters


@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set
namespace Montgomery.RationalMoment.RightDetector.Physical
open MathCollab.Density.Stronger MathCollab.Density TaoTrudgianYang2025

/-- Actual zeta zeros from a genuine analytic pair, with every detector and
tail input discharged. The two exact exponent budgets are numerical. -/
theorem density_of_pair_window {k l σ a ε m : ℝ}
    (hpair : ExponentPair k l) (hk : 0 < k)
    (hw : PhysicalDetectorWindow σ a) (hm : m ≤ 999)
    (poly : ∀ η : ℝ, 0 < η → η ≤ 1/1800 → η ≤ (1-3*a/2)/2 → 9*η < a*(4*σ-3) →
      PolyBound σ a η (3*a*(1-σ)+m*η))
    (hfirst : 1-6*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ))
    (hsecond : 1+l/k-(4+(2+4*l)/k)*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ))
    (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ T : ℝ,2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(3*a*(1-σ)+ε) := by
  have ha := hw.a_low
  have hu := hw.sigma_high
  have ht := hw.threshold
  have hg : 0 < a*(4*σ-3) := mul_pos ha (by linarith [hw.sigma_low])
  let θ := 3*a/4*(σ-1/2)
  let b := 4+(2+4*l)/k
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) hpair.inTriangle.2.2.1
  have hb : 0 < b := by unfold b; positivity
  let η := min (min (ε/(1001+6*b)) ((θ-1/8)/10))
    (min (1/1800) (min ((1-3*a/2)/2) (a*(4*σ-3)/10)))
  have he : 0 < η := lt_min (lt_min (by positivity) (by unfold θ; linarith))
    (lt_min (by norm_num) (lt_min (by linarith [hw.a_high]) (by positivity)))
  obtain ⟨⟨hep,heθ⟩,he',hea,hg'⟩ : (η ≤ ε/(1001+6*b) ∧ η ≤ (θ-1/8)/10) ∧ η ≤ 1/1800 ∧
      η ≤ (1-3*a/2)/2 ∧ η ≤ a*(4*σ-3)/10 := by simp only [← le_min_iff]; exact le_rfl
  have heε := (le_div_iff₀ (by positivity)).mp hep
  have hq : 1/8+2*η ≤ θ-5*η := by linarith
  have h := pair_mass (d := 3*a*(1-σ)+(30+5*b)*η) hpair hk he hq
    (by change 1-6*θ ≤ _ at hfirst; linarith only [hfirst,mul_pos hb he])
    (by change 1+l/k-b*θ ≤ _ at hsecond; change 1+l/k-b*(θ-5*η) ≤ _; linarith)
  have hs := mean_of_mass he (by linarith : 0 ≤ θ-5*η) (r := (3*a/4-η)*(σ-1/2)-η)
    (by unfold θ; linarith only [mul_lt_mul_of_pos_left hu he,he]) h
  have hy : 0 < 3*a/4-η := by linarith [mul_lt_mul_of_pos_left hu ha]
  have := mul_pos hb he
  exact density (by linarith [hw.sigma_low]) hu ha (by linarith [hw.a_high]) hy
    (by linarith [hw.a_high]) he (by linarith) he (blocks_of_cutoff (by linarith))
    (poly η he he' hea (by linarith)) hs (by linarith [mul_le_mul_of_nonneg_right hm he.le])
    (by linarith) (by have := sub_pos.mpr hu; positivity)

end Montgomery.RationalMoment.RightDetector.Physical

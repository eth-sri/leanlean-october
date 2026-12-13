module
public import ExtendedHB.Detector.Counts
public import ExtendedHB.ActualDensity.Sampling

@[expose] public section
noncomputable section
open MathCollab.Density MathCollab.Density.Stronger GuthMaynard.Improvement
open Filter Finset
namespace Montgomery.RationalMoment.RightDetector

/-- A large mean requires at least a unit of the clipped excess after scaling. -/
theorem mean_of_mass {η q d r : ℝ} (he : 0 < η) (hq : 0 ≤ q) (hqr : q+3*η ≤ r)
    (h : Mass q d η) : MeanBound r d := by
  filter_upwards [sample_critical he hq h, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop he).eventually_ge_atTop 2] with T h ht h2 W hW hw hbad
  obtain ⟨f,hf,_,hf'⟩ := h
  have hp : 0 < T := by linarith
  have hsum : (∑ _t ∈ W, T^(q+2*η)) ≤ T^(q+d+2*η) := by
    refine (sum_le_sum fun t ht' => ?_).trans (hf' W hw)
    have h1 : 2*T^(q+2*η) ≤ T^r := by
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    obtain ⟨hl,hu⟩ := hW t ht'
    linarith [hf t (abs_le.mpr ⟨by linarith,by linarith⟩),hbad t ht',
      Real.rpow_le_rpow_of_exponent_le ht (show q+η ≤ q+2*η by linarith)]
  rw [sum_const,nsmul_eq_mul,show q+d+2*η = d+(q+2*η) by ring,Real.rpow_add hp d] at hsum
  exact le_of_mul_le_mul_right hsum (by positivity)

theorem fourth_density {σ a y η m ε : ℝ} (hs : 1/2 < σ) (hu : σ < 1) (ha : 0 < a) (ha' : a < 1)
    (he : 0 < η) (he' : η ≤ 1) (hy : 0 < y) (hy' : y ≤ 1) (hm : m ≤ 998) (heε : η ≤ ε/1000)
    (hq : 4*η ≤ y*(σ-1/2)) (hd : 1-4*y*(σ-1/2) ≤ 3*a*(1-σ)+4*η)
    (hw : Blocks σ a η y) (poly : PolyBound σ a η (3*a*(1-σ)+m*η)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(3*a*(1-σ)+ε) := by
  have h := mean_of_mass he (sub_nonneg.mpr hq) (r := y*(σ-1/2)-η) (by linarith) (fourth_mass _ he)
  exact density hs hu ha ha' hy hy' he he' he hw poly h
    (by linarith [mul_le_mul_of_nonneg_right hm he.le]) (by linarith)
    (by
      have hε : 0 < ε := by linarith
      exact add_pos (mul_pos (by positivity) (sub_pos.mpr hu)) hε)

/-- For `a ≥ 2/3` the fourth moment always pays for the critical mean. -/
theorem lower_density {σ a p ε m : ℝ} (hs : 1/2 < σ) (hu : σ < 1) (ha : 2/3 ≤ a) (ha' : a < 1)
    (hp : p = 3*a*(1-σ)) (hε : 0 < ε) (hm : m ≤ 998)
    (poly : ∀ η : ℝ, 0 < η → η ≤ 1/100 → PolyBound σ a η (p+m*η)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(p+ε) := by
  subst p
  have ht := sub_pos.mpr hs
  have ha0 : 0 < a := by linarith
  let η := min (min (ε/1000) (1/100)) (3*a/4*(σ-1/2)/5)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨⟨heε,he'⟩,hq⟩ : (η ≤ ε/1000 ∧ η ≤ 1/100) ∧ η ≤ 3*a/4*(σ-1/2)/5 := by
    simp only [← le_min_iff]; exact le_rfl
  have := mul_lt_mul_of_pos_left hu he
  exact fourth_density hs hu ha0 ha' he (by linarith) (y := 3*a/4-η) (by linarith) (by linarith)
    hm heε (by linarith) (by linarith) (blocks_of_cutoff (by linarith)) (poly η he he')

end Montgomery.RationalMoment.RightDetector

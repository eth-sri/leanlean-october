module

public import DOZZ.GMC.SharpMoments.BallScaling
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Powers of a fixed extended real are continuous in a positive exponent. -/
theorem ennreal_rpow_tendsto_of_exponent_tendsto {x : ℝ≥0∞} (y : ℕ → ℝ) (y₀ : ℝ) (hy : Tendsto y atTop (𝓝 y₀)) (hy0 : 0 < y₀) (hypos : ∀ n, 0 < y n) :
    Tendsto (fun n => x ^ y n) atTop (𝓝 (x ^ y₀)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp_all
  rcases eq_or_ne x ⊤ with rfl | hxtop
  · simp_all
  have hxpos  := ENNReal.toReal_pos hx0 hxtop
  simp only [show ∀ t : ℝ, x ^ t = ENNReal.ofReal (x.toReal ^ t) by
      intro t
      grind [ENNReal.ofReal_rpow_of_pos, ENNReal.ofReal_toReal]]
  apply (ENNReal.continuous_ofReal.tendsto _).comp
  exact ((Real.continuousAt_const_rpow hxpos.ne').tendsto).comp hy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (p : ℝ)

include hX hγ hγ2 hM

/-- At and above `4/γ²` every disk has infinite moment. -/
theorem gmc_ball_moment_eq_top_of_critical_le (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hp : 4 / γ ^ 2 ≤ p) :
    gmcMassMoment P M (Metric.ball z ρ) p = ⊤ := by
  let _  := hX.1
  set pc : ℝ := 4 / γ ^ 2 with hpcdef
  have hpc1 : 1 < pc := by
    rw [hpcdef, lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]
  have hp0 : 0 < p := by linarith
  set ρ' : ℝ := min ρ (1 / 8) with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ (by norm_num)
  have hρ'8 : ρ' ≤ _ := min_le_right ..
  -- it suffices to treat the smaller disk and the critical order
  have hmono : gmcMassMoment P M (Metric.ball z ρ') p ≤ gmcMassMoment P M (Metric.ball z ρ) p := by
    apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball (min_le_left ..))) hp0.le
  suffices hcrit : gmcMassMoment P M (Metric.ball z ρ') pc = ⊤ by
    apply top_unique
    refine le_trans ?_ hmono
    -- `x^pc ≤ 1 + x^p`, so a finite `p`-th moment would make the critical moment finite
    by_contra hlt
    push Not at hlt
    have hpoint ω : M ω (Metric.ball z ρ') ^ pc ≤ 1 + M ω (Metric.ball z ρ') ^ p := by
      rcases le_or_gt (M ω (Metric.ball z ρ')) 1 with h1 | h1
      · exact (ENNReal.rpow_le_one h1 (by linarith)).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h1.le hp).trans le_add_self
    have hfin : gmcMassMoment P M .. < ⊤ := ((lintegral_mono hpoint).trans_eq (by
                                                   rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
                                                   rfl)).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hlt⟩)
    grind
  -- the reference disk at the origin has infinite critical moment
  have href : gmcMassMoment P M (Metric.ball 0 ρ') pc = ⊤ := by
    have hsq := gmc_openSquare_critical_moment_eq_top_of_chart (ρ' / 2) hX hγ hγ2 hM (by positivity) (by linarith)
    apply top_unique
    rw [← hsq]
    apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow (measure_mono (by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right]
        have := Complex.norm_le_abs_re_add_abs_im x
        linarith [hx.1, hx.2])) (by linarith)
  by_contra hne
  have hA  := lt_top_iff_ne_top.mpr hne
  -- subcritical orders increasing to `pc`
  set y : ℕ → ℝ := fun n => pc - (pc - 1) / (n + 2) with hydef
  have hy1 n : 1 ≤ y n := by
    have : (pc - 1) / (n + 2) ≤ pc - 1 := by
      bound
    linarith
  have hylt n : y n < pc := by
    have : 0 < (pc - 1) / ((n : ℝ) + 2) := by
      positivity
    linarith
  set R : ℝ := ‖z‖ + ρ' with hRdef
  have hR : 0 ≤ R := by positivity
  set Tstar : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * (pc ^ 2 + pc))) * ENNReal.ofReal ((1 + R) ^ 4) ^ pc with hTstar
  have hfatou : gmcMassMoment P M (Metric.ball 0 ρ') pc ≤
      Tstar * (1 + gmcMassMoment P M (Metric.ball z ρ') pc) := (Eq.trans_le (by
                                                     apply lintegral_congr
                                                     intro ω
                                                     exact (((fun ω =>
                                                     ennreal_rpow_tendsto_of_exponent_tendsto y pc (by
                                                     have := (tendsto_const_nhds (x := pc)).sub ((tendsto_const_nhds (x := pc - 1)).div_atTop
                                                                 (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
                                                     grind) (by linarith) fun n => lt_of_lt_of_le zero_lt_one (hy1 n)) ω).liminf_eq).symm) (lintegral_liminf_le' (fun n =>
                                                     (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
                                                     Metric.isOpen_ball.measurableSet).pow_const _ : ∀ n, AEMeasurable (fun ω => M ω (Metric.ball 0 ρ') ^ y n) P))).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => by
                                                                obtain ⟨n, hn⟩ := hb.exists
                                                                exact hn.trans ((show ∀ n, gmcMassMoment .. ≤
                                                           Tstar * (1 + gmcMassMoment ..) by
                                                                    intro n
                                                                    have htr := gmc_ball_moment_transfer hX hγ 0 hγ2 hM ρ' hρ' hρ'8 (hylt n) z hR (by simp [hRdef]) le_rfl
                                                                    have hyn0  := le_trans zero_le_one (hy1 n)
                                                                    have hfac : ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
                                                                        |y n ^ 2 - y n|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |y n| ≤ Tstar := by
                                                                      have habs1 : |y n ^ 2 - y n| ≤ pc ^ 2 + pc := by
                                                                        rw [abs_of_nonneg (by linarith only [mul_nonneg hyn0 (sub_nonneg.2 (hy1 n))])]
                                                                        linarith only [pow_le_pow_left₀ hyn0 (hylt n).le 2, hyn0, hpc1]
                                                                      have habs2 : |y n| ≤ pc := by rw [abs_of_nonneg hyn0]; exact (hylt n).le
                                                                      have hC : 0 ≤ γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 := by
                                                                        have h1 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
                                                                        positivity
                                                                      have hbase : 1 ≤ ENNReal.ofReal ((1 + R) ^ 4) := by
                                                                        grind [ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal, one_le_pow₀]
                                                                      rw [hTstar]
                                                                      gcongr
                                                                    have hmom : gmcMassMoment P M (Metric.ball z ρ') (y n) ≤
                                                                        1 + gmcMassMoment P M (Metric.ball z ρ') pc := by
                                                                      have hpoint ω : M ω (Metric.ball z ρ') ^ y n ≤ 1 + M ω (Metric.ball z ρ') ^ pc := by
                                                                        rcases le_or_gt (M ω (Metric.ball z ρ')) 1 with h1 | h1
                                                                        · exact (ENNReal.rpow_le_one h1 hyn0).trans le_self_add
                                                                        · exact (ENNReal.rpow_le_rpow_of_exponent_le h1.le (hylt n).le).trans le_add_self
                                                                      exact (lintegral_mono hpoint).trans_eq (by
                                                                              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
                                                                              rfl)
                                                                    exact htr.trans (by gcongr)) n))
  rw [href] at hfatou
  exact (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                       (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hA⟩)).not_ge hfatou

/-- On each bounded nonempty open set the moment is finite exactly for `p < 4/γ²`, including all
negative `p`; at and above the endpoint it diverges. See [KRV, (condmom)]. -/
theorem equatorGFF_GMC_moment_range {O : Set ℂ} (hOopen : IsOpen O) (hObounded : Bornology.IsBounded O) (hOne : O.Nonempty) :
     gmcMassMoment P M O p < ⊤  ↔ p < 4 / γ ^ 2 := by
  obtain ⟨z, hz⟩ := hOne
  obtain ⟨ρ₀, hρ₀, hballO⟩ := Metric.isOpen_iff.mp hOopen z hz
  constructor
  · intro hfin
    by_contra hge
    push Not at hge
    have htop := gmc_ball_moment_eq_top_of_critical_le hX hγ hγ2 hM p z ρ₀ hρ₀ hge
    have hle : gmcMassMoment P M (Metric.ball z ρ₀) p ≤ gmcMassMoment P M O p := by
      apply lintegral_mono
      intro ω
      exact ENNReal.rpow_le_rpow (measure_mono hballO) (le_trans (by positivity) hge)
    grind
  · intro hp
    rcases le_or_gt 0 p with hp0 | hpneg
    · grind [gmc_bounded_moment_lt_top]
    · set ρ : ℝ := min ρ₀ (1 / 8) with hρdef
      refine lt_of_le_of_lt ?_ (gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM p z ρ (by positivity) (min_le_right ..) hp)
      apply lintegral_mono
      intro ω
      exact ennreal_rpow_antitone_of_nonpos (measure_mono ((Metric.ball_subset_ball (min_le_left ..)).trans hballO)) hpneg.le

end DOZZ.Proofs

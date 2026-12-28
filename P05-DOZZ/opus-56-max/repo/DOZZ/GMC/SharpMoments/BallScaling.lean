module

public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.Construction.GMCIntensityAdapter
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.LaplaceTail
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (z : ℂ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)
  {Xc : Ω → ℂ → ℝ → ℝ} (ρ : ℝ) (hXc : IsCircleAverage P X Xc) (hρ : 0 < ρ) {R : ℝ}
  (hρ8 : ρ ≤ 1 / 8) {p : ℝ} (hp : p < 4 / γ ^ 2)

include hX hγ hγ2 hM hXc in
/-- Cutoff masses of a bounded measurable set converge in probability along the integer
cutoffs. -/
theorem regularizedGMC_mass_toReal_tendstoInMeasure {A : Set ℂ} (hA : MeasurableSet A) (hAR : A ⊆ Metric.closedBall 0 R) :
    TendstoInMeasure P (fun (n : ℕ) ω => (regularizedGMC P Xc γ n ω A).toReal) atTop
       fun ω => (M ω A).toReal  := by
  set f : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ n ω A).toReal with hf
  set g : Ω → ℝ := fun ω => (M ω A).toReal with hg
  intro ε hε
  by_cases hεtop : ε = ⊤
  · simp_all
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        simpa using  ENNReal.Tendsto.div_const ((equatorGFF_GMC_bounded_mass_l1_of_uniform_L1 hX hγ hγ2 hA hM hXc hAR).comp tendsto_natCast_atTop_atTop) (Or.inr hε.ne') )
      (fun _ => zero_le) (by
        intro n
        refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
                                                                       (((measurable_regularizedGMC_apply_toReal hX hXc hA γ) n).aemeasurable.sub (ENNReal.measurable_toReal.comp_aemeasurable
                                                                                                       (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM A hA))))) hε.ne' hεtop)
        simp_all [edist_dist, Real.dist_eq])

theorem ball_subset_closedBall_norm_add :
    Metric.ball z ρ ⊆ Metric.closedBall 0 (‖z‖ + ρ) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  calc _ = ‖ x - z  + z‖ := by simp
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

include hX hγ hγ2 hM hXc hρ hρ8 hp

/-- Moments of every subcritical order of a small disk converge along the integer cutoffs. -/
theorem gmc_ball_moment_tendsto (c : ℂ) :
    Tendsto (fun n : ℕ => gmcMassMoment P (regularizedGMC P Xc γ n) (Metric.ball c ρ) p) atTop
      (𝓝 (gmcMassMoment P M (Metric.ball c ρ) p)) := by
  let _  := hX.1
  rcases lt_trichotomy p 0 with hpneg | hp0 | hppos
  · obtain ⟨K, hK, hKb⟩ := regularizedGMC_ball_moment_uniform_any_center hX hγ hγ2 (p - 1) c ρ hρ hρ8 (by linarith) hXc
    exact lintegral_rpow_tendsto_of_uniform_moment (Eventually.of_forall fun ω => by
        have := hM.1 ω
        simp) hK.ne (fun n => ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable γ n hX hXc)).aemeasurable) (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ Metric.isOpen_ball.measurableSet) fun n => by
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
        simp (regularizedGMC_mass_toReal_tendstoInMeasure hX hγ hγ2 hM hXc Metric.isOpen_ball.measurableSet (ball_subset_closedBall_norm_add ..)) (Or.inr ⟨by linarith, hpneg⟩) fun n => hKb n (Nat.cast_nonneg n)
  · subst hp0
    simp only [gmcMassMoment]
    simp
  · set p' : ℝ := (p + 4 / γ ^ 2) / 2 with hp'
    obtain ⟨K, hK, hKb⟩ := regularizedGMC_ball_moment_uniform_any_center hX hγ hγ2 p' c ρ hρ hρ8 (by linarith) hXc
    exact lintegral_rpow_tendsto_of_uniform_moment (Eventually.of_forall fun ω => by
        have := hM.1 ω
        simp) hK.ne (fun n => ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable γ n hX hXc)).aemeasurable) (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ Metric.isOpen_ball.measurableSet) fun n => by
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
        simp (regularizedGMC_mass_toReal_tendstoInMeasure hX hγ hγ2 hM hXc Metric.isOpen_ball.measurableSet (ball_subset_closedBall_norm_add ..)) (Or.inl ⟨hppos, by linarith⟩) fun n => hKb n (Nat.cast_nonneg n)

omit hXc

/-- The location transfer of every subcritical moment of a small disk, for `IsGMCOf` limits. -/
theorem gmc_ball_moment_transfer (z₀ : ℂ) (hR : 0 ≤ R) (hzR : ‖z‖ + ρ ≤ R) (hz₀R : ‖z₀‖ + ρ ≤ R) :
    gmcMassMoment P M (Metric.ball z ρ) p ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        gmcMassMoment P M (Metric.ball z₀ ρ) p := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  set T : ℝ≥0∞ := ENNReal.ofReal _ * ENNReal.ofReal _ ^ |p| with hT
  have hcut (n : ℕ) : gmcMassMoment P (regularizedGMC P Xc γ n) (Metric.ball z ρ) p ≤
      T * gmcMassMoment P (regularizedGMC P Xc γ n) (Metric.ball z₀ ρ) p := by
    have htr := cutoff_translate_moment_le γ hX hXc (Nat.cast_nonneg n) z₀ z hR ρ measurable_const p hzR hz₀R 1 fun _ => le_rfl
    aesop
  exact le_of_tendsto_of_tendsto' (gmc_ball_moment_tendsto hX hγ hγ2 hM ρ hXc hρ hρ8 hp z) (ENNReal.Tendsto.const_mul
                                                                                   (gmc_ball_moment_tendsto hX hγ hγ2 hM ρ hXc hρ hρ8 hp z₀) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                                                                                                                                  (by simp)))) hcut

omit hρ hρ8

/-- Sharp upper bound for subcritical moments of small disks at a fixed center:
`E M(B(z,ρ))^p ≤ C ρ^{ξ(p)}` for all `0 < ρ ≤ 1/8`. -/
theorem gmc_ball_moment_sharp_upper_center :
    ∃ C , 0 < C ∧ ∀ ρ , 0 < ρ → ρ ≤ 1 / 8 →
      gmcMassMoment P M (Metric.ball z ρ) p ≤
        ENNReal.ofReal (C * ρ ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) := by
  set ξ : ℝ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 with hξ
  set R : ℝ := ‖z‖ + 1 / 8 with hRdef
  set T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| with hT
  have hTtop : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by simp)
  set m₀ : ℝ≥0∞ := gmcMassMoment P M (Metric.ball 0 (1 / 8)) p with hm₀
  have hm₀top : m₀ ≠ ⊤ := (gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM p 0 _ (by norm_num) le_rfl hp).ne
  set C : ℝ := T.toReal * m₀.toReal * 8 ^ ξ + 1 with hC
  refine ⟨C, by positivity, fun ρ hρ hρ8 => ?_⟩
  have hscale := gmc_affine_openBall_moment_scale (a := 0) (c := 8 * ρ) (R := 1 / 8) γ (by positivity) p (by linarith) hX hγ hγ2 hM (by norm_num) (by norm_num) (by simp; linarith)
  rw [show 8 * ρ * (1 / 8) = ρ by ring] at hscale
  calc _ ≤ T * (ENNReal.ofReal ((8 * ρ) ^ ξ) * m₀) := (gmc_ball_moment_transfer (R := R) hX hγ z hγ2 hM ρ hρ hρ8 hp 0 (by positivity) (by linarith) (by bound)).trans_eq (by grind)
    _ = ENNReal.ofReal (T.toReal * m₀.toReal * 8 ^ ξ * ρ ^ ξ) := by
        rw [← ENNReal.ofReal_toReal hTtop, ← ENNReal.ofReal_toReal hm₀top,
          Real.mul_rpow (by norm_num) hρ.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring_nf
    _ ≤ _ := by
        bound

end DOZZ.Proofs

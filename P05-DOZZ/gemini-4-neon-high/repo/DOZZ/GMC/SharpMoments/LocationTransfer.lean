/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CircleField
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosConstantTrickConcave

/-! # Transfer of cutoff moments between locations -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

theorem measurable_normPlus : Measurable normPlus :=
  measurable_const.max measurable_norm

theorem one_le_normPlus (x : ℂ) : 1 ≤ normPlus x := le_max_left _ _

/-- Multiplying by a positive finite constant commutes with every real power. -/
theorem ennreal_mul_rpow_of_ne_zero_ne_top (a y : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) (z : ℝ) :
    (a * y) ^ z = a ^ z * y ^ z := by
  rw [ENNReal.mul_rpow_eq_ite]; simp [ha0, hat]

/-- Real powers with nonpositive exponent are antitone on `ℝ≥0∞`. -/
theorem ennreal_rpow_antitone_of_nonpos {u v : ℝ≥0∞} (huv : u ≤ v) {z : ℝ} (hz : z ≤ 0) :
    v ^ z ≤ u ^ z := by
  rw [show v ^ z = (v ^ (-z))⁻¹ by rw [← ENNReal.rpow_neg, neg_neg],
    show u ^ z = (u ^ (-z))⁻¹ by rw [← ENNReal.rpow_neg, neg_neg]]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow huv (by linarith))

/-- Location transfer of every real moment of a weighted cutoff mass at a fixed cutoff. -/
theorem cutoff_translate_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) (hr : 0 ≤ r)
    (z z₀ : ℂ) (ρ R : ℝ) (hR : 0 ≤ R) (hzR : ‖z‖ + ρ ≤ R) (hz₀R : ‖z₀‖ + ρ ≤ R)
    (w : ℂ → ℝ≥0) (hw : Measurable w) (c : ℝ≥0) (hwc : ∀ y, w y ≤ c) (p : ℝ) :
    ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) ^ p ∂P ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        ∫⁻ ω, (∫⁻ x in Metric.ball z₀ ρ, (w (x - z₀) : ℝ≥0∞)
          ∂regularizedGMC P Xc γ r ω) ^ p ∂P := by
  let _ := hX.1
  set C : ℝ := 2 * (Real.log 3 + 2 * Real.log (1 + R))
  have hC : 0 ≤ C := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
    dsimp [C]; positivity
  set ν : Measure ℂ := volume.restrict (Metric.ball 0 ρ)
  have hνfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let trW (z' y : ℂ) : ℝ≥0 := w y * (normPlus (y + z') ^ (-4 : ℝ)).toNNReal
  have hfield (z' : ℂ) : IsCenteredGaussianField P (fun ω y => Xc ω (y + z') r) :=
    ⟨(hXc.1 r).comp (measurable_fst.prodMk (measurable_snd.add_const z')),
      fun _ y => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc (fun i => (y i + z', r))⟩
  have hmass (z' : ℂ) (ω : Ω) :
      (∫⁻ x in Metric.ball z' ρ, (w (x - z') : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) =
        fieldChaosMass P (fun ω y => Xc ω (y + z') r) ν (trW z') γ ω := by
    let E (x : ℂ) : ℝ≥0∞ := ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))
    have hV : Measurable (fun x : ℂ => ∫ ω', Xc ω' x r ^ 2 ∂P) :=
      (((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
    have hEm : Measurable E := ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      ((((hXc.1 r).comp (measurable_const.prodMk measurable_id)).const_mul γ).sub (hV.const_mul _))).mul
      (measurable_normPlus.pow_const _))
    have hlhs : (∫⁻ x in Metric.ball z' ρ, (w (x - z') : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) =
        ∫⁻ x, (Metric.ball z' ρ).indicator (fun x => (w (x - z') : ℝ≥0∞) * E x) x := by
      rw [regularizedGMC, restrict_withDensity Metric.isOpen_ball.measurableSet,
        lintegral_withDensity_eq_lintegral_mul _ hEm ((hw.comp (measurable_id.sub_const z')).coe_nnreal_ennreal),
        ← lintegral_indicator Metric.isOpen_ball.measurableSet]
      exact lintegral_congr fun x => by dsimp [Set.indicator]; split_ifs <;> simp [mul_comm]
    rw [hlhs, ← lintegral_add_right_eq_self _ z', fieldChaosMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun y => ?_
    have hmem : y + z' ∈ Metric.ball z' ρ ↔ y ∈ Metric.ball (0 : ℂ) ρ := by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
    by_cases hy : y ∈ Metric.ball (0 : ℂ) ρ
    · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
      simp only [E, add_sub_cancel_right, trW, ENNReal.coe_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [show ((normPlus (y + z') ^ (-4 : ℝ)).toNNReal : ℝ≥0∞) = ENNReal.ofReal (normPlus (y + z') ^ (-4 : ℝ)) from rfl]
      ring
    · rw [Set.indicator_of_notMem (fun h => hy (hmem.mp h)), Set.indicator_of_notMem hy]
  simp only [hmass]
  have hh : Measurable (trW z) := hw.mul ((measurable_normPlus.comp (measurable_id.add_const z)).pow_const _).real_toNNReal
  have hhb : ∃ c' : ℝ≥0, ∀ y, trW z y ≤ c' := ⟨c, fun y =>
    (mul_le_mul' (hwc y) (Real.toNNReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos (one_le_normPlus _) (by norm_num)))).trans_eq (mul_one c)⟩
  have hin (y : ℂ) (hy : ‖y‖ < ρ) : ‖y + z‖ ≤ R ∧ ‖y + z₀‖ ≤ R :=
    ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
  have hball : ∀ᵐ y ∂ν, ‖y‖ < ρ :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy => by simpa using hy
  have hcov_pt (y y' : ℂ) (hy : ‖y + z‖ ≤ R) (hy' : ‖y' + z‖ ≤ R) (hy₀ : ‖y + z₀‖ ≤ R) (hy₀' : ‖y' + z₀‖ ≤ R) :
      |(∫ ω, Xc ω (y + z) r * Xc ω (y' + z) r ∂P) - (∫ ω, Xc ω (y + z₀) r * Xc ω (y' + z₀) r ∂P)| ≤ C := by
    have h1 := circleField_covariance_le_log P X hX Xc hXc R r hR hr _ _ hy hy'
    have h2 := circleField_covariance_ge_log P X hX Xc hXc R r hR hr _ _ hy hy'
    have h3 := circleField_covariance_le_log P X hX Xc hXc R r hR hr _ _ hy₀ hy₀'
    have h4 := circleField_covariance_ge_log P X hX Xc hXc R r hR hr _ _ hy₀ hy₀'
    rw [show (y + z) - (y' + z) = (y + z₀) - (y' + z₀) by ring] at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hcov : ∀ᵐ q ∂ν.prod ν, |(∫ ω, Xc ω (q.1 + z) r * Xc ω (q.2 + z) r ∂P) - (∫ ω, Xc ω (q.1 + z₀) r * Xc ω (q.2 + z₀) r ∂P)| ≤ C := by
    rw [show ν.prod ν = (volume.prod volume).restrict (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : ℂ) ρ) from Measure.prod_restrict _ _ _ _]
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)] with q hq
    have h1 := hin q.1 (by simpa using hq.1); have h2 := hin q.2 (by simpa using hq.2)
    exact hcov_pt q.1 q.2 h1.1 h2.1 h1.2 h2.2
  have hdiag : ∀ᵐ y ∂ν, |(∫ ω, Xc ω (y + z) r ^ 2 ∂P) - (∫ ω, Xc ω (y + z₀) r ^ 2 ∂P)| ≤ C :=
    hball.mono fun y hy => by
      have h1 := hin y hy; simpa [pow_two] using hcov_pt y y h1.1 h1.1 h1.2 h1.2
  have hstep1 : (∫⁻ ω, fieldChaosMass P (fun ω y => Xc ω (y + z) r) ν (trW z) γ ω ^ p ∂P) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * |p ^ 2 - p|)) *
        ∫⁻ ω, fieldChaosMass P (fun ω y => Xc ω (y + z₀) r) ν (trW z) γ ω ^ p ∂P := by
    by_cases hp : p ≤ 0 ∨ 1 ≤ p
    · rw [abs_of_nonneg (by rcases hp with hp | hp <;> nlinarith)]
      exact (kahane_field_constant_trick P P _ _ (hfield z) (hfield z₀) ν (trW z) hh hhb γ C p hC hp hcov hdiag).2
    · push Not at hp
      rw [show |p ^ 2 - p| = p - p ^ 2 by rw [abs_of_neg (by nlinarith)]; ring]
      exact (kahane_field_constant_trick_concave P P _ _ (hfield z) (hfield z₀) ν (trW z) hh hhb γ C p hC ⟨hp.1, hp.2⟩ hcov hdiag).2
  have hwt (a b y : ℂ) (hy : ‖y + b‖ ≤ R) : (trW a y : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + R) ^ 4) * trW b y := by
    have hpos : 0 < normPlus (y + b) := lt_of_lt_of_le zero_lt_one (one_le_normPlus _)
    have hlow : 1 ≤ (1 + R) ^ 4 * normPlus (y + b) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hpos.le (max_le (by linarith) (by linarith)) 4
    dsimp only [trW]; rw [ENNReal.coe_mul, ENNReal.coe_mul, ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [show ((normPlus (y + a) ^ (-4 : ℝ)).toNNReal : ℝ≥0∞) = ENNReal.ofReal (normPlus (y + a) ^ (-4 : ℝ)) from rfl,
      show ((normPlus (y + b) ^ (-4 : ℝ)).toNNReal : ℝ≥0∞) = ENNReal.ofReal (normPlus (y + b) ^ (-4 : ℝ)) from rfl,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_one_of_one_le_of_nonpos (one_le_normPlus _) (by norm_num)).trans hlow)
  have hcmp (a b : ℂ) (h : ∀ᵐ y ∂ν, (trW a y : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + R) ^ 4) * trW b y) (ω : Ω) :
      fieldChaosMass P (fun ω y => Xc ω (y + z₀) r) ν (trW a) γ ω ≤
        ENNReal.ofReal ((1 + R) ^ 4) * fieldChaosMass P (fun ω y => Xc ω (y + z₀) r) ν (trW b) γ ω := by
    unfold fieldChaosMass; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (h.mono fun y hy => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hy zero_le)
  have h1 := hcmp z z₀ (hball.mono fun y hy => hwt z z₀ y (hin y hy).2)
  have h2 := hcmp z₀ z (hball.mono fun y hy => hwt z₀ z y (hin y hy).1)
  have hone : 1 ≤ ENNReal.ofReal ((1 + R) ^ 4) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
  have ha0 : ENNReal.ofReal ((1 + R) ^ 4) ≠ 0 := (lt_of_lt_of_le zero_lt_one hone).ne'
  have hstep2 : (∫⁻ ω, fieldChaosMass P (fun ω y => Xc ω (y + z₀) r) ν (trW z) γ ω ^ p ∂P) ≤
      ENNReal.ofReal ((1 + R) ^ 4) ^ |p| * ∫⁻ ω, fieldChaosMass P (fun ω y => Xc ω (y + z₀) r) ν (trW z₀) γ ω ^ p ∂P := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun ω => ?_
    rcases le_or_gt 0 p with hp | hp
    · rw [abs_of_nonneg hp, ← ennreal_mul_rpow_of_ne_zero_ne_top _ _ ha0 ENNReal.ofReal_ne_top p]
      exact ENNReal.rpow_le_rpow (h1 ω) hp
    · rw [abs_of_neg hp]
      have hax : ENNReal.ofReal ((1 + R) ^ 4) ^ p * fieldChaosMass P (fun ω y => Xc ω (y + z₀) r) ν (trW z) γ ω ^ p ≤
          fieldChaosMass P (fun ω y => Xc ω (y + z₀) r) ν (trW z₀) γ ω ^ p := by
        rw [← ennreal_mul_rpow_of_ne_zero_ne_top _ _ ha0 ENNReal.ofReal_ne_top p]
        exact ennreal_rpow_antitone_of_nonpos (h2 ω) hp.le
      calc _ = ENNReal.ofReal ((1 + R) ^ 4) ^ (-p) * (ENNReal.ofReal ((1 + R) ^ 4) ^ p * _) := by
              rw [← mul_assoc, ← ENNReal.rpow_add _ _ ha0 ENNReal.ofReal_ne_top, neg_add_cancel, ENNReal.rpow_zero, one_mul]
        _ ≤ _ := by gcongr
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 zero_le).trans_eq (mul_assoc _ _ _).symm)

end DOZZ.Proofs

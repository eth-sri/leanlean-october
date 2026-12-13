/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Annulus.PositiveBase
public import DOZZ.GMC.Annulus.BallCover
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

theorem regularizedGMC_reference_positive_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ p : ℝ) (hγ : 0 < γ) (hp : 1 < p) (hcrit : p < 4 / γ ^ 2)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C := by
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hstep : ∀ n : ℕ, ∀ p : ℝ, 1 < p → p ≤ (n : ℝ) + 2 → p < 4 / γ ^ 2 →
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
        gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C := by
    intro n
    induction n with
    | zero =>
      intro p hp hp2 hcrit
      exact regularizedGMC_reference_positive_moment_uniform_upto_two P X hX Xc hXc γ p hγ hp
        (by simpa only [Nat.cast_zero, zero_add] using hp2) hcrit hR hRsmall
    | succ n ih =>
      intro p hp hpn hcrit
      by_cases hsmall : p ≤ (n : ℝ) + 2
      · exact ih p hp hsmall hcrit
      have hq : 1 ≤ p - 1 := by linarith
      have hq0 : 0 < p - 1 := by linarith
      have hcritq : (p - 1) + 1 < 4 / γ ^ 2 := by linarith
      obtain ⟨C, hC, hRef⟩ := ih (p - 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by simp only [Nat.cast_add, Nat.cast_one] at hpn; linarith) (by linarith)
      set q := p - 1
      have hloc : ∀ {s t : ℝ}, 0 < s → s ≤ R → Real.exp (-t) ≤ s → ∀ z : ℂ, ‖z‖ ≤ R →
          gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) q ≤
            ENNReal.ofReal ((s / R) ^ gmcRootOrderExponent γ q) * C := fun {s t} hs hsR hcut z hz => by
        have hsc : Real.exp (-(t + Real.log (s / R))) = Real.exp (-t) * (R / s) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hs hR), inv_div]
        have hm : Real.exp (-t) * (R / s) ≤ R :=
          (mul_le_mul_of_nonneg_right hcut (div_nonneg hR.le hs.le)).trans_eq (by field_simp)
        have hr : 0 ≤ t + Real.log (s / R) :=
          neg_nonpos.mp (Real.exp_le_one_iff.mp (by rw [hsc]; linarith))
        rw [regularizedGMC_local_ball_moment_scale P X hX γ Xc hXc z hs hsR hR (by linarith)
          (by linarith) (by linarith) (by linarith) q]
        exact mul_le_mul' le_rfl (hRef _ hr)
      set a : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-gmcRootAnnularExponent γ q))
      set D : ℝ≥0∞ := ENNReal.ofReal (R ^ (-γ ^ 2 * q) * (2 : ℝ) ^ (γ ^ 2 * q))
      set Cd : ℝ≥0∞ := (D ^ (1 / q) * (1 - a ^ (1 / q))⁻¹ * C ^ (1 / q)) ^ q
      have hCd : Cd < ∞ := by
        have ha := ENNReal.rpow_lt_one (gmc_clipped_dyadic_ratio_lt_one γ q hγ hq0 hcritq) (one_div_pos.mpr hq0)
        have hd : 1 - a ^ (1 / q) ≠ 0 := fun h => (not_le_of_gt ha) (tsub_eq_zero_iff_le.mp h)
        exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hq0).le ENNReal.ofReal_ne_top)
            (ENNReal.inv_ne_top.mpr hd))
          (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hq0).le hC.ne)))
      set Cc : ℝ≥0∞ := (3 : ℝ≥0∞) ^ q *
        (gmcRootInnerConstant γ q R * C + ENNReal.ofReal (R ^ (-γ ^ 2 * q)) * C + Cd)
      have hCc : Cc < ∞ := ENNReal.mul_lt_top
        (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp)))
        (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC⟩, hCd⟩)
      let T : ℝ := Real.log (2 / R)
      let F : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * q)) *
        (Cc * gmcReferenceMeasure (Metric.ball 0 R))
      let B : ℝ≥0∞ := (gmcReferenceMeasure (Metric.ball (0 : ℂ) R)) ^ p *
        ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R)))
      have hchart : ∀ x ∈ Metric.ball (0 : ℂ) R, ‖x‖ ≤ R := fun x hx =>
        (show ‖x‖ < R by simpa only [Metric.mem_ball, dist_zero_right] using hx).le
      refine ⟨F + B, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hCc (measure_lt_top _ _)),
        ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr
          (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _))) ENNReal.ofReal_lt_top⟩, ?_⟩
      intro t ht
      by_cases hcut : 2 * Real.exp (-t) ≤ R
      · have h := regularizedGMC_positive_moment_le_clipped P X hX Xc hXc γ R t p hR.le ht
          (by linarith) (Metric.ball 0 R) Metric.isOpen_ball.measurableSet hchart
        have hb : (∫⁻ u in Metric.ball (0 : ℂ) R, ∫⁻ ω,
            (∫⁻ x in Metric.ball (0 : ℂ) R, ENNReal.ofReal
              ((max ‖x - u‖ (Real.exp (-t))) ^ (-γ ^ 2)) ∂regularizedGMC P Xc γ t ω) ^ q
                ∂P ∂gmcReferenceMeasure) ≤ Cc * gmcReferenceMeasure (Metric.ball 0 R) := by
          refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u hu => ?_).trans_eq
            (by rw [lintegral_const, Measure.restrict_apply_univ])
          have hu' := hchart u hu
          let I : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((Real.exp (-t)) ^ (-γ ^ 2)) *
            regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))
          let O : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (R ^ (-γ ^ 2)) *
            regularizedGMC P Xc γ t ω (Metric.ball 0 R)
          let S : Ω → ℝ≥0∞ := fun ω => ∑' k : ℕ,
            gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u k
          have hI : Measurable (fun ω => I ω ^ q) := ENNReal.continuous_rpow_const.measurable.comp
            (measurable_const.mul ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
              (regularizedGMC_measurable P X hX Xc hXc γ t)))
          have hO : Measurable (fun ω => O ω ^ q) := ENNReal.continuous_rpow_const.measurable.comp
            (measurable_const.mul ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
              (regularizedGMC_measurable P X hX Xc hXc γ t)))
          have hOb : (∫⁻ ω, O ω ^ q ∂P) ≤ ENNReal.ofReal (R ^ (-γ ^ 2 * q)) * C := by
            simp only [O, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl (hRef t ht)
          have hIb : (∫⁻ ω, I ω ^ q ∂P) ≤ gmcRootInnerConstant γ q R * C := by
            let δ := Real.exp (-t)
            let ξ := gmcRootOrderExponent γ q
            have hδ : 0 < δ := Real.exp_pos _
            have heI : (∫⁻ ω, I ω ^ q ∂P) = ENNReal.ofReal (δ ^ (-γ ^ 2 * q)) *
                gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball u (2 * δ)) q := by
              simp only [I, δ, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
                ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ _), ← Real.rpow_mul hδ.le]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
            rw [heI]
            have h1 := mul_le_mul' (le_refl (ENNReal.ofReal (δ ^ (-γ ^ 2 * q))))
              (hloc (mul_pos two_pos hδ) hcut (by dsimp [δ]; linarith [Real.exp_pos (-t)]) u hu')
            have hecoef : δ ^ (-γ ^ 2 * q) * ((2 * δ) / R) ^ ξ =
                (2 : ℝ) ^ ξ * R ^ (-ξ) * δ ^ (ξ - γ ^ 2 * q) := by
              rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by norm_num) hδ.le,
                div_eq_mul_inv, ← Real.rpow_neg hR.le, sub_eq_add_neg, Real.rpow_add hδ]; ring_nf
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), hecoef] at h1
            have hp1 : δ ^ (ξ - γ ^ 2 * q) ≤ 1 := Real.rpow_le_one hδ.le (by dsimp [δ]; linarith)
              (gmcRootAnnularExponent_pos γ q hγ hq0 hcritq).le
            exact h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
              ((mul_le_mul_of_nonneg_left hp1 (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (Real.rpow_nonneg hR.le _))).trans_eq (mul_one _))) le_rfl)
          have hSb : (∫⁻ ω, S ω ^ q ∂P) ≤ Cd := by
            let Fn : ℕ → Ω → ℝ≥0∞ := fun k ω =>
              gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u k
            have hFn (k : ℕ) : (∫⁻ ω, Fn k ω ^ q ∂P) ≤ D * a ^ k * C := by
              by_cases ha : Real.exp (-t) ≤ gmcDyadicRadius R k
              · have hk : 0 < gmcDyadicRadius R k := by unfold gmcDyadicRadius; positivity
                have hkR : gmcDyadicRadius R k ≤ R := by
                  unfold gmcDyadicRadius
                  exact (div_le_iff₀ (by positivity)).mpr
                    ((mul_one R).symm.le.trans (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hR.le))
                have hk1 : 0 < gmcDyadicRadius R (k + 1) := by unfold gmcDyadicRadius; positivity
                have he : (∫⁻ ω, Fn k ω ^ q ∂P) =
                    ENNReal.ofReal ((gmcDyadicRadius R (k + 1)) ^ (-γ ^ 2 * q)) *
                      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball u (gmcDyadicRadius R k)) q := by
                  simp only [Fn, gmcClippedDyadicTerm, ite_eq_left ha,
                    ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
                    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hk1 _), ← Real.rpow_mul hk1.le]
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
                rw [he]
                have h1 := mul_le_mul' (le_refl (ENNReal.ofReal ((gmcDyadicRadius R (k + 1)) ^ (-γ ^ 2 * q))))
                  (hloc hk hkR ha u hu')
                rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hk1.le _),
                  gmc_dyadic_weight_scale_eq_geometric γ q (gmcRootOrderExponent γ q) R hR k,
                  ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h1
                exact h1
              · simp only [Fn, gmcClippedDyadicTerm, ite_eq_right ha, ENNReal.zero_rpow_of_pos hq0,
                  lintegral_zero]; exact zero_le
            have hrb (k : ℕ) : (∫⁻ ω, Fn k ω ^ q ∂P) ^ (1 / q) ≤
                D ^ (1 / q) * (a ^ (1 / q)) ^ k * C ^ (1 / q) := by
              have h1 := ENNReal.rpow_le_rpow (hFn k) (one_div_pos.mpr hq0).le
              rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le,
                ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le] at h1
              exact h1.trans_eq (by
                rw [show (a ^ k) ^ (1 / q) = (a ^ (1 / q)) ^ k by
                  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
                  congr 1; ring])
            have hs1 : (∑' k : ℕ, (∫⁻ ω, Fn k ω ^ q ∂P) ^ (1 / q)) ≤
                D ^ (1 / q) * (1 - a ^ (1 / q))⁻¹ * C ^ (1 / q) := by
              have h1 := ENNReal.tsum_le_tsum hrb
              rwa [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at h1
            exact (lintegral_tsum_rpow_le_root_moments_power P Fn
              (fun k => (measurable_regularizedGMC_clipped_dyadic_term P X hX Xc hXc γ R t u k).aemeasurable)
              q hq).trans (ENNReal.rpow_le_rpow hs1 hq0.le)
          calc _ ≤ ∫⁻ ω, (3 : ℝ≥0∞) ^ q * (I ω ^ q + O ω ^ q + S ω ^ q) ∂P := lintegral_mono fun ω =>
                (ENNReal.rpow_le_rpow (gmc_clipped_mass_le_dyadic
                  (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) hR (Real.exp_pos _) u
                  (Metric.ball 0 R)) hq0.le).trans (by
                  simpa [Fin.sum_univ_succ, add_assoc] using
                    ennreal_finset_sum_rpow_le_card_rpow_sum (Finset.univ : Finset (Fin 3))
                      ⟨0, Finset.mem_univ 0⟩ ![I ω, O ω, S ω] q hq0.le)
            _ = (3 : ℝ≥0∞) ^ q * ((∫⁻ ω, I ω ^ q ∂P) + (∫⁻ ω, O ω ^ q ∂P) + (∫⁻ ω, S ω ^ q ∂P)) := by
                rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp)),
                  lintegral_add_left' (hI.add hO).aemeasurable, lintegral_add_left' hI.aemeasurable]
            _ ≤ Cc := mul_le_mul' le_rfl (add_le_add (add_le_add hIb hOb) hSb)
        exact (h.trans (mul_le_mul' le_rfl hb)).trans (le_add_of_nonneg_right zero_le)
      · have htT : t ≤ T := by
          have he : Real.exp (-T) = R / 2 := by
            dsimp [T]; rw [Real.exp_neg, Real.exp_log (div_pos two_pos hR), inv_div]
          exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp (by rw [he]; linarith))).le
        exact (regularizedGMC_coarse_chart_moment_upper P X hX Xc hXc γ R T p hR.le (by linarith)
          (Metric.ball 0 R) Metric.isOpen_ball.measurableSet hchart t ht htT).trans
            (le_add_of_nonneg_left zero_le)
  obtain ⟨n, hn⟩ := exists_nat_gt p
  exact hstep n p hp (by linarith [Nat.cast_nonneg (α := ℝ) n]) hcrit

theorem regularizedGMC_reference_moment_uniform_nonnegative
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ p : ℝ) (hγ : 0 < γ) (hp : 0 ≤ p) (hcrit : p < 4 / γ ^ 2)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C := by
  by_cases hp1 : p ≤ 1
  · exact ⟨gmcRootSubunitReference R, gmcRootSubunitReference_lt_top R, fun t _ =>
      regularizedGMC_subunit_moment_uniform P X hX Xc hXc γ t p hp hp1
        (Metric.ball 0 R) Metric.isOpen_ball.measurableSet⟩
  · exact regularizedGMC_reference_positive_moment_uniform P X hX Xc hXc γ p hγ
      (lt_of_not_ge hp1) hcrit hR hRsmall

theorem gmc_reference_nonnegative_moment_finite
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ p : ℝ) (hγ : 0 < γ) (hp : 0 ≤ p) (hcrit : p < 4 / γ ^ 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    gmcMassMoment P M (Metric.ball 0 R) p < ∞ := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  by_cases hp1 : p ≤ 1
  · exact (gmc_mass_subunit_moment_bound P X hX γ M hM (Metric.ball 0 R) hp hp1).trans_lt
      (ENNReal.add_lt_top.mpr ⟨by simp, measure_lt_top _ _⟩)
  have hp' : 1 < p := lt_of_not_ge hp1
  obtain ⟨Xc, hXc, hlimit⟩ := hM.2
  obtain ⟨C, hC, hbound⟩ := regularizedGMC_reference_positive_moment_uniform
    P X hX Xc hXc γ p hγ hp' hcrit hR hRsmall
  let f : ℕ → BoundedContinuousFunction ℂ ℝ := fun k => openBallApprox 0 R k
  let F : ℕ → Ω → ℝ := fun k ω => ∫ x, f k x ∂M ω
  have hcut (k n : ℕ) : AEMeasurable (fun ω => ∫ x, f k x ∂regularizedGMC P Xc γ n ω) P :=
    regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ n
      (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet
      (fun x hx => by have : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx; linarith)
      (f k) (f k).continuous.measurable
      (boundedContinuousFunction_eq_zero_off_tsupport_subset (f k) (Metric.closedBall 0 R)
        (openBallApprox_tsupport_subset 0 R k))
  have hconv (k : ℕ) : TendstoInMeasure P
      (fun n : ℕ => fun ω => ∫ x, f k x ∂regularizedGMC P Xc γ n ω) atTop (F k) :=
    (hlimit (f k)).comp tendsto_natCast_atTop_atTop
  have hF (k : ℕ) : AEMeasurable (F k) P := (hconv k).aemeasurable (hcut k)
  have hFn (k : ℕ) (ω : Ω) : 0 ≤ F k ω :=
    integral_nonneg fun x => (openBallApproxFun_bounds 0 R k x).1
  have hfirst (k : ℕ) : (∫⁻ ω, ENNReal.ofReal (F k ω) ^ p ∂P) ≤ C :=
    lintegral_ennreal_rpow_le_of_tendstoInMeasure P _ (F k) p C (hconv k)
      (fun n => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (ENNReal.measurable_ofReal.comp_aemeasurable ((hcut k n).max aemeasurable_const)))
      (ae_of_all P (hFn k)) (fun n => (lintegral_mono_ae (by
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hfin
        let _ := hfin
        rw [max_eq_left (integral_nonneg fun x => (openBallApproxFun_bounds 0 R k x).1)]
        exact ENNReal.rpow_le_rpow
          (gmc_ball_approx_ofReal_integral_le_mass (regularizedGMC P Xc γ n ω) 0 R k) (by linarith))).trans
        (hbound n (Nat.cast_nonneg n)))
  let G : Ω → ℝ := fun ω => (M ω (Metric.ball 0 R)).toReal
  have hf := lintegral_ennreal_rpow_le_of_tendstoInMeasure P F G p C
    (tendstoInMeasure_of_tendsto_ae (fun k => (hF k).aestronglyMeasurable) (by
      filter_upwards with ω; let _ := hM.1 ω
      simpa only [F, f, G, measureReal_def] using openBallApprox_integral_tendsto 0 R (M ω)))
    (fun k => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (ENNReal.measurable_ofReal.comp_aemeasurable ((hF k).max aemeasurable_const)))
    (ae_of_all P fun _ => ENNReal.toReal_nonneg)
    (fun k => by simpa only [max_eq_left (hFn k _)] using hfirst k)
  have he : (∫⁻ ω, ENNReal.ofReal (G ω) ^ p ∂P) = gmcMassMoment P M (Metric.ball 0 R) p :=
    lintegral_congr fun ω => by
      let _ := hM.1 ω; change ENNReal.ofReal ((M ω (Metric.ball 0 R)).toReal) ^ p = _
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
  change (∫⁻ ω, ENNReal.ofReal (G ω) ^ p ∂P) ≤ C at hf
  rw [he] at hf; exact hf.trans_lt hC

end DOZZ.Proofs

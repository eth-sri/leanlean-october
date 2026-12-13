/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.LaplaceTail
public import DOZZ.GMC.SharpMoments.ReverseJensen

/-! # Gaussian decay of cutoff Laplace transforms at bounded cutoff -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- At cutoffs in a bounded range, the Laplace transform of a reference-ball mass has Gaussian
decay in the logarithmic level, uniformly in the cutoff. -/
theorem cutoffLaplace_le_gaussian_bounded_cutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hγ : 0 < γ)
    (R T : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hT : 0 ≤ T) :
    ∃ A c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → r ≤ T → ∀ x : ℝ, 0 ≤ x →
      cutoffLaplace P Xc γ r (Metric.ball 0 R) x ≤ A * Real.exp (-c * x ^ 2) := by
  let _ : IsProbabilityMeasure P := hX.1
  set D : Set ℂ := Metric.ball (0 : ℂ) R
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hD0 : gmcReferenceMeasure D ≠ 0 := by
    have hv := congrArg (fun μ : Measure ℂ => μ Set.univ)
      (gmcReferenceMeasure_restrict_unit_chart D hDm fun x hx => (mem_ball_zero_iff.mp hx).le.trans hR1)
    simp only [Measure.restrict_apply_univ] at hv
    exact (hv ▸ Metric.measure_ball_pos volume 0 hR).ne'
  have hDtop : gmcReferenceMeasure D ≠ ⊤ :=
    ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))
  have hVpos : 0 < T + gmcCircleChartRemainder R := add_pos_of_nonneg_of_pos hT
    (add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
  set b : ℝ := γ ^ 2 * (T + gmcCircleChartRemainder R) / 2
  set a : ℝ := b - Real.log (gmcReferenceMeasure D).toReal
  have hbpos : 0 < b := div_pos (mul_pos (pow_pos hγ 2) hVpos) two_pos
  set c : ℝ := min (1 / (32 * b)) (1 / 8)
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  refine ⟨Real.exp (a ^ 2 / (4 * b)) + 1 + Real.exp (c * (2 * a) ^ 2), c, hc0, fun r hr0 hrT x hx0 => ?_⟩
  set E : ℝ := Real.exp (-c * x ^ 2)
  have hE0 : 0 < E := Real.exp_pos _
  by_cases hax : a < x / 2
  · have hmom (q : ℝ) (hq : 0 < q) : ∫⁻ ω, (regularizedGMC P Xc γ r ω D) ^ (-q) ∂P ≤
        ENNReal.ofReal (Real.exp (a * q + b * q ^ 2)) := by
      refine (regularizedGMC_inverse_moment_le_variance P X hX Xc hXc γ r q (T + gmcCircleChartRemainder R) hq D hDm hD0 hDtop
        fun y hy => gmcCircle_variance_le_coarse_chart P X hX Xc hXc R r T hR.le hr0 hrT y (mem_ball_zero_iff.mp hy).le).trans
        (le_of_eq ?_)
      have hσ : 0 < (gmcReferenceMeasure D).toReal := ENNReal.toReal_pos hD0 hDtop
      rw [← ENNReal.ofReal_toReal hDtop, ENNReal.ofReal_rpow_of_pos hσ,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hσ.le _), Real.rpow_def_of_pos hσ, ← Real.exp_add]
      congr 2; dsimp [a, b]; ring
    have hLap : cutoffLaplace P Xc γ r D x ≤ Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) + Real.exp (-Real.exp (x / 2)) := by
      have hm := measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r D hDm
      have hset : MeasurableSet {ω | (regularizedGMC P Xc γ r ω D).toReal ≤ Real.exp (-(x / 2))} :=
        measurableSet_le hm measurable_const
      have hint : Integrable (fun ω => Real.exp (-(Real.exp x) * (regularizedGMC P Xc γ r ω D).toReal)) P :=
        Integrable.of_bound (C := 1) (Real.measurable_exp.comp (hm.const_mul _)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact cutoffLaplace_integrand_le_one _ _ (Real.exp_pos x).le ENNReal.toReal_nonneg)
      have hind : Integrable ({ω | (regularizedGMC P Xc γ r ω D).toReal ≤ Real.exp (-(x / 2))}.indicator (1 : Ω → ℝ)) P :=
        (integrable_const 1).indicator hset
      have hL1 : cutoffLaplace P Xc γ r D x ≤ P.real {ω | (regularizedGMC P Xc γ r ω D).toReal ≤ Real.exp (-(x / 2))} +
          Real.exp (-Real.exp (x / 2)) := by
        calc cutoffLaplace P Xc γ r D x
            ≤ ∫ ω, ({ω | (regularizedGMC P Xc γ r ω D).toReal ≤ Real.exp (-(x / 2))}.indicator (1 : Ω → ℝ) ω +
                Real.exp (-Real.exp (x / 2))) ∂P := integral_mono hint (hind.add (integrable_const _)) fun ω => by
                  by_cases hω : (regularizedGMC P Xc γ r ω D).toReal ≤ Real.exp (-(x / 2))
                  · rw [Set.indicator_of_mem hω, Pi.one_apply]
                    linarith [cutoffLaplace_integrand_le_one _ _ (Real.exp_pos x).le (ENNReal.toReal_nonneg (a := regularizedGMC P Xc γ r ω D)),
                      Real.exp_pos (-Real.exp (x / 2))]
                  · rw [Set.indicator_of_notMem hω, zero_add]
                    refine Real.exp_le_exp.mpr ?_
                    have hmul := mul_lt_mul_of_pos_left (not_le.mp hω) (Real.exp_pos x)
                    rw [← Real.exp_add, show x + -(x / 2) = x / 2 by ring] at hmul; linarith
          _ = _ := by rw [integral_add hind (integrable_const _), integral_indicator_one hset]; simp
      have hchernoff := measure_le_exp_neg_of_negMoment P _
        ((Measure.measurable_coe hDm).comp (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable a b hbpos hmom (x / 2) hax
      have hsub : P {ω | (regularizedGMC P Xc γ r ω D).toReal ≤ Real.exp (-(x / 2))} ≤
          P {ω | regularizedGMC P Xc γ r ω D ≤ ENNReal.ofReal (Real.exp (-(x / 2)))} :=
        measure_mono_ae ((regularizedGMC_finite_ae P X hX Xc hXc γ r).mono fun ω _ h =>
          (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr h)
      have htail : P.real {ω | (regularizedGMC P Xc γ r ω D).toReal ≤ Real.exp (-(x / 2))} ≤
          Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsub.trans hchernoff)).trans_eq (ENNReal.toReal_ofReal (Real.exp_pos _).le)
      linarith
    have hshift : Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) ≤ Real.exp (a ^ 2 / (4 * b)) * Real.exp (-(x ^ 2 / (32 * b))) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h : a ^ 2 / (4 * b) + -(x ^ 2 / (32 * b)) - (-(x / 2 - a) ^ 2 / (4 * b)) = (x - 4 * a) ^ 2 / (32 * b) := by grind
      linarith [show 0 ≤ (x - 4 * a) ^ 2 / (32 * b) by positivity]
    have hdbl : Real.exp (-Real.exp (x / 2)) ≤ Real.exp (-(x ^ 2 / 8)) := Real.exp_le_exp.mpr <| by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith)
      have : (x / 2) ^ 2 / 2 = x ^ 2 / 8 := by ring
      linarith
    have h4 : Real.exp (-(x ^ 2 / (32 * b))) ≤ E := Real.exp_le_exp.mpr <| by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (32 * b)) (1 / 8)) (sq_nonneg x)
      have : 1 / (32 * b) * x ^ 2 = x ^ 2 / (32 * b) := by ring
      linarith
    have h5 : Real.exp (-(x ^ 2 / 8)) ≤ E := Real.exp_le_exp.mpr <| by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (32 * b)) (1 / 8)) (sq_nonneg x)
      have : (1 / 8 : ℝ) * x ^ 2 = x ^ 2 / 8 := by ring
      linarith
    have h6 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (a ^ 2 / (4 * b))).le
    have h7 : 0 ≤ Real.exp (c * (2 * a) ^ 2) * E := by positivity
    linarith
  · have h1 : 1 ≤ Real.exp (c * (2 * a) ^ 2) * E := by
      rw [← Real.exp_add]; apply Real.one_le_exp
      linarith [mul_nonneg hc0.le (sub_nonneg.mpr (pow_le_pow_left₀ hx0 (show x ≤ 2 * a by linarith) 2))]
    have h2 : 0 ≤ Real.exp (a ^ 2 / (4 * b)) * E := by positivity
    linarith [cutoffLaplace_le_one P X hX Xc γ r D x]

end DOZZ.Proofs

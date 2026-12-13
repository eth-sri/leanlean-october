/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.GMC.Moments.CircleScale
public import DOZZ.GFFStructure.PoissonEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

private theorem originCircleLateralL2_covariance_kernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (x y : ℂ) (r s : ℝ)
    (hx : ρ ≤ ‖x‖ - Real.exp (-r)) (hy : σ ≤ ‖y‖ - Real.exp (-s)) :
    covariance (originCircleLateralL2 hc ρ x r) (originCircleLateralL2 hc σ y s) P =
      ∫ w, ∫ v, gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v
        ∂circleMeasure y s ∂circleMeasure x r := by
  let _ : IsProbabilityMeasure P := hX.1
  have hinner_cov : ∀ w, ρ ≤ ‖w‖ → covariance (circleAverageL2 hc (0, clampedLogRadius ρ w))
      (originCircleRadialL2 hc σ y s) P = ∫ v, originRadialCovariance (-Real.log ‖w‖) v ∂circleMeasure y s := fun w hw => by
    rw [covariance_comm, originCircleRadialL2_covariance P X Xc hX hc σ hσ]
    refine integral_congr_ae ?_
    filter_upwards [circle_norm_lower_ae y s σ hy] with v hv
    rw [covariance_comm, covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
      clampedLogRadius_eq ρ w hw, clampedLogRadius_eq σ v hv, origin_circle_radial_covariance X Xc hX hc]
  have hdbl : covariance (originCircleRadialL2 hc ρ x r) (originCircleRadialL2 hc σ y s) P =
      ∫ w, ∫ v, originRadialCovariance (-Real.log ‖w‖) v ∂circleMeasure y s ∂circleMeasure x r := by
    rw [originCircleRadialL2_covariance P X Xc hX hc ρ hρ]
    exact integral_congr_ae (by filter_upwards [circle_norm_lower_ae x r ρ hx] with w hw using hinner_cov w hw)
  have hr_int : Integrable (fun w => ∫ v, originRadialCovariance (-Real.log ‖w‖) v ∂circleMeasure y s) (circleMeasure x r) := by
    refine ((innerSL ℝ (originCircleRadialL2 hc σ y s)).integrable_comp
      (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r)).congr ?_
    filter_upwards [circle_norm_lower_ae x r ρ hx] with w hw
    change inner ℝ (originCircleRadialL2 hc σ y s) (circleAverageL2 hc (0, clampedLogRadius ρ w)) = _
    rw [real_inner_comm]
    have he := covariance_L2_eq (circleAverageL2 hc (0, clampedLogRadius ρ w)) (originCircleRadialL2 hc σ y s)
    rw [circleAverageL2_integral_eq_zero P X Xc hX hc, zero_mul, sub_zero] at he
    rw [← he, hinner_cov w hw]
  have hg_int : Integrable (fun w => ∫ v, gffKernel w v ∂circleMeasure y s) (circleMeasure x r) := by
    simp_rw [integral_gffKernel_circleMeasure]
    exact integrable_continuous_circleMeasure x r _
      (((continuous_const.max (continuous_const.sub continuous_id).norm).log
        fun _ => ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ _))).neg.add
          CirclePotential.continuous_log_normPlus |>.add continuous_const)
  rw [originCircleLateralL2_covariance_expansion P X Xc hX hc ρ σ hρ hσ x y r s hx hy,
    covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
    circleAverage_covariance_integral P X Xc hX hc, hdbl, ← integral_sub hg_int hr_int]
  refine integral_congr_ae (ae_of_all _ fun w => (integral_sub (integrable_gffKernel_circleMeasure y w s) ?_).symm)
  refine (integrable_continuous_circleMeasure y s
    (fun v => min (-Real.log ‖w‖) (clampedLogRadius σ v) + max 0 (-(-Real.log ‖w‖)) + max 0 (-clampedLogRadius σ v))
    (((continuous_const.min (continuous_clampedLogRadius σ hσ)).add continuous_const).add
      (continuous_const.max (continuous_clampedLogRadius σ hσ).neg))).congr ?_
  filter_upwards [circle_norm_lower_ae y s σ hy] with v hv
  dsimp [originRadialCovariance]; rw [clampedLogRadius_eq σ v hv, neg_neg]

theorem originLateralCircleRegularization_dilation_fdd_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ c ε : ℝ) (hρ : 0 < ρ) (hcpos : 0 < c) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (n : ℕ) (xs : Fin n → ℂ) (hxs : ∀ i, xs i ∈ originLateralChart ρ) :
    P.map (fun ω i => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * xs i)) =
      P.map (fun ω i => originLateralCircleRegularization Xc ρ ω ε (xs i)) := by
  classical
  have hdl : ∀ ρ' (x : ℂ) r, ρ' ≤ ‖x‖ - Real.exp (-r) → c * ρ' ≤ ‖(c : ℂ) * x‖ - Real.exp (-(r - Real.log c)) := fun ρ' x r hx => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos,
      show Real.exp (-(r - Real.log c)) = c * Real.exp (-r) by rw [show -(r - Real.log c) = Real.log c + -r by ring, Real.exp_add, Real.exp_log hcpos],
      ← mul_sub]
    exact mul_le_mul_of_nonneg_left hx hcpos.le
  let p : Fin n → OriginCircleCutoff := fun i => ⟨(ρ, xs i, Real.log (1 / ε)), hρ, originLateralChart_cutoff_lower ρ ε (xs i) (hxs i) hε hερ⟩
  let dp : Fin n → OriginCircleCutoff := fun i => ⟨(c * (p i).val.1, (c * (p i).val.2.1, (p i).val.2.2 - Real.log c)),
    mul_pos hcpos (p i).property.1, hdl _ _ _ (p i).property.2⟩
  have hr : Real.log (1 / (c * ε)) = Real.log (1 / ε) - Real.log c := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hcpos.ne' hε.ne']; ring
  have hcov_eq : ∀ a b : OriginCircleCutoff,
      covariance (originCircleLateralL2 hc (c * a.val.1) (c * a.val.2.1) (a.val.2.2 - Real.log c))
        (originCircleLateralL2 hc (c * b.val.1) (c * b.val.2.1) (b.val.2.2 - Real.log c)) P =
      covariance (originCircleLateralL2 hc a.val.1 a.val.2.1 a.val.2.2)
        (originCircleLateralL2 hc b.val.1 b.val.2.1 b.val.2.2) P := fun a b => by
    let _ : IsProbabilityMeasure (circleMeasure b.val.2.1 b.val.2.2) := circleMeasure_isProbability _ _
    let F : ℂ → ℂ → ℝ := fun w v => gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v
    have hF : Measurable (fun z : ℂ × ℂ => F z.1 z.2) := by dsimp [F, gffKernel, originRadialCovariance, normPlus]; fun_prop
    have hscale : Measurable (fun z : ℂ => (c : ℂ) * z) := by fun_prop
    have hinner (w : ℂ) : (∫ v, F w v ∂circleMeasure (c * b.val.2.1) (b.val.2.2 - Real.log c)) =
        ∫ v, F w (c * v) ∂circleMeasure b.val.2.1 b.val.2.2 := by
      rw [circleMeasure_scale hcpos]
      exact integral_map hscale.aemeasurable ((hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
    have ho : Measurable (fun w => ∫ v, F w (c * v) ∂circleMeasure b.val.2.1 b.val.2.2) :=
      (hF.comp (f := fun z : ℂ × ℂ => (z.1, (c : ℂ) * z.2)) (measurable_fst.prodMk (hscale.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
    rw [originCircleLateralL2_covariance_kernel P X Xc hX hc _ _ (mul_pos hcpos a.property.1) (mul_pos hcpos b.property.1)
        _ _ _ _ (hdl _ _ _ a.property.2) (hdl _ _ _ b.property.2),
      originCircleLateralL2_covariance_kernel P X Xc hX hc _ _ a.property.1 b.property.1 _ _ _ _ a.property.2 b.property.2]
    change (∫ w, ∫ v, F w v ∂circleMeasure (c * b.val.2.1) (b.val.2.2 - Real.log c) ∂circleMeasure (c * a.val.2.1) (a.val.2.2 - Real.log c)) = _
    simp_rw [hinner]; rw [circleMeasure_scale hcpos, integral_map hscale.aemeasurable ho.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [circle_norm_lower_ae _ _ _ a.property.2] with w hw
    refine integral_congr_ae ?_
    let _ : NullSingletonClass (circleMeasure b.val.2.1 b.val.2.2) := circleMeasure_noAtoms _ _
    filter_upwards [circle_norm_lower_ae _ _ _ b.property.2, (circleMeasure b.val.2.1 b.val.2.2).ae_ne w] with v hv hsep
    exact origin_lateralKernel_dilation (c : ℂ) w v (by exact_mod_cast hcpos.ne')
      (norm_pos_iff.mp (a.property.1.trans_le hw)) (norm_pos_iff.mp (b.property.1.trans_le hv)) hsep.symm
  have hfdd : P.map (fun ω i => originCircleLateralL2 hc (c * (p i).val.1) (c * (p i).val.2.1) ((p i).val.2.2 - Real.log c) ω) =
      P.map (fun ω i => originCircleLateralL2 hc (p i).val.1 (p i).val.2.1 (p i).val.2.2 ω) :=
    map_eq_of_centeredJointlyGaussian_of_covariance_eq
      (originCircleLateralL2_centeredJointlyGaussian P X Xc hX hc n dp)
      (originCircleLateralL2_centeredJointlyGaussian P X Xc hX hc n p) fun i j => by
        simpa only [gaussianCovariance, covariance, originCircleLateralL2_integral_eq_zero P X Xc hX hc,
          mul_pos hcpos (p i).property.1, mul_pos hcpos (p j).property.1, (p i).property.1, (p j).property.1, sub_zero]
          using hcov_eq (p i) (p j)
  calc _ = P.map (fun ω i => originCircleLateralL2 hc (c * ρ) (c * xs i) (Real.log (1 / ε) - Real.log c) ω) :=
          Measure.map_congr <| by
            filter_upwards [ae_all_iff.mpr fun i => clampedCircleLateralSample_ae_eq P X Xc hX hc hm (c * ρ)
              (mul_pos hcpos hρ) (c * xs i) (Real.log (1 / (c * ε)))] with ω hω
            exact funext fun i => by rw [← hr]; exact (hω i).symm
    _ = _ := hfdd
    _ = _ := Measure.map_congr <| by
          filter_upwards [ae_all_iff.mpr fun i => clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ (xs i) (Real.log (1 / ε))]
            with ω hω using funext hω

theorem originLateralCircleRegularization_dilation_variance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ c ε : ℝ) (hρ : 0 < ρ) (hcpos : 0 < c) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (x : ℂ) (hx : x ∈ originLateralChart ρ) :
    gaussianVariance P (fun ω => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * x)) =
      gaussianVariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x) := by
  have hs := congrArg (fun μ : Measure (Fin 1 → ℝ) => ∫ v, (v 0) ^ 2 ∂μ)
    (originLateralCircleRegularization_dilation_fdd_law P X Xc hX hc hm ρ c ε hρ hcpos hε hερ 1 (fun _ => x) (fun _ => hx))
  have hml : Measurable (fun ω (_ : Fin 1) => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * x)) :=
    measurable_pi_iff.mpr fun _ => (originLateralCircleRegularization_measurableAtScale Xc hm (c * ρ)
      (mul_pos hcpos hρ) (c * ε)).comp (measurable_id.prodMk measurable_const)
  have hmr : Measurable (fun ω (_ : Fin 1) => originLateralCircleRegularization Xc ρ ω ε x) :=
    measurable_pi_iff.mpr fun _ => (originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ ε).comp
      (measurable_id.prodMk measurable_const)
  rw [integral_map hml.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable,
    integral_map hmr.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable] at hs
  simpa only [gaussianVariance, gaussianCovariance, pow_two] using hs

theorem logRadiusProjection_inversion (F : Measure ℂ) :
    (F.map (fun z : ℂ => z⁻¹)).map (fun z => -Real.log ‖z‖) =
      (F.map (fun z => -Real.log ‖z‖)).map (fun s : ℝ => -s) := by
  have hm : Measurable (fun z : ℂ => -Real.log ‖z‖) := by fun_prop
  rw [Measure.map_map hm measurable_inv, Measure.map_map measurable_neg hm]
  congr 1; funext z; simp only [Function.comp_apply, norm_inv, Real.log_inv]

theorem logRadiusProjection_dilation (F : Measure ℂ) (hF : F {0} = 0) (c : ℝ) (hc : 0 < c) :
    (F.map (fun z : ℂ => (c : ℂ) * z)).map (fun z => -Real.log ‖z‖) =
      (F.map (fun z => -Real.log ‖z‖)).map (fun s : ℝ => s - Real.log c) := by
  have hm : Measurable (fun z : ℂ => -Real.log ‖z‖) := by fun_prop
  rw [Measure.map_map hm (by fun_prop), Measure.map_map (by fun_prop) hm]
  refine Measure.map_congr ?_
  filter_upwards [ae_iff.mpr (by simpa only [not_not, ofPred_eq_eq_singleton] using hF)] with z hz
  dsimp only [Function.comp_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hz)]; ring

theorem originLateralPlaneDensity_dilation (c : ℝ) (hc : 0 < c) (x : ℂ) :
    originLateralPlaneDensity (c * x) = c ^ (-2 : ℝ) * originLateralPlaneDensity x := by
  unfold originLateralPlaneDensity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg x)]

theorem originLateralChart_dilation_mem (ρ c : ℝ) (hc : 0 < c) (x : ℂ) :
    (c : ℂ) * x ∈ originLateralChart (c * ρ) ↔ x ∈ originLateralChart ρ := by
  change 2 * (c * ρ) < ‖(c : ℂ) * x‖ ↔ 2 * ρ < ‖x‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    show 2 * (c * ρ) = c * (2 * ρ) by ring, mul_lt_mul_iff_right₀ hc]

end DOZZ.Proofs

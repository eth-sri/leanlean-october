/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.LogCorrelated.ABK.ScaleLimit.PowerDecomposition

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace GaussianFields

theorem covariance_abkLogCorrelatedFieldL2Canonical_eq_logCovariancePairing {d : Nat}
    (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) :
    cov[abkLogCorrelatedFieldL2Canonical hd ζ ψ,
        abkLogCorrelatedFieldL2Canonical hd ζ φ;
        scaleSpaceWhiteNoiseMeasure d] =
      abkLGFCovarianceConstant d * abkLogCovariancePairing ψ φ := by
  rw [covariance_abkLogCorrelatedFieldL2Canonical_eq_scale_selfConvolution_integral hd ζ ψ φ]
  have hscale :
      (∫ r : ℝ, if 0 < r then abkNormalizationRadicand ζ * r ^ (-((d : ℝ) + 1)) *
            (∫ x : Vec d, ψ x * (∫ z : Vec d, φ z * abkScaledCutoffSelfConvolution ζ r (x - z) ∂(volume : Measure (Vec d)))
              ∂(volume : Measure (Vec d))) else 0 ∂(volume : Measure ℝ)) =
        abkNormalizationRadicand ζ * (∫ r : ℝ, abkScaleProductSection ζ ψ φ r ∂(volume : Measure ℝ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : 0 < r
    · dsimp only; rw [ite_eq_left hr, abkScaleProductSection_eq_selfConvolution_integral_of_pos ζ ψ φ hr]; ring
    · dsimp only; rw [ite_eq_right hr, abkScaleProductSection_eq_zero_of_not_pos ζ ψ φ hr]; ring
  rw [hscale]
  suffices (∫ r : ℝ, abkScaleProductSection ζ ψ φ r ∂(volume : Measure ℝ)) = abkM0 ζ * abkLogCovariancePairing ψ φ by
    rw [this]; exact abkNormalizationRadicand_mul_logCovarianceLimit ζ ψ φ
  rcases integral_norm_sq_abkLogKernelProd_le_small 1 ζ ψ with ⟨Cψ0, hCψ0, hψs⟩
  rcases integral_norm_sq_abkLogKernelProd_le_small 1 ζ φ with ⟨Cφ0, hCφ0, hφs⟩
  rcases integral_norm_sq_abkLogKernelProd_le_large 1 ζ ψ with ⟨Cψi, _, hψl⟩
  rcases integral_norm_sq_abkLogKernelProd_le_large 1 ζ φ with ⟨Cφi, _, hφl⟩
  have hhalf (r : ℝ) : |abkScaleProductSection ζ ψ φ r| ≤
      ((∫ y : Vec d, ‖(abkLogKernelProd 1 ζ ψ (r, y)) ^ (2 : Nat)‖ ∂(volume : Measure (Vec d))) +
        ∫ y : Vec d, ‖(abkLogKernelProd 1 ζ φ (r, y)) ^ (2 : Nat)‖ ∂(volume : Measure (Vec d))) / 2 := by
    have hA := integrable_sq_abkLogKernelProd_section 1 ζ ψ r
    have hB := integrable_sq_abkLogKernelProd_section 1 ζ φ r
    have hP := integrable_abkLogKernelProd_mul_section 1 ζ ψ φ r
    have hM : Integrable (fun y : Vec d => (‖(abkLogKernelProd 1 ζ ψ (r, y)) ^ (2 : Nat)‖ +
        ‖(abkLogKernelProd 1 ζ φ (r, y)) ^ (2 : Nat)‖) / 2) (volume : Measure (Vec d)) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using (hA.norm.add hB.norm).const_mul ((2 : ℝ)⁻¹)
    calc |abkScaleProductSection ζ ψ φ r|
        = ‖∫ y : Vec d, abkLogKernelProd 1 ζ ψ (r, y) * abkLogKernelProd 1 ζ φ (r, y) ∂(volume : Measure (Vec d))‖ := by
            rw [Real.norm_eq_abs]; rfl
      _ ≤ ∫ y : Vec d, ‖abkLogKernelProd 1 ζ ψ (r, y) * abkLogKernelProd 1 ζ φ (r, y)‖ ∂(volume : Measure (Vec d)) :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y : Vec d, (‖(abkLogKernelProd 1 ζ ψ (r, y)) ^ (2 : Nat)‖ +
            ‖(abkLogKernelProd 1 ζ φ (r, y)) ^ (2 : Nat)‖) / 2 ∂(volume : Measure (Vec d)) :=
            integral_mono_ae hP.norm hM (Filter.Eventually.of_forall fun y => by
              simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using abs_mul_le_half_sq_add_sq _ _)
      _ = _ := by rw [integral_div, integral_add hA.norm hB.norm]
  let C0 : ℝ := (Cψ0 + Cφ0) / 2
  let Cinf : ℝ := (Cψi + Cφi) / 2
  let bound : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator (fun r => C0 * r ^ ((d : ℝ) - 3 / 2)) +
    (Set.Ioi (1 : ℝ)).indicator (fun r => Cinf * r ^ (-3 : ℝ))
  have hbi : Integrable bound (volume : Measure ℝ) :=
    (IntegrableOn.integrable_indicator
      (((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).2
        (by have : (1 : ℝ) ≤ d := (by exact_mod_cast (Nat.succ_le_iff.mpr hd : 1 ≤ d)); linarith : (-1 : ℝ) < (d : ℝ) - 3 / 2)).congr_set_ae Ioo_ae_eq_Ioc.symm
        |>.const_mul C0) measurableSet_Ioc).add
      (IntegrableOn.integrable_indicator
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul Cinf)
        measurableSet_Ioi)
  have hlim := tendsto_integral_filter_of_dominated_convergence bound
    (eventually_aestronglyMeasurable_abkRegularizedScaleProductSection ζ ψ φ)
    (by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
      refine Filter.Eventually.of_forall fun r => ?_
      by_cases hrpos : 0 < r
      · have hrp : 0 ≤ r ^ (-α) := Real.rpow_nonneg hrpos.le _
        by_cases hrle : r ≤ 1
        · have hsec : |abkScaleProductSection ζ ψ φ r| ≤ C0 * r ^ ((d : ℝ) - 1) :=
            (hhalf r).trans <| (div_le_div_of_nonneg_right (add_le_add
              (hψs r hrpos hrle (integrable_sq_abkSpatialConvolution ζ ψ hrpos))
              (hφs r hrpos hrle (integrable_sq_abkSpatialConvolution ζ φ hrpos))) (by norm_num)).trans_eq (by dsimp [C0]; ring)
          have hpow : r ^ (-α) ≤ r ^ (-(1 / 2 : ℝ)) := (Real.antitone_rpow_of_base_le_one hrpos hrle) (by linarith [hα.2])
          rw [abkRegularizedScaleProductSection, ite_eq_left hrpos, Real.norm_eq_abs, abs_mul, abs_of_nonneg hrp]
          calc r ^ (-α) * |abkScaleProductSection ζ ψ φ r|
              ≤ r ^ (-(1 / 2 : ℝ)) * (C0 * r ^ ((d : ℝ) - 1)) :=
                (mul_le_mul_of_nonneg_left hsec hrp).trans (mul_le_mul_of_nonneg_right hpow (mul_nonneg (by positivity) (Real.rpow_nonneg hrpos.le _)))
            _ = C0 * r ^ ((d : ℝ) - 3 / 2) := by
                rw [show r ^ (-(1 / 2 : ℝ)) * (C0 * r ^ ((d : ℝ) - 1)) = C0 * (r ^ (-(1 / 2 : ℝ)) * r ^ ((d : ℝ) - 1)) by ring,
                  ← Real.rpow_add hrpos]; congr 2; ring
            _ = bound r := by simp [bound, Set.mem_Ioc, hrpos, hrle, Set.mem_Ioi, not_lt.mpr hrle]
        · have hrl : 1 < r := lt_of_not_ge hrle
          have hsec : |abkScaleProductSection ζ ψ φ r| ≤ Cinf * r ^ (-3 : ℝ) :=
            (hhalf r).trans <| (div_le_div_of_nonneg_right (add_le_add
              (hψl r hrl.le (integrable_sq_abkSpatialConvolution ζ ψ (zero_lt_one.trans hrl)))
              (hφl r hrl.le (integrable_sq_abkSpatialConvolution ζ φ (zero_lt_one.trans hrl)))) (by norm_num)).trans_eq (by dsimp [Cinf]; ring)
          rw [abkRegularizedScaleProductSection, ite_eq_left hrpos, Real.norm_eq_abs, abs_mul, abs_of_nonneg hrp]
          calc r ^ (-α) * |abkScaleProductSection ζ ψ φ r|
              ≤ 1 * (Cinf * r ^ (-3 : ℝ)) :=
                mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hrl.le (neg_nonpos.mpr hα.1.le)) hsec (abs_nonneg _) zero_le_one
            _ = bound r := by simp [bound, Set.mem_Ioc, hrle, Set.mem_Ioi, hrl]
      · simp [abkRegularizedScaleProductSection, hrpos, bound, Set.mem_Ioc, Set.mem_Ioi, show ¬(1 : ℝ) < r by linarith])
    hbi (ae_tendsto_abkRegularizedScaleProductSection ζ ψ φ)
  refine tendsto_nhds_unique hlim ((tendsto_abkMAlphaInv_mul_centeredRieszDifferencePairing hd ζ ψ φ).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
  exact (integral_abkRegularizedScaleProductSection_eq_mAlphaInv_mul_centeredRiesz hd ζ ψ φ hα.1 hα.2).symm

end GaussianFields

end

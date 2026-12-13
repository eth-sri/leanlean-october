/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.LogCorrelated.ABK.ScaleLimit.ProductSection

/-! # GaussianFields ABK power decomposition -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace GaussianFields

/-- Abel-regularized scale-product integrals are the power-decomposition/Riesz pairings. -/
theorem integral_abkRegularizedScaleProductSection_eq_mAlphaInv_mul_centeredRiesz
    {d : Nat} (hd : 0 < d) (ζ : ABKCutoff d)
    (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    (∫ r : ℝ, abkRegularizedScaleProductSection ζ ψ φ α r
        ∂(volume : Measure ℝ)) =
      abkMAlphaInv ζ α * abkCenteredRieszDifferencePairing ψ φ α := by
  let μ : Measure (Vec d × Vec d) := (volume : Measure (Vec d)).prod (volume : Measure (Vec d))
  let F : (Vec d × Vec d) × ℝ → ℝ := fun q =>
    if 0 < q.2 then ψ q.1.1 * φ q.1.2 * (q.2 ^ (-(1 + (d : ℝ) + α)) *
      abkScaledCutoffSelfConvolution ζ q.2 (q.1.1 - q.1.2)) else 0
  let G : (Vec d × Vec d) × ℝ → ℝ := fun q =>
    |ψ q.1.1 * φ q.1.2| * (Set.Ici (euclideanNorm (q.1.1 - q.1.2) / 2)).indicator
      (fun s : ℝ => (2 : ℝ) ^ d * s ^ (-(1 + α))) q.2
  have hR : Integrable (fun p : Vec d × Vec d => ψ p.1 * φ p.2 * abkRieszKernel α p.1 p.2) μ :=
    integrable_abkRieszKernel_integrand_of_pos_le_half hd ψ φ hα_pos hα_le
  have hG_meas : AEStronglyMeasurable G (μ.prod (volume : Measure ℝ)) := by
    let S : Set ((Vec d × Vec d) × ℝ) := {q | euclideanNorm (q.1.1 - q.1.2) / 2 ≤ q.2}
    have hS : MeasurableSet S := measurableSet_le
      (((continuous_euclideanNorm (d := d)).comp ((continuous_fst.fst).sub (continuous_fst.snd))).div_const 2).measurable
      continuous_snd.measurable
    refine (((((ψ.continuous.comp continuous_fst.fst).mul (φ.continuous.comp continuous_fst.snd)).abs.aestronglyMeasurable).mul
      ((aestronglyMeasurable_const (b := (2 : ℝ) ^ d)).mul (continuous_snd.measurable.pow_const (-(1 + α))).aestronglyMeasurable)).indicator hS).congr ?_
    filter_upwards with q
    by_cases hq : q ∈ S
    · simp [G, Set.indicator_of_mem hq, Set.indicator_of_mem (show q.2 ∈ Set.Ici _ from hq)]
    · simp [G, Set.indicator_of_notMem hq, Set.indicator_of_notMem (show q.2 ∉ Set.Ici _ from hq)]
  have hG_int : Integrable G (μ.prod (volume : Measure ℝ)) := by
    have hsec : ∀ p : Vec d × Vec d, p.1 ≠ p.2 → Integrable (fun r => G (p, r)) volume := fun p hp => by
      have hc : 0 < euclideanNorm (p.1 - p.2) / 2 := by
        have := abkEuclideanNorm_pos_of_ne_zero (sub_ne_zero.2 hp); positivity
      have hconst : Integrable ((Set.Ici (euclideanNorm (p.1 - p.2) / 2)).indicator
          (fun r : ℝ => (2 : ℝ) ^ d * r ^ (-(1 + α)))) volume := by
        convert (integrable_indicator_Ici_rpow_neg_one_sub hα_pos hc).const_mul ((2 : ℝ) ^ d) using 1
        funext r; by_cases hr : r ∈ Set.Ici (euclideanNorm (p.1 - p.2) / 2) <;> simp [hr]
      simpa [G, mul_assoc] using hconst.const_mul |ψ p.1 * φ p.2|
    refine (integrable_prod_iff hG_meas).2 ⟨(ae_fst_ne_snd_volume_prod hd).mono hsec, ?_⟩
    refine (hR.norm.const_mul ((2 : ℝ) ^ d * (2 / α))).mono' hG_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_fst_ne_snd_volume_prod hd] with p hp
    have hρ : 0 < euclideanNorm (p.1 - p.2) := abkEuclideanNorm_pos_of_ne_zero (sub_ne_zero.2 hp)
    have hc : 0 < euclideanNorm (p.1 - p.2) / 2 := by positivity
    have hG0 : ∀ r, 0 ≤ G (p, r) := fun r => mul_nonneg (abs_nonneg _) <| by
      by_cases hr : r ∈ Set.Ici (euclideanNorm (p.1 - p.2) / 2)
      · rw [Set.indicator_of_mem hr]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (hc.le.trans hr) _)
      · rw [Set.indicator_of_notMem hr]
    have hGeval : (∫ r, ‖G (p, r)‖) = |ψ p.1 * φ p.2| * ((2 : ℝ) ^ d * ((euclideanNorm (p.1 - p.2) / 2) ^ (-α) / α)) := by
      rw [integral_congr_ae (Eventually.of_forall fun r => Real.norm_of_nonneg (hG0 r))]
      dsimp only [G]
      rw [integral_const_mul, show (∫ r, (Set.Ici (euclideanNorm (p.1 - p.2) / 2)).indicator
          (fun s : ℝ => (2 : ℝ) ^ d * s ^ (-(1 + α))) r) =
        (2 : ℝ) ^ d * ∫ r, (Set.Ici (euclideanNorm (p.1 - p.2) / 2)).indicator (fun s : ℝ => s ^ (-(1 + α))) r by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        by_cases hr : r ∈ Set.Ici (euclideanNorm (p.1 - p.2) / 2) <;> simp [hr],
        integral_indicator_Ici_rpow_neg_one_sub hα_pos hc]
    have hdiv : (euclideanNorm (p.1 - p.2) / 2) ^ (-α) ≤ 2 * (euclideanNorm (p.1 - p.2)) ^ (-α) := by
      rw [div_eq_mul_inv, Real.mul_rpow hρ.le (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
        show ((2 : ℝ)⁻¹) ^ (-α) = (2 : ℝ) ^ α by rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv],
        mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : α ≤ 1))
        (Real.rpow_nonneg hρ.le _)
    have htarget : ‖ψ p.1 * φ p.2 * abkRieszKernel α p.1 p.2‖ = |ψ p.1 * φ p.2| * (euclideanNorm (p.1 - p.2)) ^ (-α) := by
      rw [Real.norm_eq_abs, abs_mul, abkRieszKernel, abs_of_nonneg (Real.rpow_nonneg hρ.le _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hGeval, htarget]
    calc _ ≤ |ψ p.1 * φ p.2| * ((2 : ℝ) ^ d * ((2 * (euclideanNorm (p.1 - p.2)) ^ (-α)) / α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv hα_pos.le) (by positivity))
            (abs_nonneg _)
      _ = _ := by ring
  have hF_meas : AEStronglyMeasurable F (μ.prod (volume : Measure ℝ)) := by
    have hself : AEStronglyMeasurable (fun q : (Vec d × Vec d) × ℝ =>
        abkScaledCutoffSelfConvolution ζ q.2 (q.1.1 - q.1.2)) (μ.prod (volume : Measure ℝ)) := by
      have hi : StronglyMeasurable (fun qy : ((Vec d × Vec d) × ℝ) × Vec d =>
          abkScaledCutoff ζ qy.1.2 qy.2 * abkScaledCutoff ζ qy.1.2 (qy.1.1.1 - qy.1.1.2 - qy.2)) := by
        unfold abkScaledCutoff
        exact (ζ.continuous.measurable.comp (by fun_prop)).stronglyMeasurable.mul
          (ζ.continuous.measurable.comp (by fun_prop)).stronglyMeasurable
      exact (hi.integral_prod_right' (ν := (volume : Measure (Vec d)))).aestronglyMeasurable
    let S : Set ((Vec d × Vec d) × ℝ) := {q | 0 < q.2}
    have hpiece := AEStronglyMeasurable.piecewise
      (measurableSet_lt measurable_const continuous_snd.measurable : MeasurableSet S)
      ((((ψ.continuous.comp continuous_fst.fst).mul (φ.continuous.comp continuous_fst.snd)).aestronglyMeasurable.restrict).mul
        (((continuous_snd.measurable.pow_const (-(1 + (d : ℝ) + α))).aestronglyMeasurable.restrict).mul hself.restrict))
      (aestronglyMeasurable_const (b := (0 : ℝ)))
    refine hpiece.congr (Eventually.of_forall fun q => ?_)
    by_cases hq : 0 < q.2 <;> simp [F, hq, Set.piecewise]
  have hF_int : Integrable F (μ.prod (volume : Measure ℝ)) := hG_int.mono' hF_meas <| Eventually.of_forall fun q => by
    by_cases hr : 0 < q.2
    · by_cases ht : q.2 ∈ Set.Ici (euclideanNorm (q.1.1 - q.1.2) / 2)
      · have hker : q.2 ^ (-(1 + (d : ℝ) + α)) * abkScaledCutoffSelfConvolution ζ q.2 (q.1.1 - q.1.2) ≤
            (2 : ℝ) ^ d * q.2 ^ (-(1 + α)) :=
          (mul_le_mul_of_nonneg_left (abkScaledCutoffSelfConvolution_le_pow ζ hr _)
            (Real.rpow_nonneg hr.le _)).trans_eq <| by
            rw [mul_pow, ← Real.rpow_natCast q.2 d]
            calc q.2 ^ (-(1 + (d : ℝ) + α)) * ((2 : ℝ) ^ d * q.2 ^ (d : ℝ))
                = (2 : ℝ) ^ d * (q.2 ^ (-(1 + (d : ℝ) + α)) * q.2 ^ (d : ℝ)) := by ring
              _ = (2 : ℝ) ^ d * q.2 ^ (-(1 + α)) := by rw [← Real.rpow_add hr]; congr 2; ring
        rw [show F q = ψ q.1.1 * φ q.1.2 * (q.2 ^ (-(1 + (d : ℝ) + α)) *
            abkScaledCutoffSelfConvolution ζ q.2 (q.1.1 - q.1.2)) by simp [F, hr],
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
            (abkScaledCutoffSelfConvolution_nonneg ζ q.2 _))]
        simpa [G, ht] using mul_le_mul_of_nonneg_left hker (abs_nonneg (ψ q.1.1 * φ q.1.2))
      · have h0 : abkScaledCutoffSelfConvolution ζ q.2 (q.1.1 - q.1.2) = 0 :=
          abkScaledCutoffSelfConvolution_eq_zero_of_two_mul_lt_norm ζ hr (by linarith [lt_of_not_ge ht])
        simp [F, G, hr, ht, h0]
    · simp only [F, ite_eq_right hr, norm_zero]
      exact mul_nonneg (abs_nonneg _) <| by
        by_cases ht : q.2 ∈ Set.Ici (euclideanNorm (q.1.1 - q.1.2) / 2)
        · rw [Set.indicator_of_mem ht]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg ((div_nonneg (euclideanNorm_nonneg _) zero_le_two).trans ht) _)
        · rw [Set.indicator_of_notMem ht]
  -- Step 1: Identify scale integral with iterated Fubini integral
  have hscale : (∫ r : ℝ, abkRegularizedScaleProductSection ζ ψ φ α r) =
      ∫ r : ℝ, ∫ p : Vec d × Vec d, F (p, r) ∂μ := by
    refine integral_congr_ae (hF_int.prod_left_ae.mono fun r hp => ?_)
    by_cases hr : 0 < r
    · have hprod : (∫ p : Vec d × Vec d, F (p, r) ∂μ) = r ^ (-(1 + (d : ℝ) + α)) *
          ∫ x, ψ x * ∫ z, φ z * abkScaledCutoffSelfConvolution ζ r (x - z) := by
        rw [integral_prod _ hp]
        simp only [F, ite_eq_left hr]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => by ring)
      dsimp only
      rw [hprod, show abkRegularizedScaleProductSection ζ ψ φ α r = r ^ (-α) * abkScaleProductSection ζ ψ φ r by
          simp [abkRegularizedScaleProductSection, hr],
        abkScaleProductSection_eq_selfConvolution_integral_of_pos ζ ψ φ hr, ← mul_assoc, ← Real.rpow_add hr]
      congr 2; ring
    · simp [abkRegularizedScaleProductSection, F, hr]
  -- Step 2: Swap Fubini order and evaluate the radial power decomposition
  have hinner : (fun p : Vec d × Vec d => ∫ r : ℝ, F (p, r)) = fun p =>
      ψ p.1 * φ p.2 * ∫ r in Set.Ioi (0 : ℝ), r ^ (-(1 + (d : ℝ) + α)) *
        abkScaledCutoffSelfConvolution ζ r (p.1 - p.2) := funext fun p => by
    change (∫ r : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun r => ψ p.1 * φ p.2 *
      (r ^ (-(1 + (d : ℝ) + α)) * abkScaledCutoffSelfConvolution ζ r (p.1 - p.2))) r) = _
    rw [integral_indicator measurableSet_Ioi, integral_const_mul]
  rw [hscale, ← integral_integral_swap (μ := μ) (ν := volume) (f := fun p r => F (p, r)) hF_int,
    hinner, integral_prod _ (by simpa [hinner] using hF_int.integral_prod_left)]
  have hfactor : (∫ x : Vec d, ∫ z : Vec d, ψ x * φ z *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (-(1 + (d : ℝ) + α)) * abkScaledCutoffSelfConvolution ζ r (x - z)) =
      ∫ x : Vec d, ψ x * ∫ z : Vec d, φ z *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (-(1 + (d : ℝ) + α)) * abkScaledCutoffSelfConvolution ζ r (x - z) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun z => by ring))
  rw [hfactor, integral_integral_abkPowerDecomposition_kernel_eq_riesz_pairing hd ζ ψ φ α,
    abkCenteredRieszDifferencePairing_eq_rieszPairing ψ φ α hR]
  congr 1; unfold abkRieszPairing
  rw [abkKernelPairing_eq_integral_integral ψ φ (abkRieszKernel α) hR]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp [abkRieszKernel]; ring)

end GaussianFields

end

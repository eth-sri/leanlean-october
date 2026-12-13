/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.LogCorrelated.ABK.Kernel

public section

open MeasureTheory ProbabilityTheory
open scoped Convolution ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace GaussianFields

@[expose]
noncomputable def abkLogKernel {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) : ScaleSpace d → ℝ :=
  abkLogKernelProd normalization ζ ψ ∘ scaleSpaceMeasurableEquiv d

theorem memLp_abkLogKernelProd_of_abk_estimates {d : Nat}
    {normalization : ℝ} {ζ : ABKCutoff d} {ψ : MeanZeroTestFunction d}
    (hd : 0 < d) :
    MemLp (abkLogKernelProd normalization ζ ψ) 2
      (volume : Measure (ℝ × Vec d)) := by
  rcases integral_norm_sq_abkLogKernelProd_le_small normalization ζ ψ with ⟨C0, _, hsmall⟩
  rcases integral_norm_sq_abkLogKernelProd_le_large normalization ζ ψ with ⟨Cinf, _, hlarge⟩
  rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_abkLogKernelProd normalization ζ ψ _),
    Measure.volume_eq_prod ℝ (Vec d),
    integrable_prod_iff (aestronglyMeasurable_sq_abkLogKernelProd normalization ζ ψ _)]
  refine ⟨Filter.Eventually.of_forall fun r => integrable_sq_abkLogKernelProd_section normalization ζ ψ r, ?_⟩
  let g : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator (fun r => C0 * r ^ ((d : ℝ) - 1)) +
    (Set.Ioi (1 : ℝ)).indicator (fun r => Cinf * r ^ (-3 : ℝ))
  have hg : Integrable g (volume : Measure ℝ) :=
    (IntegrableOn.integrable_indicator
      (((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).2
        (by have : (0 : ℝ) < d := Nat.cast_pos.2 hd; linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm
        |>.const_mul C0) measurableSet_Ioc).add
      (IntegrableOn.integrable_indicator
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul Cinf)
        measurableSet_Ioi)
  refine hg.mono' (aestronglyMeasurable_integral_norm_sq_abkLogKernelProd_section normalization ζ ψ)
    (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  by_cases hrpos : 0 < r
  · by_cases hrle : r ≤ 1
    · simpa [g, Set.mem_Ioc, hrpos, hrle, Set.mem_Ioi, not_lt.mpr hrle] using
        hsmall r hrpos hrle (integrable_sq_abkSpatialConvolution ζ ψ hrpos)
    · have hrlarge : 1 < r := lt_of_not_ge hrle
      simpa [g, Set.mem_Ioc, hrle, Set.mem_Ioi, hrlarge] using
        hlarge r hrlarge.le (integrable_sq_abkSpatialConvolution ζ ψ (zero_lt_one.trans hrlarge))
  · have hzero : (fun y : Vec d => ‖(abkLogKernelProd normalization ζ ψ (r, y)) ^ (2 : Nat)‖) = fun _ => 0 :=
      funext fun y => by simp [abkLogKernelProd, hrpos]
    rw [hzero, integral_zero]
    simp [g, Set.mem_Ioc, Set.mem_Ioi, hrpos, show ¬(1 : ℝ) < r by linarith]

@[expose]
noncomputable def abkLogKernelLp {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d)
    (hprod : MemLp (abkLogKernelProd normalization ζ ψ) 2 (volume : Measure (ℝ × Vec d))) :
    ScaleSpaceWhiteNoiseHilbert d :=
  (show MemLp (abkLogKernel normalization ζ ψ) 2 (volume : Measure (ScaleSpace d)) from
    hprod.comp_measurePreserving (scaleSpaceMeasurePreserving d)).toLp
    (abkLogKernel normalization ζ ψ)

@[expose]
noncomputable def abkLogCorrelatedFieldL2 {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d)
    (hprod : MemLp (abkLogKernelProd normalization ζ ψ) 2 (volume : Measure (ℝ × Vec d))) :
    Lp ℝ 2 (scaleSpaceWhiteNoiseMeasure d) :=
  scaleSpaceWhiteNoiseL2 d (abkLogKernelLp normalization ζ ψ hprod)

theorem covariance_abkLogCorrelatedFieldL2_eq_prod_integral {d : Nat}
    (normalization : ℝ) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d)
    (hψ : MemLp (abkLogKernelProd normalization ζ ψ) 2 (volume : Measure (ℝ × Vec d)))
    (hφ : MemLp (abkLogKernelProd normalization ζ φ) 2 (volume : Measure (ℝ × Vec d))) :
    cov[abkLogCorrelatedFieldL2 normalization ζ ψ hψ,
        abkLogCorrelatedFieldL2 normalization ζ φ hφ;
        scaleSpaceWhiteNoiseMeasure d] =
      ∫ p : ℝ × Vec d,
        abkLogKernelProd normalization ζ ψ p * abkLogKernelProd normalization ζ φ p := by
  rw [abkLogCorrelatedFieldL2, abkLogCorrelatedFieldL2, covariance_scaleSpaceWhiteNoiseL2,
    abkLogKernelLp, abkLogKernelLp]
  exact (inner_toLp_real _ _).trans <|
    (scaleSpaceMeasurePreserving d).integral_comp' (f := scaleSpaceMeasurableEquiv d)
      (g := fun p => abkLogKernelProd normalization ζ ψ p * abkLogKernelProd normalization ζ φ p)

end GaussianFields

end

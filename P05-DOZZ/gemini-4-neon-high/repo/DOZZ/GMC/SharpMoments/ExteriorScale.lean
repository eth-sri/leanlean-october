/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.LocationTransfer
public import DOZZ.GMC.Moments.CircleScale
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.FieldChaosConcavePower
public import DOZZ.GMC.FieldChaosConvexPower

/-! # Exact scaling of cutoff chaos outside the unit disk -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Exact scaling of exterior cutoff moments: dilating a set outside the disk of radius two by
`c ≥ 1` multiplies every moment by `c ^ (-2p) e^{γ² log c (p² - p) / 2}` and shifts the cutoff
by `log c`. -/
theorem cutoff_exterior_scale_moment_eq
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {c : ℝ} (hc : 1 ≤ c) (A : Set ℂ) (hA : MeasurableSet A) (hA2 : ∀ x ∈ A, 2 ≤ ‖x‖)
    (w : ℂ → ℝ≥0) (hw : Measurable w) (hwb : ∃ b : ℝ≥0, ∀ x, w x ≤ b) (p : ℝ) :
    ∫⁻ ω, (∫⁻ y in {y : ℂ | (c : ℂ)⁻¹ * y ∈ A}, (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ r ω) ^ p ∂P =
      ENNReal.ofReal (c ^ (-2 * p) * Real.exp (γ ^ 2 * Real.log c / 2 * (p ^ 2 - p))) *
        ∫⁻ ω, (∫⁻ x in A, (w x : ℝ≥0∞) ∂regularizedGMC P Xc γ (r + Real.log c) ω) ^ p ∂P := by
  let _ : IsProbabilityMeasure P := hX.1
  have hc0 : 0 < c := by linarith
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  set ν : Measure ℂ := gmcReferenceMeasure.restrict A
  set G : Measure ℝ := gaussianReal 0 1
  set Φ : Ω → ℂ → ℝ := fun ω x => Xc ω ((c : ℂ) * x) r
  set Ψ : Ω → ℂ → ℝ := fun ω x => Xc ω x (r + Real.log c)
  set Ψ' : Ω × ℝ → ℂ → ℝ := fun ω x => Ψ ω.1 x + Real.sqrt (Real.log c) * ω.2
  have hΦg : IsCenteredGaussianField P Φ :=
    ⟨(hXc.1 r).comp (measurable_fst.prodMk (measurable_snd.const_mul (c : ℂ))),
      fun _ y => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc fun i => ((c : ℂ) * y i, r)⟩
  have hΨg : IsCenteredGaussianField P Ψ := circleAverage_isCenteredGaussianField P X hX Xc hXc (r + Real.log c)
  have hΨ'g : IsCenteredGaussianField (P.prod G) Ψ' := independent_common_scalar_add_isCenteredGaussianField P Ψ hΨg _
  have hpinScale (x : ℂ) (s : ℝ) (hout : 1 + Real.exp (-s) ≤ ‖x‖) :
      circleLogPotential ‖(c : ℂ) * x‖₊ ⟨Real.exp (-(s - Real.log c)), Real.exp_pos _⟩ ⟨1, by norm_num⟩ =
        Real.log c + circleLogPotential ‖x‖₊ ⟨Real.exp (-s), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
    let _ := circleMeasure_isProbability x s
    rw [← integral_log_normPlus_circleMeasure_eq_closed, ← integral_log_normPlus_circleMeasure_eq_closed,
      circleMeasure_scale hc0 x s, integral_map (by fun_prop : Measurable fun z : ℂ => (c : ℂ) * z).aemeasurable
        continuous_log_normPlus.measurable.aestronglyMeasurable]
    have hae : (fun z => Real.log (normPlus ((c : ℂ) * z))) =ᵐ[circleMeasure x s] fun z => Real.log c + Real.log (normPlus z) :=
      (ae_mem_sphere_circleMeasure x s).mono fun z hz => by
        have hz1 : 1 ≤ ‖z‖ := by have := norm_sub_norm_le x z; rw [norm_sub_rev] at this; linarith [mem_sphere_iff_norm.1 hz]
        rw [normPlus, normPlus, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
          max_eq_right hz1, max_eq_right (by nlinarith), Real.log_mul hc0.ne' (by linarith)]
    rw [integral_congr_ae hae, integral_add (integrable_const _)
      (integrable_circleMeasure_of_circleIntegrable x s continuous_log_normPlus.measurable
        continuous_log_normPlus.continuousOn.circleIntegrable'), integral_const, probReal_univ, one_smul]
  have hcovpt (x : ℂ) (hx : x ∈ A) (y : ℂ) (hy : y ∈ A) :
      ∫ ω, Φ ω x * Φ ω y ∂P = ∫ ω, Ψ' ω x * Ψ' ω y ∂(P.prod G) := by
    have hexp : Real.exp (-(r + Real.log c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := gaussianCovariance_field_independent_common_scalar_add P Ψ hΨg (Real.sqrt (Real.log c)) x y
    rw [Real.sq_sqrt hlogc] at h2
    change gaussianCovariance P _ _ = gaussianCovariance (P.prod G) _ _
    rw [h2, isCircleAverage_covariance P X hX Xc hXc, isCircleAverage_covariance P X hX Xc hXc,
      ← circleAverage_covariance_integral P X Xc hX hXc, ← circleAverage_covariance_integral P X Xc hX hXc,
      circleAverage_covariance P X Xc hX hXc, circleAverage_covariance P X Xc hX hXc]
    have hs := circleLogPotential_scale hc0 x y (r + Real.log c) (r + Real.log c)
    have hpx := hpinScale x (r + Real.log c) (by linarith [hA2 x hx])
    have hpy := hpinScale y (r + Real.log c) (by linarith [hA2 y hy])
    rw [show r + Real.log c - Real.log c = r by ring] at hs hpx hpy
    linarith
  have hAA : ∀ᵐ q ∂ν.prod ν, q.1 ∈ A ∧ q.2 ∈ A := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (hA.prod hA)
  have hAν : ∀ᵐ x ∂ν, x ∈ A := ae_restrict_mem hA
  have hcov₁ := hAA.mono fun q hq => (hcovpt q.1 hq.1 q.2 hq.2).le
  have hcov₂ := hAA.mono fun q hq => (hcovpt q.1 hq.1 q.2 hq.2).ge
  have hdiag₁ := hAν.mono fun x hx => by simpa only [pow_two] using (hcovpt x hx x hx).le
  have hdiag₂ := hAν.mono fun x hx => by simpa only [pow_two] using (hcovpt x hx x hx).ge
  have hmom : ∫⁻ ω, fieldChaosMass P Φ ν w γ ω ^ p ∂P =
      ∫⁻ ω, fieldChaosMass (P.prod G) Ψ' ν w γ ω ^ p ∂(P.prod G) := by
    by_cases hp : p ≤ 0 ∨ 1 ≤ p
    · exact le_antisymm
        (kahane_field_power_convex P (P.prod G) Φ Ψ' hΦg hΨ'g ν w hw hwb γ p hp hcov₁ hdiag₁)
        (kahane_field_power_convex (P.prod G) P Ψ' Φ hΨ'g hΦg ν w hw hwb γ p hp hcov₂ hdiag₂)
    · push Not at hp
      exact le_antisymm
        (kahane_field_power_concave (P.prod G) P Ψ' Φ hΨ'g hΦg ν w hw hwb γ p ⟨hp.1, hp.2⟩ hcov₂ hdiag₂)
        (kahane_field_power_concave P (P.prod G) Φ Ψ' hΦg hΨ'g ν w hw hwb γ p ⟨hp.1, hp.2⟩ hcov₁ hdiag₁)
  have hfac := fieldChaosMoment_independent_common_scalar_factor P Ψ hΨg ν w hw hwb γ (Real.sqrt (Real.log c)) p
  rw [Real.sq_sqrt hlogc] at hfac
  have hlhs (ω : Ω) : (∫⁻ y in {y : ℂ | (c : ℂ)⁻¹ * y ∈ A}, (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)
      ∂regularizedGMC P Xc γ r ω) = ENNReal.ofReal (c ^ (-2 : ℝ)) * fieldChaosMass P Φ ν w γ ω := by
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    set E : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))
    have hV : Measurable (fun x : ℂ => ∫ ω', Xc ω' x r ^ 2 ∂P) :=
      (((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
    have hX1 : Measurable (fun x : ℂ => Xc ω x r) := (hXc.1 r).comp (measurable_const.prodMk measurable_id)
    have hEm : Measurable E := ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      ((hX1.const_mul γ).sub (hV.const_mul _))).mul (measurable_normPlus.pow_const _))
    set S : Set ℂ := {y : ℂ | (c : ℂ)⁻¹ * y ∈ A}
    have hSm : MeasurableSet S := (measurable_const_mul _) hA
    have hwS : Measurable (fun y : ℂ => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)) := (hw.comp (measurable_const_mul _)).coe_nnreal_ennreal
    have hdens : Measurable fun x : ℂ => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) :=
      ENNReal.measurable_ofReal.comp (measurable_normPlus.pow_const _)
    set W : ℂ → ℝ≥0∞ := fun x => (w x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * Xc ω ((c : ℂ) * x) r -
      γ ^ 2 / 2 * ∫ ω', Xc ω' ((c : ℂ) * x) r ^ 2 ∂P))
    have hWm : Measurable W := hw.coe_nnreal_ennreal.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((hX1.comp (measurable_const_mul _)).const_mul γ).sub ((hV.comp (measurable_const_mul _)).const_mul _))))
    have hdil : ∫⁻ y, S.indicator (fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y) y =
        ENNReal.ofReal (c ^ 2) * ∫⁻ x, S.indicator (fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y) ((c : ℂ) * x) := by
      have hmap := Measure.map_addHaar_smul (volume : Measure ℂ) hc0.ne'
      rw [Complex.finrank_real_complex] at hmap
      have hlin : ∫⁻ x, S.indicator (fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y) ((c : ℂ) * x) =
          ENNReal.ofReal (|(c ^ 2)⁻¹|) * ∫⁻ y, S.indicator (fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y) y := by
        simp_rw [← Complex.real_smul]
        rw [← lintegral_map ((hwS.mul hEm).indicator hSm) (measurable_const_smul c), hmap, lintegral_smul_measure, smul_eq_mul]
      rw [hlin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
        mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    rw [regularizedGMC, restrict_withDensity hSm, lintegral_withDensity_eq_lintegral_mul _ hEm hwS, ← lintegral_indicator hSm,
      show (E * fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)) = fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y from funext fun _ => mul_comm _ _,
      hdil]
    have hpt (x : ℂ) : S.indicator (fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y) ((c : ℂ) * x) =
        ENNReal.ofReal (c ^ (-4 : ℝ)) * A.indicator (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) * W x) x := by
      have hcx : (c : ℂ)⁻¹ * ((c : ℂ) * x) = x := by field_simp
      by_cases hx : x ∈ A
      · have hxS : (c : ℂ) * x ∈ S := by show (c : ℂ)⁻¹ * ((c : ℂ) * x) ∈ A; rwa [hcx]
        have hx1 : 1 ≤ ‖x‖ := le_trans one_le_two (hA2 x hx)
        have hn : normPlus ((c : ℂ) * x) = c * normPlus x := by
          rw [normPlus, normPlus, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
            max_eq_right hx1, max_eq_right (by nlinarith)]
        have hnx : 0 ≤ normPlus x := zero_le_one.trans (le_max_left _ _)
        rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hx, hcx]; dsimp only [E, W]
        rw [hn, Real.mul_rpow hc0.le hnx,
          show Real.exp (γ * Xc ω ((c : ℂ) * x) r - γ ^ 2 / 2 * ∫ ω', Xc ω' ((c : ℂ) * x) r ^ 2 ∂P) *
            (c ^ (-4 : ℝ) * normPlus x ^ (-4 : ℝ)) =
            c ^ (-4 : ℝ) * (normPlus x ^ (-4 : ℝ) * Real.exp (γ * Xc ω ((c : ℂ) * x) r -
              γ ^ 2 / 2 * ∫ ω', Xc ω' ((c : ℂ) * x) r ^ 2 ∂P)) by ring,
          ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le _), ENNReal.ofReal_mul (Real.rpow_nonneg hnx _)]
        ring
      · have hxS : (c : ℂ) * x ∉ S := by show (c : ℂ)⁻¹ * ((c : ℂ) * x) ∉ A; rwa [hcx]
        rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hx, mul_zero]
    rw [lintegral_congr hpt, lintegral_const_mul _ ((hdens.mul hWm).indicator hA), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), show c ^ 2 * c ^ (-4 : ℝ) = c ^ (-2 : ℝ) by
        rw [show c ^ 2 = c ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hc0]; norm_num]
    congr 1
    rw [fieldChaosMass, gmcReferenceMeasure, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul _ hdens hWm, lintegral_indicator hA]; rfl
  have hrhs (ω : Ω) : (∫⁻ x in A, (w x : ℝ≥0∞) ∂regularizedGMC P Xc γ (r + Real.log c) ω) =
      fieldChaosMass P Ψ ν w γ ω :=
    regularizedGMC_weighted_eq_fieldChaosMass P X hX Xc hXc γ (r + Real.log c) A hA w hw ω
  have hc2 : ENNReal.ofReal (c ^ (-2 : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc0 _)).ne'
  simp only [hlhs, hrhs]
  rw [lintegral_congr fun ω => ennreal_mul_rpow_of_ne_zero_ne_top _ _ hc2 ENNReal.ofReal_ne_top p,
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hc2 ENNReal.ofReal_ne_top), hmom,
    hfac, ← mul_assoc, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc0 _),
    ← Real.rpow_mul hc0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le _)]

end DOZZ.Proofs

/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.RegularizedGMC
public import DOZZ.GMC.Moments.LocalBallProbability
public import DOZZ.GMC.Moments.CircleScaleWick
public import DOZZ.GMC.Moments.AffineVolume
public import DOZZ.GMC.AdmissibleGMCRestriction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Local test-integral representations needed to transfer exact scaling from circle fields to the
regularized GMC measures `DOZZ.regularizedGMC`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

private lemma regGMC_local_wick
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) (K : Set ℂ)
    (hK : MeasurableSet K) (hK_unit : ∀ x ∈ K, ‖x‖ ≤ 1) (f : ℂ → ℝ)
    (hf_zero : ∀ x, x ∉ K → f x = 0) (ω : Ω) :
    (∫ x, f x ∂regularizedGMC P Xc γ r ω) =
      ∫ x in K, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => Xc ω' x r)) ∂volume := by
  let _ : IsProbabilityMeasure P := hX.1
  have hV : Measurable (fun x : ℂ => ∫ ω', Xc ω' x r ^ 2 ∂P) := by
    convert circleAverage_variance_measurable (P := P) Xc hXc.1 r using 1
    funext x; simp [gaussianVariance, gaussianCovariance, pow_two]
  have hfield : Measurable (fun x : ℂ => Xc ω x r) := (hXc.1 r).comp (measurable_const.prodMk measurable_id)
  have hnp : Measurable (fun x : ℂ => normPlus x) := measurable_const.max measurable_norm
  have hD : Measurable (fun x : ℂ => ENNReal.ofReal (Real.exp (γ * Xc ω x r -
      γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))) := by fun_prop
  rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul hD (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_restrict_eq_integral_of_zero_on_compl volume K hK _ (fun x hx => by simp [hf_zero x hx])]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hnp0 : 0 ≤ normPlus x ^ (-4 : ℝ) := (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _).le
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hnp0), smul_eq_mul]
  by_cases hx : x ∈ K
  · simp [normPlus, max_eq_left (hK_unit x hx), gaussianVariance, gaussianCovariance, pow_two, mul_comm]
  · simp [hf_zero x hx]

/-- Compactly supported cutoff tests are measurable random variables. This is needed to pass the
finite-cutoff scaling law to limits specified by `IsGMCOf`. -/
theorem regularizedGMC_test_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (K : Set ℂ) (hK : MeasurableSet K)
    (hK_unit : ∀ x ∈ K, ‖x‖ ≤ 1) (f : ℂ → ℝ) (hf : Measurable f)
    (hf_zero : ∀ x, x ∉ K → f x = 0) :
    AEMeasurable (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) P := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  have hvar := circleAverage_variance_measurable (P := P) Xc hXc.1 r
  let G : Ω × ℂ → ℝ := fun p => if p.2 ∈ K then f p.2 * Real.exp
    (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * gaussianVariance P (fun ω => Xc ω p.2 r)) else 0
  have hG : Measurable G := Measurable.ite (hK.preimage measurable_snd)
    ((hf.comp measurable_snd).mul <| Real.measurable_exp.comp
      ((measurable_const.mul (hXc.1 r)).sub (measurable_const.mul (hvar.comp measurable_snd)))) measurable_const
  rw [show (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) = fun ω => ∫ x, G (ω, x) ∂volume from funext fun ω => by
    rw [regGMC_local_wick P X hX Xc hXc γ r K hK hK_unit f hf_zero ω, ← integral_indicator hK]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ K <;> simp [G, hx])]
  exact hG.stronglyMeasurable.integral_prod_right'.measurable.aemeasurable

/-- The regularized measures `DOZZ.regularizedGMC` obey exact affine scaling on compactly supported
chart tests at matching cutoffs. The scalar is independent and has the Gaussian law dictated by the
kernel constant. -/
theorem regularizedGMC_affine_cutoff_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) {a : ℂ} {c R r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 0 < R)
    (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖x.1‖ + Real.exp (-r) ≤ 1)
    (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1)
    (hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1)
    (htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1)
    (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hf_nonneg : ∀ j x, 0 ≤ f j x)
    (hf_support : ∀ j, tsupport (f j : ℂ → ℝ) ⊆ Metric.closedBall a (c * R)) :
    Measure.map (fun ω j => ∫ x, f j x ∂regularizedGMC P Xc γ (r - Real.log c) ω) P =
      Measure.map (fun p : Ω × ℝ => fun j => c ^ 2 *
        Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
          ∫ x, f j (a + c • x) ∂regularizedGMC P Xc γ r p.1)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩)) := by
  classical
  let S := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}
  let _ : MeasureSpace S := Measure.Subtype.measureSpace
  let _ : IsProbabilityMeasure (localBallProbability R) := localBallProbability_isProbability hR
  let _ : IsProbabilityMeasure P := hX.1
  let G : Measure ℝ := gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let weight : Fin m → S → ℝ := fun j x => f j (a + c • x.1)
  let varBase : S → ℝ≥0 := fun x => (gaussianVariance P fun ω => Xc ω x.1 r).toNNReal
  let varTot : S → ℝ≥0 := fun x => (gaussianVariance P fun ω => Xc ω (a + c • x.1) (r - Real.log c)).toNNReal
  let tWick : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, weight j x * Real.exp (γ * Xc ω (a + c • x.1) (r - Real.log c) - γ ^ 2 / 2 * (varTot x : ℝ)) ∂localBallProbability R
  let bWick : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, weight j x * Real.exp (γ * Xc ω x.1 r - γ ^ 2 / 2 * (varBase x : ℝ)) ∂localBallProbability R
  let area : ℝ := (ENNReal.ofReal R ^ 2 * (NNReal.pi : ℝ≥0∞)).toReal
  let A : (Fin m → ℝ) → Fin m → ℝ := fun v j => (c ^ 2 * area) * v j
  have himage : (fun x : ℂ => a + c • x) '' Metric.closedBall (0 : ℂ) R = Metric.closedBall a (c * R) :=
    complex_affine_image_closedBall hc
  have hfzeroT (j : Fin m) : ∀ x, x ∉ Metric.closedBall a (c * R) → f j x = 0 :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset (f j) _ (hf_support j)
  have hfzeroB (j : Fin m) : ∀ x, x ∉ Metric.closedBall (0 : ℂ) R → f j (a + c • x) = 0 := fun x hx =>
    hfzeroT j _ fun hy => by
      obtain ⟨y, hyb, hye⟩ := himage ▸ hy
      exact hx ((smul_right_injective ℂ hc.ne' (add_left_cancel hye.symm)) ▸ hyb)
  have hballArea (h : ℂ → ℝ) : (∫ x in Metric.closedBall (0 : ℂ) R, h x ∂volume) =
      area * ∫ x : S, h x.1 ∂localBallProbability R := by
    let m0 : ℝ≥0∞ := (volume : Measure S) Set.univ
    have hm : m0 = ENNReal.ofReal R ^ 2 * (NNReal.pi : ℝ≥0∞) := by
      dsimp [m0, S]; rw [Measure.Subtype.volume_univ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
        Complex.volume_closedBall]
    have hmc : m0.toReal * (m0⁻¹).toReal = 1 := by
      rw [← ENNReal.toReal_mul, ENNReal.mul_inv_cancel
        (by rw [hm]; exact (ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_ne_zero_iff.mpr hR))
          (ENNReal.coe_ne_zero.mpr NNReal.pi_pos.ne')).ne')
        (by rw [hm]; exact ENNReal.mul_ne_top (by simp) (by simp)), ENNReal.toReal_one]
    rw [localBallProbability, integral_smul_measure, smul_eq_mul, ← integral_subtype Metric.isClosed_closedBall.measurableSet]
    dsimp only [area]; rw [← hm, ← mul_assoc, hmc, one_mul]
  have hvarTotM : Measurable (fun p : Ω × S => (varTot p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (((measurable_real_toNNReal.comp
      (circleAverage_variance_measurable (P := P) Xc hXc.1 (r - Real.log c))).comp
        (by fun_prop : Measurable fun x : S => a + c • x.1)).comp measurable_snd)
  have hvarBaseM : Measurable (fun p : Ω × S => (varBase p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (((measurable_real_toNNReal.comp
      (circleAverage_variance_measurable (P := P) Xc hXc.1 r)).comp measurable_subtype_coe).comp measurable_snd)
  have htWickM : Measurable tWick := measurable_pi_iff.2 fun j =>
    (((by dsimp [weight]; fun_prop : Measurable (weight j)).comp measurable_snd).mul
      (Real.measurable_exp.comp ((measurable_const.mul ((hXc.1 _).comp
        (measurable_fst.prodMk (measurable_const.add ((measurable_subtype_coe.comp measurable_snd).const_smul c))))).sub
        (measurable_const.mul hvarTotM)))).stronglyMeasurable.integral_prod_right'.measurable
  have hbWickM : Measurable bWick := measurable_pi_iff.2 fun j =>
    (((by dsimp [weight]; fun_prop : Measurable (weight j)).comp measurable_snd).mul
      (Real.measurable_exp.comp ((measurable_const.mul ((hXc.1 _).comp
        (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)))).sub
        (measurable_const.mul hvarBaseM)))).stronglyMeasurable.integral_prod_right'.measurable
  have hwick : Measure.map tWick P = Measure.map
      (fun p : Ω × ℝ => fun j => Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) * bWick p.1 j) (P.prod G) :=
    circleAverage_affine_scaled_wick_integral_law X Xc hX hXc (localBallProbability R)
      (a := a) (c := c) (r := r) (γ := γ) hc hc1 (fun x : S => x.1) measurable_subtype_coe
      hsourceCut htargetCut weight (fun j => by dsimp [weight]; fun_prop) (fun j x => hf_nonneg j _)
      (fun j => (integrable_const ‖f j‖).mono' (by dsimp [weight]; fun_prop : Measurable (weight j)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (f j).norm_coe_le_norm _))
  have htEq : (fun ω j => ∫ x, f j x ∂regularizedGMC P Xc γ (r - Real.log c) ω) = A ∘ tWick := funext fun ω => funext fun j => by
    rw [regGMC_local_wick P X hX Xc hXc γ (r - Real.log c) _ Metric.isClosed_closedBall.measurableSet
      htargetUnit (f j) (hfzeroT j) ω]
    have hg : Measurable (fun y : ℂ => f j y * Real.exp (γ * Xc ω y (r - Real.log c) -
        γ ^ 2 / 2 * gaussianVariance P fun ω' => Xc ω' y (r - Real.log c))) :=
      (f j).continuous.measurable.mul <| Real.measurable_exp.comp
        ((measurable_const.mul ((hXc.1 _).comp (measurable_const.prodMk measurable_id))).sub
          (measurable_const.mul (circleAverage_variance_measurable (P := P) Xc hXc.1 _)))
    have hch := complex_integral_affine_restrict hc.ne' (Metric.closedBall (0 : ℂ) R)
      (by rw [himage]; exact Metric.isClosed_closedBall.measurableSet) _ hg
    rw [← himage, hch, show (|(c ^ 2)⁻¹|)⁻¹ = c ^ 2 by rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hc)), inv_inv],
      hballArea]
    have hveq : (∫ x : S, f j (a + c • x.1) * Real.exp (γ * Xc ω (a + c • x.1) (r - Real.log c) -
        γ ^ 2 / 2 * gaussianVariance P fun ω' => Xc ω' (a + c • x.1) (r - Real.log c)) ∂localBallProbability R) = tWick ω j :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [tWick, weight, varTot,
          Real.coe_toNNReal _ (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc _ _).2])
    rw [hveq]; dsimp [A]; ring
  have hbEq : (fun p : Ω × ℝ => fun j => c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
      ∫ x, f j (a + c • x) ∂regularizedGMC P Xc γ r p.1) =
      A ∘ fun p : Ω × ℝ => fun j => Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) * bWick p.1 j :=
    funext fun p => funext fun j => by
      rw [regGMC_local_wick P X hX Xc hXc γ r _ Metric.isClosed_closedBall.measurableSet
        hsourceUnit (fun x => f j (a + c • x)) (hfzeroB j) p.1, hballArea]
      have hveq : (∫ x : S, f j (a + c • x.1) * Real.exp (γ * Xc p.1 x.1 r -
          γ ^ 2 / 2 * gaussianVariance P fun ω' => Xc ω' x.1 r) ∂localBallProbability R) = bWick p.1 j :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simp only [bWick, weight, varBase,
            Real.coe_toNNReal _ (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc _ _).2])
      rw [hveq]; dsimp [A]; ring
  have hAm : Measurable A := by dsimp [A]; fun_prop
  rw [htEq, hbEq, ← Measure.map_map hAm htWickM, hwick, Measure.map_map hAm (by fun_prop)]

end DOZZ.Proofs

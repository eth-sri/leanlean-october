/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.Field
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.GaussianInputs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

theorem integrable_continuous_circleMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℂ) (r : ℝ) (F : ℂ → E) (hF : Continuous F) :
    Integrable F (circleMeasure x r) := by
  unfold circleMeasure
  exact ((integrable_map_measure hF.aestronglyMeasurable (measurable_circleMap x _).aemeasurable).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((hF.comp (continuous_circleMap x _)).intervalIntegrable 0 (2 * Real.pi)))).smul_measure (by simp)

noncomputable def clampedLogRadius (ρ : ℝ) (z : ℂ) : ℝ := -Real.log (max ρ ‖z‖)

theorem continuous_clampedLogRadius (ρ : ℝ) (hρ : 0 < ρ) : Continuous (clampedLogRadius ρ) :=
  ((continuous_const.max continuous_norm).log fun z => (hρ.trans_le (le_max_left ρ ‖z‖)).ne').neg

theorem clampedLogRadius_eq (ρ : ℝ) (z : ℂ) (hz : ρ ≤ ‖z‖) :
    clampedLogRadius ρ z = -Real.log ‖z‖ := by rw [clampedLogRadius, max_eq_right hz]

theorem circle_norm_lower_ae (x : ℂ) (r ρ : ℝ) (hρ : ρ ≤ ‖x‖ - Real.exp (-r)) :
    ∀ᵐ z ∂circleMeasure x r, ρ ≤ ‖z‖ :=
  (ae_norm_sub_center_circleMeasure x r).mono fun z hz => by
    have h := norm_sub_norm_le x z; rw [norm_sub_rev x z, hz] at h; linarith

theorem continuous_clampedRadialCircleL2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z : ℂ => circleAverageL2 hc (0, clampedLogRadius ρ z)) :=
  (continuous_circleAverageL2 P X Xc hX hc).comp (continuous_const.prodMk (continuous_clampedLogRadius ρ hρ))

noncomputable def originCircleRadialL2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x : ℂ) (r : ℝ) : Lp ℝ 2 P :=
  ∫ z : ℂ, circleAverageL2 hc (0, clampedLogRadius ρ z) ∂circleMeasure x r

theorem integrable_clampedRadialCircleL2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    Integrable (fun z : ℂ => circleAverageL2 hc (0, clampedLogRadius ρ z)) (circleMeasure x r) :=
  integrable_continuous_circleMeasure x r _ (continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ)

theorem originCircleRadialL2_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    (∫ ω, originCircleRadialL2 hc ρ x r ω ∂P) = 0 := by
  let _ := hX.1
  rw [originCircleRadialL2, integral_mean_L2_integral _ _ (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r)]
  simp_rw [circleAverageL2_integral_eq_zero P X Xc hX hc]; simp only [integral_zero]

theorem originCircleRadialL2_covariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) (V : Lp ℝ 2 P) :
    covariance (originCircleRadialL2 hc ρ x r) V P =
      ∫ z : ℂ, covariance (circleAverageL2 hc (0, clampedLogRadius ρ z)) V P ∂circleMeasure x r := by
  let _ := hX.1
  exact covariance_L2_integral_left _ _ (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r) V
    fun z => circleAverageL2_integral_eq_zero P X Xc hX hc _

theorem originCircleRadialL2_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    (⇑(originCircleRadialL2 hc ρ x r)) =ᵐ[P]
      fun ω => ∫ z : ℂ, Xc ω 0 (clampedLogRadius ρ z) ∂circleMeasure x r := by
  let _ := hX.1
  let _ := circleMeasure_isProbability x r
  exact L2_integral_ae_eq_integral _ _ (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r)
    (hm.comp (measurable_snd.prodMk (measurable_const.prodMk
      ((continuous_clampedLogRadius ρ hρ).measurable.comp measurable_fst)))).aestronglyMeasurable
    fun z => circleAverageL2_ae_eq hc _

noncomputable def originCircleLateralL2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x : ℂ) (r : ℝ) : Lp ℝ 2 P :=
  circleAverageL2 hc (x, r) - originCircleRadialL2 hc ρ x r

private theorem originCircleLateralL2_mem_span
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    originCircleLateralL2 hc ρ x r ∈ gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) := by
  let _ := hX.1; let _ := circleMeasure_isProbability x r
  exact Submodule.sub_mem _ (mem_gaussianHilbertSpan _ (Sum.inl (x, r)))
    (integral_mem_gaussianHilbertSpan (circleMeasure x r) _ _
      (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r)
      (ae_of_all _ fun z => mem_gaussianHilbertSpan _ (Sum.inl (0, clampedLogRadius ρ z))))

theorem originCircleLateralL2_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    (∫ ω, originCircleLateralL2 hc ρ x r ω ∂P) = 0 := by
  let _ := hX.1
  rw [originCircleLateralL2, integral_congr_ae (Lp.coeFn_sub _ _)]
  change (∫ ω, circleAverageL2 hc (x, r) ω - originCircleRadialL2 hc ρ x r ω ∂P) = 0
  rw [integral_sub ((Lp.memLp _).integrable (by norm_num)) ((Lp.memLp _).integrable (by norm_num)),
    circleAverageL2_integral_eq_zero P X Xc hX hc, originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ x r, sub_self]

private theorem originCircleLateralL2_origin_cov_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r s : ℝ) (hbound : ρ ≤ ‖x‖ - Real.exp (-r)) :
    covariance (originCircleLateralL2 hc ρ x r) (circleAverageL2 hc (0, s)) P = 0 := by
  let _ := hX.1
  rw [originCircleLateralL2, covariance_congr_ae (Lp.coeFn_sub _ _) (EventuallyEq.rfl : (⇑(circleAverageL2 hc (0, s))) =ᵐ[P] _),
    covariance_sub_left (Lp.memLp _) (Lp.memLp _) (Lp.memLp _),
    covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
    circleAverage_covariance_integral P X Xc hX hc, originCircleRadialL2_covariance P X Xc hX hc ρ hρ x r,
    integral_congr_ae ((circle_norm_lower_ae x r ρ hbound).mono fun z hz => by
      rw [origin_circleKernelPotential_eq s z (norm_pos_iff.mp (hρ.trans_le hz)),
        clampedLogRadius_eq ρ z hz, covariance_comm,
        covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
        origin_circle_radial_covariance X Xc hX hc s z]), sub_self]

abbrev OriginCircleCutoff := {p : ℝ × (ℂ × ℝ) // 0 < p.1 ∧ p.1 ≤ ‖p.2.1‖ - Real.exp (-p.2.2)}

theorem originCircleLateralL2_centeredJointlyGaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (n : ℕ) (p : Fin n → OriginCircleCutoff) :
    IsCenteredJointlyGaussian P
      (fun ω i => originCircleLateralL2 hc (p i).val.1 (p i).val.2.1 (p i).val.2.2 ω) := by
  let _ := hX.1
  exact centeredJointlyGaussian_of_isGaussianProcess P _
    (isGaussianProcess_of_mem_gaussianHilbertSpan (gffStructureL2Family_isGaussianProcess X Xc hX hc)
      (fun i : Fin n => originCircleLateralL2 hc (p i).val.1 (p i).val.2.1 (p i).val.2.2)
      fun i => originCircleLateralL2_mem_span P X Xc hX hc (p i).val.1 (p i).property.1 (p i).val.2.1 (p i).val.2.2)
    fun i => originCircleLateralL2_integral_eq_zero P X Xc hX hc (p i).val.1 (p i).property.1 (p i).val.2.1 (p i).val.2.2

theorem originCircleLateralL2_covariance_expansion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (x y : ℂ) (r t : ℝ)
    (hx : ρ ≤ ‖x‖ - Real.exp (-r)) (hy : σ ≤ ‖y‖ - Real.exp (-t)) :
    covariance (originCircleLateralL2 hc ρ x r) (originCircleLateralL2 hc σ y t) P =
      covariance (circleAverageL2 hc (x, r)) (circleAverageL2 hc (y, t)) P -
        covariance (originCircleRadialL2 hc ρ x r) (originCircleRadialL2 hc σ y t) P := by
  let _ := hX.1
  have hrc : ∀ (ρ₁ σ₁ : ℝ) (_ : 0 < ρ₁) (_ : 0 < σ₁) (u v : ℂ) (a b : ℝ),
      ρ₁ ≤ ‖u‖ - Real.exp (-a) →
      covariance (originCircleLateralL2 hc ρ₁ u a) (originCircleRadialL2 hc σ₁ v b) P = 0 :=
    fun ρ₁ σ₁ hρ₁ hσ₁ u v a b hu => by
      rw [covariance_comm, originCircleRadialL2_covariance P X Xc hX hc σ₁ hσ₁ v b,
        show (fun z : ℂ => covariance (circleAverageL2 hc (0, clampedLogRadius σ₁ z)) (originCircleLateralL2 hc ρ₁ u a) P) =
          fun _ => 0 from funext fun z => by
            rw [covariance_comm, originCircleLateralL2_origin_cov_zero P X Xc hX hc ρ₁ hρ₁ u a _ hu],
        integral_zero]
  let Cx := circleAverageL2 hc (x, r); let Cy := circleAverageL2 hc (y, t)
  let Rx := originCircleRadialL2 hc ρ x r; let Ry := originCircleRadialL2 hc σ y t
  have h1 := hrc ρ σ hρ hσ x y r t hx; have h2 := hrc σ ρ hσ hρ y x t r hy
  change covariance (⇑(Cx - Rx)) Ry P = 0 at h1; change covariance (⇑(Cy - Ry)) Rx P = 0 at h2
  rw [covariance_congr_ae (Lp.coeFn_sub Cx Rx) (EventuallyEq.rfl : (⇑Ry) =ᵐ[P] _),
    covariance_sub_left (Lp.memLp Cx) (Lp.memLp Rx) (Lp.memLp Ry)] at h1
  rw [covariance_congr_ae (Lp.coeFn_sub Cy Ry) (EventuallyEq.rfl : (⇑Rx) =ᵐ[P] _),
    covariance_sub_left (Lp.memLp Cy) (Lp.memLp Ry) (Lp.memLp Rx), covariance_comm Ry Rx, covariance_comm Cy Rx] at h2
  change covariance (⇑(Cx - Rx)) (⇑(Cy - Ry)) P = _
  rw [covariance_congr_ae (Lp.coeFn_sub Cx Rx) (Lp.coeFn_sub Cy Ry),
    covariance_sub_sub (Lp.memLp Cx) (Lp.memLp Rx) (Lp.memLp Cy) (Lp.memLp Ry)]
  linarith only [h1, h2]

theorem originCircleLateralL2_wick_factorization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r γ : ℝ) (hx : ρ ≤ ‖x‖ - Real.exp (-r)) :
    ∀ᵐ ω ∂P,
      Real.exp (γ * circleAverageL2 hc (x, r) ω -
        γ ^ 2 / 2 * gaussianVariance P (circleAverageL2 hc (x, r))) =
      Real.exp (γ * originCircleLateralL2 hc ρ x r ω -
        γ ^ 2 / 2 * gaussianVariance P (originCircleLateralL2 hc ρ x r)) *
      Real.exp (γ * originCircleRadialL2 hc ρ x r ω -
        γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r)) := by
  have hvar : gaussianVariance P (circleAverageL2 hc (x, r)) =
      gaussianVariance P (originCircleLateralL2 hc ρ x r) + gaussianVariance P (originCircleRadialL2 hc ρ x r) := by
    have h := originCircleLateralL2_covariance_expansion P X Xc hX hc ρ ρ hρ hρ x x r r hx hx
    simp only [ProbabilityTheory.covariance, circleAverageL2_integral_eq_zero P X Xc hX hc,
      originCircleLateralL2_integral_eq_zero P X Xc hX hc ρ hρ x r,
      originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ x r, sub_zero] at h
    unfold gaussianVariance gaussianCovariance; linarith only [h]
  filter_upwards [Lp.coeFn_sub (circleAverageL2 hc (x, r)) (originCircleRadialL2 hc ρ x r)] with ω hω
  have hsub : originCircleLateralL2 hc ρ x r ω = circleAverageL2 hc (x, r) ω - originCircleRadialL2 hc ρ x r ω := hω
  rw [← Real.exp_add, hsub, hvar]; congr 1; ring

noncomputable def originCircleLateralCutoff
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (p : OriginCircleCutoff) (ω : Ω) : ℝ :=
  Xc ω p.val.2.1 p.val.2.2 - ∫ z : ℂ, Xc ω 0 (-Real.log ‖z‖) ∂circleMeasure p.val.2.1 p.val.2.2

theorem originRadialPath_circleLateralCutoff_indepFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    IndepFun (originRadialPath Xc)
      (fun ω => fun p : OriginCircleCutoff => originCircleLateralCutoff Xc p ω) P := by
  let _ := hX.1
  have hae (p : OriginCircleCutoff) : (⇑(originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)) =ᵐ[P]
      originCircleLateralCutoff Xc p := by
    filter_upwards [Lp.coeFn_sub (circleAverageL2 hc (p.val.2.1, p.val.2.2)) (originCircleRadialL2 hc p.val.1 p.val.2.1 p.val.2.2),
      circleAverageL2_ae_eq hc (p.val.2.1, p.val.2.2),
      originCircleRadialL2_ae_eq P X Xc hX hc hm p.val.1 p.property.1 p.val.2.1 p.val.2.2] with ω hsub hcirc hrad
    rw [originCircleLateralL2, hsub]
    change circleAverageL2 hc (p.val.2.1, p.val.2.2) ω - originCircleRadialL2 hc p.val.1 p.val.2.1 p.val.2.2 ω = _
    rw [hcirc, hrad, originCircleLateralCutoff]
    congr 1
    exact integral_congr_ae ((circle_norm_lower_ae p.val.2.1 p.val.2.2 p.val.1 p.property.2).mono fun z hz =>
      clampedLogRadius_eq p.val.1 z hz)
  have hgp : IsGaussianProcess (Sum.elim (fun s ω => Xc ω 0 s) (originCircleLateralCutoff Xc)) P :=
    (isGaussianProcess_of_mem_gaussianHilbertSpan (gffStructureL2Family_isGaussianProcess X Xc hX hc)
      (Sum.elim (fun s => circleAverageL2 hc (0, s)) (fun p : OriginCircleCutoff => originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2))
      fun j => by cases j with
        | inl s => exact mem_gaussianHilbertSpan _ (Sum.inl (0, s))
        | inr p => exact originCircleLateralL2_mem_span P X Xc hX hc p.val.1 p.property.1 p.val.2.1 p.val.2.2).congr
      fun j => by cases j with
        | inl s => exact circleAverageL2_ae_eq hc (0, s)
        | inr p => exact hae p
  have hind : IndepFun (fun ω => fun s : ℝ => Xc ω 0 s)
      (fun ω => fun p : OriginCircleCutoff => originCircleLateralCutoff Xc p ω) P :=
    hgp.indepFun_of_covariance_eq_zero (fun s => (hc.2.1 0 s).aemeasurable)
      (fun p => (Lp.memLp _).aemeasurable.congr (hae p))
      fun s p => by
        rw [← covariance_congr_ae (circleAverageL2_ae_eq hc (0, s)) (hae p), covariance_comm]
        exact originCircleLateralL2_origin_cov_zero P X Xc hX hc p.val.1 p.property.1 p.val.2.1 p.val.2.2 s p.property.2
  have hcoords : IndepFun (fun ω => fun s : ℝ => originRadialPath Xc ω s)
      (fun ω => fun p : OriginCircleCutoff => originCircleLateralCutoff Xc p ω) P :=
    hind.congr ((originRadialPath_eval_ae hcont).mono fun ω hω => funext fun s => (hω s).symm) EventuallyEq.rfl
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let _ := hDc.to_subtype
  let E : TwoSidedPath → (D → ℝ) := fun p t => p t.1
  have hEmb := (Measurable.of_eval fun t : D => ContinuousMap.measurable_eval t.1).measurableEmbedding
    fun p q hpq => ContinuousMap.ext (congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq))
  have hi := hcoords.comp (Measurable.of_eval fun t : D => measurable_pi_apply t.1) measurable_id
  change IndepFun (E ∘ originRadialPath Xc) _ P at hi
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp, hEmb.comap_eq] at hi
  exact (IndepFun_iff_Indep _ _ P).2 hi

noncomputable def clampedCircleRadialSample
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) (x : ℂ) (r : ℝ) : ℝ :=
  ∫ z : ℂ, Xc ω 0 (clampedLogRadius ρ z) ∂circleMeasure x r

noncomputable def clampedCircleLateralSample
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) (x : ℂ) (r : ℝ) : ℝ :=
  Xc ω x r - clampedCircleRadialSample Xc ρ ω x r

theorem clampedCircleLateralSample_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) (r : ℝ) :
    (⇑(originCircleLateralL2 hc ρ x r)) =ᵐ[P] fun ω => clampedCircleLateralSample Xc ρ ω x r := by
  filter_upwards [Lp.coeFn_sub (circleAverageL2 hc (x, r)) (originCircleRadialL2 hc ρ x r),
    circleAverageL2_ae_eq hc (x, r), originCircleRadialL2_ae_eq P X Xc hX hc hm ρ hρ x r] with ω hsub hcircle hrad
  rw [originCircleLateralL2, hsub]
  change circleAverageL2 hc (x, r) ω - originCircleRadialL2 hc ρ x r ω = _
  rw [hcircle, hrad]; rfl

theorem clampedCircleLateralSample_centeredJointlyGaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (p : Fin n → ℂ × ℝ) :
    IsCenteredJointlyGaussian P (fun ω i => clampedCircleLateralSample Xc ρ ω (p i).1 (p i).2) := by
  let _ := hX.1
  refine centeredJointlyGaussian_of_isGaussianProcess P _
    ((isGaussianProcess_of_mem_gaussianHilbertSpan (gffStructureL2Family_isGaussianProcess X Xc hX hc)
      (fun i : Fin n => originCircleLateralL2 hc ρ (p i).1 (p i).2)
      fun i => originCircleLateralL2_mem_span P X Xc hX hc ρ hρ (p i).1 (p i).2).congr
      fun i => clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ (p i).1 (p i).2)
    fun i => ?_
  rw [← integral_congr_ae (clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ (p i).1 (p i).2)]
  exact originCircleLateralL2_integral_eq_zero P X Xc hX hc ρ hρ (p i).1 (p i).2

theorem measurable_clampedCircleLateralSample
    {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    Measurable (fun p : Ω × (ℂ × ℝ) => clampedCircleLateralSample Xc ρ p.1 p.2.1 p.2.2) := by
  let f : (Ω × (ℂ × ℝ)) × ℝ → ℝ := fun q =>
    Xc q.1.1 0 (clampedLogRadius ρ (circleMap q.1.2.1 (Real.exp (-q.1.2.2)) q.2))
  have hf : Measurable f := hm.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_const.prodMk
    ((continuous_clampedLogRadius ρ hρ).measurable.comp (by fun_prop [circleMap]))))
  have hrad : Measurable (fun p : Ω × (ℂ × ℝ) => clampedCircleRadialSample Xc ρ p.1 p.2.1 p.2.2) := by
    rw [show (fun p : Ω × (ℂ × ℝ) => clampedCircleRadialSample Xc ρ p.1 p.2.1 p.2.2) =
      fun p => (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), f (p, θ) from funext fun p => by
        rw [clampedCircleRadialSample, integral_circleMeasure_eq_circleAverage _ _ _
          (hm.comp (measurable_const.prodMk (measurable_const.prodMk (continuous_clampedLogRadius ρ hρ).measurable))),
          Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]; rfl]
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).measurable.const_mul _
  exact hm.sub hrad

theorem continuous_clampedCircleLateralSample
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ω : Ω)
    (hω : Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    Continuous (fun p : ℂ × ℝ => clampedCircleLateralSample Xc ρ ω p.1 p.2) := by
  let F : ℂ → ℝ := fun z => Xc ω 0 (clampedLogRadius ρ z)
  have hF : Continuous F := hω.comp (continuous_const.prodMk (continuous_clampedLogRadius ρ hρ))
  have hrad : Continuous (fun p : ℂ × ℝ => clampedCircleRadialSample Xc ρ ω p.1 p.2) := by
    rw [show (fun p : ℂ × ℝ => clampedCircleRadialSample Xc ρ ω p.1 p.2) =
      fun p => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap p.1 (Real.exp (-p.2)) θ) from
      funext fun p => by rw [clampedCircleRadialSample, integral_circleMeasure_eq_circleAverage p.1 p.2 F hF.measurable,
        Real.circleAverage_def]; rfl]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hF.comp (by fun_prop [circleMap]))).const_mul _
  exact hω.sub hrad

theorem integral_circleMeasure_uniform_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℂ → E) (hF : Continuous F) (K : Set ℂ) (hK : IsCompact K)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, Real.exp (-r) ≤ δ → ∀ x ∈ K,
      ‖(∫ z, F z ∂circleMeasure x r) - F x‖ < η := by
  obtain ⟨S, hS⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let R := max S 0 + 1
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous hF.continuousOn) (η / 2) (half_pos hη)
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one, fun r hr x hx => ?_⟩
  let _ := circleMeasure_isProbability x r
  have hxS : ‖x‖ ≤ max S 0 := (hS (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hxR : x ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hxS.trans (le_add_of_nonneg_right zero_le_one)
  have hb : ∀ᵐ z ∂circleMeasure x r, ‖F z - F x‖ ≤ η / 2 :=
    (ae_norm_sub_center_circleMeasure x r).mono fun z hz => by
      have hzR : z ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ max S 0 + 1 := by rw [hz, add_comm]; exact add_le_add hxS (hr.trans (min_le_right _ _))
      rw [← dist_eq_norm]
      exact (hclose z hzR x hxR (by rw [dist_eq_norm, hz]; exact (hr.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))).le
  have hnorm := norm_integral_le_of_norm_le_const hb
  rw [probReal_univ, mul_one] at hnorm
  rw [show (∫ z, F z ∂circleMeasure x r) - F x = ∫ z, F z - F x ∂circleMeasure x r by
    rw [integral_sub (integrable_continuous_circleMeasure x r F hF) (integrable_const (F x)), integral_const]
    simp only [probReal_univ, one_smul]]
  exact hnorm.trans_lt (half_lt_self hη)

end DOZZ.Proofs

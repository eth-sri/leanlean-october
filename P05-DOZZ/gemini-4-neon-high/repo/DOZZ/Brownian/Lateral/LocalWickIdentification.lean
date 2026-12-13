/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.UniformWeightLimit
public import DOZZ.GMC.Moments.InversionAdmissibleVersion

/-! # Identifying the local radial-removed plane chaos -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

/-- The independent local chaos is the actual radial-removed plane GMC on its chart,
with all measures identified on one common probability-one event. -/
theorem exists_originLateralChartGMC_radial_removed_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ γ : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ N : Ω → Measure ℂ,
      IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
        (originLateralCircleRegularization Xc ρ) γ N ∧
      IndepFun (originRadialPath Xc) N P ∧
      ∀ᵐ ω ∂P, N ω = ((M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))).restrict
        (originLateralChart ρ) := by
  let _ := hX.1
  let U := originLateralChart ρ
  obtain ⟨N, hN, hi, hw⟩ := exists_originLateralChartGMC_cutoff_weighted_limit
    P X Xc hX hc hm hcont ρ hρ γ hγ hγ2
  obtain ⟨Mc, hMc, _, hMcEq⟩ := isGMCOf_restrict_admissible_version P X hX γ hγ hγ2 M hM
    Xc hc U (isOpen_originLateralChart ρ)
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  let A := hA.mk (originRadialPath Xc)
  have hAm : Measurable A := hA.measurable_mk
  have hAe : A =ᵐ[P] originRadialPath Xc := hA.ae_eq_mk.symm
  have hdC : Measurable (fun x : ℂ => normPlus x ^ (-4 : ℝ)) := by fun_prop [normPlus]
  have hdL : Measurable originLateralPlaneDensity := by fun_prop [originLateralPlaneDensity]
  have hpC (x : ℂ) : 0 ≤ normPlus x ^ (-4 : ℝ) := Real.rpow_nonneg (zero_lt_one.trans_le (le_max_left _ _)).le _
  have hpL (x : ℂ) : 0 ≤ originLateralPlaneDensity x := Real.rpow_nonneg (norm_nonneg _) _
  have hdensEq (dens : ℂ → ℝ) (hdm : Measurable dens) (hdp : ∀ x, 0 ≤ dens x)
      (Y : Ω → ℝ → ℂ → ℝ) (r : ℝ) (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ) :
      regularizedLogChaosTestMass P U dens Y γ r ω f =
        ∫ x in U, dens x * f x * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
          gaussianVariance P (fun ω' => Y ω' (Real.exp (-r)) x)) := by
    unfold regularizedLogChaosTestMass logRegularizationReference
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hdm) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae <| ae_of_all _ fun x => by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hdp x)]; unfold gaussianVariance gaussianCovariance; simp [pow_two, mul_assoc]
  have hY := originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ
  have htest (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ))
      (hfU : tsupport (f : ℂ → ℝ) ⊆ U) :
      (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] fun ω => ∫ x, originRadialWeightedTest ρ γ hρ (originRadialPath Xc ω) f hfc x ∂N ω := by
    let F : ℝ → Ω → ℝ := fun r ω => regularizedLogChaosTestMass P U (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ r ω f
    let G : ℝ → Ω → ℝ := fun r ω => regularizedLogChaosTestMass P U originLateralPlaneDensity
      (originLateralCircleRegularization Xc ρ) γ r ω (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (originRadialPath Xc ω) f hfc)
    have hFG : ∀ᶠ r : ℝ in atTop, G r =ᵐ[P] F r := by
      filter_upwards [eventually_ge_atTop (-Real.log ρ)] with r hr
      have hcut : Real.exp (-r) ≤ ρ := (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hρ)
      let C : Ω → ℂ → ℝ := fun ω x => normPlus x ^ (-4 : ℝ) *
        Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * gaussianVariance P (fun ω' => Xc ω' x r))
      let L : Ω → ℂ → ℝ := fun ω x => originLateralPlaneDensity x *
        originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x *
        Real.exp (γ * originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x - γ ^ 2 / 2 *
          gaussianVariance P (fun ω' => originLateralCircleRegularization Xc ρ ω' (Real.exp (-r)) x))
      have hvC : Measurable (fun x : ℂ => gaussianVariance P (fun ω => Xc ω x r)) := by
        unfold gaussianVariance gaussianCovariance
        exact (((hc.1 r).comp measurable_swap).mul ((hc.1 r).comp measurable_swap)).stronglyMeasurable.integral_prod_right.measurable
      have hvL := admissibleLogRegularization_variance_measurable P U originLateralPlaneDensity (min ρ 1)
        (originLateralCircleRegularization Xc ρ) hY (Real.exp (-r))
      have hW : Measurable (fun p : Ω × ℂ => originRadialCutoffReinsertionWeight hc ρ γ r (A p.1) p.2) :=
        (continuous_originRadialCutoffReinsertionWeight_joint P X Xc hX hc ρ γ hρ).measurable.comp
          ((hAm.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_const (a := r))))
      have hCL : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict U, C ω x = L ω x := by
        refine (Measure.ae_ae_comm (μ := P) (ν := volume.restrict U) (measurableSet_eq_fun
          ((hdC.comp measurable_snd).mul (((hc.1 r).const_mul γ).sub ((hvC.comp measurable_snd).const_mul (γ ^ 2 / 2))).exp)
          (((hdL.comp measurable_snd).mul hW).mul (((hY.measurableAtScale _).const_mul γ).sub ((hvL.comp measurable_snd).const_mul (γ ^ 2 / 2))).exp))).2 ?_
        filter_upwards [ae_restrict_mem (isOpen_originLateralChart ρ).measurableSet] with x hx
        have hxρ : ρ ≤ ‖x‖ := by linarith [show 2 * ρ < ‖x‖ from hx, hρ]
        have hl (ω : Ω) : originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x = clampedCircleLateralSample Xc ρ ω x r := by
          simp only [originLateralCircleRegularization, one_div, Real.log_inv, Real.log_exp, neg_neg]
        have hCV : gaussianVariance P (circleAverageL2 hc (x, r)) = gaussianVariance P (fun ω => Xc ω x r) := by
          unfold gaussianVariance gaussianCovariance
          exact integral_congr_ae <| (circleAverageL2_ae_eq hc (x, r)).mono fun ω hω => by rw [hω]
        have hLV : gaussianVariance P (originCircleLateralL2 hc ρ x r) =
            gaussianVariance P (fun ω => originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x) := by
          unfold gaussianVariance gaussianCovariance
          exact integral_congr_ae <| (clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ x r).mono fun ω hω => by rw [hl, hω]
        filter_upwards [originCircleLateralL2_wick_factorization P X Xc hX hc ρ hρ x r γ (by linarith [show 2 * ρ < ‖x‖ from hx, hcut]),
          circleAverageL2_ae_eq hc (x, r), clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ x r,
          originCircleRadialL2_ae_eq P X Xc hX hc hm ρ hρ x r, hAe, originRadialPath_eval_ae hcont]
          with ω hw' hC hL' hR' hAω hpath
        have hrad : (∫ z, (A ω) (clampedLogRadius ρ z) ∂circleMeasure x r) = originCircleRadialL2 hc ρ x r ω := by
          rw [hR', hAω]; exact integral_congr_ae (ae_of_all _ fun z => hpath _)
        rw [hC, hL', hCV, hLV, ← hl] at hw'
        have hd := originRadialCutoffReinsertionWeight_density_identity hc ρ γ r (A ω) x (norm_pos_iff.mp (hρ.trans_le hxρ)) hxρ
        rw [hrad] at hd; dsimp only [C, L]; rw [hw', ← mul_assoc, hd]
      filter_upwards [hCL, hAe] with ω hω hAω
      dsimp only [G, F]; rw [← hAω, hdensEq _ hdL hpL, hdensEq _ hdC hpC]
      rw [show Real.log (1 / Real.exp (-r)) = r by simp]
      refine integral_congr_ae <| hω.mono fun x hx => ?_
      change originLateralPlaneDensity x * (f x * originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x) * _ = _
      dsimp only [C, L] at hx; linarith [congrArg (f x * ·) hx]
    filter_upwards [tendstoInMeasure_ae_unique (hMc.2.2.2 f hfc hfU) (TendstoInMeasure.congr' hFG EventuallyEq.rfl (hw f hfc hfU)), hMcEq]
      with ω hω hMω
    rw [← hMω] at hω
    rwa [← integral_restrict_eq_integral_of_zero_on_compl (M ω) U (isOpen_originLateralChart ρ).measurableSet f
      (boundedContinuousFunction_eq_zero_off_tsupport_subset f U hfU)]
  obtain ⟨K, hKc, hKU, _, _, hKcofinal, f, hf, hdense⟩ :=
    exists_countable_dense_admissible_tests U (isOpen_originLateralChart ρ)
  let Nr : Ω → Measure ℂ := fun ω => (N ω).withDensity
    (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ (originRadialPath Xc ω) x))
  have hwCont (A : TwoSidedPath) : Continuous (originRadialReinsertionWeight ρ γ A) :=
    (continuous_originRadialReinsertionWeight ρ γ hρ).comp (continuous_const.prodMk continuous_id)
  have hEach (nm : ℕ × ℕ) : (fun ω => ∫ x, f nm x ∂Nr ω) =ᵐ[P] fun ω => ∫ x, f nm x ∂(M ω).restrict U := by
    filter_upwards [htest (f nm) (hf nm.1 nm.2).1 (hf nm.1 nm.2).2.2] with ω hω
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp (hwCont _).measurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_congr_ae (ae_of_all _ fun x => by
        rw [ENNReal.toReal_ofReal (originRadialReinsertionWeight_pos ρ γ _ x).le, smul_eq_mul,
          originRadialWeightedTest_apply, mul_comm]),
      integral_restrict_eq_integral_of_zero_on_compl (M ω) U (isOpen_originLateralChart ρ).measurableSet (f nm)
        (boundedContinuousFunction_eq_zero_off_tsupport_subset (f nm) _ (hf nm.1 nm.2).2.2)]
    exact hω.symm
  refine ⟨N, hN, hi, ?_⟩
  filter_upwards [ae_all_iff.mpr hEach] with ω hω
  have hMfin := hM.1 ω
  have heq : Nr ω = (M ω).restrict U := admissible_countable_tests_determine_chart_measures U
    (isOpen_originLateralChart ρ) (Nr ω) ((M ω).restrict U)
    (withDensity_absolutelyContinuous _ _ (hN.2.1 ω))
    (by rw [Measure.restrict_apply (isOpen_originLateralChart ρ).measurableSet.compl]; simp)
    (fun L hL hLU => by
      obtain ⟨C, hC⟩ := hL.bddAbove_image (hwCont _).continuousOn
      rw [withDensity_apply _ hL.measurableSet]
      exact ((lintegral_mono_ae ((ae_restrict_mem hL.measurableSet).mono fun x hx =>
          ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hx)))).trans_eq
        (by rw [lintegral_const, Measure.restrict_apply_univ])).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hN.2.2.1 ω L hL hLU)))
    (fun L _ _ => measure_lt_top _ _)
    K hKc hKU hKcofinal f (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩) hdense fun n m => hω (n, m)
  have hcancel : (Nr ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω)) = N ω := by
    rw [← withDensity_mul (N ω) (ENNReal.measurable_ofReal.comp (hwCont _).measurable)
        (measurable_lateralRadialWeight.comp (measurable_const.prodMk measurable_id))]
    exact (withDensity_congr_ae ((ae_iff.mpr (hN.2.1 ω)).mono fun x hx =>
      originRadialReinsertionWeight_removal_mul ρ γ hρ _ x hx)).trans (withDensity_one _)
  rw [heq, ← restrict_withDensity (isOpen_originLateralChart ρ).measurableSet] at hcancel
  exact hcancel.symm

end DOZZ.Proofs

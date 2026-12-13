/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.WickReinsertion
public import DOZZ.GMC.CompatibleAdmissibleGMCUnique

/-!
# Uniform compact changes of a Wick test
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

open DOZZ.Assembly

/-- The finite radial factor is jointly continuous in the entire continuous path,
center and logarithmic cutoff. Evaluation is continuous on the compact-open path space. -/
theorem continuous_originRadialCutoffReinsertionWeight_joint
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ γ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun p : TwoSidedPath × (ℂ × ℝ) =>
      originRadialCutoffReinsertionWeight hc ρ γ p.2.2 p.1 p.2.1) := by
  have hR : Continuous (fun p : TwoSidedPath × (ℂ × ℝ) => originCircleRadialL2 hc ρ p.2.1 p.2.2) := by
    have hF := continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ
    have hcirc : Continuous (fun q : ℂ × ℝ => originCircleRadialL2 hc ρ q.1 q.2) := by
      have heq : (fun q : ℂ × ℝ => originCircleRadialL2 hc ρ q.1 q.2) = fun q =>
          (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (clampedRadialCircleL2 hc ρ (circleMap q.1 (Real.exp (-q.2)) θ)) := funext fun q => by
        rw [originCircleRadialL2, circleMeasure, integral_smul_measure,
          integral_map (measurable_circleMap q.1 (Real.exp (-q.2))).aemeasurable hF.aestronglyMeasurable,
          ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
      rw [heq]
      exact continuous_const.smul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' <|
        hF.comp (by fun_prop [circleMap])
    exact hcirc.comp continuous_snd
  have hv : Continuous (fun p : TwoSidedPath × (ℂ × ℝ) =>
      gaussianVariance P (originCircleRadialL2 hc ρ p.2.1 p.2.2)) := by
    have heq : (fun p : TwoSidedPath × (ℂ × ℝ) => gaussianVariance P (originCircleRadialL2 hc ρ p.2.1 p.2.2)) =
        fun p => ⟪originCircleRadialL2 hc ρ p.2.1 p.2.2, originCircleRadialL2 hc ρ p.2.1 p.2.2⟫_ℝ :=
      funext fun p => by unfold gaussianVariance gaussianCovariance; rw [integral_mul_eq_inner]
    rw [heq]; exact hR.inner hR
  have hi : Continuous (fun p : TwoSidedPath × (ℂ × ℝ) =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), p.1 (clampedLogRadius ρ (circleMap p.2.1 (Real.exp (-p.2.2)) θ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' <|
      continuous_eval.comp (continuous_fst.fst.prodMk ((continuous_clampedLogRadius ρ hρ).comp (by fun_prop [circleMap])))
  have ha : Continuous (fun p : TwoSidedPath × (ℂ × ℝ) =>
      ∫ z, p.1 (clampedLogRadius ρ z) ∂circleMeasure p.2.1 p.2.2) := by
    rw [show (fun p : TwoSidedPath × (ℂ × ℝ) => ∫ z, p.1 (clampedLogRadius ρ z) ∂circleMeasure p.2.1 p.2.2) =
        fun p => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          p.1 (clampedLogRadius ρ (circleMap p.2.1 (Real.exp (-p.2.2)) θ)) from funext fun p => by
      rw [integral_circleMeasure_eq_circleAverage p.2.1 p.2.2 _ (p.1.continuous.comp (continuous_clampedLogRadius ρ hρ)).measurable,
        Real.circleAverage_def]; rfl]
    exact hi.const_mul _
  exact (((ha.const_mul γ).sub (hv.const_mul (γ ^ 2 / 2))).sub
    (((continuous_clampedLogRadius ρ hρ).comp continuous_snd.fst).abs.const_mul 2)).rexp

/-- The literal finite radial-weighted compact test, with no change of its variance. -/
noncomputable def originRadialCutoffWeightedTest
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ γ r : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ)) :
    BoundedContinuousFunction ℂ ℝ := by
  let F : ℂ → ℝ := fun x => f x * originRadialCutoffReinsertionWeight hc ρ γ r A x
  have hF : Continuous F := f.continuous.mul <|
    (continuous_originRadialCutoffReinsertionWeight_joint P X Xc hX hc ρ γ hρ).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hb := hF.bounded_above_of_compact_support hfc.mul_right
  exact BoundedContinuousFunction.ofNormedAddCommGroup F hF hb.choose hb.choose_spec

/-- The actual local lateral chaos admits the finite radial cutoff-weighted limit on the
original field space, while remaining independent of the whole radial path. -/
theorem exists_originLateralChartGMC_cutoff_weighted_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ N : Ω → Measure ℂ,
      IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
        (originLateralCircleRegularization Xc ρ) γ N ∧
      IndepFun (originRadialPath Xc) N P ∧
      ∀ (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ)),
        tsupport (f : ℂ → ℝ) ⊆ originLateralChart ρ →
        TendstoInMeasure P
          (fun r ω => regularizedLogChaosTestMass P (originLateralChart ρ)
            originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω
              (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (originRadialPath Xc ω) f hfc)) atTop
          (fun ω => ∫ x,
            originRadialWeightedTest ρ γ hρ (originRadialPath Xc ω) f hfc x ∂N ω) := by
  let _ := hX.1
  have hpath := originLateralCutoffPath_aemeasurable P Xc hm hcont ρ hρ
  set π := hpath.mk (originLateralCutoffPath Xc ρ)
  have hπm : Measurable π := hpath.measurable_mk
  have hπ : π =ᵐ[P] originLateralCutoffPath Xc ρ := hpath.ae_eq_mk.symm
  have hAm := originRadialPath_aemeasurable P X Xc hc hcont
  set A := hAm.mk (originRadialPath Xc)
  have hAm' : Measurable A := hAm.measurable_mk
  have hA : A =ᵐ[P] originRadialPath Xc := hAm.ae_eq_mk.symm
  have hi : IndepFun A π P :=
    (originRadialPath_lateralCutoffPath_indepFun P X Xc hX hc hm hcont ρ hρ).congr hAm.ae_eq_mk hpath.ae_eq_mk
  set U := originLateralChart ρ; set dens := originLateralPlaneDensity
  set ε₀ := Real.exp (-originLateralCutoffBaseTime ρ)
  set Y := originLateralUniversalRegularization ρ hρ
  have hY := originLateralUniversalRegularization_admissible P X Xc hX hc hm hcont ρ hρ π hπm hπ
  obtain ⟨N, hN⟩ := admissibleLogRegularization_GMC_exists (P.map π) U dens ε₀ Y hY γ hγ hγ2
  have hcomp := originLateralUniversalRegularization_comp_ae P Xc hcont ρ hρ π hπ
  refine ⟨fun ω => N (π ω),
    isAdmissibleGMCVersion_map_pullback P π hπm U (isOpen_originLateralChart ρ) dens _ (Real.exp_pos _)
      (originLateralCircleRegularization Xc ρ) Y (originLateralUniversalRegularization_measurableAtScale ρ hρ) hcomp γ N hN,
    (hi.congr hA EventuallyEq.rfl).comp measurable_id hN.1, fun f hfc hfU => ?_⟩
  set K := tsupport (f : ℂ → ℝ)
  set F : ℝ → TwoSidedPath → _ → ℝ := fun r v ξ =>
    regularizedLogChaosTestMass (P.map π) U dens Y γ r ξ (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ v f hfc)
  set G : TwoSidedPath → _ → ℝ := fun v ξ => ∫ x, originRadialWeightedTest ρ γ hρ v f hfc x ∂N ξ
  have hmF (r : ℝ) : Measurable (Function.uncurry (F r)) := by
    have hv : Measurable (fun x : ℂ => ∫ ξ, Y ξ (Real.exp (-r)) x ^ 2 ∂P.map π) :=
      (((hY.measurableAtScale _).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
    have hw := (continuous_originRadialCutoffReinsertionWeight_joint P X Xc hX hc ρ γ hρ).measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const : Measurable (fun _ => r))))
    have htest : Measurable (fun p : (TwoSidedPath × _) × ℂ =>
        originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ p.1.1 f hfc p.2) :=
      ((f.continuous.measurable.comp measurable_snd).mul hw).comp (measurable_fst.fst.prodMk measurable_snd)
    have hfield : Measurable (fun p : (TwoSidedPath × _) × ℂ => Y p.1.2 (Real.exp (-r)) p.2) :=
      (hY.measurableAtScale _).comp (measurable_fst.snd.prodMk measurable_snd)
    exact (htest.mul ((hfield.const_mul γ).sub ((hv.comp measurable_snd).const_mul (γ ^ 2 / 2))).exp).stronglyMeasurable.integral_prod_right.measurable
  have hmG : Measurable (Function.uncurry G) :=
    originRadialWeightedTest_integral_measurable ρ γ hρ f hfc N hN.1 (fun ξ => hN.2.2.1 ξ _ hfc hfU)
  have ht_fixed (v : TwoSidedPath) : TendstoInMeasure (P.map π) (fun r ξ => F r v ξ) atTop (fun ξ => G v ξ) := by
    set fr : ℝ → BoundedContinuousFunction ℂ ℝ := fun r => originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ v f hfc
    set g : BoundedContinuousFunction ℂ ℝ := originRadialWeightedTest ρ γ hρ v f hfc
    have hfg : ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, ∀ x, |fr r x - g x| ≤ η := fun η hη => by
      have hδ : 0 < η / (‖f‖ + 1) := div_pos hη (by positivity)
      set EF : ℝ → ℂ → ℝ := fun r x =>
        γ * (∫ z, v (clampedLogRadius ρ z) ∂circleMeasure x r) -
          γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r) - 2 * |clampedLogRadius ρ x|
      set EG : ℂ → ℝ := fun x => γ * v (clampedLogRadius ρ x) - γ * Q γ * |clampedLogRadius ρ x|
      have hEG : Continuous EG :=
        (continuous_const.mul (v.continuous.comp (continuous_clampedLogRadius ρ hρ))).sub
          (continuous_const.mul (continuous_clampedLogRadius ρ hρ).abs)
      obtain ⟨C, hC⟩ := hfc.bddAbove_image hEG.norm.continuousOn
      set B := |C| + 1
      have hGB (x : ℂ) (hx : x ∈ K) : |EG x| ≤ |C| := (hC (mem_image_of_mem _ hx)).trans (le_abs_self C)
      obtain ⟨δ₁, hδ₁, hclose⟩ := (Metric.uniformContinuousOn_iff.1
        (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn)) (η / (‖f‖ + 1)) hδ
      set η' := min δ₁ 1; have hη' : 0 < η' := lt_min hδ₁ zero_lt_one
      have hden : 0 < |γ| + |γ ^ 2 / 2| + 1 := by positivity
      set δ₂ := η' / (|γ| + |γ ^ 2 / 2| + 1); have hδ₂ : 0 < δ₂ := div_pos hη' hden
      obtain ⟨ε₁, hε₁, hrad⟩ := integral_circleMeasure_uniform_approx (fun z => v (clampedLogRadius ρ z))
        (v.continuous.comp (continuous_clampedLogRadius ρ hρ)) K hfc δ₂ hδ₂
      obtain ⟨ε₂, hε₂, hvar⟩ := originCircleRadialL2_uniform_variance_approx P X Xc hX hc ρ hρ K hfc hfU δ₂ hδ₂
      filter_upwards [(tendsto_order.1 Real.tendsto_exp_neg_atTop_nhds_zero).2 (min ε₁ (min ε₂ ρ))
        (lt_min hε₁ (lt_min hε₂ hρ))] with r hr x
      change |f x * originRadialCutoffReinsertionWeight hc ρ γ r v x - f x * originRadialReinsertionWeight ρ γ v x| ≤ η
      by_cases hx : x ∈ K
      · have hb₁ : |(∫ z, v (clampedLogRadius ρ z) ∂circleMeasure x r) - v (clampedLogRadius ρ x)| < δ₂ := by
          simpa only [Real.norm_eq_abs] using hrad r (hr.le.trans (min_le_left _ _)) x hx
        have hb₂ := hvar (Real.exp (-r)) (Real.exp_pos _) (hr.le.trans (min_le_right _ _)) x hx
        simp only [one_div, Real.log_inv, Real.log_exp, neg_neg] at hb₂
        have hxρ : ρ ≤ ‖x‖ := by have : 2 * ρ < ‖x‖ := hfU hx; linarith
        have hEF : |EF r x - EG x| < η' := by
          have heq : EF r x - EG x =
              γ * ((∫ z, v (clampedLogRadius ρ z) ∂circleMeasure x r) - v (clampedLogRadius ρ x)) -
              γ ^ 2 / 2 * (gaussianVariance P (originCircleRadialL2 hc ρ x r) - |Real.log ‖x‖|) := by
            dsimp only [EF, EG]; rw [clampedLogRadius_eq ρ x hxρ, abs_neg, gamma_mul_Q_eq γ hγ.ne']; ring
          rw [heq]
          have htri := abs_sub (γ * ((∫ z, v (clampedLogRadius ρ z) ∂circleMeasure x r) - v (clampedLogRadius ρ x)))
            (γ ^ 2 / 2 * (gaussianVariance P (originCircleRadialL2 hc ρ x r) - |Real.log ‖x‖|))
          rw [abs_mul γ, abs_mul (γ ^ 2 / 2)] at htri
          calc _ ≤ |γ| * δ₂ + |γ ^ 2 / 2| * δ₂ := htri.trans (add_le_add
                (mul_le_mul_of_nonneg_left hb₁.le (abs_nonneg _)) (mul_le_mul_of_nonneg_left hb₂.le (abs_nonneg _)))
            _ < (|γ| + |γ ^ 2 / 2| + 1) * δ₂ := by nlinarith
            _ = η' := mul_div_cancel₀ _ hden.ne'
        have hFmem : EF r x ∈ Icc (-B) B := abs_le.1 <| by
          calc |EF r x| = |(EF r x - EG x) + EG x| := by congr 1; ring
            _ ≤ |EF r x - EG x| + |EG x| := abs_add_le _ _
            _ ≤ 1 + |C| := add_le_add (hEF.le.trans (min_le_right _ _)) (hGB x hx)
            _ = B := by dsimp [B]; ring
        have hGmem : EG x ∈ Icc (-B) B := abs_le.1 ((hGB x hx).trans (by dsimp [B]; linarith))
        have hw : |originRadialCutoffReinsertionWeight hc ρ γ r v x - originRadialReinsertionWeight ρ γ v x| < η / (‖f‖ + 1) := by
          simpa only [Real.dist_eq] using hclose (EF r x) hFmem (EG x) hGmem
            (by simpa only [Real.dist_eq] using hEF.trans_le (min_le_left _ _))
        rw [← mul_sub, abs_mul]
        calc _ ≤ ‖f‖ * (η / (‖f‖ + 1)) := mul_le_mul (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
              hw.le (abs_nonneg _) (norm_nonneg _)
          _ ≤ (‖f‖ + 1) * (η / (‖f‖ + 1)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
          _ = η := mul_div_cancel₀ _ (by positivity)
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul, sub_self, abs_zero]; exact hη.le
    have hl1 : Tendsto (fun r => ∫⁻ ξ, ENNReal.ofReal
        |regularizedLogChaosTestMass (P.map π) U dens Y γ r ξ (fr r) -
          regularizedLogChaosTestMass (P.map π) U dens Y γ r ξ g| ∂P.map π) atTop (𝓝 0) := by
      have hσ := admissible_logRegularization_reference_measure_ne_top (P.map π) U dens ε₀ Y hY K hfc hfU
      have hc' : ∀ᶠ r : ℝ in atTop, Real.exp (-r) ≤ ε₀ :=
        (eventually_ge_atTop (-Real.log ε₀)).mono fun r hr =>
          (Real.exp_le_exp.2 (by linarith)).trans_eq (Real.exp_log hY.cutoffPositive)
      refine ENNReal.tendsto_atTop_zero.2 fun η hη => ?_
      by_cases hηtop : η = ⊤
      · exact ⟨0, fun _ _ => hηtop ▸ le_top⟩
      have hδ : 0 < η.toReal / ((logRegularizationReference U dens K).toReal + 1) :=
        div_pos (ENNReal.toReal_pos hη.ne' hηtop) (by positivity)
      obtain ⟨R, hR⟩ := eventually_atTop.1 ((hfg _ hδ).and hc')
      refine ⟨R, fun r hr => ?_⟩
      have hf0 : ∀ x ∉ K, fr r x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_mul_subset_left h)
      have hg0 : ∀ x ∉ K, g x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_originRadialWeightedTest_subset ρ γ hρ v f hfc h)
      have hfI := admissibleCutoff_integrand_integrable_ae (P.map π) U dens ε₀ Y hY K hfc hfU γ r (hR r hr).2
        ‖fr r‖ (fr r) (fr r).continuous.measurable (fun x => by simpa only [Real.norm_eq_abs] using (fr r).norm_coe_le_norm x) hf0
      have hgI := admissibleCutoff_integrand_integrable_ae (P.map π) U dens ε₀ Y hY K hfc hfU γ r (hR r hr).2
        ‖g‖ g g.continuous.measurable (fun x => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x) hg0
      have hle : ∫⁻ ξ, ENNReal.ofReal |regularizedLogChaosTestMass (P.map π) U dens Y γ r ξ (fr r) -
          regularizedLogChaosTestMass (P.map π) U dens Y γ r ξ g| ∂P.map π ≤
          ENNReal.ofReal (η.toReal / ((logRegularizationReference U dens K).toReal + 1)) * logRegularizationReference U dens K :=
        (lintegral_mono_ae <| hfI.and hgI |>.mono fun ξ ⟨hfξ, hgξ⟩ => by
          unfold regularizedLogChaosTestMass
          rw [← integral_sub hfξ hgξ, integral_congr_ae (ae_of_all _ fun x => show
            fr r x * Real.exp (γ * Y ξ (Real.exp (-r)) x - γ ^ 2 / 2 * ∫ ξ', Y ξ' (Real.exp (-r)) x ^ 2 ∂P.map π) -
            g x * Real.exp (γ * Y ξ (Real.exp (-r)) x - γ ^ 2 / 2 * ∫ ξ', Y ξ' (Real.exp (-r)) x ^ 2 ∂P.map π) =
            (fr r x - g x) * Real.exp (γ * Y ξ (Real.exp (-r)) x - γ ^ 2 / 2 * ∫ ξ', Y ξ' (Real.exp (-r)) x ^ 2 ∂P.map π) by ring)]
          have he := enorm_integral_le_lintegral_enorm (μ := logRegularizationReference U dens)
            (fun x => (fr r x - g x) * Real.exp (γ * Y ξ (Real.exp (-r)) x - γ ^ 2 / 2 * ∫ ξ', Y ξ' (Real.exp (-r)) x ^ 2 ∂P.map π))
          simp only [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at he
          rwa [lintegral_cutoff_integrand_eq_chartMass (P.map π) U dens Y K γ r _ (fun _ => abs_nonneg _)
            (fun x hx => by rw [hf0 x hx, hg0 x hx, sub_self, abs_zero]) ξ] at he).trans
        (lintegral_chartMass_le (P.map π) U dens ε₀ Y hY K γ r (hR r hr).2 _ (fun x => |fr r x - g x|)
          (continuous_abs.measurable.comp ((fr r).continuous.measurable.sub g.continuous.measurable)) (hR r hr).1)
      refine hle.trans ?_
      rw [← ENNReal.ofReal_toReal hσ, ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_toReal hηtop]
      exact ENNReal.ofReal_le_ofReal <|
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))
    set Fv : ℝ → _ → ℝ := fun r ξ => F r v ξ
    set Gv : ℝ → _ → ℝ := fun r ξ => regularizedLogChaosTestMass (P.map π) U dens Y γ r ξ g
    have hz : TendstoInMeasure (P.map π) (fun r ξ => Gv r ξ - Fv r ξ) atTop (fun _ => 0) :=
      tendstoInMeasure_of_tendsto_lintegral_ofReal_abs (P.map π) _ _
        (fun r => ((admissibleCutoffIntegral_measurable (P.map π) U dens ε₀ Y hY γ r g g.continuous.measurable).sub
          (admissibleCutoffIntegral_measurable (P.map π) U dens ε₀ Y hY γ r (fr r) (fr r).continuous.measurable)).aestronglyMeasurable)
        aestronglyMeasurable_const (by simpa only [sub_zero, abs_sub_comm] using hl1)
    have hgt : TendstoInMeasure (P.map π) Gv atTop (fun ξ => G v ξ) :=
      hN.2.2.2 g (hfc.of_isClosed_subset (isClosed_tsupport _) (tsupport_originRadialWeightedTest_subset ρ γ hρ v f hfc))
        ((tsupport_originRadialWeightedTest_subset ρ γ hρ v f hfc).trans hfU)
    have ht := tendstoInMeasure_sub (P.map π) Gv (fun r ξ => Gv r ξ - Fv r ξ) (fun ξ => G v ξ) (fun _ => 0) hgt hz
    simpa only [show (fun r ξ => Gv r ξ - (Gv r ξ - Fv r ξ)) = Fv from funext fun r => funext fun ξ => by ring, sub_zero] using ht
  have ht := tendstoInMeasure_independent_parameters P A π hAm' hπm hi F G hmF hmG ht_fixed
  have hleft : ∀ᶠ r : ℝ in atTop, (fun ω => F r (A ω) (π ω)) =ᵐ[P] fun ω =>
      regularizedLogChaosTestMass P U dens (originLateralCircleRegularization Xc ρ) γ r ω
        (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (originRadialPath Xc ω) f hfc) :=
    (eventually_ge_atTop (originLateralCutoffBaseTime ρ)).mono fun r hr => by
      have heq := regularizedLogChaosTestMass_randomTest_map_comp P π hπm U (isOpen_originLateralChart ρ) dens
        (originLateralCircleRegularization Xc ρ) Y (originLateralUniversalRegularization_measurableAtScale ρ hρ) γ r
        (fun ω => originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (A ω) f hfc)
        (hcomp.mono fun ω hω => hω _ (Real.exp_pos _) (Real.exp_le_exp.2 (neg_le_neg hr)))
      filter_upwards [heq, hA] with ω hω hAω; rw [hω, hAω]
  exact TendstoInMeasure.congr' hleft (hA.mono fun ω hω => by dsimp only [G]; rw [hω]) ht

end DOZZ.Proofs

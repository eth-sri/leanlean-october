/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.GMC.Construction.GMCIntensityL1
public import Mathlib.Topology.UrysohnsLemma
public import DOZZ.Brownian.Coupling.CylindricalIntegral

/-! Exact expected local lateral measure, obtained from admissible cutoff L¹ convergence. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

open DOZZ.Assembly

private lemma integrable_compact_test_of_chart (μ : Measure ℂ)
    (f : BoundedContinuousFunction ℂ ℝ) (hfin : μ (tsupport (f : ℂ → ℝ)) < ⊤) :
    Integrable (f : ℂ → ℝ) μ := by
  let _ : IsFiniteMeasure (μ.restrict (tsupport (f : ℂ → ℝ))) := isFiniteMeasure_restrict.mpr hfin.ne
  rw [show (f : ℂ → ℝ) = (tsupport (f : ℂ → ℝ)).indicator f from funext fun x => by
    by_cases hx : x ∈ tsupport (f : ℂ → ℝ)
    · exact (indicator_of_mem hx _).symm
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]]
  exact (f.integrable (μ := μ.restrict (tsupport (f : ℂ → ℝ)))).integrable_indicator
    (isClosed_tsupport _).measurableSet

private lemma admissibleGMCVersion_expected_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P U dens Y γ N) :
    P.bind N = logRegularizationReference U dens := by
  have hexp (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ))
      (hfU : tsupport (f : ℂ → ℝ) ⊆ U) (hf0 : ∀ x, 0 ≤ f x) :
      ∫⁻ x, ENNReal.ofReal (f x) ∂P.bind N =
        ∫⁻ x, ENNReal.ofReal (f x) ∂logRegularizationReference U dens := by
    rw [Measure.lintegral_bind hN.1.aemeasurable (ENNReal.measurable_ofReal.comp f.continuous.measurable).aemeasurable,
      lintegral_congr_ae (ae_of_all _ fun ω => (ofReal_integral_eq_lintegral_ofReal
        (integrable_compact_test_of_chart _ f (hN.2.2.1 ω _ hfc hfU)) (ae_of_all _ hf0)).symm)]
    let R : ℝ := -Real.log ε₀
    have hR (r : ℝ) (hr : R ≤ r) : Real.exp (-r) ≤ ε₀ :=
      (Real.exp_le_exp.mpr (neg_le_neg hr)).trans_eq (by simp [R, Real.exp_log hY.cutoffPositive])
    refine lintegral_ofReal_eq_of_tendsto_l1 P
      (fun r => admissibleCutoffIntegral P U dens Y γ (max r R) f) (fun ω => ∫ x, f x ∂N ω)
      (fun r => (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ (max r R) f f.continuous.measurable).aemeasurable)
      (((measurable_compact_parameter_integral (fun _ : Unit => f)
        (f.continuous.measurable.comp measurable_snd) (tsupport (f : ℂ → ℝ)) hfc (fun _ => subset_rfl)
        N hN.1 (fun ω => hN.2.2.1 ω _ hfc hfU)).comp ((measurable_const : Measurable (fun _ : Ω => ())).prodMk
        measurable_id)).aemeasurable)
      (fun r ω => integral_nonneg fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le)
      (fun ω => integral_nonneg hf0) (fun r => ?_) ?_
    · have hr := hR _ (le_max_right r R)
      have hint := admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY
        (tsupport (f : ℂ → ℝ)) hfc hfU γ (max r R) hr ‖f‖ f f.continuous.measurable
        (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x)
        (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      rw [lintegral_congr_ae (hint.mono fun ω hω => by
        rw [admissibleCutoffIntegral, ofReal_integral_eq_lintegral_ofReal hω
          (ae_of_all _ fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le)]
        exact lintegral_congr fun x => by rw [ENNReal.ofReal_mul (hf0 x), ofReal_exp_eq_admissibleLogWickWeight]),
        lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp (f.continuous.measurable.comp measurable_snd)).mul
          (admissibleLogWickWeight_measurable_joint P U dens ε₀ Y hY γ _)).aemeasurable)]
      exact lintegral_congr fun x => by
        rw [lintegral_const_mul _ (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY γ _ x),
          lintegral_admissibleLogWickWeight P U dens ε₀ Y hY γ _ (Real.exp_pos _) hr x, mul_one]
    · refine (ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_).comp
        (tendsto_atTop_mono (fun r => le_max_left r R) tendsto_id)
      by_cases hδtop : δ = ⊤
      · exact Eventually.of_forall fun _ => hδtop ▸ le_top
      obtain ⟨R', hR'⟩ := admissibleGMCVersion_lintegral_abs_sub_le P U dens ε₀ Y hY γ hγ hγ2
        N hN f hfc hfU δ.toReal (ENNReal.toReal_pos hδ.ne' hδtop)
      exact (eventually_ge_atTop R').mono fun r hr => (hR' r hr).trans_eq (ENNReal.ofReal_toReal hδtop)
  have hfin (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) : P.bind N K < ⊤ := by
    obtain ⟨g, hg1, hgc, hgU, hg01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hY.openChart hKU
    let f : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g g.continuous 1
      fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]; exact (hg01 x).2
    have hlow : P.bind N K ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂P.bind N := by
      rw [← lintegral_indicator_one hK.measurableSet]
      exact lintegral_mono fun x => by
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, f, hg1 hx]
        · simp [indicator_of_notMem hx]
    have href : (∫⁻ x, ENNReal.ofReal (f x) ∂logRegularizationReference U dens) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_compact_test_of_chart _ f
        (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY _
          (hasCompactSupport_def.mpr hgc) hgU).lt_top) (ae_of_all _ fun x => (hg01 x).1)]
      exact ENNReal.ofReal_lt_top
    exact hlow.trans_lt ((hexp f (hasCompactSupport_def.mpr hgc) hgU fun x => (hg01 x).1).symm ▸ href)
  have hpos (g : BoundedContinuousFunction ℂ ℝ) (hgc : HasCompactSupport (g : ℂ → ℝ))
      (hgU : tsupport (g : ℂ → ℝ) ⊆ U) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂P.bind N) =
        ∫⁻ x, ENNReal.ofReal (g x) ∂logRegularizationReference U dens := by
    let gp : BoundedContinuousFunction ℂ ℝ := g ⊔ 0
    have hs : tsupport (gp : ℂ → ℝ) ⊆ tsupport (g : ℂ → ℝ) := closure_mono fun x hx => by
      intro h0; exact hx (by change max (g x) 0 = 0; rw [h0, max_self])
    have hev (x : ℂ) : ENNReal.ofReal (gp x) = ENNReal.ofReal (g x) := by
      change ENNReal.ofReal (max (g x) 0) = ENNReal.ofReal (g x)
      simp [ENNReal.ofReal_max]
    simpa only [hev] using hexp gp (hgc.isCompact.of_isClosed_subset (isClosed_tsupport _) hs)
      (hs.trans hgU) fun _ => le_max_right _ _
  obtain ⟨K, hKc, hKU, _, _, hKcofinal, f, hf, hdense⟩ :=
    exists_countable_dense_admissible_tests U hY.openChart
  refine admissible_countable_tests_determine_chart_measures U hY.openChart
    (P.bind N) (logRegularizationReference U dens)
    (by rw [Measure.bind_apply hY.openChart.measurableSet.compl hN.1.aemeasurable]; simp [hN.2.1])
    (withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply hY.openChart.measurableSet.compl]; simp))
    hfin (fun L hL hLU => (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY L hL hLU).lt_top)
    K hKc hKU hKcofinal f (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩) hdense fun n m => ?_
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        (integrable_compact_test_of_chart _ _ (hfin _ (hf n m).1 (hf n m).2.2)),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        (integrable_compact_test_of_chart _ _ (admissible_logRegularization_reference_measure_ne_top
          P U dens ε₀ Y hY _ (hf n m).1 (hf n m).2.2).lt_top),
      hpos _ (hf n m).1 (hf n m).2.2,
      hpos (-f (n, m)) (hf n m).1.neg (by simpa only [BoundedContinuousFunction.coe_neg, tsupport_neg] using (hf n m).2.2)]

/-- The actual projected chaos has the exact interval intensity required by the lateral
predicate `DOZZ.IsLateralGMCOf`. This is proved before stationarity or any moment
theorem is used. -/
theorem lateralProjectedGMC_interval_intensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (a b : ℝ) :
    ∫⁻ ω, lateralProjectedGMC γ (originRadialPath Xc ω) (M ω) (Ioc a b) ∂P =
      ENNReal.ofReal (2 * Real.pi * (b - a)) := by
  let _ : IsProbabilityMeasure P := hX.1
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hMm := equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM
  have hF := originRadialRemovedGMC_aemeasurable P γ (originRadialPath Xc) hA M hMm hM.1
  have hZ := lateralProjectedGMC_aemeasurable P γ (originRadialPath Xc) hA M hMm hM.1
  have hlog : Measurable (fun x : ℂ => -Real.log ‖x‖) :=
    measurable_neg.comp (Real.measurable_log.comp measurable_norm)
  have hrem : P.bind (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) =
      (volume : Measure ℂ).withDensity (fun x => ENNReal.ofReal (originLateralPlaneDensity x)) := by
    refine originRadialRemovedGMC_eq_of_chart_restrictions
      (by rw [Measure.bind_apply (measurableSet_singleton (0 : ℂ)) hF]
          simp only [originRadialRemovedGMC_origin, lintegral_zero])
      (withDensity_absolutelyContinuous _ _ (measure_singleton 0)) fun n => ?_
    let ρ := originLateralChartRadius n
    obtain ⟨N, hN, _, heq⟩ := exists_originLateralChartGMC_radial_removed_identity
      P X Xc hX hc hm hcont ρ γ (originLateralChartRadius_pos n) hγ hγ2 M hM
    rw [logRegularizationReference, restrict_withDensity (isOpen_originLateralChart ρ).measurableSet,
      ← admissibleGMCVersion_expected_measure P (originLateralChart ρ) originLateralPlaneDensity
        (min ρ 1) (originLateralCircleRegularization Xc ρ)
        (originLateralCircleRegularization_admissible P X Xc hX hc hm ρ (originLateralChartRadius_pos n))
        γ hγ hγ2 N hN]
    ext S hS
    rw [Measure.restrict_apply hS, Measure.bind_apply (hS.inter (isOpen_originLateralChart ρ).measurableSet) hF,
      Measure.bind_apply hS hN.1.aemeasurable]
    exact lintegral_congr_ae <| heq.mono fun ω hω => by rw [hω, Measure.restrict_apply hS]
  have hmap : P.bind (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) =
      ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ) := by
    ext S hS
    rw [Measure.bind_apply hS hZ, Measure.smul_apply, smul_eq_mul,
      show (∫⁻ ω, lateralProjectedGMC γ (originRadialPath Xc ω) (M ω) S ∂P) =
        P.bind (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω)))
          ((fun x : ℂ => -Real.log ‖x‖) ⁻¹' S) from by
        rw [Measure.bind_apply (hS.preimage hlog) hF]
        exact lintegral_congr fun ω => Measure.map_apply hlog hS,
      hrem, ← lintegral_indicator_one (hS.preimage hlog),
      lintegral_withDensity_eq_lintegral_mul _
        (by unfold originLateralPlaneDensity; fun_prop) (measurable_const.indicator (hS.preimage hlog))]
    let F : ℝ → ℝ≥0∞ := S.indicator (1 : ℝ → ℝ≥0∞)
    have hFmeas : Measurable F := measurable_const.indicator hS
    have hG : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (-2 : ℝ)) * F (-Real.log r)) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-2 : ℝ))).mul
        (hFmeas.comp (measurable_neg.comp Real.measurable_log))
    have hcyl := lintegral_complex_cylindricalRadius 0 _ hG
    have hcr (r : ℝ) (hr : 0 ≤ r) : cylindricalRadius 0 r = r := by
      simp [cylindricalRadius, abs_of_nonneg hr]
    simp_rw [hcr _ (norm_nonneg _)] at hcyl
    have hpolar : (∫⁻ z : ℂ, ENNReal.ofReal (originLateralPlaneDensity z) *
        ((fun x : ℂ => -Real.log ‖x‖) ⁻¹' S).indicator 1 z) =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹) * F (-Real.log r) := by
      rw [show (fun z : ℂ => ENNReal.ofReal (originLateralPlaneDensity z) *
            ((fun x : ℂ => -Real.log ‖x‖) ⁻¹' S).indicator 1 z) =
          fun z => ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) * F (-Real.log ‖z‖) from funext fun z => by
            simp [originLateralPlaneDensity, F, Set.indicator_comp_of_zero],
        hcyl]
      congr 1
      exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
        rw [hcr r hr.le, ← mul_assoc, ← ENNReal.ofReal_mul hr.le,
          show r * r ^ (-2 : ℝ) = r⁻¹ by rw [Real.rpow_neg hr.le, Real.rpow_two]; field_simp]
    rw [hpolar, ← lintegral_indicator_one hS]
    congr 1
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun s _ => (by simpa only [mul_neg_one] using (hasDerivAt_neg s).exp :
        HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s).hasDerivWithinAt)
      (fun s _ t _ h => neg_injective (Real.exp_injective h))
      (fun r => ENNReal.ofReal (r⁻¹) * F (-Real.log r))
    rw [show (fun s : ℝ => Real.exp (-s)) '' univ = Ioi (0 : ℝ) from by
        ext r; exact ⟨by rintro ⟨s, _, rfl⟩; exact Real.exp_pos _,
          fun hr => ⟨-Real.log r, mem_univ _, by simp [Real.exp_log hr]⟩⟩,
      Measure.restrict_univ] at hjac
    rw [hjac]
    exact lintegral_congr fun s => by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        mul_inv_cancel₀ (Real.exp_pos _).ne', ENNReal.ofReal_one, one_mul, Real.log_exp, neg_neg]
  rw [← Measure.bind_apply measurableSet_Ioc hZ, hmap, Measure.smul_apply, smul_eq_mul,
    Real.volume_Ioc, ← ENNReal.ofReal_mul (mul_pos (by norm_num) Real.pi_pos).le]

end DOZZ.Proofs

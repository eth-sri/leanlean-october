module

public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.GMC.Construction.GMCIntensityL1
public import Mathlib.Topology.UrysohnsLemma
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Brownian.Lateral.LocalWickIdentification
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.Assembly.CutoffCauchy
public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.GMC.Assembly.KernelTail
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {F : ℝ → ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Set ℂ} {dens : ℂ → ℝ} {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ}
  (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) {f : BoundedContinuousFunction ℂ ℝ} {γ : ℝ}
  (hγ : 0 < γ) (hγ2 : γ < 2) {N : Ω → Measure ℂ} (hN : IsAdmissibleGMCVersion P U dens Y γ N)

/-- A bounded continuous compact test is integrable whenever its support has finite
measure. No global finiteness of the chart measure is required. -/
theorem integrable_compact_test_of_chart {μ : Measure ℂ} (hfin : μ (tsupport f) < ⊤) :
    Integrable f μ := by
  let  :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hi : IntegrableOn (f : _) _ μ := f.integrable (μ := μ.restrict (tsupport (f : ℂ → ℝ)))
  rw [← show (tsupport (f : ℂ → ℝ)).indicator (f : ℂ → ℝ) = (f : ℂ → ℝ) by
      grind [indicator_of_mem, indicator_of_notMem, image_eq_zero_of_notMem_tsupport]]
  exact hi.integrable_indicator (isClosed_tsupport _).measurableSet

include hY hγ hγ2 hN

/-- Integrating a nonnegative compact test against the expected random measure equals
its deterministic reference integral. -/
theorem admissibleGMCVersion_expected_test_lintegral (hfc : HasCompactSupport (f : ℂ → ℝ)) (hfU : tsupport (f : ℂ → ℝ) ⊆ U) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂P.bind N =
      ∫⁻ x, ENNReal.ofReal (f x) ∂logRegularizationReference U dens := by
  have hfmeas : Measurable  fun x : ℂ => ENNReal.ofReal (f x)  :=
    ENNReal.measurable_ofReal.comp f.continuous.measurable
  rw [Measure.lintegral_bind hN.1.aemeasurable hfmeas.aemeasurable, lintegral_congr_ae (by
      apply ae_of_all
      intro ω
      exact (ofReal_integral_eq_lintegral_ofReal
        (integrable_compact_test_of_chart (hN.2.2.1 ω _ hfc hfU))
        (ae_of_all _ hf0)).symm)]
  let R  := -Real.log ε₀
  have hR r (hr : R ≤ r) : Real.exp (-r) ≤ ε₀ := (Real.exp_le_exp.mpr (neg_le_neg hr)).trans_eq (by simp only [R, neg_neg, Real.exp_log hY.cutoffPositive])
  apply lintegral_ofReal_eq_of_tendsto_l1 (fun r => Assembly.admissibleCutoffIntegral P U dens Y γ (max r R) f)
  · intro r
    exact (Assembly.admissibleCutoffIntegral_measurable (max r R) f.continuous.measurable hY γ).aemeasurable
  · exact ((measurable_compact_parameter_integral (f.continuous.measurable.comp measurable_snd) hfc (fun _ => subset_rfl) hN.1 fun ω => hN.2.2.1 ω _ hfc hfU).comp ((measurable_const : Measurable fun _ : Ω => ()).prodMk
      measurable_id)).aemeasurable
  · intro r ω
    exact integral_nonneg fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le
  · intro ω
    exact integral_nonneg hf0
  · intro r
    have hint := Assembly.admissibleCutoff_integrand_integrable_ae hY (tsupport f) hfc γ hfU (max r R) (hR (max r R) (le_max_right r R)) ‖f‖ f.continuous.measurable (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x) fun x => image_eq_zero_of_notMem_tsupport
    have heq : (fun ω => ENNReal.ofReal (Assembly.admissibleCutoffIntegral P U dens Y γ (max r R) f ω)) =ᵐ[P]
        fun ω => ∫⁻ x, ENNReal.ofReal (f x) *
          admissibleLogWickWeight P Y γ (Real.exp (-(max r R))) x ω ∂logRegularizationReference U dens := by
      filter_upwards [hint] with ω hω
      rw [Assembly.admissibleCutoffIntegral, ofReal_integral_eq_lintegral_ofReal hω
        (ae_of_all _ fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le)]
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_mul (hf0 x), Assembly.ofReal_exp_eq_admissibleLogWickWeight]
    rw [lintegral_congr_ae heq]
    have hF  :=
      (ENNReal.measurable_ofReal.comp (f.continuous.measurable.comp measurable_snd)).mul
        (Assembly.admissibleLogWickWeight_measurable_joint hY γ (Real.exp (-(max r R))))
    rw [lintegral_lintegral_swap hF.aemeasurable]
    apply lintegral_congr
    intro x
    rw [lintegral_const_mul _ (Assembly.admissibleLogWickWeight_measurable_sample hY (Real.exp (-(max r R))) x γ), Assembly.lintegral_admissibleLogWickWeight hY γ x (Real.exp_pos _) (hR (max r R) (le_max_right r R)), mul_one]
  · exact (show Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |Assembly.admissibleCutoffIntegral P U dens Y γ r f ω - ∫ x, f x ∂N ω| ∂P) atTop (𝓝 0) by
        apply ENNReal.tendsto_nhds_zero.mpr
        intro δ hδ
        by_cases hδtop : δ = ⊤
        · simp_all
        obtain ⟨R, hR⟩ := Assembly.admissibleGMCVersion_lintegral_abs_sub_le P U dens ε₀ Y hY γ hγ hγ2
          N hN f hfc hfU δ.toReal (ENNReal.toReal_pos hδ.ne' hδtop)
        filter_upwards [eventually_ge_atTop R] with r hr
        simp_all).comp (tendsto_atTop_mono (fun r => le_max_left r R) tendsto_id)

/-- The expected admissible chaos is finite on every compact subset of its chart. -/
theorem admissibleGMCVersion_expected_compact_lt_top {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) : P.bind N K < ⊤ := by
  obtain ⟨g, hg1, hgc, hgU, hg01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hY.openChart hKU
  let f  := BoundedContinuousFunction.ofNormedAddCommGroup
    g g.continuous 1 fun x => by
     grind [Real.norm_eq_abs]
  have hfc  := hasCompactSupport_def.mpr hgc
  have hf0 x : 0 ≤ f x := (hg01 x).1
  have heq := admissibleGMCVersion_expected_test_lintegral hY hγ hγ2 hN hfc hgU hf0
  have hlow : P.bind N K ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂P.bind N := by
    rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      change 1 ≤ ENNReal.ofReal (g x)
      rw [hg1 hx]
      simp
    simp_all
  have href :  ∫⁻ x, ENNReal.ofReal (f x) ∂logRegularizationReference U dens  < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_compact_test_of_chart (admissible_logRegularization_reference_measure_ne_top hY hfc hgU).lt_top) (ae_of_all _ hf0)]
    simp
  grind

/-- The expected admissible chaos measure is exactly its reference measure. This is
an equality of measures, rather than merely an upper intensity bound. -/
theorem admissibleGMCVersion_expected_measure :
    P.bind N = logRegularizationReference U dens := by
  obtain ⟨K, hKc, hKU, _, _, hKcofinal, f, hf, hdense⟩ :=
    exists_countable_dense_admissible_tests hY.openChart
  refine admissible_countable_tests_determine_chart_measures hY.openChart ?_ ?_ (fun L => admissibleGMCVersion_expected_compact_lt_top hY hγ hγ2 hN) (fun L hL hLU => (admissible_logRegularization_reference_measure_ne_top hY hL hLU).lt_top) hKc hKU hKcofinal f (fun n m => ⟨(hf ..).1, (hf ..).2.1⟩) hdense fun n m => (by
      have hfc := (hf n m).1
      have hfU := (hf n m).2.2
      have hpos (g : BoundedContinuousFunction ℂ ℝ) : HasCompactSupport g → tsupport g ⊆ U →
           ∫⁻ x, ENNReal.ofReal (g x) ∂P.bind N  =
            ∫⁻ x, ENNReal.ofReal (g x) ∂logRegularizationReference U dens := by
        intro hgc hgU
        let gp  := g ⊔ 0
        have hs : tsupport gp ⊆ tsupport g := by
          apply closure_mono
          intro x hx hzero
          change max (g x) 0 ≠ 0 at hx
          grind
        have heq := admissibleGMCVersion_expected_test_lintegral hY hγ hγ2 hN (hgc.isCompact.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hgU) fun x => le_max_right _ _
        aesop
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_compact_test_of_chart (admissibleGMCVersion_expected_compact_lt_top hY hγ hγ2 hN hfc hfU)),
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_compact_test_of_chart (admissible_logRegularization_reference_measure_ne_top hY hfc hfU).lt_top), hpos _ hfc hfU]
      exact congrArg (fun x  =>
          (∫⁻ x, ENNReal.ofReal ((f (n, m)) x) ∂logRegularizationReference U dens).toReal - x.toReal)
        (hpos (-(f (n, m))) hfc.neg (by simp_all)))
  · simp [Measure.bind_apply hY.openChart.measurableSet.compl hN.1.aemeasurable, hN.2.1]
  · apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply hY.openChart.measurableSet.compl]
    simp

omit hY hγ hγ2 hN

/-- The substitution `r = exp(-s)` converts the radial density `1/r` into Lebesgue
measure on the whole logarithmic cylinder, with both signs of `s` included. -/
theorem lintegral_logRadius_jacobian :
     ∫⁻ r in Ioi 0, ENNReal.ofReal  r⁻¹  * F (-Real.log r)  = ∫⁻ s , F s := by
  have hderiv s : HasDerivAt (fun t  => Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ t _ h => neg_injective (Real.exp_injective h))
    fun r => ENNReal.ofReal (r⁻¹) * F (-Real.log r)
  rw [show (fun s  => Real.exp _) '' univ = Ioi (0 : ℝ) by
      ext r
      constructor
      · grind [Real.exp_pos]
      · intro hr
        exact ⟨-Real.log r, mem_univ _, by simp [Real.exp_log hr]⟩, Measure.restrict_univ] at h
  rw [h]
  apply lintegral_congr
  intro s
  rw [abs_neg, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul,
    Real.log_exp, neg_neg]

/-- The radial density of the removed chaos gives exactly the flat cylinder
reference, including the angular factor `2π`. -/
theorem lintegral_flatLateralReference_logRadius (hF : Measurable F) :
     ∫⁻ x, F (-Real.log ‖x‖) ∂volume.withDensity
      (fun x => ENNReal.ofReal (originLateralPlaneDensity x))  =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ s , F s := by
  have hd : Measurable  fun x : ℂ => ENNReal.ofReal (originLateralPlaneDensity x)  := by
    unfold originLateralPlaneDensity
    fun_prop
  have hf : Measurable  fun x : ℂ => F (-Real.log ‖x‖)  :=
    hF.comp (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf]
  let G (r : ℝ) := ENNReal.ofReal (r ^ (-2 : ℝ)) * F (-Real.log r)
  change  ∫⁻ x , G _  = _
  rw [show  ∫⁻ z : ℂ, G _  = ENNReal.ofReal _ * ∫⁻ r in Ioi _, ENNReal.ofReal r * G r by
      have heq r (hr : 0 ≤ r) : cylindricalRadius 0 r = r := by
        simp [cylindricalRadius, Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
      have h := lintegral_complex_cylindricalRadius (F := G) 0 (by fun_prop)
      simp_rw [heq _ (norm_nonneg _)] at h
      rw [h]
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      grind, show  ∫⁻ r in Ioi _, ENNReal.ofReal r * G r  =
      ∫⁻ r in Ioi _, ENNReal.ofReal  _  * F _ by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp [G]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, show r * r ^ (-2 : ℝ) = r⁻¹ by
          grind [Real.rpow_neg, Real.rpow_two]], lintegral_logRadius_jacobian]

include hγ hγ2

omit [IsProbabilityMeasure P] in
/-- The actual projected chaos has the exact interval intensity required by the lateral
predicate `DOZZ.IsLateralGMCOf`. This is proved before stationarity or any moment
theorem is used. -/
theorem lateralProjectedGMC_interval_intensity {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (a b : ℝ) :
    ∫⁻ ω, lateralProjectedGMC γ (originRadialPath Xc ω) (M ω) (Ioc a b) ∂P =
      ENNReal.ofReal (2 * Real.pi * (b - a)) := by
  rw [← Measure.bind_apply measurableSet_Ioc (lateralProjectedGMC_aemeasurable     (originRadialPath_aemeasurable    hc hcont) (equatorGFF_GMC_aemeasurable     hX hγ hγ2 hM) hM.1),
    show P.bind (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) = ENNReal.ofReal (2 * Real.pi) • volume by
      rw [show P.bind (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) = (volume.withDensity fun x => ENNReal.ofReal (originLateralPlaneDensity x)).map  fun x => -Real.log ‖x‖  by
          have hA := originRadialPath_aemeasurable    hc hcont
          have hMm := equatorGFF_GMC_aemeasurable     hX hγ hγ2 hM
          have hlog : Measurable  fun x : ℂ => -Real.log ‖x‖  :=
            measurable_neg.comp (Real.measurable_log.comp measurable_norm)
          rw [← show P.bind (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) = volume.withDensity _ by
              apply originRadialRemovedGMC_eq_of_chart_restrictions
              · rw [Measure.bind_apply (by measurability) (originRadialRemovedGMC_aemeasurable    γ (by fun_prop) (by fun_prop) hM.1)]
                grind [originRadialRemovedGMC_origin, lintegral_zero]
              · simp
              · intro n
                rw [show (P.bind _).restrict _ = logRegularizationReference _ originLateralPlaneDensity by
                    have hρ  :=  originLateralChartRadius_pos n 
                    let  := hX.1
                    obtain ⟨N, hN, _, heq⟩ := exists_originLateralChartGMC_radial_removed_identity      P hX hc hm hρ hcont hγ hγ2 hM
                    rw [← admissibleGMCVersion_expected_measure        (originLateralCircleRegularization_admissible    hX _ hc hm hρ) hγ hγ2 hN]
                    apply Measure.ext
                    intro S hS
                    rw [Measure.restrict_apply hS, Measure.bind_apply
                      (hS.inter (isOpen_originLateralChart _).measurableSet) (originRadialRemovedGMC_aemeasurable    γ (by fun_prop) (by fun_prop) hM.1),
                      Measure.bind_apply hS hN.1.aemeasurable]
                    apply lintegral_congr_ae
                    filter_upwards [heq] with ω hω
                    grind [Measure.restrict_apply],
                  logRegularizationReference,
                  restrict_withDensity (isOpen_originLateralChart _).measurableSet]]
          apply Measure.ext
          intro S hS
          rw [Measure.bind_apply hS (lateralProjectedGMC_aemeasurable     hA hMm hM.1), Measure.map_apply hlog hS,
            Measure.bind_apply (hS.preimage hlog) (originRadialRemovedGMC_aemeasurable    γ hA hMm hM.1)]
          apply lintegral_congr
          intro ω
          exact Measure.map_apply hlog hS,
        show ((volume : Measure ℂ).withDensity fun x => ENNReal.ofReal (originLateralPlaneDensity x)).map (fun x => -Real.log ‖x‖) = ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ) by
          apply Measure.ext
          intro S hS
          have h := lintegral_flatLateralReference_logRadius (F :=  S.indicator (1 : ℝ → ℝ≥0∞) ) (measurable_const.indicator hS)
          have hmap := lintegral_map (μ := (volume : Measure ℂ).withDensity
            fun x => ENNReal.ofReal (originLateralPlaneDensity x))
            (g := fun x : ℂ => -Real.log ‖x‖)
            (f := S.indicator (1 : ℝ → ℝ≥0∞))
            (by fun_prop) (by fun_prop)
          simp_all],
    Measure.smul_apply, smul_eq_mul, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by positivity)]

end DOZZ.Proofs

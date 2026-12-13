/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.CountableLimit
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.GMC.Moments.RhoCoulomb

@[expose] public noncomputable section

section

/-! Exact expected local lateral measure, obtained from admissible cutoff L¹ convergence. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

open DOZZ.Assembly

/-- The mean of a nonnegative compact cutoff test is exactly its reference integral,
once the cutoff lies in the admissible scale range. -/
theorem admissibleCutoffIntegral_nonnegative_intensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (γ r : ℝ)
    (hr : Real.exp (-r) ≤ ε₀)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ ω, ENNReal.ofReal (admissibleCutoffIntegral P U dens Y γ r f ω) ∂P =
      ∫⁻ x, ENNReal.ofReal (f x) ∂logRegularizationReference U dens := by
  have heq : (fun ω => ENNReal.ofReal (admissibleCutoffIntegral P U dens Y γ r f ω)) =ᵐ[P]
      fun ω => ∫⁻ x, ENNReal.ofReal (f x) *
        admissibleLogWickWeight P Y γ (Real.exp (-r)) x ω ∂logRegularizationReference U dens := by
    filter_upwards [(admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY
      (tsupport (f : ℂ → ℝ)) hfc hfU γ r hr ‖f‖ f f.continuous.measurable
      (fun x => f.norm_coe_le_norm x)
      (fun x hx => image_eq_zero_of_notMem_tsupport hx))] with ω hω
    rw [admissibleCutoffIntegral, ofReal_integral_eq_lintegral_ofReal hω
      (ae_of_all _ (fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le))]
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (hf0 x), ofReal_exp_eq_admissibleLogWickWeight]
  rw [lintegral_congr_ae heq]
  rw [lintegral_lintegral_swap ((ENNReal.measurable_ofReal.comp (f.continuous.measurable.comp measurable_snd)).mul
    (admissibleLogWickWeight_measurable_joint P U dens ε₀ Y hY γ (Real.exp (-r)))).aemeasurable]
  apply lintegral_congr
  intro x
  rw [lintegral_const_mul _ (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY
    γ _ x), lintegral_admissibleLogWickWeight P U dens ε₀ Y hY γ
    _ (Real.exp_pos _) hr x, mul_one]

/-- Every actual admissible version is the L¹ limit of its compact cutoff tests. -/
theorem admissibleGMCVersion_test_L1
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P U dens Y γ N)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) :
    Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
      ∫ x, f x ∂N ω| ∂P) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  by_cases hδtop : δ = ⊤
  · exact Eventually.of_forall (fun _ => hδtop ▸ le_top)
  obtain ⟨R, hR⟩ := admissibleGMCVersion_lintegral_abs_sub_le P U dens ε₀ Y hY γ hγ hγ2
    N hN f hfc hfU δ.toReal (ENNReal.toReal_pos hδ.ne' hδtop)
  filter_upwards [eventually_ge_atTop R] with r hr
  exact (hR r hr).trans_eq (ENNReal.ofReal_toReal hδtop)

/-- A bounded continuous compact test is integrable whenever its support has finite
measure. No global finiteness of the chart measure is required. -/
theorem integrable_compact_test_of_chart (μ : Measure ℂ)
    (f : BoundedContinuousFunction ℂ ℝ) (hfin : μ (tsupport f) < ⊤) :
    Integrable f μ := by
  have hK : MeasurableSet (tsupport f) := (isClosed_tsupport _).measurableSet
  let : IsFiniteMeasure (μ.restrict (tsupport f)) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hi : IntegrableOn f (tsupport f) μ := f.integrable (μ := μ.restrict (tsupport (f : ℂ → ℝ)))
  have heq : (tsupport f).indicator f = f := by
    funext x
    by_cases hx : x ∈ tsupport f
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  exact heq.symm ▸ hi.integrable_indicator hK

/-- Integrating a nonnegative compact test against the expected random measure equals
its deterministic reference integral. -/
theorem admissibleGMCVersion_expected_test_lintegral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P U dens Y γ N)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂P.bind N =
      ∫⁻ x, ENNReal.ofReal (f x) ∂logRegularizationReference U dens := by
  have hfmeas : Measurable (fun x => ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp f.continuous.measurable
  rw [Measure.lintegral_bind hN.1.aemeasurable hfmeas.aemeasurable, lintegral_congr_ae (by
      apply ae_of_all
      intro ω
      exact (ofReal_integral_eq_lintegral_ofReal
        (integrable_compact_test_of_chart _ f (hN.2.2.1 ω _ hfc hfU))
        (ae_of_all _ hf0)).symm)]
  /- Compact nonnegative tests of the actual admissible limit retain the exact Wick
mean; convergence in probability is upgraded using the proved L¹ theorem. -/
  let R := -Real.log ε₀
  have hR (r : ℝ) (hr : R ≤ r) : Real.exp (-r) ≤ ε₀ := by
    refine le_of_le_of_eq (Real.exp_le_exp.mpr (neg_le_neg hr)) ?_
    simp [R, neg_neg, Real.exp_log hY.cutoffPositive]
  apply lintegral_ofReal_eq_of_tendsto_l1 P (fun r => admissibleCutoffIntegral P U dens Y γ (max r R) f) _
  · intro r
    exact (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ _ f
      f.continuous.measurable).aemeasurable
  · exact ((measurable_compact_parameter_integral (fun _ : Unit => f)
      (f.continuous.measurable.comp measurable_snd) (tsupport (f : ℂ → ℝ)) hfc
      (fun _ => subset_rfl) N hN.1 (fun ω => hN.2.2.1 ω _ hfc hfU)).comp ((measurable_const : Measurable (fun _ : Ω => ())).prodMk
      measurable_id)).aemeasurable
  · intro r ω
    exact integral_nonneg (fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le)
  · intro ω
    exact integral_nonneg hf0
  · intro r
    exact admissibleCutoffIntegral_nonnegative_intensity P U dens ε₀ Y hY γ _
      (hR _ (le_max_right _ _)) f hfc hfU hf0
  · exact (admissibleGMCVersion_test_L1 P U dens ε₀ Y hY γ hγ hγ2 N hN f hfc hfU).comp (tendsto_atTop_mono (le_max_left · R) tendsto_id)

/-- The expected admissible chaos is finite on every compact subset of its chart. -/
theorem admissibleGMCVersion_expected_compact_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P U dens Y γ N)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) : P.bind N K < ⊤ := by
  obtain ⟨g, hg1, hgc, hgU, hg01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hY.openChart hKU
  let f := BoundedContinuousFunction.ofNormedAddCommGroup
    g g.continuous 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]
      exact (hg01 x).2)
  have hfc := hasCompactSupport_def.mpr hgc
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hg01 x).1
  have hlow : P.bind N K ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂P.bind N := by
    rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      change 1 ≤ ENNReal.ofReal (g x)
      simp [hg1 hx]
    · rw [indicator_of_notMem hx]
      exact zero_le
  exact hlow.trans_lt ((admissibleGMCVersion_expected_test_lintegral P U dens ε₀ Y hY γ hγ hγ2 N hN
    f hfc hgU hf0).symm ▸ (by
    have hi := integrable_compact_test_of_chart (logRegularizationReference U dens) f (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY
      (tsupport (f : ℂ → ℝ)) hfc hgU).lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0)]
    exact ENNReal.ofReal_lt_top))

/-- The expected admissible chaos measure is exactly its reference measure. This is
an equality of measures, rather than merely an upper intensity bound. -/
theorem admissibleGMCVersion_expected_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P U dens Y γ N) :
    P.bind N = logRegularizationReference U dens := by
  /- The expected measure has the same signed compact-test integrals as the reference
measure, by positive and negative parts and local finiteness. -/
  have admissibleGMCVersion_expected_signed_test (f : BoundedContinuousFunction ℂ ℝ)
      (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
      (∫ x, f x ∂P.bind N) = ∫ x, f x ∂logRegularizationReference U dens := by
    have hpos : ∀ g : BoundedContinuousFunction ℂ ℝ,
        HasCompactSupport g → tsupport g ⊆ U →
        (∫⁻ x, ENNReal.ofReal (g x) ∂P.bind N) =
          ∫⁻ x, ENNReal.ofReal (g x) ∂logRegularizationReference U dens := by
      intro g hgc hgU
      let gp := g ⊔ 0
      have hs : tsupport gp ⊆ tsupport g := by
        apply closure_mono
        intro x hx
        change _ ≠ 0
        intro hzero
        change max (g x) 0 ≠ 0 at hx
        rw [hzero, max_self] at hx
        exact hx rfl
      have heval (x : ℂ) : ENNReal.ofReal (gp x) = ENNReal.ofReal (g x) := by
        change ENNReal.ofReal (max (g x) 0) = _
        simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
      simpa only [heval] using admissibleGMCVersion_expected_test_lintegral P U dens ε₀ Y hY γ hγ hγ2 N hN
        gp (hgc.isCompact.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hgU) (fun x => le_max_right _ _)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_compact_test_of_chart _ f
      (admissibleGMCVersion_expected_compact_lt_top P U dens ε₀ Y hY γ hγ hγ2 N hN
        _ hfc hfU)),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_compact_test_of_chart _ f
        (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY
          _ hfc hfU).lt_top), hpos f hfc hfU]
    exact congrArg (fun x =>
        (∫⁻ x, ENNReal.ofReal (f x) ∂logRegularizationReference U dens).toReal - x.toReal)
      (hpos (-f) hfc.neg (by simpa using hfU))
  obtain ⟨K, hKc, hKU, _, _, hKcofinal, f, hf, hdense⟩ :=
    exists_countable_dense_admissible_tests U hY.openChart
  refine admissible_countable_tests_determine_chart_measures U hY.openChart
    (P.bind N) (logRegularizationReference U dens) ?_ ?_
    (fun L hL hLU => admissibleGMCVersion_expected_compact_lt_top
      P U dens ε₀ Y hY γ hγ hγ2 N hN L hL hLU)
    (fun L hL hLU => (admissible_logRegularization_reference_measure_ne_top
      P U dens ε₀ Y hY L hL hLU).lt_top)
    K hKc hKU hKcofinal f (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩)
    hdense (fun n m => admissibleGMCVersion_expected_signed_test (f (n, m)) (hf n m).1 (hf n m).2.2)
  · simp [Measure.bind_apply hY.openChart.measurableSet.compl hN.1.aemeasurable, hN.2.1]
  · apply withDensity_absolutelyContinuous
    simp [Measure.restrict_apply hY.openChart.measurableSet.compl]

/-- The expected actual removed measure on each chart is the flat-cylinder plane
reference measure on that chart. -/
theorem originRadialRemovedGMC_chart_intensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ γ : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    (P.bind (fun ω => (M ω).withDensity
      (lateralRadialWeight γ (originRadialPath Xc ω)))).restrict (originLateralChart ρ) =
        logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity := by
  let : IsProbabilityMeasure P := hX.1
  let F := fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))
  obtain ⟨N, hN, _, heq⟩ := exists_originLateralChartGMC_radial_removed_identity
    P X Xc hX hc hm hcont ρ γ hρ hγ hγ2 M hM
  rw [← admissibleGMCVersion_expected_measure P (originLateralChart ρ)
    originLateralPlaneDensity (min ρ 1) (originLateralCircleRegularization Xc ρ)
    (originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ)
    γ hγ hγ2 N hN]
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS, Measure.bind_apply
    (hS.inter (isOpen_originLateralChart ρ).measurableSet) (originRadialRemovedGMC_aemeasurable P γ
      _ (originRadialPath_aemeasurable P X Xc hc hcont) M
        (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1),
    Measure.bind_apply hS hN.1.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [heq] with ω hω
  rw [hω, Measure.restrict_apply hS]

/-- The expected actual polar projection is the logarithmic-radius image of the flat
plane reference measure. This uses measure equality before the polar integral. -/
theorem lateralProjectedGMC_expected_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    P.bind (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) =
      (volume.withDensity (fun x => ENNReal.ofReal
        (originLateralPlaneDensity x))).map (fun x => -Real.log ‖x‖) := by
  /- The entire expected removed plane measure has density `norm(x)^(-2)`.
The origin causes no atom in either measure; the countable charts determine both. -/
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hMm := equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM
  have hF := originRadialRemovedGMC_aemeasurable P γ (originRadialPath Xc) hA M hMm hM.1
  have hZ := lateralProjectedGMC_aemeasurable P γ (originRadialPath Xc) hA M hMm hM.1
  have hlog : Measurable (fun x : ℂ => -Real.log ‖x‖) :=
    measurable_neg.comp (Real.measurable_log.comp measurable_norm)
  conv_rhs => rhs; equals P.bind (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) =>
    symm
    let F := fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))
    apply originRadialRemovedGMC_eq_of_chart_restrictions
    · rw [Measure.bind_apply (measurableSet_singleton (0 : ℂ)) (originRadialRemovedGMC_aemeasurable P γ
      (originRadialPath Xc) (originRadialPath_aemeasurable P X Xc hc hcont) M
        (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1)]
      simp only [originRadialRemovedGMC_origin, lintegral_zero]
    · exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
    · intro n
      rw [originRadialRemovedGMC_chart_intensity P X Xc hX hc hm hcont
        _ γ (originLateralChartRadius_pos n) hγ hγ2 M hM,
        logRegularizationReference,
        restrict_withDensity (isOpen_originLateralChart _).measurableSet]
  apply Measure.ext
  intro S hS
  rw [Measure.bind_apply hS hZ, Measure.map_apply hlog hS,
    Measure.bind_apply (hS.preimage hlog) hF]
  apply lintegral_congr
  intro ω
  exact Measure.map_apply hlog hS

/-- Complex polar coordinates for a general nonnegative radial test. -/
theorem lintegral_complex_norm (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : ℂ, F ‖z‖) = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ r in Ioi 0, ENNReal.ofReal r * F r := by
  have heq (r : ℝ) (hr : 0 ≤ r) : cylindricalRadius 0 r = r := by
    simp only [cylindricalRadius, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
  have h := lintegral_complex_cylindricalRadius 0 F hF
  simp_rw [heq _ (norm_nonneg _)] at h
  rw [h]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  grind

/-- The substitution `r = exp(-s)` converts the radial density `1/r` into Lebesgue
measure on the whole logarithmic cylinder, with both signs of `s` included. -/
theorem lintegral_logRadius_jacobian (F : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹) * F (-Real.log r)) = ∫⁻ s : ℝ, F s := by
  have hderiv (s : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun s _ => (hderiv s).hasDerivWithinAt) (by
      intro s _ t _ h
      exact neg_injective (Real.exp_injective h))
    (fun r => ENNReal.ofReal (r⁻¹) * F (-Real.log r))
  conv at h => lhs; lhs; rhs; equals Ioi 0 =>
    ext r
    constructor
    · rintro ⟨s, _, rfl⟩
      exact Real.exp_pos _
    · intro hr
      exact ⟨-Real.log r, mem_univ _, by simp [neg_neg, Real.exp_log hr]⟩
  rw [Measure.restrict_univ] at h
  rw [h]
  apply lintegral_congr
  intro s
  rw [abs_neg, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_inv_cancel₀ (Real.exp_pos _).ne', ENNReal.ofReal_one, one_mul,
    Real.log_exp, neg_neg]

/-- The radial density of the removed chaos gives exactly the flat cylinder
reference, including the angular factor `2π`. -/
theorem lintegral_flatLateralReference_logRadius
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (-Real.log ‖x‖) ∂volume.withDensity
      (fun x => ENNReal.ofReal (originLateralPlaneDensity x))) =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ s : ℝ, F s := by
  have hd : Measurable (fun x => ENNReal.ofReal (originLateralPlaneDensity x)) := by
    unfold originLateralPlaneDensity
    fun_prop
  have hf : Measurable (fun x : ℂ => F (-Real.log ‖x‖)) :=
    hF.comp (measurable_neg.comp (Real.measurable_log.comp measurable_norm))
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf]
  let G : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (-2 : ℝ)) * F (-Real.log r)
  change (∫⁻ x : ℂ, G ‖x‖) = _
  rw [lintegral_complex_norm G (by fun_prop)]
  conv_lhs => arg 2; equals ∫⁻ r in Ioi 0, ENNReal.ofReal (r⁻¹) * F (-Real.log r) =>
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp [G]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le]
    rw [Real.rpow_neg hr.le, Real.rpow_two]
    field_simp
  rw [lintegral_logRadius_jacobian]

/-- The logarithmic-radius image of the planar reference is exactly `2π` times
Lebesgue measure, as a full equality of measures. -/
theorem flatLateralReference_logRadius :
    ((volume : Measure ℂ).withDensity (fun x => ENNReal.ofReal
      (originLateralPlaneDensity x))).map (fun x => -Real.log ‖x‖) =
        ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ) := by
  apply Measure.ext
  intro S hS
  have h := lintegral_flatLateralReference_logRadius (S.indicator (1 : ℝ → ℝ≥0∞))
    (measurable_const.indicator hS)
  have hmap := lintegral_map (μ := (volume : Measure ℂ).withDensity
    (fun x => ENNReal.ofReal (originLateralPlaneDensity x)))
    (g := fun x : ℂ => -Real.log ‖x‖)
    (f := S.indicator (1 : ℝ → ℝ≥0∞))
    ((measurable_const : Measurable (1 : ℝ → ℝ≥0∞)).indicator hS) (measurable_neg.comp (Real.measurable_log.comp measurable_norm))
  rw [← hmap] at h
  simpa [lintegral_indicator_one hS, Measure.smul_apply, smul_eq_mul] using h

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
  rw [← Measure.bind_apply measurableSet_Ioc (lateralProjectedGMC_aemeasurable P γ (originRadialPath Xc) (originRadialPath_aemeasurable P X Xc hc hcont) M
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1),
    lateralProjectedGMC_expected_measure P X Xc hX hc hm hcont γ hγ hγ2 M hM,
    flatLateralReference_logRadius, Measure.smul_apply, smul_eq_mul, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (mul_pos (by norm_num) Real.pi_pos).le]

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open DOZZ.Assembly Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Dilation transport for the actual radial-removed chaos. -/

/-- Exact dilation change of variables for the full flat lateral planar reference. -/
theorem lintegral_flatLateralReference_dilation
    (c : ℝ) (hc : 0 < c) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (c * x) ∂volume.withDensity
      (fun x => ENNReal.ofReal (originLateralPlaneDensity x))) =
    ∫⁻ x, f x ∂volume.withDensity
      (fun x => ENNReal.ofReal (originLateralPlaneDensity x)) := by
  let d : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (originLateralPlaneDensity x)
  have hd : Measurable d := by
    dsimp [d, originLateralPlaneDensity]
    fun_prop
  have hm : Measurable ((c : ℂ) * ·) := by fun_prop
  have hdc (x : ℂ) : ENNReal.ofReal (c ^ 2) * d (c * x) = d x := by
    dsimp [d]
    rw [originLateralPlaneDensity_dilation c hc,
      Real.rpow_neg hc.le, Real.rpow_two,
      ← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), one_mul]
  have hv := complexVolume_map_smul hc.ne'
  simp only [Complex.real_smul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hc))] at hv
  have hfc : Measurable (fun x => f (c * x)) := hf.comp hm
  change (∫⁻ x, f (c * x) ∂volume.withDensity d) =
    ∫⁻ x, f x ∂volume.withDensity d
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hfc,
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  change (∫⁻ x : ℂ, d x * f (c * x)) = ∫⁻ x : ℂ, d x * f x
  have hprod : Measurable (fun x => d (c * x) * f (c * x)) :=
    (hd.comp hm).mul hfc
  have hdf : Measurable (fun x => d x * f x) := hd.mul hf
  calc
    (∫⁻ x : ℂ, d x * f (c * x)) =
        ENNReal.ofReal (c ^ 2) * ∫⁻ x : ℂ, d (c * x) * f (c * x) := by
      rw [← lintegral_const_mul _ hprod]
      apply lintegral_congr
      intro x
      rw [← mul_assoc, hdc]
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ x : ℂ, d x * f x
        ∂volume.map ((c : ℂ) * ·) := by
      rw [lintegral_map hdf hm]
  rw [hv, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg c),
    mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), ENNReal.ofReal_one, one_mul]

/-- The flat planar reference is a measure-preserving dilation measure. -/
theorem flatLateralReference_dilation (c : ℝ) (hc : 0 < c) :
    ((volume : Measure ℂ).withDensity
      (fun x => ENNReal.ofReal (originLateralPlaneDensity x))).map (fun x : ℂ => c * x) =
      (volume : Measure ℂ).withDensity
        (fun x => ENNReal.ofReal (originLateralPlaneDensity x)) := by
  apply Measure.ext
  intro S hS
  have h := lintegral_flatLateralReference_dilation c hc (S.indicator (1 : ℂ → ℝ≥0∞))
    (measurable_const.indicator hS)
  have he := lintegral_map (μ := (volume : Measure ℂ).withDensity
    (fun x => ENNReal.ofReal (originLateralPlaneDensity x)))
    (g := fun x : ℂ => (c : ℂ) * x) (f := S.indicator (1 : ℂ → ℝ≥0∞))
    ((measurable_const : Measurable (1 : ℂ → ℝ≥0∞)).indicator hS) (by fun_prop)
  rw [← he] at h
  simpa [lintegral_indicator_one hS] using h

/-- Chart restriction commutes with dilation of the flat reference measure. -/
theorem originLateralReference_dilation (ρ c : ℝ) (hc : 0 < c) :
    (logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity).map
      ((c : ℂ) * ·) =
    logRegularizationReference (originLateralChart (c * ρ)) originLateralPlaneDensity := by
  have hs := (isOpen_originLateralChart (c * ρ)).measurableSet
  unfold logRegularizationReference
  rw [← restrict_withDensity (isOpen_originLateralChart ρ).measurableSet,
    ← restrict_withDensity hs, ← show ((c : ℂ) * ·) ⁻¹' originLateralChart (c * ρ) =
      originLateralChart ρ by
    ext x
    exact originLateralChart_dilation_mem ρ c hc x,
    ← Measure.restrict_map (by fun_prop) hs, flatLateralReference_dilation c hc]

/-- Extending a chart cutoff by zero preserves the dilation finite-dimensional law on the
whole plane. This permits spatial-law transfer against a finite compact reference. -/
theorem originLateralCircleRegularization_dilation_zeroed_fdd_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ c ε : ℝ) (hρ : 0 < ρ) (hcpos : 0 < c) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (K : Set ℂ) (hKU : K ⊆ originLateralChart ρ) (n : ℕ) (xs : Fin n → ℂ) :
    P.map (fun ω i => K.indicator
      (fun x => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * x)) (xs i)) =
    P.map (fun ω i => K.indicator
      (fun x => originLateralCircleRegularization Xc ρ ω ε x) (xs i)) := by
  classical
  let x₀ : ℂ := (3 * ρ : ℝ)
  have hx₀ : x₀ ∈ originLateralChart ρ := by
    change 2 * ρ < ‖((3 * ρ : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) hρ)]
    linarith
  let ys : Fin n → ℂ := fun i => if xs i ∈ K then xs i else x₀
  have hys i : ys i ∈ originLateralChart ρ := by
    dsimp [ys]
    split
    · grind
    · exact hx₀
  let mask : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => if xs i ∈ K then u i else 0
  have hmask : Measurable mask := by
    apply measurable_pi_iff.mpr
    intro i
    dsimp [mask]
    split
    · fun_prop
    · exact measurable_const
  have hmy : Measurable (fun ω i =>
      originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * ys i)) :=
    measurable_pi_iff.mpr fun i =>
      (originLateralCircleRegularization_measurableAtScale Xc hm (c * ρ)
        (mul_pos hcpos hρ) (c * ε)).comp (measurable_id.prodMk measurable_const)
  have hmx : Measurable (fun ω i => originLateralCircleRegularization Xc ρ ω ε (ys i)) :=
    measurable_pi_iff.mpr fun i =>
      (originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ ε).comp
        (measurable_id.prodMk measurable_const)
  have h := congrArg (fun μ => μ.map mask)
    (originLateralCircleRegularization_dilation_fdd_law P X Xc hX hc hm
      ρ c ε hρ hcpos hε hερ n ys hys)
  rw [Measure.map_map hmask hmy, Measure.map_map hmask hmx] at h
  convert h using 1
  · congr 1
    funext ω i
    by_cases hi : xs i ∈ K <;> simp [mask, ys, hi]
  · congr 1
    funext ω i
    by_cases hi : xs i ∈ K <;> simp [mask, ys, hi]

/-- Transport of the actual cutoff integral, with the exact scaled cutoff radius and
reference Jacobian. It does not assert equality of source and transformed samples. -/
theorem originLateralCutoff_dilation_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (ρ c : ℝ) (hc : 0 < c) (γ r : ℝ)
    (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ) :
    regularizedLogChaosTestMass P (originLateralChart (c * ρ)) originLateralPlaneDensity
      (originLateralCircleRegularization Xc (c * ρ)) γ (r - Real.log c) ω f =
    ∫ x, f (c * x) * Real.exp
      (γ * originLateralCircleRegularization Xc (c * ρ) ω (c * Real.exp (-r)) (c * x) -
        γ ^ 2 / 2 * gaussianVariance P (fun η =>
          originLateralCircleRegularization Xc (c * ρ) η (c * Real.exp (-r)) (c * x)))
      ∂logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity := by
  /- The reference transport is a measure-preserving map between the two charts. -/
  have originLateralReference_measurePreserving_dilation :
      MeasurePreserving ((c : ℂ) * ·)
        (logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity)
        (logRegularizationReference (originLateralChart (c * ρ)) originLateralPlaneDensity) := ⟨by fun_prop, originLateralReference_dilation ρ c hc⟩
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hm : Measurable (fun x : ℂ => (c : ℂ) * x) := by fun_prop
  unfold regularizedLogChaosTestMass
  rw [show Real.exp (-(r - Real.log c)) = c * Real.exp (-r) by
    conv_lhs => arg 1; equals Real.log c + -r => ring
    rw [Real.exp_add, Real.exp_log hc]]
  have h := ((originLateralReference_measurePreserving_dilation).integral_comp (hm.measurableEmbedding (fun _ _ h => mul_left_cancel₀ hcn h))
    (fun x => f x * Real.exp (γ * originLateralCircleRegularization Xc (c * ρ) ω
      (c * Real.exp (-r)) x - γ ^ 2 / 2 * gaussianVariance P (fun η =>
        originLateralCircleRegularization Xc (c * ρ) η (c * Real.exp (-r)) x)))).symm
  simpa [gaussianVariance, gaussianCovariance, pow_two] using h

/-- Every finite compact test vector of the actual lateral Wick cutoffs has the exact
spatial dilation law, with the transformed cutoff radius kept explicit. -/
theorem originLateralCutoff_dilation_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ c : ℝ) (hρ : 0 < ρ) (hcpos : 0 < c) (γ r : ℝ)
    (hr : Real.exp (-r) ≤ min ρ 1)
    (hrc : c * Real.exp (-r) ≤ min (c * ρ) 1)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ)
    {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hzero : ∀ j x, x ∉ K → f j (c * x) = 0) :
    P.map (fun ω j => regularizedLogChaosTestMass P (originLateralChart (c * ρ))
      originLateralPlaneDensity (originLateralCircleRegularization Xc (c * ρ))
      γ (r - Real.log c) ω (f j)) =
    P.map (fun ω j => regularizedLogChaosTestMass P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω
      ((f j).compContinuous ⟨fun x : ℂ => (c : ℂ) * x, by fun_prop⟩)) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let U := originLateralChart ρ
  let V := originLateralChart (c * ρ)
  let Y := originLateralCircleRegularization Xc ρ
  let Z := originLateralCircleRegularization Xc (c * ρ)
  let ε := Real.exp (-r)
  let ν : Measure ℂ := (logRegularizationReference U originLateralPlaneDensity).restrict K
  have hY := originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ
  have hZ := originLateralCircleRegularization_admissible P X Xc hX hc hm
    (c * ρ) (mul_pos hcpos hρ)
  have hKmeas := hK.measurableSet
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (admissible_logRegularization_reference_measure_ne_top P U originLateralPlaneDensity
      _ Y hY K hK hKU).lt_top
  let : IsFiniteMeasure ν := hν
  let νf : FiniteMeasure ℂ := ⟨ν, hν⟩
  let variance : ℂ → ℝ := fun x => gaussianVariance P (fun ω => Y ω ε x)
  have hv :=
    admissibleLogRegularization_variance_measurable P U originLateralPlaneDensity
      (min ρ 1) Y hY ε
  let W : Ω → ℂ → ℝ := fun ω x => K.indicator (Y ω ε) x
  let W' : Ω → ℂ → ℝ := fun ω x => K.indicator (fun x => Z ω (c * ε) (c * x)) x
  have harg : Measurable (fun p : Ω × ℂ => (p.1, (c : ℂ) * p.2)) :=
    measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hW' : Measurable (fun p : Ω × ℂ => W' p.1 p.2) :=
    ((hZ.measurableAtScale (c * ε)).comp harg).indicator (hKmeas.preimage measurable_snd)
  let z : Fin m → ℂ → ℝ → ℝ := fun j x t => f j (c * x) *
    Real.exp (γ * t - γ ^ 2 / 2 * variance x)
  have hz j : Measurable (fun p : ℂ × ℝ => z j p.1 p.2) := by
    fun_prop
  have hiW j : ∀ᵐ ω ∂P, Integrable (fun x => z j x (W ω x)) ν := by
    have hi := admissibleCutoff_integrand_integrable_ae P U originLateralPlaneDensity
      (min ρ 1) Y hY K hK hKU γ r hr ‖f j‖ (fun x => f j (c * x))
      (by fun_prop) (fun x => (f j).norm_coe_le_norm _)
      (hzero j)
    filter_upwards [hi] with ω hω
    apply hω.restrict.congr
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    simp only [z, W, indicator_of_mem hx, variance, ε, gaussianVariance,
      gaussianCovariance, pow_two]
  let scale : ℂ → ℂ := fun x => c * x
  have hscale : Measurable scale := by fun_prop
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hinj : Function.Injective scale := fun _ _ h => mul_left_cancel₀ hcn h
  have hsKU : scale '' K ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    exact (originLateralChart_dilation_mem ρ c hcpos y).mpr (hKU hy)
  have hzerotarget j x (hx : x ∉ scale '' K) : f j x = 0 := by
    let y : ℂ := (c : ℂ)⁻¹ * x
    have hxy : scale y = x := by
      simp [scale, y, ← mul_assoc, mul_inv_cancel₀ hcn, one_mul]
    simpa only [← hxy] using hzero j y (hx ⟨y, ·, hxy⟩)
  have hexp : Real.exp (-(r - Real.log c)) = c * ε := by
    conv_lhs => arg 1; equals Real.log c + -r => ring
    rw [Real.exp_add, Real.exp_log hcpos]
  have hiW' j : ∀ᵐ ω ∂P, Integrable (fun x => z j x (W' ω x)) ν := by
    have hi := admissibleCutoff_integrand_integrable_ae P V originLateralPlaneDensity
      (min (c * ρ) 1) Z hZ (scale '' K) (hK.image (by fun_prop)) hsKU γ (r - Real.log c)
      (hexp ▸ hrc) ‖f j‖ (f j) (f j).continuous.measurable
      (fun x => (f j).norm_coe_le_norm x)
      (hzerotarget j)
    filter_upwards [hi] with ω hω
    rw [hexp] at hω
    rw [← originLateralReference_dilation ρ c hcpos] at hω
    have hipull := (hscale.measurableEmbedding hinj).integrable_map_iff.mp hω
    apply hipull.restrict.congr
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    dsimp only [Function.comp_apply, scale]
    simp only [z, W', indicator_of_mem hx, variance]
    conv_lhs => arg 2; arg 1; arg 2; arg 2; equals gaussianVariance P (fun η => Y η ε x) =>
      simpa [gaussianVariance, gaussianCovariance, pow_two] using originLateralCircleRegularization_dilation_variance P X Xc hX hc hm
        ρ c ε hρ hcpos (Real.exp_pos _) (hr.trans (min_le_left _ _)) x (hKU hx)
  have hfdd (n : ℕ) (xs : Fin n → ℂ) :=
    (originLateralCircleRegularization_dilation_zeroed_fdd_law P X Xc hX hc hm
      ρ c ε hρ hcpos (Real.exp_pos _) (hr.trans (min_le_left _ _)) K hKU n xs).symm
  have hlaw := spatialIntegral_vector_law_of_fdd_finite νf W W' z ((hY.measurableAtScale ε).indicator (hKmeas.preimage measurable_snd)) hW' hz hiW hiW' hfdd
  have hleft ω j : (∫ x, z j x (W ω x) ∂ν) =
      regularizedLogChaosTestMass P U originLateralPlaneDensity Y γ r ω
        ((f j).compContinuous ⟨scale, by fun_prop⟩) := by
    rw [← integral_indicator hKmeas]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · simp [W, z, variance, ε, scale, hx, BoundedContinuousFunction.compContinuous_apply,
          gaussianVariance, gaussianCovariance, pow_two]
      · simp [hx, hzero, BoundedContinuousFunction.compContinuous_apply, scale]
  have hright ω j : (∫ x, z j x (W' ω x) ∂ν) =
      regularizedLogChaosTestMass P V originLateralPlaneDensity Z γ (r - Real.log c) ω (f j) := by
    rw [originLateralCutoff_dilation_integral P Xc ρ c hcpos γ r ω (f j)]
    rw [← integral_indicator hKmeas]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · simp only [indicator_of_mem hx, W', z, variance]
        rw [originLateralCircleRegularization_dilation_variance P X Xc hX hc hm
          ρ c ε hρ hcpos (Real.exp_pos _) (hr.trans (min_le_left _ _)) x (hKU hx)]
      · simp [indicator_of_notMem hx, z, hzero j x hx, zero_mul]
  change P.map (fun ω j => ∫ x, z j x (W ω x) ∂ν) =
    P.map (fun ω j => ∫ x, z j x (W' ω x) ∂ν) at hlaw
  simp_rw [hleft, hright] at hlaw
  exact hlaw.symm

/-- Compact tests of the actual radial-removed measure are limits of its actual lateral Wick
cutoffs. The local independent chaos is used only through its proved identification. -/
theorem originRadialRemovedGMC_test_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ γ : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ originLateralChart ρ) :
    TendstoInMeasure P
      (fun r ω => regularizedLogChaosTestMass P (originLateralChart ρ) originLateralPlaneDensity
        (originLateralCircleRegularization Xc ρ) γ r ω f) atTop
      (fun ω => ∫ x, f x ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) := by
  obtain ⟨N, hN, _, hid⟩ := exists_originLateralChartGMC_radial_removed_identity
    P X Xc hX hc hm hcont ρ γ hρ hγ hγ2 M hM
  apply TendstoInMeasure.congr_right _ (hN.2.2.2 f hfc hfU)
  filter_upwards [hid] with ω hω
  rw [hω, ← integral_indicator (isOpen_originLateralChart ρ).measurableSet]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ originLateralChart ρ
    · exact indicator_of_mem hx _
    · simp [image_eq_zero_of_notMem_tsupport (fun hf => hx (hfU hf))]

/-- The exact dilation law of every finite compact test vector passes to the actual
radial-removed GMC on the original probability space. -/
theorem originRadialRemovedGMC_dilation_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ c γ : ℝ) (hρ : 0 < ρ) (hcpos : 0 < c) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ)
    {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hfc : ∀ j, HasCompactSupport (f j))
    (hfV : ∀ j, tsupport (f j) ⊆ originLateralChart (c * ρ))
    (hzero : ∀ j x, x ∉ K → f j (c * x) = 0)
    (hgc : ∀ j, HasCompactSupport (fun x => f j (c * x)))
    (hgU : ∀ j, tsupport (fun x => f j (c * x)) ⊆ originLateralChart ρ) :
    P.map (fun ω j => ∫ x, f j x
      ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) =
    P.map (fun ω j => ∫ x, f j (c * x)
      ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) := by
  let : IsProbabilityMeasure P := hX.1
  let g : Fin m → BoundedContinuousFunction ℂ ℝ := fun j =>
    (f j).compContinuous ⟨fun x => c * x, by fun_prop⟩
  let T := fun r ω j => regularizedLogChaosTestMass P (originLateralChart (c * ρ))
    originLateralPlaneDensity (originLateralCircleRegularization Xc (c * ρ)) γ r ω (f j)
  let S := fun r ω j => regularizedLogChaosTestMass P (originLateralChart ρ)
    originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω (g j)
  have hA := originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ
  have hB := originLateralCircleRegularization_admissible P X Xc hX hc hm
    (c * ρ) (mul_pos hcpos hρ)
  have hmT r j : Measurable (fun ω => T r ω j) :=
    admissibleCutoffIntegral_measurable P _ _ _ _ hB γ r (f j) (f j).continuous.measurable
  have hmS r j : Measurable (fun ω => S r ω j) :=
    admissibleCutoffIntegral_measurable P _ _ _ _ hA γ r (g j) (g j).continuous.measurable
  have heps : Tendsto (fun n : ℕ => Real.exp (-n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (heps.eventually (gt_mem_nhds (lt_min (lt_min hρ zero_lt_one) (div_pos (lt_min (mul_pos hcpos hρ) zero_lt_one) hcpos))))
  let t : ℕ → ℝ := fun n => (L + n : ℕ)
  have ht : Tendsto t atTop atTop := by
    simpa only [t, Nat.add_comm, Function.comp_def] using
      (tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat L)
  have htt : Tendsto (t · - Real.log c) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-Real.log c) ht).congr fun _ => by ring
  have hlimT j := (originRadialRemovedGMC_test_limit P X Xc hX hc hm hcont
    (c * ρ) γ (mul_pos hcpos hρ) hγ hγ2 M hM (f j) (hfc j) (hfV j)).comp htt
  have hlimS j := (originRadialRemovedGMC_test_limit P X Xc hX hc hm hcont
    ρ γ hρ hγ hγ2 M hM (g j) (hgc j) (hgU j)).comp ht
  apply gmc_limit_test_vector_law
    (fun n ω j => T (t n - Real.log c) ω j) (fun n ω j => S (t n) ω j)
  · fun_prop
  · fun_prop
  · exact AEMeasurable.of_eval fun j =>
      ((hlimT j).aestronglyMeasurable (fun n => (hmT _ j).aestronglyMeasurable)).aemeasurable
  · exact AEMeasurable.of_eval fun j =>
      ((hlimS j).aestronglyMeasurable (fun n => (hmS _ j).aestronglyMeasurable)).aemeasurable
  · intro n
    have hb := (hL _ (Nat.le_add_right L n)).le
    refine originLateralCutoff_dilation_test_vector_law P X Xc hX hc hm
      ρ c hρ hcpos γ _ (hb.trans (min_le_left _ _)) ?_ K hK hKU f hzero
    simpa only [t, mul_comm] using
      (le_div_iff₀ hcpos).mp (hb.trans (min_le_right _ _))
  · exact hlimT
  · exact hlimS

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set
open scoped Distributions _root_.ENNReal Topology

/-- A bounded open annulus used to exhaust the punctured plane. -/
def lateralLawAnnulus (n : ℕ) : Set ℂ :=
  {x | 1 / ((n : ℝ) + 2) < ‖x‖ ∧ ‖x‖ < (n : ℝ) + 2}

/-- The annular exhaustion consists of open sets. -/
theorem isOpen_lateralLawAnnulus (n : ℕ) : IsOpen (lateralLawAnnulus n) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

/-- Its closure is compact and stays away from the origin. -/
theorem lateralLawAnnulus_closure (n : ℕ) :
    IsCompact (closure (lateralLawAnnulus n)) ∧ 0 ∉ closure (lateralLawAnnulus n) := by
  have hs : closure (lateralLawAnnulus n) ⊆
      {x : ℂ | 1 / (n + 2) ≤ ‖x‖ ∧ ‖x‖ ≤ n + 2} := by
    apply closure_minimal
    · exact fun _ hx => ⟨hx.1.le, hx.2.le⟩
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
  constructor
  · apply (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 2)).of_isClosed_subset isClosed_closure
    intro x hx
    simpa using (hs hx).2
  · intro h
    refine (not_le_of_gt ?_) (by simpa using (hs h).1)
    positivity

/-- The annuli increase. -/
theorem lateralLawAnnulus_monotone : Monotone lateralLawAnnulus := by
  intro n k hnk x hx
  have hnk' : (n : ℝ) + 2 ≤ k + 2 := by gcongr
  exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hnk') hx.1,
    hx.2.trans_le hnk'⟩

/-- Every nonzero point is in some annulus. -/
theorem lateralLawAnnulus_exhaustion :
    (⋃ n, lateralLawAnnulus n) = ({0})ᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact norm_pos_iff.mp (lt_trans (by positivity) hn.1)
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ (1 / ‖x‖))
    apply mem_iUnion.mpr
    refine ⟨n, ?_, ?_⟩
    · have ht : 1 / ‖x‖ < n + 2 := (le_max_right _ _).trans_lt hn |>.trans (by linarith)
      exact (div_lt_iff₀ (by positivity)).mpr
        (by simpa [one_mul, mul_comm] using (div_lt_iff₀ (norm_pos_iff.mpr hx)).mp ht)
    · exact (le_max_left _ _).trans_lt hn |>.trans (by linarith)

private abbrev LateralAnnularOpen :=
  {U : Set ℂ // IsOpen U ∧ IsCompact (closure U) ∧ (0 : ℂ) ∉ closure U}
private abbrev LateralLocallyFiniteMeasure :=
  {μ : Measure ℂ // μ {0} = 0 ∧ ∀ K : Set ℂ,
    IsCompact K → (0 : ℂ) ∉ K → μ K < ⊤}
private def lateralAnnularMeasureCode (μ : LateralLocallyFiniteMeasure) :
    LateralAnnularOpen → ℝ≥0∞ := fun U => μ.1 U.1

/-- The law of a locally finite punctured-plane random measure is determined by finite
vectors of relatively compact open masses. Measurability up to a null event suffices. -/
theorem lateral_random_measure_law_of_annular_open_fdd
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (M N : Ω → Measure ℂ) (hM : AEMeasurable M P) (hN : AEMeasurable N P)
    (hMf : ∀ ω, M ω {0} = 0 ∧ ∀ K : Set ℂ,
      IsCompact K → (0 : ℂ) ∉ K → M ω K < ⊤)
    (hNf : ∀ ω, N ω {0} = 0 ∧ ∀ K : Set ℂ,
      IsCompact K → (0 : ℂ) ∉ K → N ω K < ⊤)
    (hfdd : ∀ (ι : Type) [Fintype ι] (U : ι → Set ℂ),
      (∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ (0 : ℂ) ∉ closure (U j)) →
      P.map (fun ω j => M ω (U j)) = P.map (fun ω j => N ω (U j))) :
    P.map M = P.map N := by
  classical
  let C := measurableCylinders (fun _ : LateralAnnularOpen => ℝ≥0∞)
  let mOutput : MeasurableSpace LateralLocallyFiniteMeasure :=
    MeasurableSpace.pi.comap lateralAnnularMeasureCode
  let : MeasurableSpace LateralLocallyFiniteMeasure := mOutput
  let outM : Ω → LateralLocallyFiniteMeasure := fun ω => ⟨M ω, hMf ω⟩
  let outN : Ω → LateralLocallyFiniteMeasure := fun ω => ⟨N ω, hNf ω⟩
  let Cout := Set.preimage lateralAnnularMeasureCode '' C
  have hgen : mOutput = MeasurableSpace.generateFrom Cout := by
    simp [mOutput, Cout, C, ← generateFrom_measurableCylinders,
      MeasurableSpace.comap_generateFrom]
  have hpi : IsPiSystem Cout := by
    intro A hA B hB hAB
    rcases hA with ⟨A', hA', rfl⟩
    rcases hB with ⟨B', hB', rfl⟩
    refine ⟨A' ∩ B', isPiSystem_measurableCylinders A' hA' B' hB' ?_, ?_⟩
    · rcases hAB with ⟨q, hq⟩
      exact ⟨lateralAnnularMeasureCode q, hq⟩
    · simp
  have hcode : Measurable lateralAnnularMeasureCode := Measurable.of_comap_le le_rfl
  have hto : @Measurable LateralLocallyFiniteMeasure LateralLocallyFiniteMeasure
      Subtype.instMeasurableSpace mOutput id := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_id]
    let : MeasurableSpace LateralLocallyFiniteMeasure := Subtype.instMeasurableSpace
    exact (measurable_pi_iff.mpr fun U =>
      (Measure.measurable_coe U.2.1.measurableSet).comp measurable_subtype_coe).comap_le
  have hom : AEMeasurable outM P :=
    @Measurable.comp_aemeasurable Ω LateralLocallyFiniteMeasure LateralLocallyFiniteMeasure
      _ mOutput P Subtype.instMeasurableSpace outM id hto
      (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ M P hM _ hMf)
  have hon : AEMeasurable outN P :=
    @Measurable.comp_aemeasurable Ω LateralLocallyFiniteMeasure LateralLocallyFiniteMeasure
      _ mOutput P Subtype.instMeasurableSpace outN id hto
      (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ N P hN _ hNf)
  have hrestrict (n : ℕ) : Measurable
      (fun q : LateralLocallyFiniteMeasure => q.1.restrict (lateralLawAnnulus n)) := by
    let : ∀ q : LateralLocallyFiniteMeasure,
        IsFiniteMeasure (q.1.restrict (lateralLawAnnulus n)) := fun q => ⟨by
      simpa using lt_of_le_of_lt (measure_mono subset_closure)
        (q.2.2 _ (lateralLawAnnulus_closure n).1 (lateralLawAnnulus_closure n).2)⟩
    apply Measurable.measure_of_isPiSystem rfl isPiSystem_isOpen
    · intro S hS
      change IsOpen S at hS
      have hcs : closure (S ∩ lateralLawAnnulus n) ⊆ closure (lateralLawAnnulus n) :=
        closure_mono inter_subset_right
      have hu : IsOpen (S ∩ lateralLawAnnulus n) ∧
          IsCompact (closure (S ∩ lateralLawAnnulus n)) ∧
          0 ∉ closure (S ∩ lateralLawAnnulus n) :=
        ⟨hS.inter (isOpen_lateralLawAnnulus n),
          (lateralLawAnnulus_closure n).1.of_isClosed_subset isClosed_closure hcs,
          fun h => (lateralLawAnnulus_closure n).2 (hcs h)⟩
      simpa only [lateralAnnularMeasureCode, Measure.restrict_apply hS.measurableSet] using
        (measurable_pi_iff.mp hcode) ⟨S ∩ lateralLawAnnulus n, hu⟩
    · simpa only [lateralAnnularMeasureCode, Measure.restrict_apply_univ] using
        (measurable_pi_iff.mp hcode) ⟨lateralLawAnnulus n,
          isOpen_lateralLawAnnulus n, lateralLawAnnulus_closure n⟩
  have hforget : Measurable (fun q : LateralLocallyFiniteMeasure => q.1) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have heq : (fun q : LateralLocallyFiniteMeasure => q.1 S) =
        fun q => ⨆ n, q.1.restrict (lateralLawAnnulus n) S := by
      funext q
      have hsupport : q.1.restrict (⋃ n, lateralLawAnnulus n) = q.1 := by
        exact lateralLawAnnulus_exhaustion ▸ Measure.restrict_eq_self_of_ae_mem (by
          rw [ae_iff]; simpa using q.2.1)
      exact congrArg (fun μ : Measure ℂ => μ S) hsupport.symm ▸ Measure.restrict_iUnion_apply_eq_iSup lateralLawAnnulus_monotone.directed_le hS
    exact heq ▸ Measurable.iSup fun n => (Measure.measurable_coe hS).comp (hrestrict n)
  have hLaw : P.map outM = P.map outN := by
    apply MeasureTheory.ext_of_generate_finite Cout hgen hpi
    · intro S hS
      rcases hS with ⟨A, hA, rfl⟩
      rcases (mem_measurableCylinders A).1 hA with ⟨s, As, hAs, rfl⟩
      let vm := fun ω (j : s) => M ω j.1.1
      let vn := fun ω (j : s) => N ω j.1.1
      have hm : AEMeasurable vm P := AEMeasurable.of_eval fun j =>
        (Measure.measurable_coe j.1.2.1.measurableSet).comp_aemeasurable hM
      have hn : AEMeasurable vn P := AEMeasurable.of_eval fun j =>
        (Measure.measurable_coe j.1.2.1.measurableSet).comp_aemeasurable hN
      have hv := hfdd s _ (·.1.2)
      have hp : P (vm ⁻¹' As) = P (vn ⁻¹' As) := by
        have h := congrArg (· As) hv
        rw [Measure.map_apply_of_aemeasurable hm hAs,
          Measure.map_apply_of_aemeasurable hn hAs] at h
        exact h
      have hs : MeasurableSet (lateralAnnularMeasureCode ⁻¹' cylinder s As) := by
        apply hcode
        rw [← generateFrom_measurableCylinders]
        exact MeasurableSpace.measurableSet_generateFrom
          (cylinder_mem_measurableCylinders (α := fun _ => ℝ≥0∞) s As hAs)
      rw [Measure.map_apply_of_aemeasurable hom hs, Measure.map_apply_of_aemeasurable hon hs]
      exact hp
    · simp only [Measure.map_apply_of_aemeasurable hom MeasurableSet.univ,
        Measure.map_apply_of_aemeasurable hon MeasurableSet.univ, preimage_univ]
  have he := congrArg (fun μ => μ.map (fun q : LateralLocallyFiniteMeasure => q.1)) hLaw
  simpa only [AEMeasurable.map_map_of_aemeasurable hforget.aemeasurable hom,
    AEMeasurable.map_map_of_aemeasurable hforget.aemeasurable hon, Function.comp_def] using he

/-- Removing the radial factor preserves finiteness on every compact subset of the
punctured plane. Its logarithmic radii lie in a compact interval. -/
theorem originRadialRemovedGMC_compact_lt_top
    (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) [IsFiniteMeasure M]
    (K : Set ℂ) (hK : IsCompact K) (hzero : 0 ∉ K) :
    M.withDensity (lateralRadialWeight γ A) K < ⊤ := by
  have hr :=
    (continuous_norm.continuousOn.log (fun x hx =>
      norm_ne_zero_iff.mpr (fun h => hzero (h ▸ hx)))).neg
  obtain ⟨a, ha⟩ := (hK.image_of_continuousOn hr).bddBelow
  obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hr).bddAbove
  refine lt_of_le_of_lt ?_ (lateralProjectedGMC_Icc_ne_top γ A M a b)
  refine le_of_le_of_eq ?_ (Measure.map_apply (measurable_neg.comp (Real.measurable_log.comp measurable_norm)) measurableSet_Icc).symm
  exact measure_mono (fun x hx =>
    ⟨ha ⟨x, hx, rfl⟩, hb ⟨x, hx, rfl⟩⟩)

/-- Bounded continuous integrals of finite random measures are measurable up to null sets. -/
theorem finiteMeasure_bcf_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (hM : AEMeasurable M P)
    (hfin : ∀ ω, IsFiniteMeasure (M ω)) (f : BoundedContinuousFunction ℂ ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  let : ∀ ω, IsFiniteMeasure (M ω) := hfin
  have hp := (Measure.measurable_lintegral
    (BoundedContinuousFunction.measurable_coe_ennreal_comp f.nnrealPart)).comp_aemeasurable hM
  have hn := (Measure.measurable_lintegral
    (BoundedContinuousFunction.measurable_coe_ennreal_comp (-f).nnrealPart)).comp_aemeasurable hM
  have h : AEMeasurable (fun ω =>
      (∫⁻ x, f.nnrealPart x ∂M ω).toReal -
      (∫⁻ x, (-f).nnrealPart x ∂M ω).toReal) P :=
    hp.ennreal_toReal.sub hn.ennreal_toReal
  simpa only [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral, Function.comp_def, Pi.sub_apply] using h

/-- A test vanishing outside a measurable set has the same integral against its restriction. -/
theorem lateral_integral_restrict_of_zero_outside
    (μ : Measure ℂ) (K : Set ℂ) (hK : MeasurableSet K) (f : ℂ → ℝ)
    (hf : ∀ x, x ∉ K → f x = 0) :
    ∫ x, f x ∂μ.restrict K = ∫ x, f x ∂μ := by
  rw [← integral_indicator hK]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx f
    · simp [indicator_of_notMem hx, hf x hx]

/-- Compactly supported test integrals of a punctured locally finite random measure
are measurable up to a null event. -/
theorem lateral_compact_test_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (hM : AEMeasurable M P)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hzero : 0 ∉ tsupport f)
    (hfin : ∀ ω K, IsCompact K → 0 ∉ K → M ω K < ⊤) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  let K := tsupport f
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hr := (measurable_measure_restrict K hK).comp_aemeasurable hM
  have hrf : ∀ ω, IsFiniteMeasure ((M ω).restrict K) := fun ω => ⟨by
    simpa using hfin ω K hfc hzero⟩
  have he ω : (∫ x, f x ∂(M ω).restrict K) = ∫ x, f x ∂M ω :=
    lateral_integral_restrict_of_zero_outside _ K hK f
      (fun x => image_eq_zero_of_notMem_tsupport)
  simpa [he] using finiteMeasure_bcf_integral_aemeasurable P _ hr hrf f

/-- Open-set distance approximations vanish outside the open set. -/
theorem gmcOpenApprox_zero_outside (U : Set ℂ) (hU : IsOpen U) (n : ℕ)
    (x : ℂ) (hx : x ∉ U) : gmcOpenApprox U hU n x = 0 := by
  classical
  have h : U ≠ univ := fun h => hx (h ▸ mem_univ x)
  simp [gmcOpenApprox, h, Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)]

/-- Every distance approximation has support in the closure of the approximated open set. -/
theorem gmcOpenApprox_tsupport_subset (U : Set ℂ) (hU : IsOpen U) (n : ℕ) :
    tsupport (gmcOpenApprox U hU n) ⊆ closure U := by
  apply closure_mono
  intro x hx
  by_contra h
  exact hx (gmcOpenApprox_zero_outside U hU n x h)

/-- Distance approximations recover the mass of a relatively compact open set under
any measure finite on its closure. -/
theorem lateral_openApprox_integral_tendsto
    (μ : Measure ℂ) (U : Set ℂ) (hU : IsOpen U) (hfin : μ (closure U) < ⊤) :
    Tendsto (fun n => ∫ x, gmcOpenApprox U hU n x ∂μ) atTop (𝓝 (μ U).toReal) := by
  let : IsFiniteMeasure (μ.restrict (closure U)) := ⟨by
    simpa using hfin⟩
  have he n :=
    lateral_integral_restrict_of_zero_outside μ _ isClosed_closure.measurableSet _
      (fun x hx => image_eq_zero_of_notMem_tsupport
        (fun h => hx (gmcOpenApprox_tsupport_subset U hU n h)))
  have hmass : μ.restrict (closure U) U = μ U := by
    rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr subset_closure]
  simpa [he, hmass] using gmcOpenApprox_integral_tendsto (μ.restrict (closure U)) U hU

/-- Equality of finite vectors of compact test integrals determines finite vectors of
relatively compact open-set masses, even for measures with infinite total mass. -/
theorem lateral_open_mass_fdd_of_compact_test_fdd
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M N : Ω → Measure ℂ) (hM : AEMeasurable M P) (hN : AEMeasurable N P)
    (hMf : ∀ ω K, IsCompact K → 0 ∉ K → M ω K < ⊤)
    (hNf : ∀ ω K, IsCompact K → (0 : ℂ) ∉ K → N ω K < ⊤)
    (htest : ∀ {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ),
      (∀ j, HasCompactSupport (f j : ℂ → ℝ)) →
      (∀ j, (0 : ℂ) ∉ tsupport (f j : ℂ → ℝ)) →
      P.map (fun ω j => ∫ x, f j x ∂M ω) = P.map (fun ω j => ∫ x, f j x ∂N ω))
    (ι : Type) [Fintype ι] (U : ι → Set ℂ)
    (hU : ∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ (0 : ℂ) ∉ closure (U j)) :
    P.map (fun ω j => M ω (U j)) = P.map (fun ω j => N ω (U j)) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let q := fun n j => gmcOpenApprox _ (hU (e j)).1 n
  have hqc n j : HasCompactSupport (q n j) :=
    (hU (e j)).2.1.of_isClosed_subset (isClosed_tsupport _)
      (gmcOpenApprox_tsupport_subset _ _ n)
  have hqzero n j : 0 ∉ tsupport (q n j) :=
    fun h => (hU (e j)).2.2 (gmcOpenApprox_tsupport_subset _ _ n h)
  let A := fun ω j => (M ω (U (e j))).toReal
  let B := fun ω j => (N ω (U (e j))).toReal
  have hA : AEMeasurable A P := AEMeasurable.of_eval fun j =>
    ((Measure.measurable_coe (hU (e j)).1.measurableSet).comp_aemeasurable hM).ennreal_toReal
  have hB : AEMeasurable B P := AEMeasurable.of_eval fun j =>
    ((Measure.measurable_coe (hU (e j)).1.measurableSet).comp_aemeasurable hN).ennreal_toReal
  have hqm n j := lateral_compact_test_integral_aemeasurable P M hM (q n j)
    (hqc n j) (hqzero n j) hMf
  have hqn n j := lateral_compact_test_integral_aemeasurable P N hN (q n j)
    (hqc n j) (hqzero n j) hNf
  have hlaw : P.map A = P.map B := by
    apply gmc_limit_test_vector_law
      (fun n ω j => ∫ x, q n j x ∂M ω) (fun n ω j => ∫ x, q n j x ∂N ω) A B
    · intro n; fun_prop
    · intro n; fun_prop
    · exact hA
    · exact hB
    · intro n; exact htest _ (hqc n) (hqzero n)
    · intro j
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hqm n j).aestronglyMeasurable)
      exact ae_of_all _ fun ω => lateral_openApprox_integral_tendsto _ _ _
        (hMf ω _ (hU (e j)).2.1 (hU (e j)).2.2)
    · intro j
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hqn n j).aestronglyMeasurable)
      exact ae_of_all _ fun ω => lateral_openApprox_integral_tendsto _ _ _
        (hNf ω _ (hU (e j)).2.1 (hU (e j)).2.2)
  let post := fun v : Fin (Fintype.card ι) → ℝ =>
    fun j : ι => ENNReal.ofReal (v (e.symm j))
  have hp : Measurable post := by fun_prop
  trans (P.map A).map post
  · rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hA]
    congr 1
    symm
    funext ω j
    simp only [post, A, Function.comp_apply, Equiv.apply_symm_apply]
    exact ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono subset_closure)
      (hMf ω _ (hU j).2.1 (hU j).2.2)).ne
  refine Eq.trans (congrArg _ hlaw) ?_
  rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hB, show post ∘ B = fun ω j => N ω (U j) by
    funext ω j
    simp only [post, B, Function.comp_apply, Equiv.apply_symm_apply]
    exact ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono subset_closure)
      (hNf ω _ (hU j).2.1 (hU j).2.2)).ne]

/-- Compact test-vector laws determine entire punctured locally finite measure laws. -/
theorem lateral_random_measure_law_of_compact_test_fdd
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M N : Ω → Measure ℂ) (hM : AEMeasurable M P) (hN : AEMeasurable N P)
    (hMf : ∀ ω, M ω {0} = 0 ∧ ∀ K : Set ℂ,
      IsCompact K → 0 ∉ K → M ω K < ⊤)
    (hNf : ∀ ω, N ω {0} = 0 ∧ ∀ K : Set ℂ,
      IsCompact K → 0 ∉ K → N ω K < ⊤)
    (htest : ∀ {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ),
      (∀ j, HasCompactSupport (f j : ℂ → ℝ)) →
      (∀ j, (0 : ℂ) ∉ tsupport (f j : ℂ → ℝ)) →
      P.map (fun ω j => ∫ x, f j x ∂M ω) = P.map (fun ω j => ∫ x, f j x ∂N ω)) :
    P.map M = P.map N :=
  lateral_random_measure_law_of_annular_open_fdd P M N hM hN hMf hNf
    (lateral_open_mass_fdd_of_compact_test_fdd P M N hM hN
      (fun ω => (hMf ω).2) (fun ω => (hNf ω).2) htest)

/-- Every compact subset of the punctured plane fits in a positive lateral chart. -/
theorem exists_originLateralChart_of_compact
    (K : Set ℂ) (hK : IsCompact K) (hzero : 0 ∉ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ K ⊆ originLateralChart ρ := by
  by_cases hn : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hn continuous_norm.continuousOn
    have hxpos := norm_pos_iff.mpr (fun h => hzero (h ▸ hx))
    refine ⟨‖x‖ / 4, by positivity, ?_⟩
    intro y hy
    have hxy := (isMinOn_iff.mp hmin) y hy
    change 2 * _ < ‖y‖
    linarith
  · exact ⟨1, zero_lt_one, (not_nonempty_iff_eq_empty.mp hn) ▸ empty_subset _⟩

/-- Nonzero dilation preserves zero origin mass and local finiteness on punctured compacts. -/
theorem lateral_locally_finite_map_dilation
    (μ : Measure ℂ) (hzero : μ {0} = 0)
    (hfin : ∀ K, IsCompact K → 0 ∉ K → μ K < ⊤)
    (c : ℝ) (hc : 0 < c) :
    (μ.map ((c : ℂ) * ·)) {0} = 0 ∧
      ∀ K, IsCompact K → 0 ∉ K →
        (μ.map ((c : ℂ) * ·)) K < ⊤ := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hm : Measurable ((c : ℂ) * ·) := by fun_prop
  constructor
  · rw [Measure.map_apply hm (measurableSet_singleton 0)]
    simpa only [preimage, mem_singleton_iff, mul_eq_zero, hc0, false_or,
      ofPred_eq_eq_singleton] using hzero
  · intro K hK hz
    exact Measure.map_apply hm hK.measurableSet ▸ hfin _ ((Homeomorph.mulLeft₀ _ hc0).isCompact_preimage.mpr hK)
      (by simpa using hz)

/-- Dilation invariance of compact-test vectors with only their intrinsic support
conditions; the common chart and pullback support are constructed here. -/
theorem originRadialRemovedGMC_dilation_annular_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (c γ : ℝ) (hcpos : 0 < c) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hfc : ∀ j, HasCompactSupport (f j))
    (hfzero : ∀ j, 0 ∉ tsupport (f j)) :
    P.map (fun ω j => ∫ x, f j x
      ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) =
    P.map (fun ω j => ∫ x, f j (c * x)
      ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) := by
  let e := Homeomorph.mulLeft₀ (c : ℂ) (by exact_mod_cast hcpos.ne')
  let T := ⋃ j, tsupport (f j : ℂ → ℝ)
  have hTzero : (0 : ℂ) ∉ T := by
    intro h; obtain ⟨j, hj⟩ := mem_iUnion.mp h; exact hfzero j hj
  let K := e ⁻¹' T
  have hK := e.isCompact_preimage.mpr (isCompact_iUnion hfc)
  obtain ⟨ρ, hρ, hKU⟩ := exists_originLateralChart_of_compact K hK (by simpa only [K, mem_preimage, e,
    Homeomorph.coe_mulLeft₀, mul_zero] using hTzero)
  have hgK j :=
    (tsupport_comp_subset_preimage _ e.continuous).trans
      (preimage_mono (subset_iUnion (fun j => tsupport (f j)) j))
  have hgc j :=
    (hfc j).comp_homeomorph e
  have hgU j :=
    (hgK j).trans hKU
  have hfV j : tsupport (f j) ⊆ originLateralChart (c * ρ) := by
    intro x hx
    have h := (originLateralChart_dilation_mem ρ c hcpos _).mpr (hKU (by
      change _ ∈ T
      rw [e.apply_symm_apply]
      exact mem_iUnion.mpr ⟨j, hx⟩))
    change e _ ∈ _ at h
    simpa only [e.apply_symm_apply] using h
  exact originRadialRemovedGMC_dilation_test_vector_law P X Xc hX hc hm hcont
    ρ c γ hρ hcpos hγ hγ2 M hM K hK hKU f hfc hfV
    (fun j x hx => image_eq_zero_of_notMem_tsupport (fun h =>
      hx (show e x ∈ T from mem_iUnion.mpr ⟨j, h⟩))) hgc hgU

/-- Translation preserves the law of the entire polar lateral projection
`DOZZ.lateralProjectedGMC`. -/
theorem lateralProjectedGMC_translation_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (t : ℝ) :
    P.map (fun ω => (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map
      (fun s : ℝ => s + t)) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) := by
  let F := fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))
  let c := Real.exp (-t)
  have hcpos : 0 < c := Real.exp_pos _
  have hs : Measurable (fun x : ℂ => (c : ℂ) * x) := by fun_prop
  have hr : Measurable (fun x : ℂ => -Real.log ‖x‖) := by fun_prop
  /- Positive dilation preserves the law of the entire actual radial-removed
measure. The measure need only be locally finite on the punctured plane. -/
  have hmap :
      P.map (fun ω => ((M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))).map
          (fun x : ℂ => (c : ℂ) * x)) =
        P.map (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) := by
    let : IsProbabilityMeasure P := hX.1
    let F := fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))
    have hA := originRadialPath_aemeasurable P X Xc hc hcont
    have hF := originRadialRemovedGMC_aemeasurable P γ _ hA M (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1
    have hs : Measurable ((c : ℂ) * ·) := by fun_prop
    have hfin ω K hK hz := @originRadialRemovedGMC_compact_lt_top γ
      (originRadialPath Xc ω) (M ω) (hM.1 ω) K hK hz
    have hf ω := lateral_locally_finite_map_dilation _
      (originRadialRemovedGMC_origin γ _ _) (hfin ω) c hcpos
    apply lateral_random_measure_law_of_compact_test_fdd P _ F ((Measure.measurable_map _ hs).comp_aemeasurable hF) hF hf
      (fun ω => ⟨originRadialRemovedGMC_origin γ _ _, hfin ω⟩)
    intro m f hfc hz
    have he ω j : (∫ x, f j x ∂(F ω).map ((c : ℂ) * ·)) =
        ∫ x, f j (c * x) ∂F ω :=
      integral_map hs.aemeasurable (f j).continuous.aestronglyMeasurable
    change P.map (fun ω j => ∫ x, f j x ∂(F ω).map (fun x : ℂ => (c : ℂ) * x)) =
      _
    simp_rw [he]
    exact (originRadialRemovedGMC_dilation_annular_test_vector_law P X Xc hX hc hm hcont
      c γ hcpos hγ hγ2 M hM f hfc hz).symm
  have hF := originRadialRemovedGMC_aemeasurable P γ _
    (originRadialPath_aemeasurable P X Xc hc hcont) M
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1
  have hN : AEMeasurable (fun ω => (F ω).map ((c : ℂ) * ·)) P :=
    (Measure.measurable_map _ hs).comp_aemeasurable hF
  have hproj := Measure.measurable_map _ hr
  have h := congrArg (fun μ : Measure (Measure ℂ) => μ.map (fun ν => ν.map
    (fun x : ℂ => -Real.log ‖x‖))) hmap
  rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hN,
    AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hF] at h
  have he ω : ((F ω).map ((c : ℂ) * ·)).map
      (fun x => -Real.log ‖x‖) =
      (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map (· + t) := by
    rw [logRadiusProjection_dilation (F ω) (originRadialRemovedGMC_origin γ _ _) c hcpos]
    congr 1
    funext s
    simp only [c, Real.log_exp, sub_neg_eq_add]
  change P.map (fun ω => ((F ω).map ((c : ℂ) * ·)).map
    (fun x => -Real.log ‖x‖)) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) at h
  simpa [he] using h

end DOZZ.Proofs

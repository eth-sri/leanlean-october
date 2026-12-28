module

public import DOZZ.Brownian.LateralTranslation
public import DOZZ.GMC.FieldChaosConstantTrickConcave
import DOZZ.Brownian.Lateral.CircleRegularization
import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.Brownian.Lateral.CircleProjection
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.Assembly.CutoffCauchy
public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Set ℂ}
  {X : Ω → Distr} {dens : ℂ → ℝ} {Y : Ω → ℝ → ℂ → ℝ} {K : Set ℂ} {Xc : Ω → ℂ → ℝ → ℝ} {ε₀ : ℝ}
  (hK : IsCompact K) (hX : IsEquatorGFF P X) (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
  (hc : IsCircleAverage P X Xc) (hKU : K ⊆ U) (γ : ℝ) {ρ : ℝ} (r : ℝ)
  {g : BoundedContinuousFunction ℂ ℝ} (hρ : 0 < ρ) (hgK : tsupport (g : ℂ → ℝ) ⊆ K)

include hK hY hKU hgK

/-- The cutoff expectation controls a uniform change of compact continuous tests, at
every allowed cutoff, with exactly the reference mass of their common support. -/
theorem regularizedLogChaosTestMass_L1_test_difference_le (hr : Real.exp (-r) ≤ ε₀) {f : BoundedContinuousFunction ℂ ℝ} (hfK : tsupport f ⊆ K) {δ : ℝ} (hδ : ∀ x, |f x - g x| ≤ δ) :
    ∫⁻ ω, ENNReal.ofReal |regularizedLogChaosTestMass P U dens Y γ r ω f -
      regularizedLogChaosTestMass P U dens Y γ r ω g| ∂P ≤
        ENNReal.ofReal δ * logRegularizationReference U dens K := by
  have hf0 : ∀ x ∉ K, _ := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hfK h)
  have hg0 : ∀ x ∉ K, _ := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hgK h)
  have hfI := Assembly.admissibleCutoff_integrand_integrable_ae hY K hK γ hKU r hr _ f.continuous.measurable  f.norm_coe_le_norm  hf0
  have hgI := Assembly.admissibleCutoff_integrand_integrable_ae hY K hK γ hKU r hr _ g.continuous.measurable  g.norm_coe_le_norm  hg0
  have hb : ∀ᵐ ω ∂P, ENNReal.ofReal |regularizedLogChaosTestMass P U dens Y γ r ω f -
      regularizedLogChaosTestMass P U dens Y γ r ω g| ≤
        Assembly.chartMass P U dens K Y γ r (fun x => |f x - g x|) ω := by
    filter_upwards [hfI, hgI] with ω hfω hgω
    unfold regularizedLogChaosTestMass
    rw [← integral_sub hfω hgω]
    have heq : (fun x => f x * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
        ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) -
        g x * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
        ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) =
        fun x => (f x - g x) * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
          ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) := by
      grind
    rw [heq]
    have he := enorm_integral_le_lintegral_enorm (μ := logRegularizationReference U dens)
      fun x => (f x - g x) * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
       ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)
    simp only [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at he
    grind [Assembly.lintegral_cutoff_integrand_eq_chartMass]
  exact (lintegral_mono_ae hb).trans
    (Assembly.lintegral_chartMass_le hY K γ r hr δ (by fun_prop) hδ)

/-- A uniformly varying compact test may replace the fixed test in an admissible GMC
limit. The result uses only the mean-one finite Wick identity. -/
theorem regularizedLogChaosTestMass_varying_test_tendstoInMeasure {N : Ω → Measure ℂ} (hN : IsAdmissibleGMCVersion P U dens Y γ N) (f : ℝ → BoundedContinuousFunction ℂ ℝ) (hfK : ∀ r, tsupport (f r) ⊆ K) (hfg : ∀ δ , 0 < δ → ∀ᶠ r  in atTop, ∀ x, |f r x - g x| ≤ δ) :
    TendstoInMeasure P (fun r ω => regularizedLogChaosTestMass P U dens Y γ r ω (f r)) atTop
      (fun ω => ∫ x, g x ∂N ω) := by
  let F : ℝ → Ω → ℝ := fun r ω => regularizedLogChaosTestMass P U dens Y γ r ω (f r)
  let G : ℝ → Ω → ℝ := fun r ω => regularizedLogChaosTestMass P U dens Y γ r ω g
  have hmF r  :=
    Assembly.admissibleCutoffIntegral_measurable r (f r).continuous.measurable hY γ
  have hmG r  :=
    Assembly.admissibleCutoffIntegral_measurable r g.continuous.measurable hY γ
  have ht := tendstoInMeasure_sub (fun r ω => G r ω - F r ω) _ (hN.2.2.2 g (hK.of_isClosed_subset (isClosed_tsupport _) hgK) (hgK.trans hKU)) (by
      apply Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _
        (fun r => ((hmG r).sub (hmF r)).aestronglyMeasurable) aestronglyMeasurable_const
      change Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |G .. - F .. - 0| ∂P) atTop (𝓝 0)
      simpa only [sub_zero, abs_sub_comm] using (show Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |regularizedLogChaosTestMass .. - regularizedLogChaosTestMass P U dens Y γ r ω g| ∂P) atTop (𝓝 0) by
          let σ := logRegularizationReference U dens K
          have hσ' : σ ≠ ⊤ := admissible_logRegularization_reference_measure_ne_top hY hK hKU
          have hc : ∀ᶠ r  in atTop, Real.exp (-r) ≤ ε₀ := by
            filter_upwards [eventually_ge_atTop (-Real.log ε₀)] with r hr
            exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hY.cutoffPositive)
          apply ENNReal.tendsto_atTop_zero.mpr
          intro η hη
          by_cases hηtop : η = ⊤
          · simp_all
          let δ := η.toReal / (σ.toReal + 1)
          have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hη.ne' hηtop) (by positivity)
          obtain ⟨R, hR⟩ := eventually_atTop.mp ((hfg δ hδ).and hc)
          refine ⟨R, fun r hr => ?_⟩
          apply (regularizedLogChaosTestMass_L1_test_difference_le hK hY hKU γ r hgK (hR r hr).2 (hfK r) (hR r hr).1 ).trans
          change ENNReal.ofReal δ * σ ≤ η
          rw [← ENNReal.ofReal_toReal hσ', ← ENNReal.ofReal_mul hδ.le,
            ← ENNReal.ofReal_toReal hηtop]
          apply ENNReal.ofReal_le_ofReal
          exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))))
  grind

omit hY hKU hgK

/-- Exponentiation preserves uniform convergence on a compact set when the limiting
exponent is continuous. Compactness keeps both exponents in one bounded interval. -/
theorem uniform_exp_approx_on_compact {F : ℝ → ℂ → ℝ} {G : ℂ → ℝ} (hG : Continuous G) (hFG : ∀ δ , 0 < δ → ∀ᶠ r  in atTop, ∀ x ∈ K, |F r x - G x| < δ) :
    ∀ η , 0 < η → ∀ᶠ r  in atTop, ∀ x ∈ K,
      |Real.exp (F r x) - Real.exp (G x)| < η := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hG.norm.continuousOn
  let B := |C| + 1
  have hGB x hx : |G x| ≤ _ :=
    (hC (mem_image_of_mem _ hx)).trans (le_abs_self C)
  have huc : UniformContinuousOn Real.exp (Icc (-B) B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := (Metric.uniformContinuousOn_iff.mp huc) η hη
  filter_upwards [hFG (min δ 1) (by positivity)] with r hr x hx
  have hdiff : _ < δ := (hr x hx).trans_le (by simp)
  have hFbound : |F r x| ≤ B := by
    grind
  have hFmem : _ ∈ Icc (-B) B := abs_le.mp hFbound
  have hGmem : _ ∈ Icc (-B) B := abs_le.mp ((hGB x hx).trans (by linarith))
  bound

omit hK

/-- Circle integration is jointly continuous in center and radius for continuous
Banach-valued integrands, by integration over the fixed angular interval. -/
theorem continuous_circleIntegral_banach [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : ℂ → E} (hF : Continuous F) :
    Continuous  fun p : ℂ × ℝ => ∫ z, F z ∂circleMeasure p.1 p.2  := by
  have hi : Continuous  fun p : ℂ × ℝ =>
      ∫ θ in (0 : ℝ).. 2 * Real.pi , F (circleMap p.1 (Real.exp (-p.2)) θ)  := by
    fun_prop [circleMap]
  rw [show (fun p : ℂ × ℝ => ∫ z, F z ∂circleMeasure p.1 p.2) =
      fun p => (2 * Real.pi)⁻¹ •
        ∫ θ in (0 : ℝ).. 2 * Real.pi , F _ by
      funext p
      rw [circleMeasure, integral_smul_measure,
        integral_map (by fun_prop) hF.aestronglyMeasurable,
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ENNReal.toReal_ofReal (by positivity)]]
  fun_prop

include hX hρ

omit [IsProbabilityMeasure P] in
/-- The actual radial Hilbert projection varies continuously with every cutoff circle. -/
theorem continuous_originCircleRadialL2 :
    Continuous  fun p : ℂ × ℝ => originCircleRadialL2 hc ρ p.1 p.2  :=
  continuous_circleIntegral_banach (continuous_clampedRadialCircleL2 hX hc hρ)

omit [IsProbabilityMeasure P] in
/-- The finite radial factor is continuous in the spatial point for every continuous
radial path, so multiplication by a compact test remains a bounded continuous test. -/
theorem continuous_originRadialCutoffReinsertionWeight (A : TwoSidedPath) :
    Continuous (originRadialCutoffReinsertionWeight hc ρ γ r A) := by
  have hR := (continuous_originCircleRadialL2 hX hc hρ).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℂ => r))
  exact (((((continuous_circleIntegral_of_continuous (A.continuous.comp (continuous_clampedLogRadius hρ))).comp
     (continuous_id.prodMk continuous_const)).const_mul γ).sub ((show Continuous _ by
      rw [show (fun x => gaussianVariance ..) =
          fun x => ⟪originCircleRadialL2 hc .., originCircleRadialL2 hc ..⟫_ℝ by rfl]
      fun_prop).const_mul _)).sub
    ((continuous_clampedLogRadius hρ).abs.const_mul 2)).rexp

omit hX hρ in
/-- The literal finite radial-weighted compact test, with no change of its variance. -/
def originRadialCutoffWeightedTest
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ γ r : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ)) :
    BoundedContinuousFunction ℂ ℝ := by
  let F : ℂ → ℝ := fun x => f x * originRadialCutoffReinsertionWeight hc ρ γ r A x
  have hF : Continuous F := f.continuous.mul
    (continuous_originRadialCutoffReinsertionWeight hX hc γ r hρ A)
  have hFc : HasCompactSupport F := hfc.mul_right
  have hb := hF.bounded_above_of_compact_support hFc
  exact BoundedContinuousFunction.ofNormedAddCommGroup F hF hb.choose hb.choose_spec

omit [IsProbabilityMeasure P] in
/-- The finite radial factor is jointly continuous in the entire continuous path,
center and logarithmic cutoff. Evaluation is continuous on the compact-open path space. -/
theorem continuous_originRadialCutoffReinsertionWeight_joint :
    Continuous  fun p : TwoSidedPath ×  ℂ × ℝ  =>
      originRadialCutoffReinsertionWeight hc ρ γ p.2.2 p.1 p.2.1  := by
  have hR : Continuous  fun p : TwoSidedPath ×  ℂ × ℝ  => originCircleRadialL2 hc ρ p.2.1 p.2.2  :=
    (continuous_originCircleRadialL2    (ρ := ρ) hX hc hρ).comp continuous_snd
  have hi : Continuous  fun p : TwoSidedPath ×  ℂ × ℝ  =>
      ∫ θ in (0 : ℝ).. 2 * Real.pi , p.1 (clampedLogRadius ρ
        (circleMap p.2.1 (Real.exp (-p.2.2)) θ))  := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous fun p : (TwoSidedPath ×  ℂ × ℝ ) × ℝ =>
     p.1.1 _
    have ht : Continuous  fun p : (TwoSidedPath ×  ℂ × ℝ ) × ℝ =>
        clampedLogRadius ρ (circleMap p.1.2.1 (Real.exp (-p.1.2.2)) p.2)  := by
      apply (continuous_clampedLogRadius (ρ := ρ) hρ).comp
      fun_prop [circleMap]
    fun_prop
  exact ((((show Continuous _ by
      rw [show (fun p : TwoSidedPath ×  ℂ × ℝ  =>
      ∫ z, p.1 _ ∂circleMeasure p.2.1 p.2.2) =
      fun p => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ).. 2 * Real.pi ,
        p.1 (clampedLogRadius ρ (circleMap p.2.1 (Real.exp (-p.2.2)) θ)) by
          funext p
          rw [integral_circleMeasure_eq_circleAverage (f := fun z => p.1 _) p.2.1 p.2.2 (p.1.continuous.comp (continuous_clampedLogRadius (ρ := ρ) hρ)).measurable,
            Real.circleAverage_def]
          rfl]
      fun_prop).const_mul γ).sub ((show Continuous _ by
      rw [show (fun p : TwoSidedPath ×  ℂ × ℝ  =>
          gaussianVariance P _) =
          fun p => ⟪originCircleRadialL2 hc ρ p.2.1 p.2.2,
            originCircleRadialL2 hc ρ p.2.1 p.2.2⟫_ℝ by rfl]
      fun_prop).const_mul _)).sub
    (((continuous_clampedLogRadius (ρ := ρ) hρ).comp continuous_snd.fst).abs.const_mul 2)).rexp

omit hX hρ in
/-- Joint measurability of a parameter-dependent compact test suffices for joint
measurability of its finite Wick integral. -/
theorem regularizedLogChaosTestMass_parameterTest_measurable {V : Type*} [MeasurableSpace V] [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {Y : E → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) {f : V → BoundedContinuousFunction ℂ ℝ} (hf : Measurable  fun p : V × ℂ => f p.1 p.2 ) :
    Measurable  fun p : V × E => regularizedLogChaosTestMass P U dens Y γ r p.2 (f p.1)  := by
  have hv : Measurable  fun x : ℂ => ∫ ξ, Y ξ (Real.exp (-r)) x ^ 2 ∂P  :=
    ((hY.measurableAtScale _).comp measurable_swap).pow_const 2
      |>.stronglyMeasurable.integral_prod_right.measurable
  have htest : Measurable  fun p : (V × E) × ℂ => f p.1.1 p.2  :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have hfield : Measurable  fun p : (V × E) × ℂ => Y p.1.2 (Real.exp (-r)) p.2  :=
    (hY.measurableAtScale _).comp (measurable_fst.snd.prodMk measurable_snd)
  exact (htest.mul ((hfield.const_mul γ).sub
    ((hv.comp measurable_snd).const_mul _)).exp).stronglyMeasurable.integral_prod_right.measurable

omit [IsProbabilityMeasure P] in
/-- The actual local lateral chaos admits the finite radial cutoff-weighted limit on the
original field space, while remaining independent of the whole radial path. -/
theorem exists_originLateralChartGMC_cutoff_weighted_limit (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ N ,
      IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
        (originLateralCircleRegularization Xc ρ) γ N ∧
      IndepFun (originRadialPath Xc) N P ∧
      ∀ (f : BoundedContinuousFunction ℂ ℝ) hfc,
        tsupport f ⊆ originLateralChart ρ →
        TendstoInMeasure P
          (fun r ω => regularizedLogChaosTestMass P (originLateralChart ρ)
            originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω
              (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (originRadialPath Xc ω) f hfc)) atTop
          (fun ω => ∫ x,
            originRadialWeightedTest ρ γ hρ (originRadialPath Xc ω) f hfc x ∂N ω) := by
  let _ := hX.1
  have hpath := originLateralCutoffPath_aemeasurable (P := P) (Xc := Xc) ρ hm hcont hρ
  let π := hpath.mk (originLateralCutoffPath Xc ρ)
  have hπm  := hpath.measurable_mk
  have hπ  := hpath.ae_eq_mk.symm
  have hAm := originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont
  let A := hAm.mk (originRadialPath Xc)
  have hA  := hAm.ae_eq_mk.symm
  have hi  :=
    (originRadialPath_lateralCutoffPath_indepFun (P := P) (X := X) (Xc := Xc) hX ρ hc hm hcont hρ).congr
      hAm.ae_eq_mk hpath.ae_eq_mk
  have hY : IsAdmissibleLogRegularization (P.map π) (originLateralChart ρ) originLateralPlaneDensity (Real.exp (-originLateralCutoffBaseTime ρ)) (originLateralUniversalRegularization ρ hρ) := by
      have hceil := originLateralCutoffBaseTime_radius_le ρ hρ 0
      simp only [NNReal.coe_zero, add_zero] at hceil
      apply isAdmissibleLogRegularization_map_of_chart_ae_eq (P := P) (π := π) (dens := originLateralPlaneDensity) _ hπm (isAdmissibleLogRegularization_smaller_cutoff (P := P) (dens := originLateralPlaneDensity) _ (originLateralCircleRegularization_admissible (P := P) (X := X) (Xc := Xc) hX ρ hc hm hρ) (Real.exp_pos _) hceil) (originLateralUniversalRegularization_measurableAtScale ρ hρ) (by
          intro f ε x hx
          simp [originLateralUniversalRegularization, hx])
      intro ε hε hεb x hx
      exact (originLateralUniversalRegularization_comp_ae (P := P) (Xc := Xc) (ρ := ρ) (π := π) hcont hρ hπ).mono
        fun ω hω => (hω ε hε hεb x hx).symm
  obtain ⟨N, hN⟩ := admissibleLogRegularization_GMC_exists (P.map π)
    (originLateralChart ρ) originLateralPlaneDensity (Real.exp (-originLateralCutoffBaseTime ρ))
    (originLateralUniversalRegularization ρ hρ) hY γ hγ hγ2
  have hcomp := originLateralUniversalRegularization_comp_ae (P := P) (Xc := Xc) (ρ := ρ) (π := π) hcont hρ hπ
  refine ⟨fun ω => N (π ω), show IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ (fun ω => N (π ω)) by
      refine ⟨hN.1.comp hπm, fun ω => hN.2.1 _,
        fun ω K hK => hN.2.2.1 _ K hK, ?_⟩
      intro f hfc hfU
      exact TendstoInMeasure.congr' (by
          filter_upwards [eventually_ge_atTop (-Real.log ((Real.exp (-originLateralCutoffBaseTime ρ)) : ℝ))] with r hr
          have hcut : Real.exp (-r) ≤ ((Real.exp (-originLateralCutoffBaseTime ρ)) : ℝ) := (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (Real.exp_pos (-originLateralCutoffBaseTime ρ)))
          have hv x (hx : x ∈ (originLateralChart ρ)) :
              (∫ ξ, (originLateralUniversalRegularization ρ hρ) ξ (Real.exp (-r)) x ^ 2 ∂P.map π) =
                ∫ ω, (originLateralCircleRegularization Xc ρ) ω (Real.exp (-r)) x ^ 2 ∂P := by
            have hm : Measurable (fun ξ => (originLateralUniversalRegularization ρ hρ) ξ (Real.exp (-r)) x ^ 2) :=
              (((originLateralUniversalRegularization_measurableAtScale ρ hρ) _).comp (measurable_id.prodMk measurable_const)).pow_const _
            rw [integral_map hπm.aemeasurable hm.aestronglyMeasurable]
            apply integral_congr_ae
            filter_upwards [hcomp] with ω hω
            grind [Real.exp_pos]
          filter_upwards [hcomp] with ω hω
          apply integral_congr_ae
          filter_upwards [((withDensity_absolutelyContinuous (volume.restrict (originLateralChart ρ)) _).ae_le (ae_restrict_mem (isOpen_originLateralChart ρ).measurableSet))] with x hx
          grind [Real.exp_pos]) EventuallyEq.rfl (tendstoInMeasure_map_comp (P := P) (π := π) (l := atTop) (g := fun ξ => ∫ x, f x ∂N ξ) hπm (hN.2.2.2 f hfc hfU)), (hi.congr hA EventuallyEq.rfl).comp measurable_id hN.1, ?_⟩
  · intro f hfc hfU
    exact TendstoInMeasure.congr' (by
        filter_upwards [eventually_ge_atTop (originLateralCutoffBaseTime ρ)] with r hr
        filter_upwards [(show (fun ω => regularizedLogChaosTestMass (P.map π) (originLateralChart ρ) originLateralPlaneDensity (originLateralUniversalRegularization ρ hρ) γ r (π ω) (((fun ω => originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (A ω) f hfc) : Ω → BoundedContinuousFunction ℂ ℝ) ω)) =ᵐ[P] fun ω => regularizedLogChaosTestMass P (originLateralChart ρ) originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω (((fun ω => originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (A ω) f hfc) : Ω → BoundedContinuousFunction ℂ ℝ) ω) by
            have hv x (hx : x ∈ (originLateralChart ρ)) :
                 ∫ ξ, (originLateralUniversalRegularization ρ hρ) ξ (Real.exp (-r)) x ^ 2 ∂P.map π  =
                  ∫ ω, (originLateralCircleRegularization Xc ρ) ω (Real.exp (-r)) x ^ 2 ∂P := by
              have hm : Measurable  fun ξ => (originLateralUniversalRegularization ρ hρ) ξ (Real.exp (-r)) x ^ 2  :=
                (((originLateralUniversalRegularization_measurableAtScale ρ hρ) _).comp (measurable_id.prodMk measurable_const)).pow_const _
              rw [integral_map hπm.aemeasurable hm.aestronglyMeasurable]
              apply integral_congr_ae
              filter_upwards [(Eventually.mono hcomp fun ω hω => hω (Real.exp (-r)) (by positivity) (Real.exp_le_exp.mpr (neg_le_neg hr)))] with ω hω
              grind
            filter_upwards [(Eventually.mono hcomp fun ω hω => hω (Real.exp (-r)) (by positivity) (Real.exp_le_exp.mpr (neg_le_neg hr)))] with ω hω
            apply integral_congr_ae
            filter_upwards [ (withDensity_absolutelyContinuous _ _).ae_le
                               (ae_restrict_mem (isOpen_originLateralChart ρ).measurableSet) ] with x hx
            grind), hA] with ω hω hAω
        grind) (by
        filter_upwards [hA] with ω hω
        grind) (show TendstoInMeasure P (fun r ω => regularizedLogChaosTestMass (P.map π) (originLateralChart ρ) originLateralPlaneDensity (originLateralUniversalRegularization ρ hρ) γ r (π ω) (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (A ω) f hfc)) atTop (fun ω => ∫ x, originRadialWeightedTest ρ γ hρ (A ω) f hfc x ∂N (π ω)) by
        let F : ℝ → TwoSidedPath → (C(OriginLateralCutoffDomain ρ, ℝ)) → ℝ := fun r v ξ =>
          regularizedLogChaosTestMass (P.map π) (originLateralChart ρ) originLateralPlaneDensity (originLateralUniversalRegularization ρ hρ) γ r ξ
            (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ v f hfc)
        have hmF r : Measurable (Function.uncurry (F r)) := by
          apply regularizedLogChaosTestMass_parameterTest_measurable (P := P.map π) (U := originLateralChart ρ) (dens := originLateralPlaneDensity) (ε₀ := ((Real.exp (-originLateralCutoffBaseTime ρ)) : ℝ)) (Y := originLateralUniversalRegularization ρ hρ) (f := fun v => originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ v f hfc) γ r hY
          have hw := (continuous_originRadialCutoffReinsertionWeight_joint (P := P) (X := X) (Xc := Xc) (ρ := ρ) hX hc γ hρ).measurable.comp
            (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const : Measurable fun _ => r)))
          exact (f.continuous.measurable.comp measurable_snd).mul hw
        exact tendstoInMeasure_independent_parameters (P := P) (a := A) (π := π) (f := F) (g := fun v ξ => ∫ x, originRadialWeightedTest ρ γ hρ v f hfc x ∂N ξ) hπm hAm.measurable_mk hi hmF (show Measurable (fun p : TwoSidedPath × (C(OriginLateralCutoffDomain ρ, ℝ)) => ∫ x, originRadialWeightedTest ρ γ hρ p.1 f hfc x ∂N p.2) by
            apply measurable_compact_parameter_integral (N := N) _ hfc (fun A => tsupport_originRadialWeightedTest_subset (ρ := ρ) γ hρ f hfc A) hN.1 fun ξ => hN.2.2.1 ξ _ hfc hfU
            exact (f.continuous.measurable.comp measurable_snd).mul
              (continuous_originRadialReinsertionWeight (ρ := ρ) γ hρ).measurable) fun v => (regularizedLogChaosTestMass_varying_test_tendstoInMeasure (P := P.map π) (U := originLateralChart ρ) (dens := originLateralPlaneDensity) (ε₀ := ((Real.exp (-originLateralCutoffBaseTime ρ)) : ℝ)) (Y := originLateralUniversalRegularization ρ hρ) (N := N) (K := tsupport f) (g := originRadialWeightedTest ρ γ hρ v f hfc) hfc hY hfU γ (tsupport_originRadialWeightedTest_subset (ρ := ρ) γ hρ f hfc v) hN (fun r => originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ v f hfc) (fun r => (tsupport_mul_subset_left)) (by
                       intro η hη
                       have hδ : 0 < η / (‖f‖ + 1) := div_pos hη (by positivity)
                       filter_upwards [(show ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, ∀ x ∈ (tsupport f), |originRadialCutoffReinsertionWeight hc ρ γ r v x - originRadialReinsertionWeight ρ γ v x| < η by
                           let F : ℝ → ℂ → ℝ := fun r x =>
                             γ * (∫ z, v (clampedLogRadius ρ z) ∂circleMeasure x r) -
                               γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r) -
                                 2 * |clampedLogRadius ρ x|
                           let G : ℂ → ℝ := fun x => γ * v (clampedLogRadius ρ x) - γ * Q γ * |clampedLogRadius ρ x|
                           exact uniform_exp_approx_on_compact (K := tsupport f) (F := F) (G := G) hfc ((continuous_const.mul (v.continuous.comp (continuous_clampedLogRadius (ρ := ρ) hρ))).sub
                                                                           (continuous_const.mul (continuous_clampedLogRadius (ρ := ρ) hρ).abs)) (by
                               intro η hη
                               let δ := η / (|γ| + |γ ^ 2 / 2| + 1)
                               have hden : 0 < |γ| + |γ ^ 2 / 2| + 1 := by positivity
                               have hδ  := div_pos hη hden
                               obtain ⟨ε₁, hε₁, hrad⟩ := integral_circleMeasure_uniform_approx (F := fun z => v (clampedLogRadius ρ z)) (K := tsupport f) (η := δ) (v.continuous.comp (continuous_clampedLogRadius (ρ := ρ) hρ)) hfc hδ
                               obtain ⟨ε₂, hε₂, hvar⟩ := originCircleRadialL2_uniform_variance_approx (P := P) (X := X) (Xc := Xc) (K := tsupport f) (η := δ) hX ρ hc hρ hfc hδ hfU
                               filter_upwards [((tendsto_order.mp Real.tendsto_exp_neg_atTop_nhds_zero).2
                                       (min ε₁ (min ε₂ ρ)) (lt_min hε₁ (lt_min hε₂ hρ)))] with r hr x hx
                               have hr₁  := hr.le.trans (min_le_left _ _)
                               have hb₂ := hvar (Real.exp (-r)) (Real.exp_pos _) (hr.le.trans (min_le_right _ _)) x hx
                               simp at hb₂
                               rw [show F r x - G x =
                                   γ * ((∫ z, v (clampedLogRadius ρ z) ∂circleMeasure x r) - v (clampedLogRadius ρ x)) -
                                   γ ^ 2 / 2 * (gaussianVariance P (originCircleRadialL2 hc ρ x r) - |Real.log ‖x‖|) by
                                   dsimp only [F, G]
                                   rw [clampedLogRadius_eq (ρ := ρ) x (by
                                       have hxU : 2 * ρ < ‖x‖ := hfU hx
                                       linarith), abs_neg, gamma_mul_Q_eq (γ := γ) hγ.ne']
                                   ring]
                               have htri := abs_sub
                                 (γ * ((∫ z, v (clampedLogRadius ρ z) ∂circleMeasure x r) - v (clampedLogRadius ρ x)))
                                 (γ ^ 2 / 2 * (gaussianVariance P (originCircleRadialL2 hc ρ x r) - |Real.log ‖x‖|))
                               rw [abs_mul γ, abs_mul (γ ^ 2 / 2)] at htri
                               exact (htri.trans (add_le_add
                           (mul_le_mul_of_nonneg_left (show |(∫ z, v (clampedLogRadius ρ z) ∂circleMeasure x r) -
                                   v (clampedLogRadius ρ x)| < δ by bound).le (abs_nonneg _))
                           (mul_le_mul_of_nonneg_left hb₂.le (abs_nonneg _)))).trans_lt (LT.lt.trans_eq (by linarith) (mul_div_cancel₀ _ hden.ne')))) (η / (‖f‖ + 1)) hδ] with r hr x
                       change |f x * originRadialCutoffReinsertionWeight hc ρ γ r v x -
                         f x * originRadialReinsertionWeight ρ γ v x| ≤ η
                       by_cases hx : x ∈ tsupport (f : ℂ → ℝ)
                       · rw [← mul_sub, abs_mul]
                         exact (mul_le_mul
                     (f.norm_coe_le_norm x) (hr x hx).le
                     (abs_nonneg _) (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (mul_div_cancel₀ _ (by positivity)))
                       grind [image_eq_zero_of_notMem_tsupport])))

end DOZZ.Proofs

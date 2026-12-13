/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.GMC.KahaneLimitFieldNegativePower

@[expose] public noncomputable section

section

/-!
# Uniform compact changes of a Wick test

The mean-one Wick identity controls cutoff integrals uniformly in the regularization
scale. Consequently uniform changes of a test on a common compact support can be passed
through the chaos limit. This is the finite radial-factor step in local reinsertion.
-/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Distributions _root_.InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

open DOZZ.Assembly

/-- The cutoff expectation controls a uniform change of compact continuous tests, at
every allowed cutoff, with exactly the reference mass of their common support. -/
theorem regularizedLogChaosTestMass_L1_test_difference_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) (γ r : ℝ)
    (hr : Real.exp (-r) ≤ ε₀)
    (f g : BoundedContinuousFunction ℂ ℝ)
    (hfK : tsupport f ⊆ K) (hgK : tsupport g ⊆ K)
    (δ : ℝ) (hδ : ∀ x, |f x - g x| ≤ δ) :
    ∫⁻ ω, ENNReal.ofReal |regularizedLogChaosTestMass P U dens Y γ r ω f -
      regularizedLogChaosTestMass P U dens Y γ r ω g| ∂P ≤
        ENNReal.ofReal δ * logRegularizationReference U dens K := by
  have hf0 : ∀ x ∉ K, f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))
  have hg0 : ∀ x ∉ K, g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hgK h))
  have hb : ∀ᵐ ω ∂P, ENNReal.ofReal |regularizedLogChaosTestMass P U dens Y γ r ω f -
      regularizedLogChaosTestMass P U dens Y γ r ω g| ≤
        chartMass P U dens K Y γ r (fun x => |f x - g x|) ω := by
    filter_upwards [(admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY K hK hKU γ r hr
      ‖f‖ f f.continuous.measurable (fun x => by exact f.norm_coe_le_norm x) hf0), (admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY K hK hKU γ r hr
        ‖g‖ g g.continuous.measurable (fun x => by exact g.norm_coe_le_norm x) hg0)] with ω hfω hgω
    unfold regularizedLogChaosTestMass
    rw [← integral_sub hfω hgω]
    conv_lhs => rhs; rhs; rhs; equals fun x => (f x - g x) * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) =>
      funext x
      ring
    have he := enorm_integral_le_lintegral_enorm (μ := logRegularizationReference U dens)
      (fun x => (f x - g x) * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
        ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P))
    simp only [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at he
    rw [lintegral_cutoff_integrand_eq_chartMass P U dens Y K γ r _ (fun x => abs_nonneg _)
      (fun x hx => by grind) ω] at he
    exact he
  exact (lintegral_mono_ae hb).trans
    (lintegral_chartMass_le P U dens ε₀ Y hY K γ r hr δ
      (fun x => |f x - g x|)
      (continuous_abs.measurable.comp (f.continuous.measurable.sub g.continuous.measurable)) hδ)

/-- A uniformly varying compact test may replace the fixed test in an admissible GMC
limit. The result uses only the mean-one finite Wick identity. -/
theorem regularizedLogChaosTestMass_varying_test_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (γ : ℝ)
    (N : Ω → Measure ℂ) (hN : IsAdmissibleGMCVersion P U dens Y γ N)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : ℝ → BoundedContinuousFunction ℂ ℝ) (g : BoundedContinuousFunction ℂ ℝ)
    (hfK : ∀ r, tsupport (f r) ⊆ K) (hgK : tsupport g ⊆ K)
    (hfg : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in atTop, ∀ x, |f r x - g x| ≤ δ) :
    TendstoInMeasure P (fun r ω => regularizedLogChaosTestMass P U dens Y γ r ω (f r)) atTop
      (fun ω => ∫ x, g x ∂N ω) := by
  let F : ℝ → Ω → ℝ := fun r ω => regularizedLogChaosTestMass P U dens Y γ r ω (f r)
  let G : ℝ → Ω → ℝ := fun r ω => regularizedLogChaosTestMass P U dens Y γ r ω g
  have hmF (r : ℝ) :=
    admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r (f r) (f r).continuous.measurable
  have hmG (r : ℝ) :=
    admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r g g.continuous.measurable
  have hz : TendstoInMeasure P (fun r ω => G r ω - F r ω) atTop (fun _ => 0) := by
    /- Uniformly converging tests on a common compact chart have vanishing cutoff error
in expected absolute value, even though the cutoff varies with the test. -/
    have tendsto_regularizedLogChaosTestMass_L1_test_difference :
        Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal
          |regularizedLogChaosTestMass P U dens Y γ r ω (f r) -
            regularizedLogChaosTestMass P U dens Y γ r ω g| ∂P) atTop (𝓝 0) := by
      let σ := logRegularizationReference U dens K
      have hσ' : σ ≠ ⊤ := admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU
      have hc : ∀ᶠ r : ℝ in atTop, Real.exp (-r) ≤ ε₀ := by
        filter_upwards [eventually_ge_atTop (-Real.log ε₀)] with r hr
        exact le_of_le_of_eq (Real.exp_le_exp.mpr (by linarith)) (Real.exp_log hY.cutoffPositive)
      apply ENNReal.tendsto_atTop_zero.mpr
      intro η hη
      by_cases hηtop : η = ⊤
      · exact ⟨0, fun _ _ => hηtop ▸ le_top⟩
      have hηr := ENNReal.toReal_pos hη.ne' hηtop
      let δ := η.toReal / (σ.toReal + 1)
      have hδ : 0 < δ := div_pos hηr (by positivity)
      obtain ⟨R, hR⟩ := eventually_atTop.mp ((hfg δ hδ).and hc)
      refine ⟨R, fun r hr => ?_⟩
      have hb := regularizedLogChaosTestMass_L1_test_difference_le P U dens ε₀ Y hY K hK hKU
        γ r (hR r hr).2 (f r) g (hfK r) hgK δ ((hR r hr).1)
      apply hb.trans
      change _ * σ ≤ η
      rw [← ENNReal.ofReal_toReal hσ', ← ENNReal.ofReal_mul hδ.le,
        ← ENNReal.ofReal_toReal hηtop]
      apply ENNReal.ofReal_le_ofReal
      exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le) (div_mul_cancel₀ _ (by positivity))
    apply tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _
      (fun r => ((hmG r).sub (hmF r)).aestronglyMeasurable) aestronglyMeasurable_const
    change Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |G r ω - F r ω - 0| ∂P) atTop _
    simpa only [sub_zero, abs_sub_comm] using tendsto_regularizedLogChaosTestMass_L1_test_difference
  have ht := tendstoInMeasure_sub P G (fun r ω => G r ω - F r ω) (fun ω => ∫ x, g x ∂N ω) (fun _ => 0) (hN.2.2.2 g (hK.of_isClosed_subset (isClosed_tsupport _) hgK) (hgK.trans hKU)) hz
  simpa using ht

/-- Exponentiation preserves uniform convergence on a compact set when the limiting
exponent is continuous. Compactness keeps both exponents in one bounded interval. -/
theorem uniform_exp_approx_on_compact
    (K : Set ℂ) (hK : IsCompact K) (F : ℝ → ℂ → ℝ) (G : ℂ → ℝ) (hG : Continuous G)
    (hFG : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in atTop, ∀ x ∈ K, |F r x - G x| < δ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, ∀ x ∈ K,
      |Real.exp (F r x) - Real.exp (G x)| < η := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hG.norm.continuousOn
  let B := |C| + 1
  have hGB (x : ℂ) (hx : x ∈ K) : |G x| ≤ |C| :=
    (hC (mem_image_of_mem _ hx)).trans (le_abs_self C)
  have huc : UniformContinuousOn Real.exp (Icc (-B) B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := (Metric.uniformContinuousOn_iff.mp huc) η hη
  filter_upwards [hFG _ (lt_min hδ zero_lt_one)] with r hr x hx
  have hdiff : |F r x - G x| < δ := (hr x hx).trans_le (min_le_left _ _)
  have hFbound : |F r x| ≤ B := by
    grind
  have hFmem : F r x ∈ Icc (-B) B := abs_le.mp hFbound
  have h := hclose _ hFmem _ (abs_le.mp ((hGB x hx).trans (by linarith))) (by assumption)
  assumption

/-- For every fixed continuous radial path the finite radial factor converges uniformly
on any compact local chart, with its literal Gaussian variance and reference correction. -/
theorem originRadialCutoffReinsertionWeight_uniform_approx
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ γ : ℝ) (hρ : 0 < ρ) (hγ : γ ≠ 0) (A : TwoSidedPath)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, ∀ x ∈ K,
      |originRadialCutoffReinsertionWeight hc ρ γ r A x -
        originRadialReinsertionWeight ρ γ A x| < η := by
  let F : ℝ → ℂ → ℝ := fun r x =>
    γ * (∫ z, A (clampedLogRadius ρ z) ∂circleMeasure x r) -
      γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r) -
        2 * |clampedLogRadius ρ x|
  let G : ℂ → ℝ := fun x => γ * A (clampedLogRadius ρ x) - γ * Q γ * |clampedLogRadius ρ x|
  have hFG : ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, ∀ x ∈ K, |F r x - G x| < η := by
    intro η hη
    let δ := η / (|γ| + |γ ^ 2 / 2| + 1)
    have hden : 0 < |γ| + |γ ^ 2 / 2| + 1 := by positivity
    have hδ := div_pos hη hden
    obtain ⟨ε₁, hε₁, hrad⟩ := integral_circleMeasure_uniform_approx
      (fun z => A _)
      (A.continuous.comp (continuous_clampedLogRadius ρ hρ)) K hK δ hδ
    obtain ⟨ε₂, hε₂, hvar⟩ := originCircleRadialL2_uniform_variance_approx
      P X Xc hX hc ρ hρ K hK hKU δ hδ
    filter_upwards [((tendsto_order.mp Real.tendsto_exp_neg_atTop_nhds_zero).2
      (min ε₁ (min ε₂ ρ)) (lt_min hε₁ (lt_min hε₂ hρ)))] with r hr x hx
    have hb₂ := hvar _ (Real.exp_pos _) (hr.le.trans (min_le_right _ _)) x hx
    simp only [one_div, Real.log_inv, Real.log_exp, neg_neg] at hb₂
    conv_lhs => rhs; equals γ * ((∫ z, A (clampedLogRadius ρ z) ∂circleMeasure x r) - A (clampedLogRadius ρ x)) -
      γ ^ 2 / 2 * (gaussianVariance P (originCircleRadialL2 hc ρ x r) - |Real.log ‖x‖|) =>
      dsimp only [F, G]
      rw [clampedLogRadius_eq ρ x (by
        have hxU : 2 * ρ < ‖x‖ := hKU hx
        linarith only [hxU, hρ]), abs_neg, gamma_mul_Q_eq γ hγ]
      ring
    have htri := abs_sub
      (γ * ((∫ z, A (clampedLogRadius ρ z) ∂circleMeasure x r) - A (clampedLogRadius ρ x)))
      (γ ^ 2 / 2 * (gaussianVariance P (originCircleRadialL2 hc ρ x r) - |Real.log ‖x‖|))
    rw [abs_mul γ, abs_mul (γ ^ 2 / 2)] at htri
    refine lt_of_le_of_lt htri ?_
    refine lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left (hrad r (hr.le.trans (min_le_left _ _)) x hx).le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb₂.le (abs_nonneg _))) ?_
    refine lt_of_lt_of_eq ?_ (mul_div_cancel₀ _ hden.ne')
    bound
  exact uniform_exp_approx_on_compact K hK F G ((continuous_const.mul (A.continuous.comp (continuous_clampedLogRadius ρ hρ))).sub
    (continuous_const.mul (continuous_clampedLogRadius ρ hρ).abs)) hFG

/-- Circle integration is jointly continuous in center and radius for continuous
Banach-valued integrands, by integration over the fixed angular interval. -/
theorem continuous_circleIntegral_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℂ → E) (hF : Continuous F) :
    Continuous (fun p : ℂ × ℝ => ∫ z, F z ∂circleMeasure p.1 p.2) := by
  have hi : Continuous (fun p : ℂ × ℝ =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap p.1 (Real.exp (-p.2)) θ)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply hF.comp
    fun_prop [circleMap]
  conv => rhs; ext p; rw [circleMeasure, integral_smul_measure,
    integral_map (measurable_circleMap _ _).aemeasurable hF.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  fun_prop

/-- The actual radial Hilbert projection varies continuously with every cutoff circle. -/
theorem continuous_originCircleRadialL2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun p : ℂ × ℝ => originCircleRadialL2 hc ρ p.1 p.2) :=
  continuous_circleIntegral_banach _ (continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ)

/-- The finite radial factor is continuous in the spatial point for every continuous
radial path, so multiplication by a compact test remains a bounded continuous test. -/
theorem continuous_originRadialCutoffReinsertionWeight
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ γ r : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) :
    Continuous (originRadialCutoffReinsertionWeight hc ρ γ r A) := by
  have hR := (continuous_originCircleRadialL2 P X Xc hX hc ρ hρ).comp
    (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℂ => r)))
  have hv : Continuous (fun x => gaussianVariance P (originCircleRadialL2 hc ρ x r)) := by
    exact hR.inner hR
  exact (((((continuous_circleIntegral_of_continuous _
    (A.continuous.comp (continuous_clampedLogRadius ρ hρ))).comp
      (continuous_id.prodMk continuous_const)).const_mul γ).sub (hv.const_mul _)).sub
    ((continuous_clampedLogRadius ρ hρ).abs.const_mul 2)).rexp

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
    (continuous_originRadialCutoffReinsertionWeight P X Xc hX hc ρ γ r hρ A)
  have hFc : HasCompactSupport F := hfc.mul_right
  have hb := hF.bounded_above_of_compact_support hFc
  exact BoundedContinuousFunction.ofNormedAddCommGroup F hF hb.choose hb.choose_spec

/-- Both weighted tests have the same fixed compact support, with uniform error tending
to zero there and exact zero error outside it. -/
theorem originRadialCutoffWeightedTest_uniform_approx
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ γ : ℝ) (hρ : 0 < ρ) (hγ : γ ≠ 0) (A : TwoSidedPath)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ originLateralChart ρ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, ∀ x,
      |originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ A f hfc x -
        originRadialWeightedTest ρ γ hρ A f hfc x| ≤ η := by
  intro η hη
  have hδ : 0 < η / (‖f‖ + 1) := div_pos hη (by positivity)
  filter_upwards [originRadialCutoffReinsertionWeight_uniform_approx P X Xc hX hc ρ γ hρ hγ A
    (tsupport (f : ℂ → ℝ)) hfc hfU (η / (‖f‖ + 1)) hδ] with r hr x
  change |f x * originRadialCutoffReinsertionWeight hc ρ γ r A x -
    f x * originRadialReinsertionWeight ρ γ A x| ≤ η
  by_cases hx : x ∈ tsupport f
  · rw [← mul_sub, abs_mul]
    refine le_trans (mul_le_mul
      (by exact f.norm_coe_le_norm x) (hr x hx).le
      (abs_nonneg _) (norm_nonneg _)) ?_
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le) (mul_div_cancel₀ _ (by positivity))
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul, sub_self, abs_zero]
    exact hη.le

/-- The finite radial factor is jointly continuous in the entire continuous path,
center and logarithmic cutoff. Evaluation is continuous on the compact-open path space. -/
theorem continuous_originRadialCutoffReinsertionWeight_joint
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ γ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun p : TwoSidedPath × (ℂ × ℝ) =>
      originRadialCutoffReinsertionWeight hc ρ γ p.2.2 p.1 p.2.1) := by
  have hR : Continuous (fun p : TwoSidedPath × (ℂ × ℝ) => originCircleRadialL2 hc ρ p.2.1 p.2.2) :=
    (continuous_originCircleRadialL2 P X Xc hX hc ρ hρ).comp continuous_snd
  have heq : (fun p : TwoSidedPath × (ℂ × ℝ) =>
      ∫ z, p.1 (clampedLogRadius ρ z) ∂circleMeasure p.2.1 p.2.2) =
      fun p => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        p.1 (clampedLogRadius ρ (circleMap p.2.1 (Real.exp (-p.2.2)) θ)) := by
    funext p
    rw [integral_circleMeasure_eq_circleAverage _ p.2.2 (fun z => p.1 (clampedLogRadius ρ z)) (p.1.continuous.comp (continuous_clampedLogRadius ρ hρ)).measurable,
      Real.circleAverage_def]
    rfl
  have ha := by
    refine heq ▸ Continuous.const_mul ?_ _
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact continuous_eval.comp (continuous_fst.fst.prodMk (by
      apply (continuous_clampedLogRadius ρ hρ).comp
      fun_prop [circleMap]))
  refine (((ha.const_mul γ).sub (Continuous.const_mul ?_ _)).sub
    (((continuous_clampedLogRadius ρ hρ).comp continuous_snd.fst).abs.const_mul 2)).rexp
  have heq : (fun p : TwoSidedPath × (ℂ × ℝ) =>
      gaussianVariance P (originCircleRadialL2 hc ρ p.2.1 p.2.2)) =
      fun p => ⟪originCircleRadialL2 hc ρ p.2.1 p.2.2,
        originCircleRadialL2 hc ρ p.2.1 p.2.2⟫_ℝ := by
    funext p
    unfold gaussianVariance gaussianCovariance
    rw [integral_mul_eq_inner]
  exact hR.inner hR

/-- The finite radial-weighted test stays in the support of the original compact test. -/
theorem originRadialCutoffWeightedTest_tsupport_subset
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ γ r : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f) :
    tsupport (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ A f hfc : ℂ → ℝ) ⊆
      tsupport (f : ℂ → ℝ) := tsupport_mul_subset_left

/-- Joint measurability of a parameter-dependent compact test suffices for joint
measurability of its finite Wick integral. -/
theorem regularizedLogChaosTestMass_parameterTest_measurable
    {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : E → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (γ r : ℝ)
    (f : V → BoundedContinuousFunction ℂ ℝ) (hf : Measurable (fun p : V × ℂ => f p.1 p.2)) :
    Measurable (fun p : V × E => regularizedLogChaosTestMass P U dens Y γ r p.2 (f p.1)) := by
  have hv : Measurable (fun x => ∫ ξ, Y ξ (Real.exp (-r)) x ^ 2 ∂P) :=
    ((hY.measurableAtScale _).comp measurable_swap).pow_const 2
      |>.stronglyMeasurable.integral_prod_right.measurable
  exact ((hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul ((((hY.measurableAtScale _).comp (measurable_fst.snd.prodMk measurable_snd)).const_mul γ).sub
    ((hv.comp measurable_snd).const_mul (γ ^ 2 / 2))).exp).stronglyMeasurable.integral_prod_right.measurable

/-- Independence inserts the whole actual radial path into the finite radial cutoff
weight, including its spatial circle average and exact deterministic variance. -/
theorem originRadialCutoffWeightedTest_independent_tendstoInMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (A : Ω → TwoSidedPath) (π : Ω → E) (hA : Measurable A) (hπ : Measurable π)
    (hi : IndepFun A π P) (ε₀ : ℝ) (Y : E → ℝ → ℂ → ℝ)
    (ρ γ : ℝ) (hρ : 0 < ρ) (hγ : γ ≠ 0)
    (hY : IsAdmissibleLogRegularization (P.map π) (originLateralChart ρ)
      originLateralPlaneDensity ε₀ Y)
    (N : E → Measure ℂ) (hN : IsAdmissibleGMCVersion (P.map π) (originLateralChart ρ)
      originLateralPlaneDensity Y γ N)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ originLateralChart ρ) :
    TendstoInMeasure P
      (fun r ω => regularizedLogChaosTestMass (P.map π) (originLateralChart ρ) originLateralPlaneDensity
        Y γ r (π ω) (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (A ω) f hfc)) atTop
      (fun ω => ∫ x, originRadialWeightedTest ρ γ hρ (A ω) f hfc x ∂N (π ω)) := by
  /- The limiting chaos integral with the radial weighted test is jointly measurable. -/
  have originRadialWeightedTest_integral_measurable (hNfin : ∀ ξ, N ξ (tsupport f) < ⊤) :
      Measurable (fun p : TwoSidedPath × E =>
        ∫ x, originRadialWeightedTest ρ γ hρ p.1 f hfc x ∂N p.2) := by
    apply measurable_compact_parameter_integral _ _ _ hfc
      (tsupport_originRadialWeightedTest_subset ρ γ hρ · f hfc) N hN.1 hNfin
    exact (f.continuous.measurable.comp measurable_snd).mul
      (continuous_originRadialReinsertionWeight ρ γ hρ).measurable
  let F : ℝ → TwoSidedPath → E → ℝ := fun r v ξ =>
    regularizedLogChaosTestMass (P.map π) (originLateralChart ρ) originLateralPlaneDensity Y γ r ξ
      (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ v f hfc)
  let G : TwoSidedPath → E → ℝ := fun v ξ => ∫ x, originRadialWeightedTest ρ γ hρ v f hfc x ∂N ξ
  have hmF (r : ℝ) : Measurable (Function.uncurry (F r)) := by
    apply regularizedLogChaosTestMass_parameterTest_measurable _ _
      originLateralPlaneDensity ε₀ Y hY γ r
      (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ · f hfc)
    have hw := (continuous_originRadialCutoffReinsertionWeight_joint P X Xc hX hc ρ γ hρ).measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const : Measurable (fun _ => r))))
    exact (f.continuous.measurable.comp measurable_snd).mul hw
  exact tendstoInMeasure_independent_parameters P A π hA hπ hi F G hmF (originRadialWeightedTest_integral_measurable
    (fun ξ => hN.2.2.1 ξ _ hfc hfU))
    (fun v => regularizedLogChaosTestMass_varying_test_tendstoInMeasure (P.map π) (originLateralChart ρ)
      originLateralPlaneDensity ε₀ Y hY γ N hN (tsupport f) hfc hfU
      (fun r => originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ v f hfc)
      (originRadialWeightedTest ρ γ hρ v f hfc)
      (fun r => originRadialCutoffWeightedTest_tsupport_subset P X Xc hX hc ρ γ r hρ v f hfc)
      (tsupport_originRadialWeightedTest_subset ρ γ hρ v f hfc)
      (originRadialCutoffWeightedTest_uniform_approx P X Xc hX hc ρ γ hρ hγ v f hfc hfU))

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.InnerProductSpace _root_.NNReal RealInnerProductSpace

/-!
# Identifying the local radial-removed plane chaos

The exact finite-cutoff Wick factorization, followed by the proved finite radial-factor
limit, identifies the independent local lateral measure with the radial removal of the
actual plane GMC. All cutoffs use the original circle-average witness.
-/

/-- Write the admissible cutoff integral against planar volume with its reference
density. This identity is valid even when a particular signed section is not integrable. -/
theorem regularizedLogChaosTestMass_eq_density_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (hm : Measurable dens) (hpos : ∀ x, 0 ≤ dens x)
    (Y : Ω → ℝ → ℂ → ℝ) (γ r : ℝ) (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ) :
    regularizedLogChaosTestMass P U dens Y γ r ω f =
      ∫ x in U, dens x * f x * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => Y ω' (Real.exp (-r)) x)) := by
  unfold regularizedLogChaosTestMass logRegularizationReference
  have hd : Measurable (fun x => ENNReal.ofReal (dens x)) := ENNReal.measurable_ofReal.comp hm
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (hpos x)]
  unfold gaussianVariance gaussianCovariance
  ring

/-- The exact finite Wick density identity integrates to equality of the original
circle test mass and the lateral mass with the actual finite radial-weighted test. -/
theorem originCircle_cutoff_wick_reinsertion_density_integral_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (A : Ω → TwoSidedPath) (hAm : Measurable A) (hA : A =ᵐ[P] originRadialPath Xc)
    (ρ γ r : ℝ) (hρ : 0 < ρ) (hr : Real.exp (-r) ≤ ρ)
    (f : ℂ → ℝ) :
    ∀ᵐ ω ∂P,
      (∫ x in originLateralChart ρ, f x * (normPlus x ^ (-4 : ℝ) *
        Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * gaussianVariance P (fun ω' => Xc ω' x r)))) =
      ∫ x in originLateralChart ρ, f x * (originLateralPlaneDensity x *
        originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x *
        Real.exp (γ * originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x -
          γ ^ 2 / 2 * gaussianVariance P
            (fun ω' => originLateralCircleRegularization Xc ρ ω' (Real.exp (-r)) x))) := by
  let _ := hX.1
  let U := originLateralChart ρ
  let C : Ω → ℂ → ℝ := fun ω x => normPlus x ^ (-4 : ℝ) * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
    gaussianVariance P (fun ω' => Xc ω' x r))
  let L : Ω → ℂ → ℝ := fun ω x => originLateralPlaneDensity x *
    originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x *
      Real.exp (γ * originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => originLateralCircleRegularization Xc ρ ω' (Real.exp (-r)) x))
  have hdC : Measurable (normPlus · ^ (-4 : ℝ)) := by
    fun_prop [normPlus]
  have hdL : Measurable originLateralPlaneDensity := by
    fun_prop [originLateralPlaneDensity]
  have hvC : Measurable (fun x : ℂ => gaussianVariance P (fun ω => Xc ω x r)) := by
    exact ((hc.1 r).comp measurable_swap).mul ((hc.1 r).comp measurable_swap)
      |>.stronglyMeasurable.integral_prod_right.measurable
  have hY := originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ
  have hvL := admissibleLogRegularization_variance_measurable P U
    originLateralPlaneDensity (min ρ 1) (originLateralCircleRegularization Xc ρ) hY (Real.exp (-r))
  have hW : Measurable (fun p : Ω × ℂ => originRadialCutoffReinsertionWeight hc ρ γ r (A p.1) p.2) := by
    change Measurable ((fun p : TwoSidedPath × (ℂ × ℝ) =>
      originRadialCutoffReinsertionWeight hc ρ γ p.2.2 p.1 p.2.1) ∘ fun p : Ω × ℂ => (A p.1, (p.2, r)))
    exact (continuous_originRadialCutoffReinsertionWeight_joint P X Xc hX hc ρ γ hρ).measurable.comp ((hAm.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_const :
      Measurable (fun _ : Ω × ℂ => r))))
  have heq : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict U, C ω x = L ω x := by
    apply (Measure.ae_ae_comm (μ := P) (ν := volume.restrict U)
      (measurableSet_eq_fun ((hdC.comp measurable_snd).mul (((hc.1 r).const_mul γ).sub
        ((hvC.comp measurable_snd).const_mul (γ ^ 2 / 2))).exp) (((hdL.comp measurable_snd).mul hW).mul
        (((hY.measurableAtScale _).const_mul γ).sub
          ((hvL.comp measurable_snd).const_mul (γ ^ 2 / 2))).exp))).2
    filter_upwards [ae_restrict_mem (isOpen_originLateralChart ρ).measurableSet] with x hx
    /- The actual finite circle Wick density is the product of the local lateral Wick
density and its exact finite radial reinsertion factor, at every valid chart point. -/
    change ∀ᵐ ω ∂P,
      normPlus x ^ (-4 : ℝ) * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => Xc ω' x r)) =
      originLateralPlaneDensity x * originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x *
        Real.exp (γ * originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x -
          γ ^ 2 / 2 * gaussianVariance P
            (fun ω' => originLateralCircleRegularization Xc ρ ω' (Real.exp (-r)) x))
    have hxU : 2 * ρ < ‖x‖ := hx
    have hxρ : ρ ≤ ‖x‖ := by linarith
    have hbound : ρ ≤ ‖x‖ - Real.exp (-r) := by linarith
    have hx0 := norm_pos_iff.mp (hρ.trans_le hxρ)
    have hCY := circleAverageL2_ae_eq hc (x, r)
    have hLY := clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ x r
    have hCV : gaussianVariance P (circleAverageL2 hc (x, r)) =
        gaussianVariance P (fun ω => Xc ω x r) := by
      apply integral_congr_ae
      filter_upwards [hCY] with ω hω
      rw [hω]
    have hLV : gaussianVariance P (originCircleLateralL2 hc ρ x r) =
        gaussianVariance P (fun ω => originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x) := by
      apply integral_congr_ae
      filter_upwards [hLY] with ω hω
      have hl : originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x =
          clampedCircleLateralSample Xc ρ ω x r := by
        simp [originLateralCircleRegularization, one_div, Real.log_inv, Real.log_exp, neg_neg]
      rw [hl, hω]
    filter_upwards [originCircleLateralL2_wick_factorization P X Xc hX hc ρ hρ x r γ hbound,
      hCY, hLY, (originCircleRadialL2_ae_eq P X Xc hX hc hm ρ hρ x r), hA, originRadialPath_eval_ae hcont] with ω hw hC hL hR hAω hpath
    have hl : originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x =
        clampedCircleLateralSample Xc ρ ω x r := by
      simp [originLateralCircleRegularization, one_div, Real.log_inv, Real.log_exp, neg_neg]
    have hrad : (∫ z, (A ω) (clampedLogRadius ρ z) ∂circleMeasure x r) =
        originCircleRadialL2 hc ρ x r ω := by
      rw [hR, hAω]
      apply integral_congr_ae
      exact ae_of_all _ (fun z => hpath _)
    rw [hC, hL, hCV, hLV, ← hl] at hw
    rw [hw]
    have hd := originRadialCutoffReinsertionWeight_density_identity hc ρ γ r (A ω) x hx0 hxρ
    rw [hrad] at hd
    grind
  filter_upwards [heq] with ω hω
  apply integral_congr_ae
  filter_upwards [hω] with x hx
  exact congrArg _ hx

/-- The independent local chaos reconstructs every compact test integral of the actual
GMC when multiplied by the radial reinsertion weight. -/
theorem exists_originLateralChartGMC_reinsertion_test_identity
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
      ∀ (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f),
        tsupport f ⊆ originLateralChart ρ →
        (fun ω => ∫ x, f x ∂M ω) =ᵐ[P]
          fun ω => ∫ x, originRadialWeightedTest ρ γ hρ (originRadialPath Xc ω) f hfc x ∂N ω := by
  /- The actual local lateral chaos admits the finite radial cutoff-weighted limit on the
original field space, while remaining independent of the whole radial path. -/
  have exists_originLateralChartGMC_cutoff_weighted_limit :
      ∃ N : Ω → Measure ℂ,
        IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
          (originLateralCircleRegularization Xc ρ) γ N ∧
        IndepFun (originRadialPath Xc) N P ∧
        ∀ (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f),
          tsupport (f : ℂ → ℝ) ⊆ originLateralChart ρ →
          TendstoInMeasure P
            (fun r ω => regularizedLogChaosTestMass P (originLateralChart ρ)
              originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω
                (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (originRadialPath Xc ω) f hfc)) atTop
            (fun ω => ∫ x,
              originRadialWeightedTest ρ γ hρ (originRadialPath Xc ω) f hfc x ∂N ω) := by
    let _ := hX.1
    have hpath := originLateralCutoffPath_aemeasurable P Xc hm hcont ρ hρ
    let π := hpath.mk (originLateralCutoffPath Xc ρ)
    have hπm : Measurable π := hpath.measurable_mk
    have hπ := hpath.ae_eq_mk.symm
    have hAm := originRadialPath_aemeasurable P X Xc hc hcont
    let A := hAm.mk (originRadialPath Xc)
    have hAm' : Measurable A := hAm.measurable_mk
    have hA : A =ᵐ[P] originRadialPath Xc := hAm.ae_eq_mk.symm
    have hi : IndepFun A π P :=
      (originRadialPath_lateralCutoffPath_indepFun P X Xc hX hc hm hcont ρ hρ).congr
        hAm.ae_eq_mk hpath.ae_eq_mk
    have hY := originLateralUniversalRegularization_admissible P X Xc hX hc hm hcont ρ hρ π hπm hπ
    obtain ⟨N, hN⟩ := admissibleLogRegularization_GMC_exists _
      _ originLateralPlaneDensity _
      _ hY γ hγ hγ2
    have hcomp := originLateralUniversalRegularization_comp_ae P Xc hcont ρ hρ π hπ
    refine ⟨fun ω => N (π ω), ?_, ?_, ?_⟩
    · exact isAdmissibleGMCVersion_map_pullback P π hπm _
        (isOpen_originLateralChart ρ) originLateralPlaneDensity _ (Real.exp_pos _)
        _ _
        (originLateralUniversalRegularization_measurableAtScale ρ hρ) hcomp γ N hN
    · exact (hi.congr hA EventuallyEq.rfl).comp measurable_id hN.1
    · intro f hfc hfU
      have ht := originRadialCutoffWeightedTest_independent_tendstoInMeasure P X Xc hX hc
        A π hAm' hπm hi _ (originLateralUniversalRegularization ρ hρ) ρ γ hρ hγ.ne' hY N hN f hfc hfU
      have hleft : ∀ᶠ r : ℝ in atTop,
          (fun ω => regularizedLogChaosTestMass (P.map π) (originLateralChart ρ)
            originLateralPlaneDensity (originLateralUniversalRegularization ρ hρ) γ r (π ω)
              (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (A ω) f hfc)) =ᵐ[P]
          fun ω => regularizedLogChaosTestMass P (originLateralChart ρ)
            originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω
              (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (originRadialPath Xc ω) f hfc) := by
        filter_upwards [eventually_ge_atTop _] with r hr
        have heq := regularizedLogChaosTestMass_randomTest_map_comp P π hπm
          (originLateralChart ρ) (isOpen_originLateralChart ρ) originLateralPlaneDensity
          (originLateralCircleRegularization Xc ρ) (originLateralUniversalRegularization ρ hρ)
          (originLateralUniversalRegularization_measurableAtScale ρ hρ) γ r
          (fun ω => originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (A ω) f hfc)
          (hcomp.mono (fun ω hω => hω _ (Real.exp_pos _) (Real.exp_le_exp.mpr (neg_le_neg hr))))
        filter_upwards [heq, hA] with ω hω hAω
        rw [hω, hAω]
      exact TendstoInMeasure.congr' hleft (by
        filter_upwards [hA] with ω hω
        rw [hω]) ht
  obtain ⟨N, hN, hi, hw⟩ := exists_originLateralChartGMC_cutoff_weighted_limit
  obtain ⟨Mc, hMc, _, hMcEq⟩ := isGMCOf_restrict_admissible_version P X hX γ hγ hγ2 M hM
    Xc hc _ (isOpen_originLateralChart ρ)
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hAe := hA.ae_eq_mk.symm
  refine ⟨N, hN, hi, ?_⟩
  intro f hfc hfU
  let F : ℝ → Ω → ℝ := fun r ω => regularizedLogChaosTestMass P (originLateralChart ρ)
    (fun x => normPlus x ^ (-4 : ℝ)) (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ r ω f
  let G : ℝ → Ω → ℝ := fun r ω => regularizedLogChaosTestMass P (originLateralChart ρ)
    originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω
      (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (originRadialPath Xc ω) f hfc)
  have hFG : ∀ᶠ r : ℝ in atTop, G r =ᵐ[P] F r := by
    filter_upwards [eventually_ge_atTop (-Real.log ρ)] with r hr
    /- The exact finite Wick density identity integrates to equality of the original
circle test mass and the lateral mass with the actual finite radial-weighted test. -/
    have heq :
        (fun ω => regularizedLogChaosTestMass P (originLateralChart ρ)
            (fun x => normPlus x ^ (-4 : ℝ)) (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ r ω f) =ᵐ[P]
          fun ω => regularizedLogChaosTestMass P (originLateralChart ρ) originLateralPlaneDensity
            (originLateralCircleRegularization Xc ρ) γ r ω
              (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ ((hA.mk (originRadialPath Xc)) ω) f hfc) := by
      let U := originLateralChart ρ
      have hdC : Measurable (normPlus · ^ (-4 : ℝ)) := by
        fun_prop [normPlus]
      have hdL : Measurable originLateralPlaneDensity := by
        fun_prop [originLateralPlaneDensity]
      have hpC (x : ℂ) : 0 ≤ normPlus x ^ (-4 : ℝ) := Real.rpow_nonneg
        (le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) _
      have hpL (x : ℂ) : 0 ≤ originLateralPlaneDensity x := Real.rpow_nonneg (norm_nonneg _) _
      filter_upwards [originCircle_cutoff_wick_reinsertion_density_integral_ae
        P X Xc hX hc hm hcont (hA.mk (originRadialPath Xc)) hA.measurable_mk hAe ρ γ r hρ (le_of_le_of_eq (Real.exp_le_exp.mpr (by linarith)) (Real.exp_log hρ)) f] with ω hω
      have hcut : Real.log (1 / Real.exp (-r)) = r := by
        simp
      trans ∫ x in U, f x * (normPlus x ^ (-4 : ℝ) *
        Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * gaussianVariance P (fun ω' => Xc ω' x r)))
      · rw [regularizedLogChaosTestMass_eq_density_integral P U _ hdC hpC]
        grind
      refine Eq.trans hω ?_
      rw [regularizedLogChaosTestMass_eq_density_integral P U _ hdL hpL]
      apply integral_congr_ae
      filter_upwards [] with x
      change _ = originLateralPlaneDensity x *
        (f x * originRadialCutoffReinsertionWeight hc ρ γ r ((hA.mk (originRadialPath Xc)) ω) x) * _
      ring
    filter_upwards [heq, hAe] with ω hω hAω
    unfold G
    rw [← hAω, ← hω]
  filter_upwards [(tendstoInMeasure_ae_unique (hMc.2.2.2 f hfc hfU) (TendstoInMeasure.congr' hFG EventuallyEq.rfl (hw f hfc hfU))), hMcEq] with ω hω hMω
  rw [← hMω] at hω
  rw [← integral_restrict_eq_integral_of_zero_on_compl (M ω) (originLateralChart ρ)
    (isOpen_originLateralChart ρ).measurableSet f
    (boundedContinuousFunction_eq_zero_off_tsupport_subset f (originLateralChart ρ) hfU)]
  exact hω

/-- Reinserting a continuous radial weight preserves compact finiteness. -/
theorem originLateralReinsertedMeasure_compact_lt_top
    (ρ γ : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) (N : Measure ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hN : N K < ⊤) :
    (N.withDensity (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x))) K < ⊤ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image ((continuous_originRadialReinsertionWeight ρ γ hρ).comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [withDensity_apply _ hK.measurableSet]
  have hb : (∫⁻ x in K, ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x) ∂N) ≤
      ENNReal.ofReal C * N K := by
    calc _ ≤ ∫⁻ _ in K, ENNReal.ofReal C ∂N := by
           apply lintegral_mono_ae
           filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
           exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hx))
      _ = _ := by simp
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)

/-- Reinsertion keeps a chart-supported measure supported in the same chart. -/
theorem originLateralReinsertedMeasure_compl
    (ρ γ : ℝ) (A : TwoSidedPath) (N : Measure ℂ) (U : Set ℂ) (hN : N Uᶜ = 0) :
    (N.withDensity (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x))) Uᶜ = 0 :=
  withDensity_absolutelyContinuous N _ hN

/-- Integration against the reinserted measure equals integration of the literal
radial-weighted compact test against the original lateral measure. -/
theorem originLateralReinsertedMeasure_test_integral
    (ρ γ : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) (N : Measure ℂ)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f) :
    (∫ x, f x ∂N.withDensity (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x))) =
      ∫ x, originRadialWeightedTest ρ γ hρ A f hfc x ∂N := by
  have hm : Measurable (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_originRadialReinsertionWeight ρ γ hρ).comp
        (continuous_const.prodMk continuous_id)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (originRadialReinsertionWeight_pos ρ γ A x).le, smul_eq_mul,
    originRadialWeightedTest_apply]
  ac_rfl

/-- On a chart-supported measure, reinsertion followed by the exact radial
removal density recovers the original measure. -/
theorem originLateralReinsertedMeasure_removal
    (ρ γ : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) (N : Measure ℂ)
    (hN : N (originLateralChart ρ)ᶜ = 0) :
    (N.withDensity (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x))).withDensity
      (lateralRadialWeight γ A) = N := by
  have hf : Measurable (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_originRadialReinsertionWeight ρ γ hρ).comp
        (continuous_const.prodMk continuous_id)).measurable
  rw [← withDensity_mul N hf (by
    have harg : Measurable (fun x : ℂ => ((γ, A), x)) := measurable_const.prodMk measurable_id
    exact measurable_lateralRadialWeight.comp harg)]
  have heq : (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x) *
      lateralRadialWeight γ A x) =ᵐ[N] 1 := by
    filter_upwards [hN] with x hx
    /- The literal removal density in the projection `DOZZ.lateralProjectedGMC`
cancels the reinsertion density on every local chart, including in extended-real
measure products. -/
    dsimp [lateralRadialWeight]
    rw [ite_eq_right (ne_of_gt (lt_trans (by linarith) hx)), originRadialReinsertionWeight_chart_eq ρ γ hρ A x hx,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  erw [withDensity_congr_ae heq, withDensity_one]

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
  /- The independent local lateral chaos reinserts to the actual GMC as measures, on one
common probability-one event, by countable compact measure determination. -/
  have exists_originLateralChartGMC_reinserted_measure_identity :
      ∃ N : Ω → Measure ℂ,
        IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
          (originLateralCircleRegularization Xc ρ) γ N ∧
        IndepFun (originRadialPath Xc) N P ∧
        ∀ᵐ ω ∂P,
          (N ω).withDensity (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ
            (originRadialPath Xc ω) x)) = (M ω).restrict (originLateralChart ρ) := by
    obtain ⟨N, hN, hi, htest⟩ := exists_originLateralChartGMC_reinsertion_test_identity
      P X Xc hX hc hm hcont ρ γ hρ hγ hγ2 M hM
    obtain ⟨K, hKc, hKU, _, _, hKcofinal, f, hf, hdense⟩ :=
      exists_countable_dense_admissible_tests _ (isOpen_originLateralChart ρ)
    let Nr : Ω → Measure ℂ := fun ω => (N ω).withDensity
      (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ (originRadialPath Xc ω) x))
    let Mr : Ω → Measure ℂ := fun ω => (M ω).restrict (originLateralChart ρ)
    have hEach : ∀ nm : ℕ × ℕ,
        (fun ω => ∫ x, f nm x ∂Nr ω) =ᵐ[P] fun ω => ∫ x, f nm x ∂Mr ω := by
      intro nm
      filter_upwards [htest _ _ (hf _ _).2.2] with ω hω
      rw [originLateralReinsertedMeasure_test_integral ρ γ hρ _ _ (f nm) (hf nm.1 nm.2).1, integral_restrict_eq_integral_of_zero_on_compl (M ω) (originLateralChart ρ)
            (isOpen_originLateralChart ρ).measurableSet (f nm)
            (boundedContinuousFunction_eq_zero_off_tsupport_subset (f nm) _ (hf nm.1 nm.2).2.2)]
      exact hω.symm
    refine ⟨N, hN, hi, ?_⟩
    filter_upwards [ae_all_iff.mpr hEach] with ω hω
    have hMfin := hM.1 ω
    refine admissible_countable_tests_determine_chart_measures (originLateralChart ρ)
      (isOpen_originLateralChart ρ) (Nr ω) (Mr ω)
      (originLateralReinsertedMeasure_compl ρ γ _ _ _ (hN.2.1 ω)) ?_
      (fun L hL hLU => originLateralReinsertedMeasure_compact_lt_top ρ γ hρ _ _ L hL
        (hN.2.2.1 ω L hL hLU))
      (fun L hL _ => by
        finiteness)
      K hKc hKU hKcofinal f (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩)
      hdense (fun n m => hω _)
    rw [Measure.restrict_apply (isOpen_originLateralChart ρ).measurableSet.compl]
    simp only [Set.compl_inter_self, measure_empty]
  obtain ⟨N, hN, hi, heq⟩ := exists_originLateralChartGMC_reinserted_measure_identity
  refine ⟨N, hN, hi, ?_⟩
  filter_upwards [heq] with ω hω
  have hcancel := originLateralReinsertedMeasure_removal ρ γ hρ (originRadialPath Xc ω)
    _ (hN.2.1 ω)
  rw [hω, ← restrict_withDensity (isOpen_originLateralChart ρ).measurableSet] at hcancel
  exact hcancel.symm

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Independence of the full lateral measure

Increasing charts exhaust the punctured plane. Their restrictions generate the full
radial-removed measure, which charges the origin by zero. Independence of the actual
local chaos from the full radial path therefore passes to the full polar projection.

The local versions need not be selected jointly independently: their almost-everywhere
identification with restrictions of a single measurable version supplies consistency.
The sigma-algebras generated by those restrictions increase, since restriction to a
smaller chart factors through restriction to a larger chart. Evaluation on any
measurable set is the supremum of the chart evaluations, so the whole random measure
is measurable for their supremum sigma-algebra. Directed independence then applies.

The final joint-law identities retain both entire objects. They are stronger than
independence of finitely many evaluations and support later parameter integration.
The scalar cutoff construction is used only to supply the identified local versions.
-/

/-- Restriction to a fixed measurable set is measurable on the space of measures. -/
theorem measurable_measure_restrict {E : Type*} [MeasurableSpace E]
    (S : Set E) (hS : MeasurableSet S) :
    Measurable (fun μ : Measure E => μ.restrict S) := by
  apply Measure.measurable_of_measurable_coe
  intro T hT
  exact funext (fun μ => Measure.restrict_apply hT) ▸ Measure.measurable_coe (hT.inter hS)

/-- An increasing measurable chart exhaustion preserves independence of an entire
random measure, provided the measure is supported on the exhausted region. -/
theorem indepFun_measure_of_restrict_exhaustion
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → F) (hA : Measurable A) (N : Ω → Measure E) (hN : Measurable N)
    (U : ℕ → Set E) (hU : ∀ n, MeasurableSet (U n)) (hmono : Monotone U)
    (hsupport : ∀ ω, (N ω).restrict (⋃ n, U n) = N ω)
    (hindep : ∀ n, IndepFun A (fun ω => (N ω).restrict (U n)) P) :
    IndepFun A N P := by
  let m : ℕ → MeasurableSpace Ω := fun n =>
    (inferInstance : MeasurableSpace (Measure E)).comap (fun ω => (N ω).restrict (U n))
  have hNSup : @Measurable Ω (Measure E) (⨆ n, m n) _ N := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have hs : (N · S) = fun ω => ⨆ n, (N ω).restrict (U n) S := by
      funext ω
      exact congrArg (fun μ : Measure E => μ S) (hsupport ω).symm ▸ Measure.restrict_iUnion_apply_eq_iSup hmono.directed_le hS
    exact hs ▸ Measurable.iSup (by
      intro n
      exact ((Measure.measurable_coe hS).comp
        (comap_measurable _)).mono (le_iSup m n) le_rfl)
  apply (IndepFun_iff _ _ P).mpr
  intro S T hS hT
  simpa [inter_comm, mul_comm] using ((Indep_iff _ _ P).mp (by
    apply indep_iSup_of_monotone
    · intro n
      exact (IndepFun_iff_Indep _ _ P).mp (hindep n).symm
    · exact fun n =>
      ((measurable_measure_restrict _ (hU n)).comp hN).comap_le
    · exact hA.comap_le
    · intro n k hnk
      apply MeasurableSpace.comap_le_comap_of_eq_comp
        _ (measurable_measure_restrict _ (hU n))
      funext ω
      exact (Measure.restrict_restrict_of_subset (hmono hnk)).symm) T S (hNSup.comap_le T hT) hS)

/-- Radii for a countable increasing exhaustion of the punctured plane. -/
def originLateralChartRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Every exhaustion radius is strictly positive. -/
theorem originLateralChartRadius_pos (n : ℕ) : 0 < originLateralChartRadius n :=
  one_div_pos.mpr (by positivity)

/-- The exhaustion radii decrease with their index. -/
theorem originLateralChartRadius_antitone : Antitone originLateralChartRadius := by
  intro n k hnk
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- The increasing charts cover exactly the punctured plane. -/
theorem originLateralChart_exhaustion :
    (⋃ n, originLateralChart (originLateralChartRadius n)) = ({0})ᶜ := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hx⟩
    exact originLateralChart_ne_zero _ (originLateralChartRadius_pos n) x hx
  · intro hx
    have hxpos := norm_pos_iff.mpr hx
    have ht : Tendsto (2 * originLateralChartRadius ·) atTop (𝓝 0) := by
      simpa only [originLateralChartRadius, mul_zero] using
        tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 _ hxpos).exists
    exact mem_iUnion.mpr ⟨n, hn⟩

/-- Removing the radial factor from a finite measure is jointly measurable in the
charge, continuous radial path and finite measure. -/
theorem measurable_originRadialRemovedGMC_finite :
    Measurable (fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      (p.2 : Measure ℂ).withDensity (lateralRadialWeight p.1.1 p.1.2)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hi : Measurable (fun p : (ℝ × TwoSidedPath) × ℂ =>
      S.indicator (lateralRadialWeight p.1.1 p.1.2) p.2) :=
    measurable_lateralRadialWeight.indicator (hS.preimage measurable_snd)
  have hm := measurable_lintegral_finiteMeasure_parameter hi
  measurability

/-- The actual radial-removed plane GMC is measurable up to a null event. -/
theorem originRadialRemovedGMC_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (A : Ω → TwoSidedPath) (hA : AEMeasurable A P)
    (M : Ω → Measure ℂ) (hMm : AEMeasurable M P)
    (hMf : ∀ ω, IsFiniteMeasure (M ω)) :
    AEMeasurable (fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω))) P := by
  let N : Ω → FiniteMeasure ℂ := fun ω => ⟨M ω, hMf ω⟩
  change AEMeasurable ((fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      (p.2 : Measure ℂ).withDensity (lateralRadialWeight p.1.1 p.1.2)) ∘
    fun ω => ((γ, A ω), N ω)) P
  exact measurable_originRadialRemovedGMC_finite.comp_aemeasurable ((aemeasurable_const.prodMk hA).prodMk (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ M P hMm {μ | IsFiniteMeasure μ} hMf))

/-- The removal weight vanishes at the origin, on every radial path. -/
theorem originRadialRemovedGMC_origin (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) :
    M.withDensity (lateralRadialWeight γ A) {0} = 0 := by
  simp [lateralRadialWeight, ENNReal.ofReal_zero]

/-- A measurable version of the actual removed measure can be chosen with exact
zero mass at the origin, without changing its almost-everywhere value. -/
theorem originRadialRemovedGMC_measurable_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (A : Ω → TwoSidedPath) (hA : AEMeasurable A P)
    (M : Ω → Measure ℂ) (hMm : AEMeasurable M P)
    (hMf : ∀ ω, IsFiniteMeasure (M ω)) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧
      (∀ ω, (N ω).restrict ({0})ᶜ = N ω) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω))) := by
  let F : Ω → Measure ℂ := fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω))
  have hF := originRadialRemovedGMC_aemeasurable P γ A hA M hMm hMf
  refine ⟨(fun ω => (hF.mk F ω).restrict ({0})ᶜ), (measurable_measure_restrict _
    (measurableSet_singleton 0).compl).comp hF.measurable_mk, ?_, ?_⟩
  · intro ω
    exact Measure.restrict_restrict_of_subset subset_rfl
  · filter_upwards [hF.ae_eq_mk] with ω hω
    change _ = F ω
    rw [← hω]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using originRadialRemovedGMC_origin γ _ _

/-- Chart independence assembles to independence of the full actual plane measure,
using its exact zero mass at the excluded origin. -/
theorem originRadialRemovedGMC_indep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    IndepFun (originRadialPath Xc)
      (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) P := by
  let : IsProbabilityMeasure P := hX.1
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  obtain ⟨N, hNm, hN0, hNF⟩ := originRadialRemovedGMC_measurable_version P γ A hA M
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1
  refine IndepFun.congr ?_ hA.ae_eq_mk.symm hNF
  apply indepFun_measure_of_restrict_exhaustion P (hA.mk A) hA.measurable_mk N hNm
    _
    (fun n => (isOpen_originLateralChart _).measurableSet) (fun _ _ h => originLateralChart_antitone (originLateralChartRadius_antitone h))
  · intro ω
    exact originLateralChart_exhaustion ▸ hN0 ω
  · have originRadialRemovedGMC_restrict_indep (ρ γ : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ2 : γ < 2)
        (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
        IndepFun (originRadialPath Xc) (fun ω =>
          ((M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))).restrict
            (originLateralChart ρ)) P := by
      obtain ⟨N, _, hi, heq⟩ := exists_originLateralChartGMC_radial_removed_identity
        P X Xc hX hc hm hcont ρ γ hρ hγ hγ2 M hM
      exact hi.congr (ae_of_all P (fun _ => rfl)) heq
    intro n
    apply (originRadialRemovedGMC_restrict_indep
      _ γ (originLateralChartRadius_pos n) hγ hγ2 M hM).congr hA.ae_eq_mk
    filter_upwards [hNF] with ω hω
    exact congrArg _ hω.symm

/-- The actual polar projection is independent of the entire radial path. -/
theorem lateralProjectedGMC_indep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    IndepFun (originRadialPath Xc)
      (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) P := by
  exact (originRadialRemovedGMC_indep P X Xc hX hc hm hcont γ hγ hγ2 M hM).comp measurable_id (Measure.measurable_map _ (measurable_neg.comp (Real.measurable_log.comp measurable_norm)))

/-- Equal restrictions on every exhaustion chart determine measures which vanish at
the excluded origin. This is the deterministic reconstruction used for whole-law transport. -/
theorem originRadialRemovedGMC_eq_of_chart_restrictions (μ ν : Measure ℂ)
    (hμ : μ {0} = 0) (hν : ν {0} = 0)
    (hchart : ∀ n, μ.restrict (originLateralChart (originLateralChartRadius n)) =
      ν.restrict (originLateralChart (originLateralChartRadius n))) : μ = ν := by
  have heq :=
    Measure.restrict_iUnion_congr.mpr hchart
  rw [originLateralChart_exhaustion] at heq
  conv at heq => lhs; equals μ =>
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    have hset : {x : ℂ | x ∉ ({0} : Set ℂ)ᶜ} = {0} := by
      ext x
      simp only [mem_ofPred_eq, mem_compl_iff, not_not]
    simpa using hμ
  conv at heq => rhs; equals ν =>
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using hν
  exact heq

/-- Every actual field/GMC pair supplies the complete source-projection predicate
`DOZZ.IsSourceLateralProjection`, including full radial-path independence.
Stationarity, reflection and intensity are additional clauses of `IsLateralGMCOf`
and are not assumed here. -/
theorem equatorGFF_exists_sourceLateralProjection
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ Xc : Ω → ℂ → ℝ → ℝ,
      IsCircleAverage P X Xc ∧
      Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) ∧
      IsSourceLateralProjection P X γ M
        (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) ∧
      (∀ᵐ ω ∂P, ∀ a b : ℝ,
        lateralProjectedGMC γ (originRadialPath Xc ω) (M ω) (Icc a b) < ⊤) := by
  obtain ⟨Xc0, hc0, _⟩ := hM.2
  obtain ⟨Xc, hc, hm, hcont, _⟩ := exists_continuous_circleAverage P X Xc0 hX hc0
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hB := originRadialPath_isBrownian P X Xc hX hc hcont
  refine ⟨Xc, hc, hm, hcont, ?_, ae_lateralProjectedGMC_interval_ne_top P γ A M hM.1⟩
  refine ⟨hX, hM, A, ⟨Xc, hc, ?_⟩, hA,
    originRadialPath_zero_ae P X Xc hc hcont, hB.1, hB.2,
    originRadialPath_halves_indep P X Xc hX hc hcont, lateralProjectedGMC_aemeasurable P γ A hA M
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1, lateralProjectedGMC_indep P X Xc hX hc hm hcont γ hγ hγ2 M hM, ae_of_all P (fun _ => rfl)⟩
  intro s
  exact (originRadialPath_eval_ae hcont).mono (fun ω hω => hω s)

end DOZZ.Proofs

module

public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.Correlations.Residue.ChartMass
public import DOZZ.GMC.Assembly.CircleIntensity
import DOZZ.GMC.Assembly.CutoffIntegral
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DOZZ.GMC.Assembly.KernelTail
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.GMC.SharpMoments.CutoffUIConvergence
import DOZZ.GMC.Moments.RhoMoment
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.SharpMoments.CutoffUIMoment

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω T : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (partition : GMCChartPartition) {Xc : Ω → ℂ → ℝ → ℝ}
  (hXc : IsCircleAverage P X Xc) (r : ℝ) {M : ℝ → Ω → Measure ℂ}
  (c : ContinuityCoulombParameter N) {S : Set (ContinuityCoulombParameter N)} (L : ℝ) (q₀ : T)
  (hS : IsCompact S)

/-- Fixed-cutoff Wick test integrals are continuous in the charge on any finite
reference measure. The spatial domination uses the mean-one normalization. -/
theorem admissibleCutoffIntegral_L1_continuous_finite_reference [IsProbabilityMeasure P] {U : Set ℂ} {dens : ℂ → ℝ} {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hν : logRegularizationReference U dens Set.univ ≠ ⊤) (hr : Real.exp (-r) ≤ ε₀) {g : ℂ → ℝ} (hg : Measurable g) (hgL : ∀ x, |g x| ≤ L) {γ₀ : ℝ} :
    Tendsto (fun γ => ∫⁻ ω, ENNReal.ofReal |Assembly.admissibleCutoffIntegral P U dens Y γ r g ω -
        Assembly.admissibleCutoffIntegral P U dens Y γ₀ r g ω| ∂P) (𝓝 γ₀) (𝓝 0) := by
  set ε := Real.exp _ with hεdef
  have hε : 0 < ε := Real.exp_pos _
  let D : ℝ → ℂ → ℝ≥0∞ := fun γ x => ∫⁻ ω, ENNReal.ofReal
    |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) -
      Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)| ∂P
  have hv : Measurable  fun x => ∫ ω', Y ω' ε x ^ 2 ∂P  := by
    have heq : (fun x => ∫ ω', Y ω' ε x ^ 2 ∂P) =
        fun x => gaussianVariance P  fun ω => Y ω ε x  := by
      funext x
      unfold gaussianVariance gaussianCovariance
      ring_nf
    rw [heq]
    exact admissibleLogRegularization_variance_measurable P hY ε
  have hfield  := hY.measurableAtScale ε
  have hjoint γ : Measurable  fun q : ℂ × Ω => ENNReal.ofReal
      |Real.exp (γ * Y q.2 ε q.1 - γ ^ 2 / 2 * ∫ ω', Y ω' ε q.1 ^ 2 ∂P) -
        Real.exp (γ₀ * Y q.2 ε q.1 - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε q.1 ^ 2 ∂P)|  := by
    have h2 : Measurable  fun q : ℂ × Ω => ∫ ω', Y ω' ε q.1 ^ 2 ∂P  := hv.comp measurable_fst
    fun_prop
  have hDmeas γ : Measurable (D γ) := (hjoint γ).lintegral_prod_right'
  have hDle γ x : D γ x ≤ 2 := by
    calc _ ≤ ∫⁻ ω,  ENNReal.ofReal (Real.exp (γ * Y ω ε x - γ ^ 2 / 2 *
          ∫ ω', Y ω' ε x ^ 2 ∂P)) + ENNReal.ofReal (Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 *
          ∫ ω', Y ω' ε x ^ 2 ∂P))  ∂P := by
          apply lintegral_mono
          intro ω
          beta_reduce
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          grind [Real.exp_pos]
      _ = 1 + 1 := by
          simp only [Assembly.ofReal_exp_eq_admissibleLogWickWeight]
          rw [lintegral_add_left (Assembly.admissibleLogWickWeight_measurable_sample hY ε x γ), Assembly.lintegral_admissibleLogWickWeight hY γ x hε hr,
            Assembly.lintegral_admissibleLogWickWeight hY γ₀ x hε hr]
      _ = 2 := by norm_num
  -- the expected difference is bounded by the integrated weight difference
  have hbound γ : ∫⁻ ω, ENNReal.ofReal |Assembly.admissibleCutoffIntegral P U dens Y γ r g ω -
      Assembly.admissibleCutoffIntegral P U dens Y γ₀ r g ω| ∂P ≤
      ENNReal.ofReal L * ∫⁻ x, D γ x ∂logRegularizationReference U dens := by
    have hpt ω : ENNReal.ofReal |Assembly.admissibleCutoffIntegral P U dens Y γ r g ω -
        Assembly.admissibleCutoffIntegral P U dens Y γ₀ r g ω| ≤
        ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal
          |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) -
            Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)|
          ∂logRegularizationReference U dens := by
      unfold Assembly.admissibleCutoffIntegral
      refine (Assembly.ofReal_abs_integral_sub_le_lintegral _ (by fun_prop) (by fun_prop)).trans ?_
      have hFx : Measurable  fun x => ENNReal.ofReal
          |Real.exp (γ * Y ω ε x - _ * ∫ ω', Y ω' ε x ^ 2 ∂P) -
            Real.exp (γ₀ * Y ω ε x - _ * ∫ ω', Y ω' ε x ^ 2 ∂P)|  :=
        (hjoint γ).comp (f := fun x : ℂ => (x, ω)) (measurable_id.prodMk measurable_const)
      rw [← lintegral_const_mul _ hFx]
      apply lintegral_mono
      intro x
      beta_reduce
      rw [← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      bound
    have hint : ∫⁻ ω, ∫⁻ x, _
          ∂logRegularizationReference U dens ∂P =
        ∫⁻ x, D γ x ∂_ := lintegral_lintegral_swap ((hjoint γ).comp measurable_swap).aemeasurable
    exact ((lintegral_mono hpt).trans_eq (by
have hΦ : Measurable (fun ω => ∫⁻ x, ENNReal.ofReal
|Real.exp (γ * Y ω ε x - _ * ∫ ω', Y ω' ε x ^ 2 ∂P) -
Real.exp (γ₀ * Y ω ε x - _ * ∫ ω', Y ω' ε x ^ 2 ∂P)|
∂logRegularizationReference U dens) :=
((hjoint γ).comp measurable_swap).lintegral_prod_right'
rw [lintegral_const_mul _ hΦ])).trans_eq (by grind)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) (by
          simpa using  tendsto_lintegral_filter_of_dominated_convergence
               (μ := logRegularizationReference U dens) (f := fun _ => 0) (fun _ => 2)
               (Eventually.of_forall hDmeas) (Eventually.of_forall fun γ => ae_of_all _ (hDle γ))
               (by
                 rw [lintegral_const]
                 exact ENNReal.mul_ne_top (by norm_num) hν)
               (ae_of_all _ fun x =>  show Tendsto (fun γ => ∫⁻ ω, ENNReal.ofReal |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) - Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)| ∂P) (𝓝 γ₀) (𝓝 0) by
              set v : ℝ := ∫ ω', Y .. ^ 2 ∂P with hvdef
              have hv : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
              set c : ℝ := |γ₀| + 1 with hcdef
              have hZ  := Assembly.admissible_field_measurable_sample hY ε x
              have hexp_le t z (ht : |t| ≤ c) :
                  Real.exp (t * z) ≤ Real.exp (c * z) + Real.exp (-c * z) := by
                have hle : t * z ≤ c * |z| := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
                rcases le_total 0 z with hz | hz
                · rw [abs_of_nonneg hz] at hle
                  exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
                · rw [abs_of_nonpos hz] at hle
                  exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
              have hweight_le t z (ht : |t| ≤ c) :
                  Real.exp (t * z - t ^ 2 / 2 * v) ≤ Real.exp (c * z) + Real.exp (-c * z) := by
                refine le_trans (Real.exp_le_exp.mpr ?_) (hexp_le t z ht)
                nlinarith
              rw [show  𝓝 _  = 𝓝 (∫⁻ _ , (0 : ℝ≥0∞) ∂P) by simp]
              apply tendsto_lintegral_filter_of_dominated_convergence  fun ω => 2 * (ENNReal.ofReal (Real.exp (c * Y ω ε x)) +
                                                 ENNReal.ofReal (Real.exp (-c * Y ω ε x)))
              · filter_upwards [] with γ
                fun_prop
              · have hball : ∀ᶠ γ in 𝓝 γ₀, |γ| ≤ c := by
                  filter_upwards [Metric.ball_mem_nhds γ₀ one_pos] with γ hγ
                  grind [Metric.mem_ball, Real.dist_eq]
                filter_upwards [hball] with γ hγ
                filter_upwards [] with ω
                have hγ₀c : |γ₀| ≤ c := by linarith
                have hsum : |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * v) - Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * v)|
                    ≤ 2 * (Real.exp (c * Y ω ε x) + Real.exp (-c * Y ω ε x)) := by
                  grind [Real.exp_pos]
                exact (ENNReal.ofReal_le_ofReal hsum).trans_eq (by
                        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (Real.exp_pos _).le
                          (Real.exp_pos _).le, ENNReal.ofReal_ofNat])
              · have hm1 : Measurable  fun ω => ENNReal.ofReal (Real.exp _)  :=
                  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hZ.const_mul c))
                have hm12 : Measurable  fun ω => _ +
                    ENNReal.ofReal (Real.exp (-c * _))  := hm1.add (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hZ.const_mul _)))
                rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
                exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨Assembly.admissible_lintegral_exp_mul_ne_top hY hε hr x c, Assembly.admissible_lintegral_exp_mul_ne_top hY hε hr x _⟩)
              · filter_upwards [] with ω
                have hcont : Continuous  fun γ : ℝ => ENNReal.ofReal
                    |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * v) - Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * v)|  :=
                  ENNReal.continuous_ofReal.comp (by fun_prop)
                simpa using  hcont.tendsto γ₀ ) )
        (Or.inr ENNReal.ofReal_ne_top)
      grind) (fun _ => zero_le)
    hbound

include hX hXc in
/-- A bounded measurable spatial test family continuous pointwise in its parameter
can vary simultaneously with the charge in the circle cutoff integral. -/
theorem regularizedGMC_testFamily_L1_continuous [PseudoMetricSpace T] (hr : 0 ≤ r) {γ : T → ℝ} (hγ : Continuous γ) {f : T → ℂ → ℝ} (hf : ∀ q, Measurable (f q)) (hfc : ∀ x, Continuous  fun q => f q x ) (hL : ∀ q x, |f q x| ≤ L) :
    Tendsto (fun q => ∫⁻ ω, ENNReal.ofReal
      |∫ x, f q x ∂regularizedGMC P Xc (γ q) r ω -
        ∫ x, f q₀ x ∂regularizedGMC P Xc (γ q₀) r ω| ∂P) (𝓝 q₀) (𝓝 0) := by
  let _  := hX.1
  have hfixed' : Tendsto (fun q => ∫⁻ ω, ENNReal.ofReal
      |∫ x, f q₀ x ∂regularizedGMC P Xc (γ q) r ω -
        ∫ x, f q₀ x ∂regularizedGMC P Xc (γ q₀) r ω| ∂P) (𝓝 q₀) (𝓝 0) := by
    simpa only [Function.comp_def, Assembly.integral_regularizedGMC_eq_admissibleCutoffIntegral hX hXc]
      using (admissibleCutoffIntegral_L1_continuous_finite_reference r L (Assembly.circleRegularization_admissible hX hXc) (by
  rw [show logRegularizationReference .. = gmcReferenceMeasure by
      unfold logRegularizationReference gmcReferenceMeasure
      simp]
  exact gmcReferenceMeasure_univ_ne_top) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) (hf q₀) (hL q₀)).comp (hγ.tendsto q₀)
  have hvar q  := (lintegral_mono fun ω => Assembly.ofReal_abs_integral_sub_le_lintegral _ (hf q) (hf q₀)).trans_eq (regularizedGMC_lintegral_test_eq_reference (γ q) r hX hXc (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((hf q).sub (hf q₀)))))
  have hsum := (show Tendsto (fun q => ∫⁻ x, ENNReal.ofReal |f q x - f q₀ x|
      ∂gmcReferenceMeasure) _ (𝓝 0) by
      have h := tendsto_lintegral_filter_of_dominated_convergence
          (fun _ => ENNReal.ofReal (2 * L))
        (Eventually.of_forall fun q => ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp ((hf q).sub (hf q₀))))
        (Eventually.of_forall fun q => ae_of_all _ fun x => ENNReal.ofReal_le_ofReal
          ((abs_sub _ _).trans (by grind)))
        (by
          rw [lintegral_const]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top gmcReferenceMeasure_univ_ne_top)
        (ae_of_all _ fun x => (ENNReal.tendsto_ofReal (((hfc x).tendsto q₀).sub_const _ |>.abs)))
      simp_all).add hfixed'
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun q => ?_
  exact (Assembly.lintegral_ofReal_abs_sub_le_add (Assembly.regularizedGMC_integral_measurable hX hXc _ r (hf q)).aemeasurable (Assembly.regularizedGMC_integral_measurable hX hXc _ r (hf q₀)).aemeasurable).trans
      (add_le_add (hvar q) le_rfl)

/-- The bounded real test against the original circle cutoff measure. -/
def continuityCutoffTest {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (x : ℂ) : ℝ :=
  continuityFiniteCutoffTest partition r c x + continuityInfinityCutoffTest partition r c x⁻¹

theorem continuityCutoffTest_nonneg {x : ℂ} :
    0 ≤ continuityCutoffTest partition r c x :=
  add_nonneg (continuityFiniteCutoffTest_nonneg _ _ _ _)
    (continuityInfinityCutoffTest_nonneg _ _ _ _)

theorem continuityCutoffTest_measurable : Measurable (continuityCutoffTest partition r c) :=
  ((continuityFiniteCutoffTest_continuous partition r).comp
    (continuous_const.prodMk continuous_id)).measurable.add
    (((continuityInfinityCutoffTest_continuous partition r).comp
      (continuous_const.prodMk continuous_id)).measurable.comp measurable_inv)

include hX hXc in
/-- The real part of the cutoff mass `DOZZ.regularizedCoulombMass` is exactly the integral of its
bounded single-chart real test. This identity also respects the integral totalizations. -/
theorem regularizedCoulombMass_real_eq_integral_test (ω : Ω) :
    (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω).toReal =
      ∫ x, continuityCutoffTest partition r c x ∂regularizedGMC P Xc c.1 r ω := by
  rw [ fun γ partition α z αinf r => regularizedCoulombMass_eq_lintegral γ hX partition α z hXc αinf r ]
  simp_rw [coulombCutoffWeight_eq_ofReal_continuityCutoffTest]
  change (∫⁻ x, ENNReal.ofReal (continuityCutoffTest ..)
    ∂_).toReal = _
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (continuityCutoffTest_nonneg ..)] using (integral_toReal
                                                                                                       (ENNReal.measurable_ofReal.comp (continuityCutoffTest_measurable partition r c)).aemeasurable
                                                                                                       (by simp)).symm

/-- Uniform approximation in probability by parameter-continuous random variables
preserves parameter continuity in probability. -/
theorem uniform_approximation_in_measure_continuous [TopologicalSpace T] (F : ℝ → T → Ω → ℝ) {G : T → Ω → ℝ} (happrox : ∀ ε , 0 < ε → Tendsto
      (fun r => ⨆ q, P {ω | ε ≤ dist (F r q ω) (G q ω)}) atTop (𝓝 0)) (hcont : ∀ r, 0 ≤ r → TendstoInMeasure P (F r) (𝓝 q₀) (F r q₀)) :
    TendstoInMeasure P G (𝓝 q₀) (G q₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨r, hr, hr0⟩ := ((happrox (ε / 3) (by linarith)).eventually
    (Iio_mem_nhds hδ3) |>.and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [((tendstoInMeasure_iff_dist.mp (hcont r hr0)) (ε / 3) (by linarith)).eventually (Iio_mem_nhds hδ3)] with q hq
  exact (measure_mono (by
intro ω hω
have htri : dist _ (G q₀ ω) ≤ _ +
  dist _ (F r q₀ ω) + _ := (dist_triangle ..).trans ((add_le_add le_rfl (dist_triangle ..)).trans_eq (by rw [dist_comm (G q ω) (F r q ω), add_assoc]))
grind)).trans ((((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans (add_le_add
(add_le_add ((le_iSup _ q).trans hr.le) hq.le) ((le_iSup _ q₀).trans hr.le))).trans_eq (ENNReal.add_thirds δ))

include hX in
/-- Subcritical root charges give a strictly positive finite actual Coulomb mass
on one probability-one event, independently of the chosen moment power. -/
theorem continuity_coulombMass_positive_finite_ae {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {z : Fin N → ℂ} (hz : Function.Injective z) {α : Fin N → ℝ} {αinf : ℝ} (hα : ∀ k, α k < Q γ) (hinf : αinf < Q γ) :
    ∀ᵐ ω ∂P, 0 < coulombMass γ (M ω) α z αinf ∧ coulombMass γ (M ω) α z αinf ≠ ⊤ := by
  have e1 : ∀ᶠ t in 𝓝[>] _, t ∈ Ioo 0 (4 / γ ^ 2) := Ioo_mem_nhdsGT (by positivity)
  have e2 : ∀ᶠ t in 𝓝[>] _, t ∈ Ioo 0 (2 / γ * (_ - αinf)) :=
    Ioo_mem_nhdsGT (mul_pos (div_pos two_pos hγ) (sub_pos.mpr hinf))
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun k => Ioo_mem_nhdsGT
                                       (mul_pos (div_pos two_pos hγ) (sub_pos.mpr (hα k)))))).exists
  have hf : ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf ≠ ⊤ := by
    filter_upwards [ae_lt_top' ((gmc_coulombMass_aemeasurable hX hγ hγ2 hM z α αinf).pow_const t) (coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM z hz α αinf ht.1.1 ht.1.2 (fun k => (ht.2.2 k).2) ht.2.1.2).ne] with ω hω htop
    simp_all
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  filter_upwards [hf,  gmc_ball_mass_pos_ae hX hγ hγ2 hM (1 + 2 * ∑ j, ‖z j‖ + 1 : ℝ) (1 / 8) (by norm_num) ] with ω hω hBω
  exact ⟨lt_of_lt_of_le (by positivity)
    (coulombMass_ge_exterior_ball _ α γ z αinf hR hzR), hω⟩

/-- The exponent of the normalized insertion moment in the two sphere charts. -/
def continuityCoulombPower {N : ℕ} (c : ContinuityCoulombParameter N) : ℝ :=
  (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1

/-- A uniform higher moment preserves expectations when both the nonnegative
random base and the real power vary, including through power zero. -/
theorem continuity_integral_varying_power [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞} {p : ℕ → ℝ} {p₀ : ℝ} (hf : ∀ n, AEMeasurable (f n) P) (hg : AEMeasurable g P) (hfp : ∀ n, ∀ᵐ ω ∂P, f n ω ^ p n ≠ ⊤) (hgfin : ∀ᵐ ω ∂P, g ω ≠ ⊤) (hgpos : ∀ᵐ ω ∂P, g ω ≠ 0) (hconv : TendstoInMeasure P (fun n ω => (f n ω).toReal) atTop
       fun ω => (g ω).toReal ) (hp : Tendsto p atTop (𝓝 p₀)) (η : ℝ) (hη : 0 < η) (B : ℝ≥0∞) (hB : B < ⊤) (hbound : ∀ n, ∫⁻ ω, f n ω ^ ((1 + η) * p n) ∂P ≤ B) :
    Tendsto (fun n => (∫⁻ ω, f n ω ^ p n ∂P).toReal) atTop
      (𝓝 (∫⁻ ω, g ω ^ p₀ ∂P).toReal) := by
  obtain ⟨_hint, hlim⟩ := gmc_integral_limit_of_higher_moment (fun n => ((hf n).pow_const _).ennreal_toReal.aestronglyMeasurable) (show TendstoInMeasure P (fun n ω => (f n ω ^ p n).toReal) atTop  fun ω => (g ω ^ p₀).toReal  by
      rw [exists_seq_tendstoInMeasure_atTop_iff fun n => ((hf n).pow_const _).ennreal_toReal.aestronglyMeasurable]
      intro ns hns
      obtain ⟨ns', hns', hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun n => (hf n).ennreal_toReal.aestronglyMeasurable).mp hconv ns hns
      refine ⟨ns', hns', ?_⟩
      filter_upwards [hae, hgfin, hgpos] with ω hω hfin hpos
      simpa only [Function.comp_def, ← ENNReal.toReal_rpow] using  (Real.continuousAt_rpow _
                                                           (Or.inl (ENNReal.toReal_pos hpos hfin).ne')).tendsto.comp (hω.prodMk_nhds (hp.comp  (hns.comp hns').tendsto_atTop ))) (1 + η) (by linarith) hB (by
      intro n
      refine (le_of_eq (lintegral_congr_ae ?_)).trans (hbound n)
      filter_upwards [hfp n] with ω hω
      simp_all [← ENNReal.rpow_mul, mul_comm _])
  have hn n  :=
    (integral_toReal (by fun_prop)
      ((hfp n).mono fun _ h => h.lt_top)).symm
  have hg'  :=
    (integral_toReal (hg.pow_const p₀) ((show ∀ᵐ ω ∂P, g ω ^ p₀ ≠ ⊤ by
      filter_upwards [hgfin, hgpos] with ω hfin hpos
      exact ENNReal.rpow_ne_top_of_ne_zero hpos hfin).mono fun _ h => h.lt_top)).symm
  simp_all

include hX hXc hS

/-- The uniform higher cutoff moment passes to the actual singular masses.
Each parameter keeps its own Seiberg power; the bound is common over the compact set. -/
theorem continuity_coulomb_higher_moment (hM : ∀ γ ∈ Ioo (0 : ℝ) 2, IsGMCOf P X γ (M γ)) (hadm : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1 ∧
      continuityCoulombPower c < 4 / c.1 ^ 2 ∧
      (∀ k, continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.1 k)) ∧
      continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.2)) :
    ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ c ∈ S,
      ∫⁻ ω, (coulombMass c.1 (M c.1 ω) c.2.2.1 c.2.1 c.2.2.2) ^
        ((1 + η) * continuityCoulombPower c) ∂P ≤ B := by
  let partition := continuityChartPartition
  obtain ⟨hprob, η, hη, B, hB, hbound⟩ := (show (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun r : ℝ => ⨆ c ∈ S, P {ω | ε ≤ edist (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω).toReal (coulombMass c.1 (M c.1 ω) c.2.2.1 c.2.1 c.2.2.2).toReal}) atTop (𝓝 0)) ∧ (∃ η : ℝ, 0 < η ∧ ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ c ∈ S, ∀ r : ℝ, 0 ≤ r → ∫⁻ ω, ENNReal.rpow (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω) ((1 + η) * ((2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1)) ∂P ≤ B) by
      exact ⟨regularizedCoulombMass_tendstoInProbability_uniform partition hS hX hXc hM (fun c hc => ⟨(hadm c hc).1, (hadm c hc).2.1, (hadm c hc).2.2.1, (hadm c hc).2.2.2.1,
          (hadm c hc).2.2.2.2.1⟩),
        regularizedCoulombMass_higher_moment_uniform hX hXc partition hS hadm⟩)
  refine ⟨η, hη, B, hB, fun c hc => ?_⟩
  obtain ⟨hγ, hγ2, hz, hα, hinf, _⟩ := hadm c hc
  exact momentConv_lintegral_rpow_limit_le ((continuity_coulombMass_positive_finite_ae hX hγ hγ2 (hM c.1 ⟨hγ, hγ2⟩) hz hα hinf).mono fun _ h => h.2) (fun n => (show Measurable (fun ω => regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 n ω) by
      simpa only [Function.comp_def, regularizedCoulombMass_eq_lintegral _ hX _ _ _ hXc] using  (Measure.measurable_lintegral
                                                                                       (measurable_coulombCutoffWeight c.1 partition c.2.2.1 c.2.1 c.2.2.2 n)).comp
                                                                                         (regularizedGMC_measurable c.1 n hX hXc)).aemeasurable) (fun n => (by
      obtain ⟨L, _hL0, hL⟩ := continuityCutoffTests_uniform_bound partition n (S := {c}) isCompact_singleton
      have hb x : continuityCutoffTest partition n c x ≤ 2 * L :=
        (le_abs_self _).trans ((abs_add_le _ _).trans (by
          grind))
      filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc c.1 n] with ω hω
      let _  := hω
      rw [regularizedCoulombMass_eq_lintegral _ hX _ _ _ hXc]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 * L))
        (measure_ne_top (regularizedGMC P Xc c.1 n ω) Set.univ)) ?_
      exact (lintegral_mono fun x => by
              rw [coulombCutoffWeight_eq_ofReal_continuityCutoffTest]
              exact ENNReal.ofReal_le_ofReal (hb x)).trans_eq (lintegral_const _))) ((show TendstoInMeasure P
      (fun r ω => (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω).toReal)
      atTop _ by
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hprob ε hε)
        (fun _ => zero_le) fun r => le_iSup_of_le c (le_iSup_of_le hc le_rfl)).comp tendsto_natCast_atTop_atTop) fun n => hbound c hc n (Nat.cast_nonneg n)

/-- Full joint continuity of the actual normalized Coulomb moment on compact
strict parameter sets, uniformly dominated by the cutoff estimate
`DOZZ.equatorGFF_extendedSeiberg_cutoff_UI`. -/
theorem continuity_coulomb_moment_on_compact (hM : ∀ γ ∈ Ioo (0 : ℝ) 2, IsGMCOf P X γ (M γ)) (hadm : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1 ∧
      continuityCoulombPower c < 4 / c.1 ^ 2 ∧
      (∀ k, continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.1 k)) ∧
      continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.2)) :
    ContinuousOn (fun c => (∫⁻ ω,
      (coulombMass c.1 (M c.1 ω) c.2.2.1 c.2.1 c.2.2.2) ^ continuityCoulombPower c ∂P).toReal) S := by
  let _  := hX.1
  obtain ⟨η, hη, B, hB, hb⟩ := continuity_coulomb_higher_moment hX hXc hS hM hadm
  let G : S → Ω → ℝ≥0∞ := fun c ω => coulombMass c.val.1 (M c.val.1 ω)
    c.val.2.2.1 c.val.2.1 c.val.2.2.2
  let p : S → ℝ := fun c => continuityCoulombPower c.val
  have hm : ∀ c : S, AEMeasurable (G c) P := fun c =>
    gmc_coulombMass_aemeasurable hX (hadm c.val c.property).1 (hadm c.val c.property).2.1 (hM _ ⟨(hadm c.val c.property).1,
        (hadm c.val c.property).2.1⟩) _ _ _
  have hf : ∀ c : S, ∀ᵐ ω ∂P, 0 < G c ω ∧ G c ω ≠ ⊤ := fun c =>
    continuity_coulombMass_positive_finite_ae hX (hadm c.val c.property).1 (hadm c.val c.property).2.1 (hM _ ⟨(hadm c.val c.property).1,
        (hadm c.val c.property).2.1⟩) (hadm c.val c.property).2.2.1 (hadm c.val c.property).2.2.2.1 (hadm c.val c.property).2.2.2.2.1
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro cs c₀ hcs
  apply continuity_integral_varying_power (fun n => hm (cs n)) (hm c₀)
  · intro n
    filter_upwards [hf (cs n)] with ω hω
    exact ENNReal.rpow_ne_top_of_ne_zero hω.1.ne' hω.2
  · simp_all
  · exact (hf c₀).mono fun _ h => h.1.ne'
  · exact (show TendstoInMeasure P (fun c : S => fun ω => (coulombMass c.val.1 (M c.val.1 ω) c.val.2.2.1 c.val.2.1 c.val.2.2.2).toReal) (𝓝 c₀) (fun ω => (coulombMass c₀.val.1 (M c₀.val.1 ω) c₀.val.2.2.1 c₀.val.2.1 c₀.val.2.2.2).toReal) by
        let partition := continuityChartPartition
        let F : ℝ → S → Ω → ℝ := fun r c ω =>
          (regularizedCoulombMass P Xc c.val.1 partition c.val.2.2.1 c.val.2.1 c.val.2.2.2 r ω).toReal
        have hFm : ∀ r c, Measurable (F r c) := fun r c => by
          simp only [F, regularizedCoulombMass_real_eq_integral_test hX _ hXc]
          exact DOZZ.Assembly.regularizedGMC_integral_measurable hX hXc _ r (continuityCutoffTest_measurable partition r c.val)
        apply uniform_approximation_in_measure_continuous c₀ F
        · intro ε hε
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (regularizedCoulombMass_tendstoInProbability_uniform partition hS hX hXc hM (fun c hc => ⟨(hadm c hc).1, (hadm c hc).2.1, (hadm c hc).2.2.1, (hadm c hc).2.2.2.1, (hadm c hc).2.2.2.2.1⟩) _ (ENNReal.ofReal_pos.mpr hε))
            (fun _ => zero_le) fun r => iSup_le fun c => ?_
          refine le_iSup_of_le c.val (le_iSup_of_le c.property ?_)
          apply measure_mono
          intro ω hω
          change _ ≤ edist (F r c ω)
            _
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal hω
        · intro r hr
          exact DOZZ.Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _
            (fun c => (hFm r c).aestronglyMeasurable) (hFm r c₀).aestronglyMeasurable
            (show Tendsto (fun c : S => ∫⁻ ω, ENNReal.ofReal |(regularizedCoulombMass P Xc c.val.1 partition c.val.2.2.1 c.val.2.1 c.val.2.2.2 r ω).toReal - (regularizedCoulombMass P Xc c₀.val.1 partition c₀.val.2.2.1 c₀.val.2.1 c₀.val.2.2.2 r ω).toReal| ∂P) (𝓝 c₀) (𝓝 0) by
              obtain ⟨L, _hL0, hL⟩ := continuityCutoffTests_uniform_bound partition r hS
              simpa only [regularizedCoulombMass_real_eq_integral_test hX _ hXc] using (regularizedGMC_testFamily_L1_continuous hX hXc r (2 * L) c₀ hr (γ := fun c : S => c.val.1) (f := fun c : S => continuityCutoffTest partition r c.val) (continuous_fst.comp continuous_subtype_val) (fun c => continuityCutoffTest_measurable partition r c.val) (by
                                                                                       intro x
                                                                                       exact ((continuityFiniteCutoffTest_continuous partition r).comp
                                                                                         (continuous_subtype_val.prodMk continuous_const)).add
                                                                                         ((continuityInfinityCutoffTest_continuous partition r).comp
                                                                                           (continuous_subtype_val.prodMk continuous_const))) (by
                                                                                       intro c x
                                                                                       exact (abs_add_le _ _).trans (by grind))))).comp hcs
  · exact ((show Continuous p by
        unfold p continuityCoulombPower Q
        fun_prop (disch := grind)).tendsto c₀).comp hcs
  · exact hη
  · exact hB
  grind

end DOZZ.Proofs

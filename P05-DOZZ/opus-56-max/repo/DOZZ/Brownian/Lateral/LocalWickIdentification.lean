module

public import DOZZ.Brownian.Lateral.UniformWeightLimit
public import DOZZ.GMC.Construction.RootedContinuousCutoff
import DOZZ.Brownian.Lateral.CutoffLaw
import DOZZ.Brownian.LateralTranslation
import DOZZ.Brownian.Lateral.CircleProjection
import DOZZ.Brownian.Lateral.CircleRegularization
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.GMC.Assembly.AdmissibleGMC
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointSExp

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
  (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) {ρ : ℝ}
  (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) {γ : ℝ} (hρ : 0 < ρ) {r : ℝ}

include hX hm hρ in
/-- The actual finite circle Wick density is the product of the local lateral Wick
density and its exact finite radial reinsertion factor, at every valid chart point. -/
theorem originCircle_cutoff_wick_reinsertion_ae (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) {A : Ω → TwoSidedPath} (hA : A =ᵐ[P] originRadialPath Xc) {x : ℂ} (hx : x ∈ originLateralChart ρ) (hr : Real.exp (-r) ≤ ρ) :
    ∀ᵐ ω ∂P,
      normPlus x ^ (-4 : ℝ) * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P  fun ω' => Xc ω' x r ) =
      originLateralPlaneDensity x * originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x *
        Real.exp (γ * originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x -
          γ ^ 2 / 2 * gaussianVariance P
             fun ω' => originLateralCircleRegularization Xc ρ ω' (Real.exp (-r)) x ) := by
  have hxU : 2 * ρ < _ := hx
  have hCY := circleAverageL2_ae_eq (x, r) hc
  have hLY := clampedCircleLateralSample_ae_eq hX hc x hρ r hm
  filter_upwards [(show ∀ᵐ ω ∂P, Real.exp (γ * circleAverageL2 hc (x, r) ω - γ ^ 2 / 2 * gaussianVariance P (circleAverageL2 hc (x, r))) = Real.exp (γ * originCircleLateralL2 hc ρ x r ω - γ ^ 2 / 2 * gaussianVariance P (originCircleLateralL2 hc ρ x r)) * Real.exp (γ * originCircleRadialL2 hc ρ x r ω - γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r)) by
      filter_upwards [Lp.coeFn_sub _
        (originCircleRadialL2 hc ρ x r)] with ω hω
      have hsub : originCircleLateralL2 hc ρ x r ω =
          circleAverageL2 hc _ ω - originCircleRadialL2 hc ρ x r ω := hω
      rw [← Real.exp_add, hsub,
        show gaussianVariance P _ = gaussianVariance P (originCircleLateralL2 hc ρ x r) + gaussianVariance P (originCircleRadialL2 hc ρ x r) by
          have hx : ρ ≤ ‖x‖ - Real.exp _ := (by linarith)
          have h := originCircleLateralL2_covariance_expansion hX hc hρ x hρ x r r hx hx
          simp only [ProbabilityTheory.covariance,
            (fun p => circleAverageL2_integral_eq_zero p hX hc),
            originCircleLateralL2_integral_eq_zero hX hc x hρ r,
            originCircleRadialL2_integral_eq_zero hX hc x hρ r,
            sub_zero] at h
          unfold gaussianVariance gaussianCovariance
          grind]
      ring_nf),
    hCY, hLY,  originCircleRadialL2_ae_eq hX hc x hρ r hm , hA, originRadialPath_eval_ae hcont] with ω hw hC hL hR hAω hpath
  have hrad :  ∫ z, (A ω) (clampedLogRadius ρ z) ∂circleMeasure x r  =
      originCircleRadialL2 hc ρ x r ω := by
    grind
  rw [hC, hL, show gaussianVariance .. =
      gaussianVariance P  fun ω => Xc ω x r  by
      apply integral_congr_ae
      filter_upwards [hCY] with ω hω
      grind, show gaussianVariance P (originCircleLateralL2 hc ..) =
      gaussianVariance P  fun ω => originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x  by
      apply integral_congr_ae
      filter_upwards [hLY] with ω hω
      simp_all [originLateralCircleRegularization], ← show originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x =
      clampedCircleLateralSample .. by simp [originLateralCircleRegularization]] at hw
  rw [hw]
  have hd : normPlus x ^ (-4 : ℝ) * Real.exp (γ * (∫ z, (A ω) (clampedLogRadius ρ z) ∂circleMeasure x r) - γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r)) = originLateralPlaneDensity x * originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x := by
      rw [originRadialCutoffReinsertionWeight, clampedLogRadius_eq x (by linarith), abs_neg,
        ← show normPlus x ^ (-4 : ℝ) * Real.exp (2 * |Real.log ‖x‖|) = originLateralPlaneDensity x by
          have hx := (norm_pos_iff.mp (hρ.trans_le (by linarith)))
          rw [originLateralPlaneDensity, Real.rpow_def_of_pos (normPlus_pos x),
            Real.rpow_def_of_pos (norm_pos_iff.mpr hx), ← Real.exp_add,
            log_normPlus_eq_max_log hx]
          congr 1
          grind, mul_assoc, ← Real.exp_add]
      simp
  grind

/-- Write the admissible cutoff integral against planar volume with its reference
density. This identity is valid even when a particular signed section is not integrable. -/
theorem regularizedLogChaosTestMass_eq_density_integral (U : Set ℂ) {dens : ℂ → ℝ} (hm : Measurable dens) (hpos : ∀ x, 0 ≤ dens x) (Y : Ω → ℝ → ℂ → ℝ) (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ) :
    regularizedLogChaosTestMass P U dens Y γ r ω f =
      ∫ x in U, dens x * f x * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
        gaussianVariance P  fun ω' => Y ω' (Real.exp (-r)) x ) := by
  unfold regularizedLogChaosTestMass logRegularizationReference
  have hd : Measurable  fun x => ENNReal.ofReal _  := ENNReal.measurable_ofReal.comp hm
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (by simp)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (hpos x)]
  unfold gaussianVariance gaussianCovariance
  ring_nf

include hρ

/-- On a chart-supported measure, reinsertion followed by the exact radial
removal density recovers the original measure. -/
theorem originLateralReinsertedMeasure_removal (A : TwoSidedPath) {N : Measure ℂ} (hN : N (originLateralChart ρ)ᶜ = 0) :
    (N.withDensity  fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x) ).withDensity
      (lateralRadialWeight γ A) = N := by
  have hf : Measurable  fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x)  :=
    ENNReal.measurable_ofReal.comp
      ((continuous_originRadialReinsertionWeight γ hρ).comp
        (continuous_const.prodMk continuous_id)).measurable
  have hg : Measurable (lateralRadialWeight γ A) := by
    have harg : Measurable  fun x : ℂ => ((γ, A), x)  := measurable_const.prodMk measurable_id
    exact measurable_lateralRadialWeight.comp harg
  rw [← withDensity_mul N hf hg]
  have hchart : ∀ᵐ x ∂N, x ∈ originLateralChart ρ := by
    assumption
  have heq : (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ A x) *
      lateralRadialWeight γ A x) =ᵐ[N] (1 : ℂ → ℝ≥0∞) := by
    filter_upwards [hchart] with x hx
    show ENNReal.ofReal _ * ENNReal.ofReal _ = 1
    rw [ite_eq_right (by
        have h : 2 * ρ < _ := hx
        grind), originRadialReinsertionWeight_chart_eq γ hρ A hx,
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    simp
  change N.withDensity (fun x => _ *
    _) = N
  simp [withDensity_congr_ae heq]

include hX hm hc

/-- The independent local chaos is the actual radial-removed plane GMC on its chart,
with all measures identified on one common probability-one event. -/
theorem exists_originLateralChartGMC_radial_removed_identity (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) :
    ∃ N ,
      IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
        (originLateralCircleRegularization Xc ρ) γ N ∧
      IndepFun (originRadialPath Xc) N P ∧
      ∀ᵐ ω ∂P, N ω = ((M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))).restrict
        (originLateralChart ρ) := by
  obtain ⟨N, hN, hi, heq⟩ := (show ∃ N , IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ N ∧ IndepFun (originRadialPath Xc) N P ∧ ∀ᵐ ω ∂P, (N ω).withDensity (fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ (originRadialPath Xc ω) x)) = (M ω).restrict (originLateralChart ρ) by
      obtain ⟨N, hN, hi, htest⟩ := (show ∃ N , IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ N ∧ IndepFun (originRadialPath Xc) N P ∧ ∀ (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ)), tsupport (f : ℂ → ℝ) ⊆ originLateralChart ρ → (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] fun ω => ∫ x, originRadialWeightedTest ρ γ hρ (originRadialPath Xc ω) f hfc x ∂N ω by
          obtain ⟨N, hN, hi, hw⟩ := exists_originLateralChartGMC_cutoff_weighted_limit hX hc γ hρ hm hcont hγ hγ2
          obtain ⟨Mc, hMc, _, hMcEq⟩ := isGMCOf_restrict_admissible_version hX hc hγ hγ2 hM (isOpen_originLateralChart ρ)
          have hA := originRadialPath_aemeasurable hc hcont
          let A := hA.mk (originRadialPath Xc)
          refine ⟨N, hN, hi, ?_⟩
          intro f hfc hfU
          filter_upwards [ tendstoInMeasure_ae_unique (hMc.2.2.2 f hfc hfU) (TendstoInMeasure.congr' (by
              filter_upwards [eventually_ge_atTop (-Real.log ρ)] with r hr
              filter_upwards [ (show (fun ω => regularizedLogChaosTestMass P (originLateralChart ρ) (fun x => normPlus x ^ (-4 : ℝ)) (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ r ω f) =ᵐ[P] fun ω => regularizedLogChaosTestMass P (originLateralChart ρ) originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ r ω (originRadialCutoffWeightedTest P X Xc hX hc ρ γ r hρ (A ω) f hfc) by
                  let U := originLateralChart ρ
                  have hpC x : 0 ≤ normPlus x ^ (-4 : ℝ) := Real.rpow_nonneg
                    (le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) _
                  have hpL x : 0 ≤ originLateralPlaneDensity x := Real.rpow_nonneg (norm_nonneg _) _
                  filter_upwards [(show ∀ᵐ ω ∂P, (∫ x in originLateralChart ρ, f x * (normPlus x ^ (-4 : ℝ) * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * gaussianVariance P fun ω' => Xc ω' x r))) = ∫ x in originLateralChart ρ, f x * (originLateralPlaneDensity x * originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x * Real.exp (γ * originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x - γ ^ 2 / 2 * gaussianVariance P fun ω' => originLateralCircleRegularization Xc ρ ω' (Real.exp (-r)) x)) by
                      let _ := hX.1
                      let C : Ω → ℂ → ℝ := fun ω x => normPlus x ^ (-4 : ℝ) * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
                        gaussianVariance P fun ω' => Xc ω' x r)
                      let L : Ω → ℂ → ℝ := fun ω x => originLateralPlaneDensity x *
                        originRadialCutoffReinsertionWeight hc ρ γ r (A ω) x *
                          Real.exp (γ * originLateralCircleRegularization Xc ρ ω (Real.exp (-r)) x - γ ^ 2 / 2 *
                            gaussianVariance P fun ω' => originLateralCircleRegularization Xc ρ ω' (Real.exp (-r)) x)
                      have hY := originLateralCircleRegularization_admissible hX ρ hc hm hρ
                      have hmL : Measurable  fun p : Ω × ℂ => L p.1 p.2  :=
                        (((show Measurable originLateralPlaneDensity by fun_prop [originLateralPlaneDensity]).comp measurable_snd).mul (by
                          change Measurable ((fun p : TwoSidedPath ×  ℂ × ℝ  =>
                            originRadialCutoffReinsertionWeight hc ρ γ p.2.2 p.1 p.2.1) ∘ fun p : Ω × ℂ => (A p.1, (p.2, r)))
                          exact (continuous_originRadialCutoffReinsertionWeight_joint hX hc γ hρ).measurable.comp (by fun_prop))).mul
                          (((hY.measurableAtScale _).const_mul γ).sub
                            (((admissibleLogRegularization_variance_measurable P hY _).comp measurable_snd).const_mul _)).exp
                      have heq : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict (originLateralChart ρ), C ω x = L ω x := by
                        have hset  :=
                          measurableSet_eq_fun (((show Measurable  fun x : ℂ => normPlus x ^ (-4 : ℝ)  by fun_prop [normPlus]).comp measurable_snd).mul (((hc.1 r).const_mul γ).sub
                                                  (((show Measurable  fun x : ℂ => gaussianVariance P fun ω => Xc ω x r  by
                                                  unfold gaussianVariance gaussianCovariance
                                                  exact ((hc.1 r).comp measurable_swap).mul (by fun_prop)
                                                    |>.stronglyMeasurable.integral_prod_right.measurable).comp measurable_snd).const_mul (γ ^ 2 / 2))).exp) hmL
                        apply (Measure.ae_ae_comm  
                           hset).2
                        filter_upwards [ae_restrict_mem (isOpen_originLateralChart ρ).measurableSet] with x hx
                        exact originCircle_cutoff_wick_reinsertion_ae P hX hc hm hρ hcont hA.ae_eq_mk.symm hx ((Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hρ))
                      filter_upwards [heq] with ω hω
                      apply integral_congr_ae
                      filter_upwards [hω] with x hx
                      grind)] with ω hω
                  exact Eq.trans (by
                          rw [regularizedLogChaosTestMass_eq_density_integral P U (by fun_prop [normPlus]) hpC]
                          simp only [show Real.log (1 / Real.exp (-r)) = r by simp]
                          apply integral_congr_ae
                          filter_upwards [] with x
                          ring) (hω.trans (by
                rw [regularizedLogChaosTestMass_eq_density_integral P U (by fun_prop [originLateralPlaneDensity]) hpL]
                apply integral_congr_ae
                filter_upwards [] with x
                change _ = originLateralPlaneDensity x *
                (f x * originRadialCutoffReinsertionWeight hc ρ γ r _ x) * _
                ring))) , hA.ae_eq_mk.symm] with ω hω hAω
              grind) EventuallyEq.rfl (hw f hfc hfU)) , hMcEq] with ω hω hMω
          rw [← hMω] at hω
          rw [← integral_restrict_eq_integral_of_zero_on_compl _ (isOpen_originLateralChart ρ).measurableSet (boundedContinuousFunction_eq_zero_off_tsupport_subset hfU)]
          assumption)
      obtain ⟨K, hKc, hKU, _, _, hKcofinal, f, hf, hdense⟩ :=
        exists_countable_dense_admissible_tests (isOpen_originLateralChart ρ)
      let Mr (ω : Ω) := (M ω).restrict (originLateralChart ρ)
      have hEach nm : (fun ω => ∫ x, f nm x ∂(fun ω => (N ω).withDensity
                      fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ (originRadialPath Xc ω) x)) ω) =ᵐ[P] fun ω => ∫ x, f nm x ∂Mr ω := by
        filter_upwards [htest (f nm) (hf nm.1 nm.2).1 (hf nm.1 nm.2).2.2] with ω hω
        rw [show (∫ x, (f nm) x ∂((N ω) : Measure ℂ).withDensity fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ ((originRadialPath Xc ω) : TwoSidedPath) x)) = ∫ x, originRadialWeightedTest ρ γ hρ ((originRadialPath Xc ω) : TwoSidedPath) (f nm) (hf nm.1 nm.2).1 x ∂((N ω) : Measure ℂ) by
            have hm : Measurable  fun x => ENNReal.ofReal (originRadialReinsertionWeight ρ γ ((originRadialPath Xc ω) : TwoSidedPath) x)  :=
              ENNReal.measurable_ofReal.comp
                ((continuous_originRadialReinsertionWeight γ hρ).comp
                  (continuous_const.prodMk continuous_id)).measurable
            rw [integral_withDensity_eq_integral_toReal_smul hm (by simp)]
            apply integral_congr_ae
            filter_upwards [] with x
            rw [ENNReal.toReal_ofReal (show 0 < originRadialReinsertionWeight ρ γ ((originRadialPath Xc ω) : TwoSidedPath) x from Real.exp_pos _).le, smul_eq_mul,
              originRadialWeightedTest_apply]
            ring, integral_restrict_eq_integral_of_zero_on_compl _ (isOpen_originLateralChart ρ).measurableSet (boundedContinuousFunction_eq_zero_off_tsupport_subset (hf nm.1 nm.2).2.2)]
        grind
      refine ⟨N, hN, hi, ?_⟩
      filter_upwards [ae_all_iff.mpr hEach] with ω hω
      have hMfin := hM.1 ω
      exact admissible_countable_tests_determine_chart_measures (isOpen_originLateralChart ρ) (withDensity_absolutelyContinuous (N ω) _ (hN.2.1 ω)) (by
          simp [Measure.restrict_apply (isOpen_originLateralChart ρ).measurableSet.compl]) (fun L hL hLU => (by
          obtain ⟨C, hC⟩ := hL.bddAbove_image ((continuous_originRadialReinsertionWeight γ hρ).comp (continuous_const.prodMk continuous_id)).continuousOn
          rw [withDensity_apply _ hL.measurableSet]
          exact (show  ∫⁻ x in L, ENNReal.ofReal _ ∂(N ω)  ≤
              ENNReal.ofReal C * (N ω) L by
              calc _ ≤ ∫⁻ _ in L, ENNReal.ofReal C ∂((N ω) : Measure ℂ) := by
                     apply lintegral_mono_ae
                     filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
                     exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hx))
                _ = _ := by simp).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hN.2.2.1 ω L hL hLU)))) (fun L hL _ => by
          norm_num) hKc hKU hKcofinal f (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩) (fun n g hg hgs => hdense n g hg hgs) fun n m => hω _)
  refine ⟨N, hN, hi, ?_⟩
  filter_upwards [heq] with ω hω
  have hcancel := originLateralReinsertedMeasure_removal (γ := γ) hρ (originRadialPath Xc ω) (hN.2.1 ω)
  rw [hω, ← restrict_withDensity (isOpen_originLateralChart ρ).measurableSet] at hcancel
  grind

end DOZZ.Proofs

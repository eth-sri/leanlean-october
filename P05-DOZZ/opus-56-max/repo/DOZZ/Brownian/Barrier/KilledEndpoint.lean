module

public import DOZZ.Brownian.ConditionedFDDUniqueness
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import DOZZ.Statements.FourPoint.FourPointT
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DOZZ.Proofs

/-- The scalar Gaussian likelihood used in the finite-horizon Brownian tilt. -/
def brownianGaussianLikelihood (a : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a*x-a^2*(v : ℝ)/2))

variable {Ω : Type*} {P : Measure BrownianPath} {p : BrownianPath} (a β c : ℝ) {ν : ℝ} (T v : ℝ≥0)
  (hβ : 0 < β) (hp0 : p 0 < c) (x : ℝ) {S : Set ℝ} (hT : T ≠ 0) {F : ℝ → ℝ} (hx : 0 < x)
  (hS : MeasurableSet S) (hν : 0 < ν) (hh : ∃ u : ℝ≥0, c ≤ p u) (y : ℝ) (hF : Measurable F)

/-- The scalar likelihood is measurable. -/
theorem measurable_brownianGaussianLikelihood :
    Measurable (brownianGaussianLikelihood a v) := by
  unfold brownianGaussianLikelihood
  fun_prop

/-- The actual scalar Gaussian measure tilted by its likelihood has the shifted Gaussian law. -/
theorem gaussianReal_withDensity_brownianGaussianLikelihood (hv : v ≠ 0) :
    (gaussianReal 0 v).withDensity (brownianGaussianLikelihood a v) = gaussianReal (a*v) v := by
  rw [gaussianReal_of_var_ne_zero 0 hv,gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul volume (by fun_prop) (measurable_brownianGaussianLikelihood ..)]
  congr 1
  funext x
  show gaussianPDF ..*brownianGaussianLikelihood .. = gaussianPDF ..
  have hvR : (v : ℝ) ≠ 0 := by positivity
  rw [gaussianPDF,gaussianPDF,brownianGaussianLikelihood,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  simp only [gaussianPDFReal,sub_zero]
  rw [mul_assoc,← Real.exp_add,show - x^2 /(2*(v : ℝ))+(a*x-a^2*(v : ℝ)/2) =
      -(x-a*(v : ℝ))^2/(2*(v : ℝ)) by grind]

/-- Pushing forward a likelihood depending on the pushed variable gives its actual tilted marginal. -/
theorem brownian_map_withDensity_comp {E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) {X : Ω → E} (hX : Measurable X) {w : E → ℝ≥0∞} (hw : Measurable w) :
    (P.withDensity  fun ω => w (X ω) ).map X = (P.map X).withDensity w := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hX hS,withDensity_apply _ (hS.preimage hX),withDensity_apply _ hS]
  exact (setLIntegral_map hS hw hX).symm

/-- Brownian bridge centered at the chosen terminal time, held constant beyond that time. -/
def brownianBridgePath (T : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p (min t T)-((min t T : ℝ≥0) : ℝ)/(T : ℝ)*p T,by fun_prop⟩

/-- At a fixed terminal time the literal bridge is continuous as a function of the input path. -/
theorem continuous_brownianBridgePath : Continuous (brownianBridgePath T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : BrownianPath × _ => _-
   _*z.1 T
  fun_prop

/-- Independence holds for the actual continuous bridge path, rather than only its finite projections. -/
theorem brownianBridgePath_indep_terminal (hB : IsPreBrownianReal (fun t p => p t) P) :
    IndepFun (brownianBridgePath T) (fun p => p T) P := by
  change Indep (MeasurableSpace.comap _ (inferInstance : MeasurableSpace BrownianPath))
    (MeasurableSpace.comap _ inferInstance) P
  rw [brownianPath_measurableSpace_eq_comap,MeasurableSpace.comap_comp]
  exact (IsGaussianProcess.indepFun_of_covariance_eq_zero (by
      classical
      apply hB.isGaussianProcess.of_isGaussianProcess
      rintro (t | ⟨⟩)
      · exact ⟨{min t T,T},
          { toFun x := x ⟨min t T,by simp⟩-((min t T : ℝ≥0) : ℝ)/(T : ℝ)*x ⟨T,by simp⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring },by simp [brownianBridgePath]⟩
      · exact ⟨{T},
          { toFun x := x ⟨T,by simp⟩
            map_add' x y := by simp
            map_smul' c x := by simp },by simp⟩)
(fun t => ((ContinuousMap.measurable_eval t).comp (continuous_brownianBridgePath T).measurable).aemeasurable)
(fun _ => (ContinuousMap.measurable_eval T).aemeasurable)
fun t _ =>  by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      change cov[fun p => _-_,_; P] = 0
      rw [covariance_fun_sub_left
        (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        ((hB.isGaussianProcess.hasGaussianLaw_eval T).memLp_two.const_mul _)
        (hB.isGaussianProcess.hasGaussianLaw_eval T).memLp_two,
        covariance_const_mul_left,hB.covariance_eval,hB.covariance_eval,min_self,
        min_eq_left (by simp)]
      by_cases hT : T = 0
      · simp_all
      simp_all ).comp measurable_id (measurable_pi_apply ())

/-- The actual finite-horizon Brownian exponential tilt on continuous paths. -/
def brownianFiniteTilt (P : Measure BrownianPath)
    (a : ℝ) (T : ℝ≥0) : Measure BrownianPath :=
  P.withDensity (fun p => brownianGaussianLikelihood a T (p T))

/-- Reconstruct a stopped path from its bridge and terminal value. -/
def brownianBridgeReconstruct (T : ℝ≥0) (z : BrownianPath × ℝ) : BrownianPath :=
  ⟨fun t => z.1 t+((min t T : ℝ≥0) : ℝ)/(T : ℝ)*z.2,by fun_prop⟩

/-- Reconstruction is continuous on the literal continuous-path and endpoint carriers. -/
theorem continuous_brownianBridgeReconstruct : Continuous (brownianBridgeReconstruct T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (BrownianPath × ℝ) × _ => _+
   _*z.1.2
  fun_prop

/-- The bridge plus its original terminal value reconstructs the literal stopped path. -/
theorem brownianBridgeReconstruct_original :
    brownianBridgeReconstruct T (brownianBridgePath T p,p T) = stopBrownianPath p T := by
  apply ContinuousMap.ext
  intro t
  change  _-_ +
    _*p T = p _
  ring

include hT

/-- The finite-horizon Gaussian change of drift on the actual stopped continuous-path carrier. -/
theorem brownianFiniteTilt_stoppedPath_map (hB : IsPreBrownianReal (fun t p => p t) P) :
    (brownianFiniteTilt P a T).map (fun p => stopBrownianPath p T) =
      P.map (fun p => stopBrownianPath (driftedBrownianPath a p) T) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmH := (continuous_brownianBridgePath T).measurable
  have hmY : Measurable (fun p : BrownianPath => p T) := ContinuousMap.measurable_eval T
  have hshift := (show IndepFun _ _ P by
      exact (brownianBridgePath_indep_terminal  T hB).comp measurable_id (measurable_id.add_const (a*T))).map_prod_eq_prod_map_map hmH.aemeasurable (hmY.add_const _).aemeasurable
  rw [(gaussianReal_add_const (hB.hasLaw_eval T) _).map_eq,zero_add] at hshift
  have hout := congrArg (fun μ  => μ.map (brownianBridgeReconstruct T)) ((show (brownianFiniteTilt P a T).map (fun p => (brownianBridgePath T p,p T)) = (P.map _).prod _ by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      have he := brownian_map_withDensity_comp  (w := fun z => brownianGaussianLikelihood a T z.2) P ((continuous_brownianBridgePath T).measurable.prodMk (ContinuousMap.measurable_eval T)) ((measurable_brownianGaussianLikelihood ..).comp measurable_snd)
      rw [(brownianBridgePath_indep_terminal (P := P) T hB).map_prod_eq_prod_map_map
    (by fun_prop)
    (ContinuousMap.measurable_eval T).aemeasurable,← prod_withDensity_right (measurable_brownianGaussianLikelihood a T),
        (hB.hasLaw_eval T).map_eq,gaussianReal_withDensity_brownianGaussianLikelihood a T hT] at he
      assumption).trans hshift.symm)
  rw [Measure.map_map (continuous_brownianBridgeReconstruct T).measurable (hmH.prodMk hmY),
    Measure.map_map (continuous_brownianBridgeReconstruct T).measurable (hmH.prodMk (hmY.add_const _))] at hout
  simpa only [Function.comp_def,brownianBridgeReconstruct_original,
    show ∀ (p : BrownianPath), brownianBridgeReconstruct T (brownianBridgePath T p,p T+a*(T : ℝ)) = stopBrownianPath (driftedBrownianPath a p) T by
      intro p
      apply ContinuousMap.ext
      intro t
      change  _-_ +
        _*(_+_) = _+a*_
      have hTR : (T : ℝ) ≠ 0 := by positivity
      grind] using hout

/-- Nonnegative stopped-path tests satisfy the finite-horizon Gaussian likelihood identity. -/
theorem brownianFiniteTilt_stoppedPath_lintegral (hB : IsPreBrownianReal (fun t p => p t) P) {F : BrownianPath → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (stopBrownianPath (driftedBrownianPath a p) T) ∂P) =
      ∫⁻ p, brownianGaussianLikelihood a T (p T)*F (stopBrownianPath p T) ∂P := by
  have hmStop : Measurable  fun p : BrownianPath => stopBrownianPath p T  :=
    continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  have hmDrift : Measurable  fun p : BrownianPath => stopBrownianPath (driftedBrownianPath a p) T  :=
    hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ q, F q ∂(brownianFiniteTilt P a T).map  fun p => stopBrownianPath p T  := (lintegral_map hF hmDrift).symm.trans (by grind [brownianFiniteTilt_stoppedPath_map])
    _ = _ := (lintegral_map hF hmStop).trans (lintegral_withDensity_eq_lintegral_mul P
 ((measurable_brownianGaussianLikelihood a T).comp (ContinuousMap.measurable_eval T))
 (hF.comp hmStop))

omit hT

/-- Stopping at the terminal horizon leaves the barrier event unchanged. -/
theorem stopBrownianPath_barrier_iff :
    (∀ u , u ≤ T → stopBrownianPath p T u ≤ β) ↔
      ∀ u , u ≤ T → p u ≤ β := by
  grind [stopBrownianPath, ContinuousMap.coe_mk]

/-- A stopped-path test is measurable as a function of its original continuous path. -/
theorem measurable_stopBrownianPath_fixed : Measurable  fun p  => stopBrownianPath p T  :=
  continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)

/-- The finite-horizon likelihood identity for arbitrary nonnegative stopped-path tests, including time zero. -/
theorem brownianFiniteTilt_stoppedPath_lintegral_all (hB : IsPreBrownianReal (fun t p => p t) P) {F : BrownianPath → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (stopBrownianPath (driftedBrownianPath a p) T) ∂P) =
      ∫⁻ p, brownianGaussianLikelihood a T (p T)*F (stopBrownianPath p T) ∂P := by
  have hmStop := measurable_stopBrownianPath_fixed T
  have hmDrift : Measurable  fun p : BrownianPath => stopBrownianPath (driftedBrownianPath a p) T  :=
    hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ q, F q ∂(brownianFiniteTilt P a T).map  fun p => stopBrownianPath p T  := (lintegral_map hF hmDrift).symm.trans (by rw [show (brownianFiniteTilt P a T).map (fun p => stopBrownianPath p T) = P.map  fun p => stopBrownianPath (driftedBrownianPath a p) T  by
                                                                                                                                   by_cases hT : T = 0
                                                                                                                                   · rw [hT,show brownianFiniteTilt .. = P by
                                                                                                                                         have he : (fun p  => brownianGaussianLikelihood a 0 (p 0)) =ᵐ[P] 1 := by
                                                                                                                                           filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
                                                                                                                                           simp [brownianGaussianLikelihood, hp]
                                                                                                                                         simp [brownianFiniteTilt, withDensity_congr_ae he]]
                                                                                                                                     congr 1
                                                                                                                                     funext p
                                                                                                                                     apply ContinuousMap.ext
                                                                                                                                     intro t
                                                                                                                                     change p _ = _+_
                                                                                                                                     simp
                                                                                                                                   grind [brownianFiniteTilt_stoppedPath_map]])
    _ = _ := (lintegral_map hF hmStop).trans (lintegral_withDensity_eq_lintegral_mul P
 ((measurable_brownianGaussianLikelihood a T).comp (ContinuousMap.measurable_eval T))
 (hF.comp hmStop))

include hT hβ hF in
/-- Weighted survival is the lower Gaussian endpoint integral minus its reflected upper tail. -/
theorem brownianPath_barrier_endpoint_integral (hB : IsBrownianReal (fun t p => p t) P) (hInt : Integrable (fun p => F (p T)) P) :
    (∫ p in {p  | ∀ u , u ≤ T → p u ≤ β}, F (p T) ∂P) =
      (∫ p in {p | p T < β}, F (p T) ∂P) - ∫ p in {p | β < p T}, F (2*β-p T) ∂P := by
  rw [setIntegral_congr_set (show {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} =ᵐ[P] {p | p T < β} \ {p | cappedBrownianFirstPassage β T p < T} by
      have hn : ∀ᵐ p ∂P,  ⨆ u : Iic T, p u  ≠ β := by
        rw [ae_iff]
        simpa using brownianPath_runningMaximum_atom_zero T hβ hT hB
      filter_upwards [hn,brownianPath_crossing_ae_firstHit β T hβ hT hB] with p hp hc
      apply propext
      constructor
      · intro h
        have hmax  :=
          lt_of_le_of_ne ((brownianPath_barrier_iff_runningMaximum ..).mp h) hp
        refine ⟨(le_ciSup (brownianPath_Iic_bddAbove ..) ⟨T,le_rfl⟩).trans_lt hmax,?_⟩
        intro hh
        obtain ⟨u,hu,hβu⟩ := (Iff.of_eq hc).mpr hh
        exact (hβu.trans (le_ciSup (brownianPath_Iic_bddAbove ..) ⟨u,hu⟩)).not_gt hmax
      grind), show {p  | p T < β} \ {p | cappedBrownianFirstPassage β T p < T} =
      {p | p T < β} \ ({p | cappedBrownianFirstPassage β T p < T} ∩ {p | p T < β}) by simp,setIntegral_sdiff ((measurableSet_lt (measurable_finite_brownian_stoppingTime (cappedBrownianFirstPassage_isStoppingTime β T)) (by fun_prop)).inter (measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const))
    hInt.integrableOn inter_subset_right,
    show  ∫ p in {p | cappedBrownianFirstPassage β T p < T} ∩ {p | p T < β}, F (p T) ∂P  = ∫ p in {p | β < p T}, F (2*β-p T) ∂P by
      have hs :  ∫ p in {p | cappedBrownianFirstPassage β T p < T}, ((Iio β).indicator F) (p T) ∂P  = ∫ p in {p | cappedBrownianFirstPassage β T p < T}, ((Iio β).indicator F) (2*β-p T) ∂P := by
          let τ := cappedBrownianFirstPassage β T
          have hτ := cappedBrownianFirstPassage_isStoppingTime β T
          have hmτ := measurable_finite_brownian_stoppingTime hτ
          have hmV : Measurable  fun p => brownianShiftPath (τ p) p  :=
            continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
          let H  := {p | τ p < T}
          have hH : MeasurableSet H := measurableSet_lt hmτ measurable_const
          let S : Set (ℝ≥0 × BrownianPath) := {z | z.1 < T}
          let G  := S.indicator fun z => ((Iio β).indicator F) (β+z.2 (T-z.1))
          have hmG : Measurable G :=
            ((hF.indicator measurableSet_Iio).comp (by fun_prop)).indicator (by measurability)
          have hlaw := brownianPath_bounded_restart_joint_neg T hB hτ (cappedBrownianFirstPassage_le β T) (measurable_finite_stoppingTime_stopped hτ)
          rw [← integral_indicator hH,← integral_indicator hH]
          exact (integral_congr_ae (by
              filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
              by_cases hτT : τ p < T
              · simp only [G,S,H,Set.indicator_apply,mem_ofPred_eq,ite_eq_left hτT]
                change ((Iio β).indicator F) (β+(_-_)) = ((Iio β).indicator F) _
                rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),cappedBrownianFirstPassage_value p β T (by linarith) hτT]
                simp
              simp [G, S, H, Set.indicator_apply, ite_eq_right hτT])).symm.trans ((show  ∫ p, G (τ p,brownianShiftPath (τ p) p) ∂P  =
              ∫ p, G (τ p,-brownianShiftPath (τ p) p) ∂P by
              exact ((integral_map (by fun_prop) hmG.aestronglyMeasurable).symm.trans (by grind)).trans (integral_map
             (by fun_prop)
             hmG.aestronglyMeasurable)).trans (integral_congr_ae (by
              filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
              by_cases hτT : τ p < T
              · simp only [G,S,H,Set.indicator_apply,mem_ofPred_eq,ite_eq_left hτT]
                change ((Iio β).indicator F) (β+-(_-_)) = ((Iio β).indicator F) _
                rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),cappedBrownianFirstPassage_value p β T (by linarith) hτT]
                ring_nf
              simp [G, S, H, Set.indicator_apply, ite_eq_right hτT])))
      rw [show (fun p  => (Iio β).indicator F _) = ({p | p T < β}).indicator _ by rfl, show (fun p  => (Iio β).indicator F _) =
          ({p | β < p T}).indicator  fun p => F (2*β-p T)  by
          funext p
          grind [Set.indicator_apply], setIntegral_indicator (measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const), setIntegral_indicator (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))] at hs
      exact hs.trans (setIntegral_congr_set (by
          filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
          apply propext
          grind [cappedBrownianFirstPassage_lt_of_terminal]))]

include hF hS

/-- A continuous Brownian terminal test over an endpoint set is its Gaussian set integral. -/
theorem brownianPath_endpoint_setIntegral (hB : IsPreBrownianReal (fun t p => p t) P) :
    (∫ p in {p | p T ∈ S}, F (p T) ∂P) = ∫ x in S, F x ∂gaussianReal 0 T := by
  rw [← (hB.hasLaw_eval T).map_eq]
  exact (setIntegral_map hS hF.aestronglyMeasurable (ContinuousMap.measurable_eval T).aemeasurable).symm

omit hF

include hT

/-- Real Gaussian set integrals use the literal scalar density. -/
theorem gaussianReal_setIntegral_pdf :
     ∫ x in S, F x ∂gaussianReal 0 T  = ∫ x in S, gaussianPDFReal 0 T x * F x := by
  rw [gaussianReal_of_var_ne_zero 0 hT,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (ae_of_all _ fun x => gaussianPDF_lt_top   ) F hS]
  simp

omit hS

/-- Gaussian integrability is precisely integrability against its scalar density. -/
theorem gaussianReal_integrable_pdf (hF : Integrable F (gaussianReal 0 T)) : Integrable  fun x => gaussianPDFReal 0 T x*F x  := by
  rw [gaussianReal_of_var_ne_zero 0 hT] at hF
  have hi := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun x => gaussianPDF_lt_top   )).mp hF
  measurability

omit hT

/-- Reflection around a real level exchanges the two open endpoint half lines. -/
theorem integral_reflection_Ioi :
     ∫ x in Ioi β, F (2*β-x)  = ∫ x in Iio β, F x := by
  simpa only [show (fun x  => 2*β-x) ⁻¹' Iio β = Ioi β by grind] using (volume.measurePreserving_sub_left (2*β)).setIntegral_preimage_emb
    (Homeomorph.subLeft (2*β)).measurableEmbedding F (Iio β)

/-- Reflection also transports integrability on either endpoint half line. -/
theorem integrableOn_reflection_Ioi_iff :
    IntegrableOn (fun x => F (2*β-x)) (Ioi β) ↔ IntegrableOn F (Iio β) := by
  simpa only [show (fun x : ℝ => 2*β-x) ⁻¹' Iio β = Ioi β by grind,Function.comp_def] using
    (volume.measurePreserving_sub_left (2*β)).integrableOn_comp_preimage
      (Homeomorph.subLeft (2*β)).measurableEmbedding (f := F) (s := Iio β)

/-- The terminal likelihood is integrable under any scalar Gaussian law. -/
theorem integrable_real_brownianGaussianLikelihood :
    Integrable (fun x => Real.exp (a*x-a^2*T/2)) (gaussianReal 0 T) := by
  rw [show (fun x  => Real.exp _) =
      fun x => Real.exp _*Real.exp _ by
      funext x
      rw [← Real.exp_add]
      rfl]
  exact (integrable_exp_mul_gaussianReal a).mul_const _

include hT hS

/-- A scalar terminal likelihood converts Gaussian set integrals to drifted Gaussian mass. -/
theorem gaussianReal_likelihood_setIntegral :
     ∫ x in S, Real.exp (a*x-a^2*T/2) ∂gaussianReal 0 T  =
      (gaussianReal (a*T) T).real S := by
  rw [Measure.real,show gaussianReal (a*T) T S =
      ENNReal.ofReal (∫ x in S, Real.exp (a*x-a^2*T/2) ∂gaussianReal 0 T) by
      rw [← gaussianReal_withDensity_brownianGaussianLikelihood a T hT,
        withDensity_apply _ hS]
      exact (ofReal_integral_eq_lintegral_ofReal
        (integrable_real_brownianGaussianLikelihood a T).integrableOn
        (ae_of_all _ fun x => (Real.exp_pos _).le)).symm,ENNReal.toReal_ofReal (by positivity)]

/-- A reflected endpoint likelihood carries the exponential height factor and the opposite drift. -/
theorem gaussianReal_reflected_likelihood_setIntegral :
     ∫ x in S, Real.exp (a*(2*β-x)-a^2*T/2) ∂gaussianReal 0 T  =
      Real.exp (2*a*β)*(gaussianReal ( -a *T) T).real S := by
  rw [show (fun x  => Real.exp (a*(2*β-x)-a^2*T/2)) =
      fun x => Real.exp (2*a*β)*Real.exp ( -a *x-(-a)^2*T/2) by
      funext x
      rw [← Real.exp_add]
      ring_nf,integral_const_mul,gaussianReal_likelihood_setIntegral (-a) T hT hS]

omit hS

include hβ

/-- The exact real probability of a finite-horizon drifted maximum exceeding a positive level. -/
theorem brownianPath_drift_finiteMaximum_real (hB : IsBrownianReal (fun t p => p t) P) :
    P.real {p | ∃ u ≤ T, β < p u+a*u} =
      1-(gaussianReal (a*T) T).real (Iio β) +
        Real.exp (2*a*β)*(gaussianReal ((-a)*T) T).real (Ioi β) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u+a*(u : ℝ) ≤ β}
  have hA : MeasurableSet A := ((brownianRawFiltration ..).le T _
    (measurableSet_brownianPath_barrier ..)).preimage (continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_id))
  rw [show {p  | ∃ u ≤ T, β < p u+a*u} = Aᶜ by
      ext p
      grind,measureReal_compl hA,probReal_univ]
  have he : P {p | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β} = ENNReal.ofReal ((∫ x in Iio β, Real.exp (a*x-a^2*T/2) ∂gaussianReal 0 T) - ∫ x in Ioi β, Real.exp (a*(2*β-x)-a^2*T/2) ∂gaussianReal 0 T) := by
      let F (x : ℝ) := Real.exp (a*x-a^2*T/2)
      have hiP : Integrable (fun p => F (p T)) P := by
        simpa only [Function.comp_def] using (hB.hasLaw_eval T).integrable_comp
          (integrable_real_brownianGaussianLikelihood ..)
      rw [show P _ = ∫⁻ p in {p  | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, brownianGaussianLikelihood .. ∂P by
          rw [← show (brownianFiniteTilt P a T) {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} = P _ by
              let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}
              have hA : MeasurableSet A :=
                (brownianRawFiltration ..).le T _
                  (measurableSet_brownianPath_barrier ..)
              have hmStop : Measurable (fun p : BrownianPath => stopBrownianPath p T) :=
                continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
              have hmDrift : Measurable (fun p : BrownianPath => stopBrownianPath (driftedBrownianPath a p) T) :=
                hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
              have he := congrArg (fun μ  => μ A) (brownianFiniteTilt_stoppedPath_map (P := P) a T hT hB.toIsPreBrownianReal)
              rw [Measure.map_apply hmStop hA,Measure.map_apply hmDrift hA] at he
              have hleft : (fun p  => stopBrownianPath p T) ⁻¹' A = A := by
                ext p
                apply stopBrownianPath_barrier_iff <;> assumption
              have hright : (fun p  => stopBrownianPath (driftedBrownianPath a p) T) ⁻¹' A =
                  {p  | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β} := by
                ext p
                change (∀ u : ℝ≥0, u ≤ T → stopBrownianPath _ T u ≤ β) ↔ _
                rw [stopBrownianPath_barrier_iff]
                rfl
              grind,brownianFiniteTilt,
            withDensity_apply _
              ((brownianRawFiltration ..).le T _
                (measurableSet_brownianPath_barrier ..))]]
      change (∫⁻ p in _, ENNReal.ofReal (F _) ∂P) = _
      rw [← ofReal_integral_eq_lintegral_ofReal hiP.integrableOn (ae_of_all _ fun p => (Real.exp_pos _).le),
        brownianPath_barrier_endpoint_integral  (F := F) β T hβ hT (by fun_prop) hB hiP]
      congr 1
      change (∫ p in {p | _ ∈ Iio β}, _ ∂P) -
        (∫ p in {p | _ ∈ Ioi β}, _ ∂P) = _
      rw [brownianPath_endpoint_setIntegral (P := P) (F := F) T measurableSet_Iio (by fun_prop) hB.toIsPreBrownianReal,
        brownianPath_endpoint_setIntegral (P := P) (F := fun x => F _) T measurableSet_Ioi (by fun_prop) hB.toIsPreBrownianReal]
  rw [gaussianReal_likelihood_setIntegral  a T hT measurableSet_Iio,
    gaussianReal_reflected_likelihood_setIntegral  a β T hT measurableSet_Ioi] at he
  have hr : P.real A = (gaussianReal (a*T) T).real (Iio β) -
      Real.exp (2*a*β)*(gaussianReal ( -a *T) T).real (Ioi β) := by
    rw [Measure.real,he,ENNReal.toReal_ofReal
      (by
        let F (x : ℝ) := Real.exp (a*x-a^2*(T : ℝ)/2)
        have hn : 0 ≤ ∫ p in {p  | ∀ u : _, u ≤ T → p u ≤ β}, F (p T) ∂P :=
          integral_nonneg fun p => (Real.exp_pos _).le
        rw [brownianPath_barrier_endpoint_integral (P := P) (F := F) β T hβ hT (by fun_prop) hB (by
            simpa only [Function.comp_def] using (hB.hasLaw_eval T).integrable_comp
              (integrable_real_brownianGaussianLikelihood a T))] at hn
        change 0 ≤ (∫ p in {p | _ ∈ Iio β}, _ ∂P) -
          (∫ p in {p | _ ∈ Ioi β}, _ ∂P) at hn
        rw [brownianPath_endpoint_setIntegral (P := P) (S := Iio β) (F := F) T measurableSet_Iio (by fun_prop) hB.toIsPreBrownianReal,
          brownianPath_endpoint_setIntegral (P := P) (S := Ioi β) (F := fun x => F _) T measurableSet_Ioi (by fun_prop) hB.toIsPreBrownianReal] at hn
        simp_all [F, gaussianReal_likelihood_setIntegral a T hT measurableSet_Iio, gaussianReal_reflected_likelihood_setIntegral a β T hT measurableSet_Ioi])]
  grind

omit hT hβ

/-- The positive-drift Gaussian terminal lower tail has an explicit exponentially decaying bound. -/
theorem brownian_gaussian_positiveDrift_lowerTail_le (hB : IsPreBrownianReal (fun t p => p t) P) (hν : 0 ≤ ν) :
    gaussianReal (ν*T) T (Iic β) ≤ ENNReal.ofReal (Real.exp (ν*β-ν^2*T/2)) := by
  rw [show gaussianReal _ T _ = P {p  | p T+ν*T ≤ β} by
      rw [← show P.map _ = gaussianReal .. by simpa using (gaussianReal_add_const (hB.hasLaw_eval T) _).map_eq,Measure.map_apply
        (show Measurable  fun p : BrownianPath => p T+_  from
          (ContinuousMap.measurable_eval T).add measurable_const) measurableSet_Iic]
      rfl]
  have hb := brownian_terminal_event_bound (a := ν) (ν*β-ν^2*T) T {p  | p T+ν*T ≤ β} hB fun p hp => by
     have hm := mul_le_mul_of_nonneg_left hp hν
     linarith
  grind

include hν

/-- The Gaussian error in the reflected finite-horizon lower bound vanishes at integer horizons. -/
theorem tendsto_brownian_negativeDrift_tail_error :
    Tendsto (fun n : ℕ => Real.exp (ν*β-ν^2*(n+1)/2)) atTop (𝓝 0) := by
  rw [show (fun n : ℕ => Real.exp _) =
      fun n : ℕ => Real.exp (ν*β-ν^2/2)*Real.exp (-( ν^2/2 *(n : ℝ))) by
      funext n
      rw [← Real.exp_add]
      ring_nf]
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
                 (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)).const_mul _

include hx in
/-- The all-time negative-drift maximum has the sharp exponential tail at positive levels. -/
theorem brownianPath_negativeDrift_maximum_tail_pos (hB : IsBrownianReal (fun t p => p t) P) :
    P {p | ∃ t , x < p t-ν*t} = ENNReal.ofReal (Real.exp (-2*ν*x)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply le_antisymm (by
      rw [show {p : BrownianPath | ∃ t : ℝ≥0, x < p t-ν*(t : ℝ)} =
          ⋃ n : ℕ, {p | ∃ t ≤ (n : ℝ≥0), x < p t-ν*(t : ℝ)} by simpa only [sub_eq_add_neg,neg_mul] using brownianPath_drift_crossing_eq_iUnion (-ν) x,(show Monotone _ by
          intro n m hnm p
          rintro ⟨t,ht,hx⟩
          exact ⟨t,ht.trans (Nat.cast_le.mpr hnm),hx⟩).measure_iUnion]
      exact iSup_le fun n =>  (measure_mono_ae (by
                           filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
                           rintro ⟨u,hu,hxu⟩
                           apply cappedBrownianFirstPassage_lt_of_strict_crossing _ n (by
                               change p 0+ -ν *(0 : ℝ) < x
                               linarith) hu
                           change x < _+_
                           linarith)).trans
                         (show P {p | cappedBrownianFirstPassage x n (brownianDriftPath (-ν) p) < n} ≤ ENNReal.ofReal _ by
          let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
          let τ (p : BrownianPath) := cappedBrownianFirstPassage x n (brownianDriftPath (-ν) p)
          have he : ∫ ω, Real.exp ( 2*ν  * (fun t p => p t) (τ ω) ω - (2*ν) ^ 2 *  (τ ω : ℝ)  / 2) ∂P = 1 := by
              obtain ⟨hτnStop, hτnT, hτnTendsto, hτnRange⟩ :=
                brownian_dyadicCeiling_properties (cappedBrownianDriftFirstPassage_isStoppingTime (β := x) ↑n (-ν)) n fun p => cappedBrownianFirstPassage_le ..
              exact brownian_exponential_bounded_optional_stopping_of_approx hB _ (2*ν) ContinuousMap.measurable_eval hτnStop hτnT hτnRange (Filter.Eventually.of_forall hτnTendsto)
          let A  := {p | τ p < n ∧ p 0 = 0}
          have hc : ∀ p ∈ A, 2*ν*x ≤  2*ν *p (τ p)-(2*ν)^2*  τ p  /2 := by
            intro p hp
            have hv := cappedBrownianFirstPassage_value _ x n (by
                change p 0+ -ν *(0 : ℝ) < x
                grind) hp.1
            change p (τ p)+_*(τ p : ℝ) = x at hv
            have hval :  2*ν *p (τ p)-(2*ν)^2*(τ p : ℝ)/2 = 2*ν*x := by
              grind
            linarith
          have hb := brownian_exp_event_bound _ A (integrable_of_integral_eq_one he) hc
          rw [he,mul_one] at hb
          have hA : {p  | τ p < n} =ᵐ[P] A := by
            filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
            grind
          rw [measure_congr hA]
          grind) )
  rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
  apply le_of_tendsto' (by
      simpa only [sub_zero,mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_brownian_negativeDrift_tail_error x hν)).const_mul
          (Real.exp (-2*ν*x)))
  intro n
  let T  := (n : ℝ≥0)+1
  have hfinite : Real.exp (-2*ν*x)*(1-Real.exp (ν*x-ν^2*(T : ℝ)/2)) ≤ P.real {p | ∃ u ≤ T, x < p u-ν*(u : ℝ)} := by
      have he := brownianPath_drift_finiteMaximum_real (-ν) x T hx (by positivity) hB
      simp only [neg_mul,← sub_eq_add_neg,neg_neg] at he
      rw [he]
      have hCDF := ENNReal.toReal_le_of_le_ofReal (by positivity)
        (brownian_gaussian_positiveDrift_lowerTail_le x T hB.toIsPreBrownianReal hν.le)
      rw [show (gaussianReal (ν*T) T).real _ =
          1-(gaussianReal ..).real _ by
          simpa using  probReal_compl_eq_one_sub (μ := gaussianReal ..) measurableSet_Iic ]
      have hi : (gaussianReal (-(ν*T)) T).real (Iio x) ≤ 1 := measureReal_le_one
      rw [show 2* -ν *x = -2*ν*x by ring_nf]
      change (gaussianReal ..).real _ ≤ _ at hCDF
      have hm := mul_le_mul_of_nonneg_left hCDF (Real.exp_pos (-2*ν*x)).le
      linarith
  exact (show Real.exp _*(1-Real.exp _) ≤
      P.real _ by assumption).trans (measureReal_mono (by grind) ..)

/-- The exact negative-drift maximum tail on the actual canonical continuous-path carrier. -/
theorem brownianPath_negativeDrift_maximum_tail (hB : IsBrownianReal (fun t p => p t) P) (hx : 0 ≤ x) :
    P {p | ∃ t , x < p t-ν*t} = ENNReal.ofReal (Real.exp (-2*ν*x)) := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h,show P _ = 1 by
        let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
        apply le_antisymm prob_le_one
        rw [← ENNReal.ofReal_one,ENNReal.ofReal_le_iff_le_toReal (by simp)]
        apply le_of_tendsto' (by
            simpa only [Real.exp_zero,Function.comp_def] using (Real.continuous_exp.tendsto 0).comp (by simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-2*ν)))
        intro n
        have hx : 0 < 1/((n : ℝ)+1) := by positivity
        rw [← show P.real _ =
            Real.exp _ by rw [Measure.real,brownianPath_negativeDrift_maximum_tail_pos _ hx hν hB,ENNReal.toReal_ofReal (by positivity)]]
        apply measureReal_mono  ..
        grind]
    simp
  grind [brownianPath_negativeDrift_maximum_tail_pos]

/-- Proof of `DOZZ.negativeDriftBrownian_maximum_tail`. -/
theorem negativeDriftBrownian_maximum_tail [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P) (hx : 0 ≤ x) :
    P {ω | ∃ t , x < B t ω - ν * t} = ENNReal.ofReal (Real.exp (-2 * ν * x)) := by
  rw [show P _ =
      (P.map (brownianContinuousPath B)) {p  | ∃ t , x < p t-ν*t} by
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_brownianContinuousPath hB) (by simpa only [sub_eq_add_neg,neg_mul] using  show MeasurableSet {p : BrownianPath | ∃ t : ℝ≥0, x < p t+ -ν *t} by
                                                                                             rw [brownianPath_drift_crossing_eq_iUnion]
                                                                                             exact MeasurableSet.iUnion fun n =>  ((brownianRawFiltration ..).le n _
                                                                                                                         (measurableSet_brownianPath_strict_crossing ..)).preimage (continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_id))  )]
      apply measure_congr
      filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
      grind]
  grind [brownianPath_negativeDrift_maximum_tail, brownianContinuousPath_isBrownian]

/-- A positive-drift Brownian path reaches every fixed real upper level almost surely. -/
theorem brownianPath_positiveDrift_hits_ae (hB : IsBrownianReal (fun t p => p t) P) :
    ∀ᵐ p ∂P, ∃ u , c ≤ driftedBrownianPath ν p u := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hle (n : ℕ) : P  {p | ¬∃ u , c ≤ driftedBrownianPath ν p u}  ≤ ENNReal.ofReal (Real.exp (ν*c-ν^2*(n+1)/2)) := by
    let T  := (n : ℝ≥0)+1
    have hl := brownian_gaussian_positiveDrift_lowerTail_le c T hB.toIsPreBrownianReal hν.le
    rw [show gaussianReal _ T _ = P {p  | p T+ν*(T : ℝ) ≤ c} by
        rw [← show P.map _ = gaussianReal .. by simpa using (gaussianReal_add_const (hB.hasLaw_eval T) _).map_eq,Measure.map_apply
          (show Measurable  fun p : BrownianPath => p T+_  from
            (ContinuousMap.measurable_eval T).add measurable_const) measurableSet_Iic]
        rfl] at hl
    exact (measure_mono (by
intro p hp
change ¬∃ u , c ≤ _+_ at hp
grind)).trans hl
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (ge_of_tendsto' (tendsto_brownian_negativeDrift_tail_error c hν)
                                                   fun n => ENNReal.toReal_le_of_le_ofReal (by positivity) (hle n)) ENNReal.toReal_nonneg)).resolve_right
    (by simp)

omit hν

include hp0 hh

/-- For a continuous path which starts below a level, a nonempty hitting set has no overshoot. -/
theorem firstPassageTime_value_of_hit : p (firstPassageTime p c) = c := by
  obtain ⟨u,hcu⟩ := hh
  let T  := u+1
  have huT : u < T := by dsimp [T]; simp
  have ht : firstPassageTime p c ≤ u := csInf_le (s := {u  | c ≤ p u}) (OrderBot.bddBelow _) hcu
  rw [firstPassageTime_eq_capped_of_hit p c T ⟨u,huT.le,hcu⟩] at ht ⊢
  apply cappedBrownianFirstPassage_value <;> grind

/-- The literal first-hit lifetime is positive whenever the path starts strictly below the level. -/
theorem firstPassageTime_pos_of_hit : 0 < firstPassageTime p c := by
  apply pos_iff_ne_zero.mpr
  grind [firstPassageTime_value_of_hit]

omit hp0 hh

include hν in
/-- Positive-drift first hits have positive lifetime and hit their level exactly, almost surely. -/
theorem brownianPath_positiveDrift_firstHit_ae (hB : IsBrownianReal (fun t p => p t) P) (hc : 0 < c) :
    ∀ᵐ p ∂P, 0 < firstPassageTime (driftedBrownianPath ν p) c ∧
      driftedBrownianPath ν p (firstPassageTime (driftedBrownianPath ν p) c) = c := by
  filter_upwards [hB.eval_zero_ae_eq_zero,brownianPath_positiveDrift_hits_ae c hν hB] with p hp hh
  have hp0 : driftedBrownianPath ν p 0 < c := by
    change _+_ < c
    simp_all
  grind [firstPassageTime_pos_of_hit, firstPassageTime_value_of_hit]

/-- Stopping at the terminal horizon preserves the entire compact running maximum. -/
theorem brownianPath_runningMaximum_stop :
     ⨆ u : Iic T, stopBrownianPath p T u  = ⨆ u : Iic T, p u := by
  congr 1
  funext u
  change p _ = _
  grind

/-- The reflected scalar endpoint density for survival below a positive barrier. -/
def brownianUpperKilledPDFReal (β : ℝ) (T : ℝ≥0) : ℝ → ℝ :=
  (Iio β).indicator (fun x => gaussianPDFReal 0 T x-gaussianPDFReal 0 T (2*β-x))

/-- The literal reflected density is measurable. -/
theorem measurable_brownianUpperKilledPDFReal :
    Measurable (brownianUpperKilledPDFReal β T) := by
  apply Measurable.indicator _ measurableSet_Iio
  fun_prop

/-- The reflected upper-barrier density is nonnegative. -/
theorem brownianUpperKilledPDFReal_nonneg (β : ℝ) (hβ : 0 < β) (T : ℝ≥0) (hT : T ≠ 0) (x : ℝ) :
    0 ≤ brownianUpperKilledPDFReal β T x := by
  classical
  by_cases hx : x < β
  · have hd : 0 ≤ Real.exp (-(( β-x  - β) ^ 2 / (2 * T))) - Real.exp (-(( β-x  + β) ^ 2 / (2 * T))) := by
        have hz : 0 ≤ 2 * (β-x) * β / T := by positivity
        rw [show Real.exp (-(( β-x  + β) ^ 2 / (2 * T))) =
              Real.exp (-(( β-x  - β) ^ 2 / (2 * T))) * Real.exp (-(2 * (β-x) * β / T)) by
            rw [← Real.exp_add]
            congr 1
            field_simp
            ring]
        calc
          _ = Real.exp (-(( β-x  - β) ^ 2 / (2 * T))) *
              (1 - Real.exp (-(2 * (β-x) * β / T))) := by ring
          _ ≥ 0 := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    simp only [show (β-x-β)^2 = x^2 by ring_nf,show β-x+β = 2*β-x by ring_nf] at hd
    simp only [brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio,ite_eq_left hx,gaussianPDFReal,sub_zero]
    simpa only [mul_sub,neg_div] using  mul_nonneg (by positivity) hd 
  simp [brownianUpperKilledPDFReal, Set.indicator_apply, ite_eq_right hx]

include hT hβ in
/-- The reflected endpoint difference is genuinely Lebesgue-integrable. -/
theorem integrable_brownianUpperKilledPDFReal :
    Integrable (brownianUpperKilledPDFReal β T) := by
  apply (integrable_gaussianPDFReal 0 T).mono' (measurable_brownianUpperKilledPDFReal ..).aestronglyMeasurable
  exact ae_of_all _ fun x => by
   rw [Real.norm_eq_abs,abs_of_nonneg (brownianUpperKilledPDFReal_nonneg β hβ T hT x)]
   classical
   by_cases hx : x < β
   · simp only [brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio,ite_eq_left hx]
     grind [gaussianPDFReal_nonneg]
   · simp only [brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio,ite_eq_right hx]
     exact gaussianPDFReal_nonneg ..

/-- Drifted barrier events are measurable on the actual continuous-path carrier. -/
theorem measurableSet_brownianPath_drift_barrier (a β : ℝ) (T : ℝ≥0) :
    MeasurableSet {p : BrownianPath | ∀ u , u ≤ T → p u+a*u ≤ β} := ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T _
                                                                           (measurableSet_brownianPath_barrier β T)).preimage (continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_id))

include hT hβ in
/-- The actual endpoint of a surviving drifted path has the likelihood-weighted reflected density. -/
theorem brownianPath_drift_barrier_endpoint_map (hB : IsBrownianReal (fun t p => p t) P) :
    (P.restrict {p  | ∀ u , u ≤ T → p u+a*u ≤ β}).map
      (fun p => p T+a*T) =
      volume.withDensity (fun x => ENNReal.ofReal (brownianUpperKilledPDFReal β T x)*brownianGaussianLikelihood a T x) := by
  rw [show (P.restrict _).map _ = ((brownianFiniteTilt P a T).restrict {p  | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}).map _ by
      let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}
      have hmStop := measurable_stopBrownianPath_fixed T
      apply Measure.ext
      intro S hS
      let E  := (fun p  => p T) ⁻¹' S ∩ A
      have hE  := (hS.preimage (ContinuousMap.measurable_eval T)).inter ((brownianRawFiltration ..).le T _
                                              (measurableSet_brownianPath_barrier β T))
      have hmap := congrArg (fun μ  => μ E)
        (brownianFiniteTilt_stoppedPath_map  a T hT hB.toIsPreBrownianReal)
      rw [Measure.map_apply hmStop hE,
        Measure.map_apply (show Measurable (fun p => stopBrownianPath (driftedBrownianPath a p) T) from hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))) hE, show (fun p  => stopBrownianPath ..) ⁻¹' E = (fun p => p T) ⁻¹' S ∩ A by
          ext p
          change stopBrownianPath p T T ∈ S ∧ (∀ u : ℝ≥0, u ≤ T → stopBrownianPath p T u ≤ β) ↔ _
          rw [stopBrownianPath_barrier_iff]
          change p _ ∈ S ∧ (∀ u : ℝ≥0, u ≤ T → p u ≤ β) ↔ _
          grind,show (fun p  => stopBrownianPath ..) ⁻¹' E =
          (fun p => p T+a*T) ⁻¹' S ∩ {p | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β} by
          ext p
          change stopBrownianPath _ T T ∈ S ∧
            (∀ u : ℝ≥0, u ≤ T → stopBrownianPath _ T u ≤ β) ↔ _
          rw [stopBrownianPath_barrier_iff]
          change p _+a*((min .. : ℝ≥0) : ℝ) ∈ S ∧ _ ↔ _
          rw [min_self]
          rfl] at hmap
      rw [Measure.map_apply
          (show Measurable (fun p  => _+_) from (ContinuousMap.measurable_eval T).add measurable_const) hS,
        Measure.map_apply (ContinuousMap.measurable_eval T) hS,
        Measure.restrict_apply (hS.preimage (show Measurable (fun p : BrownianPath => p T+_) from
          (ContinuousMap.measurable_eval T).add measurable_const)),
        Measure.restrict_apply (hS.preimage (ContinuousMap.measurable_eval T))]
      grind,
    brownianFiniteTilt,restrict_withDensity ((brownianRawFiltration ..).le T _
                                   (measurableSet_brownianPath_barrier ..)),
    brownian_map_withDensity_comp _ (ContinuousMap.measurable_eval T) (measurable_brownianGaussianLikelihood ..),
    show (P.restrict _).map _ = volume.withDensity _ by
      classical
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}
      apply Measure.ext
      intro S hS
      let F  := S.indicator fun _ => (1 : ℝ)
      rw [← show ENNReal.ofReal (∫ p in A, F (p T) ∂P) = (P.restrict A).map _ S by
          rw [show (fun p  => F _) = ((fun p  => p T) ⁻¹' S).indicator _ by rfl,setIntegral_indicator (hS.preimage (ContinuousMap.measurable_eval T)),integral_const, Measure.map_apply (ContinuousMap.measurable_eval T) hS,
            Measure.restrict_apply (hS.preimage (ContinuousMap.measurable_eval T)),inter_comm]
          simp, show (∫ p in {p  | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, F _ ∂P) = ∫ x in Iio β, (gaussianPDFReal 0 T x-gaussianPDFReal 0 T (2*β-x))*F x by
          have hF : Measurable F := (measurable_const.indicator hS)
          rw [brownianPath_barrier_endpoint_integral (P := P) (F := F) β T hβ hT hF hB (by exact (hB.hasLaw_eval T).integrable_comp ((Integrable.indicator (integrable_const 1) hS) : Integrable F (gaussianReal 0 T)))]
          change (∫ p in {p | p T ∈ Iio β}, F _ ∂P) -
            (∫ p in {p | p T ∈ Ioi β}, F _ ∂P) = _
          rw [brownianPath_endpoint_setIntegral (P := P) (F := F) T measurableSet_Iio hF hB.toIsPreBrownianReal,
            brownianPath_endpoint_setIntegral (P := P) (F := fun x => F _) T measurableSet_Ioi (by fun_prop) hB.toIsPreBrownianReal,
            gaussianReal_setIntegral_pdf (S := Iio β) (F := F) T hT measurableSet_Iio,
            gaussianReal_setIntegral_pdf (S := Ioi β) T hT measurableSet_Ioi]
          have hr : (fun x => gaussianPDFReal 0 T x*F (2*β-x)) =
              (fun x => (gaussianPDFReal 0 T (2*β-x)*F x)) ∘ (fun x => 2*β-x) := by
            grind
          rw [hr,show (∫ x in Ioi β, ((fun x => gaussianPDFReal ..*F x) ∘ (fun x => 2*β-x)) x) =
              ∫ x in Iio β, gaussianPDFReal ..*F x by exact integral_reflection_Ioi (F := fun x => gaussianPDFReal ..*F x) β,
            ← integral_sub (gaussianReal_integrable_pdf (F := F) T hT (by fun_prop)).integrableOn ((integrableOn_reflection_Ioi_iff β).mp
                                                                         (by simpa only [Function.comp_def] using
                                                                           (show IntegrableOn ((fun x => gaussianPDFReal 0 T (2*β-x)*F x) ∘ (fun x => 2*β-x)) (Ioi β) from
                                                                             hr ▸ (gaussianReal_integrable_pdf T hT ((Eq.mpr
          (id
            (congrArg (fun _a => Integrable _a (gaussianReal 0 T))
              (have this := Eq.refl fun x => F (2 * β - x);
              this)))
          (Integrable.indicator (integrable_const 1) (MeasurableSet.preimage hS (Measurable.sub measurable_const measurable_id)))) : Integrable (fun x => F (2*β-x)) (gaussianReal 0 T))).integrableOn)))]
          grind,show  ∫ x in Iio β, (gaussianPDFReal ..-gaussianPDFReal ..)*F x  =
          ∫ x in S, brownianUpperKilledPDFReal β T x by
          rw [← integral_indicator measurableSet_Iio,← integral_indicator hS]
          apply integral_congr_ae
          apply ae_of_all
          intro x
          by_cases h1 : x < β <;> by_cases h2 : x ∈ S <;>
            simp only [F,brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio,
              h1,h2,ite_true,ite_false,mul_one,mul_zero],withDensity_apply _ hS,← ofReal_integral_eq_lintegral_ofReal
        (integrable_brownianUpperKilledPDFReal β T hβ hT).integrableOn
        (ae_of_all _ (brownianUpperKilledPDFReal_nonneg β hβ T hT))],
    ← withDensity_mul volume (measurable_brownianUpperKilledPDFReal ..).ennreal_ofReal
      (measurable_brownianGaussianLikelihood ..)]
  rfl

/-- Reflecting a scalar Lebesgue density around a level composes the density with that reflection. -/
theorem brownian_scalar_reflection_withDensity {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (volume.withDensity w).map (fun x => c-x) = volume.withDensity  fun y => w (c-y)  := by
  let f (x : ℝ) := c-x
  have hf : Measurable f := measurable_const.sub measurable_id
  have hmap := brownian_map_withDensity_comp  (w := fun y => w _) volume hf (hw.comp hf)
  rw [show (fun x => w _) = w by grind,(volume.measurePreserving_sub_left c).map_eq] at hmap
  assumption

/-- Reflecting the surviving upper endpoint measure gives the actual lower-killed drifted endpoint. -/
theorem brownianPath_lowerKilled_endpoint_map_eq_upper (hB : IsBrownianReal (fun t p => p t) P) :
    (P.restrict {p  | ∀ u , u ≤ T → 0 ≤ x+p u+a*u}).map
      (fun p => x+p T+a*T) =
      ((P.restrict {p  | ∀ u , u ≤ T → p u+(-a)*u ≤ x}).map
        (fun p => p T+(-a)*T)).map (fun y => x-y) := by
  have hmUp : Measurable  fun p : BrownianPath => p T+ -a *(T : ℝ)  :=
    (ContinuousMap.measurable_eval T).add measurable_const
  have hmLow : Measurable  fun p : BrownianPath => x+p T+a*(T : ℝ)  :=
    (measurable_const.add (ContinuousMap.measurable_eval T)).add measurable_const
  have hf : Measurable  fun y : ℝ => x-y  := measurable_const.sub measurable_id
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hmLow hS,Measure.restrict_apply (hS.preimage hmLow),
    Measure.map_map hf hmUp,Measure.map_apply (hf.comp hmUp) hS,
    Measure.restrict_apply (by measurability)]
  conv_rhs => rw [← brownianPath_neg_map hB]
  rw [Measure.map_apply measurable_neg ((hS.preimage (hf.comp hmUp)).inter (measurableSet_brownianPath_drift_barrier ..))]
  congr 1
  ext p
  simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq,Function.comp_def]
  rw [show x-((-p) T+ -a *(T : ℝ)) = x+p T+a*(T : ℝ) by
      change x-(-p T+_) = _
      ring_nf]
  apply and_congr_right
  intro hSx
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro hu
  change _ ↔  -p u+_ ≤ x 
  grind

/-- The killed transition density on the positive half line, for either sign of the Brownian drift. -/
def brownianKilledTransitionPDF (a : ℝ) (T : ℝ≥0) (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then Real.exp (a*(y-x)-a^2*(T : ℝ)/2)*
    (gaussianPDFReal 0 T (y-x)-gaussianPDFReal 0 T (y+x)) else 0

/-- The scalar killed kernel is jointly measurable in its two states. -/
theorem measurable_brownianKilledTransitionPDF :
    Measurable  fun z : ℝ × ℝ => brownianKilledTransitionPDF a T z.1 z.2  := by
  classical
  apply Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd))
    _ measurable_const
  fun_prop

/-- The centered Gaussian density is symmetric in its argument. -/
theorem brownian_gaussianPDFReal_neg (z : ℝ) :
    gaussianPDFReal 0 T (-z) = gaussianPDFReal 0 T z := by
  simp [gaussianPDFReal]

include hT hx in
/-- The actual killed Brownian endpoint law has the source's positive-half-line kernel. -/
theorem brownianPath_lowerKilled_endpoint_map (hB : IsBrownianReal (fun t p => p t) P) :
    (P.restrict {p  | ∀ u , u ≤ T → 0 ≤ x+p u+a*u}).map
      (fun p => x+p T+a*T) =
      volume.withDensity (fun y => ENNReal.ofReal (brownianKilledTransitionPDF a T x y)) := by
  rw [show (P.restrict _).map _ = volume.withDensity _ by
      rw [brownianPath_lowerKilled_endpoint_map_eq_upper a T x hB,
        brownianPath_drift_barrier_endpoint_map _ x T hx hT hB]
      exact brownian_scalar_reflection_withDensity x ((measurable_brownianUpperKilledPDFReal ..).ennreal_ofReal.mul (measurable_brownianGaussianLikelihood ..))]
  congr 1
  funext y
  exact (show ENNReal.ofReal _ = ENNReal.ofReal _*brownianGaussianLikelihood .. by
      classical
      by_cases hy : 0 < y
      · simp only [brownianKilledTransitionPDF,ite_eq_left (show 0 < x ∧ 0 < y from ⟨hx,hy⟩),brownianUpperKilledPDFReal,
          Set.indicator_apply,mem_Iio]
        rw [ite_eq_left (by linarith)]
        change ENNReal.ofReal _ =
          ENNReal.ofReal _*
            ENNReal.ofReal _
        rw [show 2*x-(x-y) = y+x by ring_nf,show -a *(x-y)-(-a)^2*T/2 = a*(y-x)-a^2*T/2 by ring_nf,show x-y = -(y-x) by ring_nf,brownian_gaussianPDFReal_neg,ENNReal.ofReal_mul (by positivity)]
        ring
      · simp [brownianKilledTransitionPDF, hy, brownianUpperKilledPDFReal]).symm

/-- Reversing the drift and exchanging the states transposes the killed Gaussian kernel. -/
theorem brownianKilledTransitionPDF_transpose :
    brownianKilledTransitionPDF (-a) T y x = brownianKilledTransitionPDF a T x y := by
  classical
  simp only [brownianKilledTransitionPDF,and_comm]
  rw [show  -a *(x-y)-(-a)^2*T/2 = a*(y-x)-a^2*T/2 by ring_nf]
  simp only [show x-y = -(y-x) by ring_nf,brownian_gaussianPDFReal_neg,add_comm ..]

include hT

/-- The killed Gaussian transition kernel is nonnegative for positive times. -/
theorem brownianKilledTransitionPDF_nonneg :
    0 ≤ brownianKilledTransitionPDF a T x y := by
  classical
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hd := brownianUpperKilledPDFReal_nonneg x hx T hT (x-y)
      simp only [brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio] at hd
      rw [ite_eq_left (by linarith),show 2*x-(x-y) = y+x by ring_nf,show x-y = -(y-x) by ring_nf,brownian_gaussianPDFReal_neg] at hd
      simp only [brownianKilledTransitionPDF,hx,hy,and_self,ite_true]
      positivity
    simp [brownianKilledTransitionPDF, hy]
  simp [brownianKilledTransitionPDF, hx]

include hx

/-- Every nonnegative endpoint test of an actually surviving path integrates against the killed transition density. -/
theorem brownianPath_lowerKilled_endpoint_lintegral (hB : IsBrownianReal (fun t p => p t) P) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in {p  | ∀ u , u ≤ T → 0 ≤ x+p u+a*u},
      F (x+p T+a*T) ∂P) =
      ∫⁻ y, ENNReal.ofReal (brownianKilledTransitionPDF a T x y)*F y := by
  have hm : Measurable  fun p : BrownianPath => x+p T+a*(T : ℝ)  :=
    (measurable_const.add (ContinuousMap.measurable_eval T)).add measurable_const
  have hk : Measurable  fun y => ENNReal.ofReal (brownianKilledTransitionPDF a T x y)  :=
    ((measurable_brownianKilledTransitionPDF ..).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  exact ((lintegral_map hF hm).symm.trans (by rw [brownianPath_lowerKilled_endpoint_map a T x hT hx hB])).trans (lintegral_withDensity_eq_lintegral_mul volume hk hF)

end DOZZ.Proofs

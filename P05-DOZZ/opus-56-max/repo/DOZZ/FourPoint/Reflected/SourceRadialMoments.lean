module

public import DOZZ.FourPoint.Reflected.ParetoIncrement
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
public import DOZZ.Brownian.TwoSided.InverseMoments
public import DOZZ.Brownian.Reflection.LastCut
import Mathlib.Topology.Order.IntermediateValue
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.FourPoint.Reflected.ChargeShift
public import DOZZ.FourPoint.Reflected.LeadingRadialMoment
public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.DualCrossingL

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω Λ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace Λ] {γ : ℝ}
  {R : Measure Λ} (p : ℝ) (hγ : 0 < γ) [IsProbabilityMeasure R] (a : ℝ) (hγ₂ : γ < 2) (ha : 0 < a)
  {S : Λ → ℝ}

include ha in
/-- The scalar Pareto expectation is measurable for the actual random mass parameters. -/
theorem reflected_pareto_increment_aestronglyMeasurable [IsProbabilityMeasure P] {A b : Ω → ℝ} (hA : AEMeasurable A P) (hb : AEMeasurable b P) (hS : AEMeasurable S R) :
    AEStronglyMeasurable (fun v  => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) ∂paretoMeasure 1 a) (P.prod R) := by
  let _  := isProbabilityMeasure_paretoMeasure zero_lt_one ha
  have hAA := (hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := paretoMeasure 1 a)).quasiMeasurePreserving
  have hbb := (hb.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := paretoMeasure 1 a)).quasiMeasurePreserving
  have hSS := (hS.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving).comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P.prod R) (ν := paretoMeasure 1 a)).quasiMeasurePreserving
  change AEMeasurable (fun v : (Ω × Λ) × ℝ => A v.1.1)
    _ at hAA
  change AEMeasurable (fun v : (Ω × Λ) × ℝ => b v.1.1)
    _ at hbb
  change AEMeasurable (fun v : (Ω × Λ) × ℝ => S v.1.2)
    _ at hSS
  have hpow : Measurable (fun x : ℝ => x^(-p)) := by fun_prop
  exact ((hpow.comp_aemeasurable (hAA.add ((hbb.mul hSS).mul measurable_snd.aemeasurable))).sub
           (hpow.comp_aemeasurable hAA)).aestronglyMeasurable.integral_prod_right'

/-- Pareto's leading and first-order weights are exactly the powers supplied by the
Cameron-Martin charge shift and the freezing estimate. -/
theorem reflected_pareto_parameter_weights {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b) :
    A^(-p)*(b/A)^a = b^a*A^(-p-a) ∧ A^(-p)*(b/A) = b*A^(-p-1) := by
  grind [Real.div_rpow, Real.rpow_sub, Real.rpow_sub_one]

include ha in
/-- The full Pareto increment factors its leading term and keeps the explicit first-order
error after integration over the actual independent outer and reflection carriers. -/
theorem reflected_pareto_product_increment_error [IsProbabilityMeasure P] (hp : 0 < p) (ha1 : a < 1) {A b : Ω → ℝ} (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 < b ω) (hS : ∀ᵐ v ∂R, 0 < S v) (hF0 : Integrable (fun ω =>  A ω ^(-p)*(b ω/A ω)^a) P) (hF1 : Integrable (fun ω =>  A ω ^(-p)*(b ω/A ω)) P) (hSa : Integrable (fun v =>  S v ^a) R) (hS1 : Integrable S R) (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hSm : AEMeasurable S R) :
    Integrable (fun v  => ∫ w,
       (A v.1+b v.1*S v.2*w)^(-p)- A v.1 ^(-p)  ∂paretoMeasure 1 a) (P.prod R) ∧
    |(∫ v ,  ∫ w,
       (A v.1+b v.1*S v.2*w)^(-p)- A v.1 ^(-p)  ∂paretoMeasure 1 a  ∂P.prod R) -
       a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫ ω,  A ω ^(-p)*(b ω/A ω)^a ∂P)*(∫ v,  S v ^a ∂R)| ≤
       a*p/(1-a) *(∫ ω,  A ω ^(-p)*(b ω/A ω) ∂P)* ∫ v, S v ∂R  := by
  let E := fun v : Ω × Λ => ∫ w,
    ((A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) ∂paretoMeasure 1 a
  let F0 ω := (A ω)^(-p)*(b ω/A ω)^a
  let F1 ω := (A ω)^(-p)*(b ω/A ω)
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let C := a*p/(1-a)
  let L := fun v : Ω × Λ => c*(F0 v.1*(S v.2)^a)
  have hL  := (hF0.mul_prod hSa).const_mul c
  have hdom : Integrable (fun v : Ω × Λ => C*(F1 v.1*_)) _ :=
    (hF1.mul_prod hS1).const_mul C
  have hbound : ∀ᵐ v  ∂P.prod R, ‖E v-L v‖ ≤ C*(F1 v.1*S v.2) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hA,
      measurePreserving_fst.quasiMeasurePreserving.ae hb,
      measurePreserving_snd.quasiMeasurePreserving.ae hS] with v hAv hbv hSv
    have hi := reflected_pareto_increment_error hp ha ha1 hAv (mul_pos hbv hSv)
    rw [show (b v.1*S v.2)/A v.1 = (b v.1/A v.1)*S v.2 by ring, Real.mul_rpow (by positivity) hSv.le] at hi
    change |_| ≤ _
    grind
  have hEi : Integrable E (P.prod R) := by
    have hh := (hdom.mono' ((reflected_pareto_increment_aestronglyMeasurable p a ha hAm hbm hSm).sub hL.aestronglyMeasurable) hbound).add hL
    change Integrable (fun v => (E v-L v)+L v) _ at hh
    simpa using hh
  refine ⟨hEi, ?_⟩
  have hi := norm_integral_le_of_norm_le hdom hbound
  rw [integral_sub hEi hL, show (∫ v, L v ∂P.prod R) = c*(∫ ω, F0 ω ∂P)*(∫ v, (S v)^a ∂R) by
      grind [integral_const_mul, integral_prod_mul, mul_assoc], integral_const_mul, integral_prod_mul] at hi
  grind [Real.norm_eq_abs]

include hγ hγ₂

/-- All maximum-dependent real cut data needed by the signed expectation squeeze are provided
by the actual supplied reflection witness and its moment theorem. -/
theorem reflected_williams_real_cut_data (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : α < Q γ) {B : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hData : IsReflectionData P γ α B Z) {B₀ : Measure BrownianPath} [SFinite B₀] (hB₀ : IsBrownianReal (fun t p => p t) B₀) {H : ℝ≥0} (hH : 0 < (H : ℝ)) :
    let J := fun v  => (twoSidedReflectionMass γ B Z v.2).toReal
    let K := fun v  => (twoSidedReflectionCutMass γ H B Z v.2).toReal
    let j := fun v  => (twoSidedReflectionCutMass γ v.1 B Z v.2).toReal
    AEMeasurable J (μ.prod P) ∧ AEMeasurable K (μ.prod P) ∧ AEMeasurable j (μ.prod P) ∧
    Integrable J (μ.prod P) ∧
    (∀ᵐ v  ∂μ.prod P, 0 ≤ j v ∧ j v ≤ J v ∧ 0 ≤ K v ∧ K v ≤ J v ∧
      (H < v.1 → K v ≤ j v)) := by
  let _  := hData.2.1.2.2.1
  have hBm := conditionedPair_aemeasurable hData.1
  refine ⟨(twoSidedReflectionMass_aemeasurable_of_lateral γ hBm hData.2.1).ennreal_toReal.comp_quasiMeasurePreserving
(measurePreserving_snd  ).quasiMeasurePreserving,(twoSidedReflectionCutMass_aemeasurable B Z γ H hBm hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal.comp_quasiMeasurePreserving
     (measurePreserving_snd  ).quasiMeasurePreserving,(((measurable_williamsCutMassCode γ).comp_aemeasurable
                                                            (measurable_fst.aemeasurable.prodMk ((hBm.prodMk hData.2.1.2.2.2.1).comp_quasiMeasurePreserving
                                                                                     (measurePreserving_snd  ).quasiMeasurePreserving))).congr (by
                                                               filter_upwards [ (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hData.2.1.2.2.2.2.1 ] with v hv
                                                               exact williamsCutMassCode_eq γ hv)).ennreal_toReal,by simpa using (integrable_const (1 : ℝ)).mul_prod (reflected_reflection_real_moment γ 1 hα hData (by
                                                                                                                       rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
                                                                                                                       nlinarith only [hγ,hγ₂])).1, ?_⟩
  filter_upwards [  show ∀ᵐ v  ∂μ.prod P, (H : ℝ) ≤ v.1 → twoSidedReflectionCutMass γ H B Z v.2 ≤ twoSidedReflectionCutMass γ v.1 B Z v.2 ∧ twoSidedReflectionCutMass γ v.1 B Z v.2 ≤ twoSidedReflectionMass γ B Z v.2 by
      let f (ω : Ω) := (B ω).2
      have hf : AEMeasurable f P := hData.1.2.1.1
      let f' := hf.mk f
      have hpf : MeasurePreserving f' P _ := ⟨hf.measurable_mk,(Measure.map_congr hf.ae_eq_mk).symm⟩
      have hpm : MeasurePreserving Real.toNNReal μ _ :=
        ⟨continuous_real_toNNReal.measurable,rfl⟩
      have hprod := hpm.prod hpf
      have htime : ∀ᵐ z  ∂(μ.map Real.toNNReal).prod (Measure.map (fun ω => (B ω).2) P), H ≤ z.1 → negativeLastExitTime z.2 H ≤ negativeLastExitTime z.2 z.1 := by
          have hleft : Measurable  fun z : ℝ≥0 × BrownianPath => negativeLastExitTime z.2 H  :=
            measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_snd)
          have hright  :=
            measurable_negativeLastExitTime_joint.comp
              ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)
          rw [Measure.ae_prod_iff_ae_ae (by measurability)]
          apply ae_of_all (μ.map Real.toNNReal)
          intro m
          by_cases hm : H ≤ m
          · exact (show ∀ᵐ p ∂ Measure.map (fun ω => (B ω).2) P , negativeLastExitTime p H ≤ negativeLastExitTime p m by
                have hν :=  sub_pos.mpr hα 
                have hm  := lt_of_lt_of_le hH (by assumption)
                filter_upwards [ae_negativeConditionedLevelHitSet_nonempty_bddAbove hData.1.2.1.2 hB₀ hν hH,
                  ae_negativeConditionedLevelHitSet_nonempty_bddAbove hData.1.2.1.2 hB₀ hν hm,
                  ae_negativeConditionedPath_above_after_lastExit hData.1.2.1.2 hB₀ hν hm] with p hpH hpm hpafter
                apply  show ∀ (hf : ∃ t , negativeLastExitTime p H ≤ t ∧ p t ≤ -m), negativeLastExitTime p H ≤ negativeLastExitTime p m by
                    have hH :=  negativeLastExitTime_mem_of_nonempty_bddAbove H hpH.1 hpH.2 
                    intro hf
                    obtain ⟨t, ht, hp⟩ := hf
                    obtain ⟨u, hu, hpu⟩ := intermediate_value_Icc' ht p.continuous.continuousOn ⟨hp, by linarith⟩
                    exact hu.1.trans (le_csSup hpm.2 hpu) 
                refine ⟨max (negativeLastExitTime ..) (negativeLastExitTime p m) + 1, (le_max_left ..).trans (le_add_of_nonneg_right zero_le), ?_⟩
                grind [lt_of_le_of_lt, le_max_right, lt_add_of_pos_right, zero_lt_one]).mono
              fun _ h _ => h
          simp_all
      have heq := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae hf.ae_eq_mk
      filter_upwards [ hprod.quasiMeasurePreserving.ae htime ,heq] with v hv he hvH
      have hm : H ≤ Real.toNNReal v.1 := by
        exact_mod_cast  hvH.trans (by simp) 
      have hl := hv hm
      change negativeLastExitTime (f' v.2) H ≤
        negativeLastExitTime (f' v.2) (Real.toNNReal v.1) at hl
      change f v.2 = f' v.2 at he
      rw [← he,Real.coe_toNNReal v.1 (hH.le.trans hvH : 0 ≤ v.1)] at hl
      exact ⟨by
          apply lintegral_mono
          intro s
          beta_reduce
          split_ifs with hHs hms
          · simp
          · linarith
          · positivity
          positivity,
        twoSidedReflectionCutMass_le_mass B Z v.2 γ v.1⟩  , (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae
              (reflected_reflection_mass_positive_finite_ae γ hγ hγ₂ hα hData) ] with v hv ht
  refine ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ht.2.ne (twoSidedReflectionCutMass_le_mass B Z v.2 γ v.1),
    ENNReal.toReal_nonneg,ENNReal.toReal_mono ht.2.ne (twoSidedReflectionCutMass_le_mass B Z v.2 ..), ?_⟩
  intro hm
  apply ENNReal.toReal_mono <;> grind

/-- The actual radial-weighted inverse moment has an integrable real representative, and
its signed real expectation equals the ENNReal expectation converted to real. -/
theorem reflected_radial_scale_real_expectation {X : Ω → Distr} (hX : IsEquatorGFF P X) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) (ν : ℝ) {h : ℝ} (s α₁ α₂ α₃ : ℝ) {ξ : ℝ} (q : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hq : 0 ≤ q) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    Integrable (fun ω =>  reflected_radial_scale γ ν h Xc z ω ^s*
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q)) P ∧
     ∫ ω,  reflected_radial_scale γ ν h Xc z ω ^s*
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q) ∂P  =
    (∫⁻ ω, ENNReal.ofReal ( reflected_radial_scale γ ν h Xc z ω ^s)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal := by
  have hf : (∫⁻ ω, ENNReal.ofReal ((reflected_radial_scale γ ν h Xc z ω)^s)* gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) < ⊤ := by
      let t := -Real.log ‖z‖
      let m := t+h
      let aTilt := γ*s
      let D := Real.exp (m*aTilt^2/2-s*γ*ν*m-s*γ^2/2*t)
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hr : ‖z‖ ≤ ‖z‖^(1-ξ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hn hz
          (by linarith : 1-ξ ≤ 1)
      have he ω :  reflected_radial_scale γ ν h Xc z ω ^s =
          D*Real.exp (aTilt*Xc ω 0 m-m*aTilt^2/2) := by
        dsimp only [reflected_radial_scale,D,m,t,aTilt]
        rw [← Real.exp_mul, ← Real.exp_add]
        ring_nf
      obtain ⟨C, _, hb⟩ := reflected_outerMass_inverse_moment_uniform hX hγ hγ₂ hM q hq (α₁+aTilt) α₂ α₃
      have hD : 0 ≤ D := (Real.exp_pos _).le
      simp_rw [he, ENNReal.ofReal_mul hD, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, reflected_outerMass_circle_tilt γ aTilt α₁ m α₂ α₃ z hX hγ hγ₂ hM hc q (by
                                                grind [Real.log_nonpos]) (by positivity) (by
                                                have hsmall : -m ≤ Real.log ‖z‖ := by linarith
                                                have hs : Real.exp (-m) ≤ ‖z‖ := by
                                                  simpa only [Real.exp_log hn] using Real.exp_le_exp.mpr hsmall
                                                linarith)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hb z ξ hz (by simpa using Real.rpow_le_rpow hn.le hz (sub_nonneg.mpr hξ1.le))).trans_lt ENNReal.ofReal_lt_top)
  have hcoord  :=
    (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
  have hβ : AEMeasurable (fun ω => reflected_radial_scale γ ν h Xc z ω) P := by
    dsimp only [reflected_radial_scale]
    fun_prop
  have hm := ((show Measurable (fun x : ℝ => ENNReal.ofReal (x^s)) by fun_prop).comp_aemeasurable hβ).mul (((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
                                   (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).pow_const (-q))
  change AEMeasurable (fun ω => ENNReal.ofReal (_^s)*
    gammaHalfOuterMass .. ^(-q)) P at hm
  have hβnonneg ω : 0 ≤ reflected_radial_scale γ ν h Xc z ω := by
    dsimp only [reflected_radial_scale]
    positivity
  have hreal ω :
      (ENNReal.ofReal ((reflected_radial_scale γ ν h Xc z ω)^s)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q)).toReal =
      (reflected_radial_scale γ ν h Xc z ω)^s*
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q) := by
    grind [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal, Real.rpow_nonneg]
  constructor
  · simpa only [hreal] using integrable_toReal_of_lintegral_ne_top hm hf.ne
  · simpa only [hreal] using integral_toReal hm (ae_lt_top' hm hf.ne)

end DOZZ.Proofs

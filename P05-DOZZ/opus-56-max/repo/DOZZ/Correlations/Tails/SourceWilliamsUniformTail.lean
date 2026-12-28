module

import DOZZ.Correlations.SeparatedTail.MixedMoment
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.GFFStructure.HarmonicMoments
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Correlations.Symmetry.SymmetricExtended
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Ring
public import DOZZ.Correlations.Tails.PrefactoredAnnularRemainder
public import DOZZ.Brownian.Reflection.Moments
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.Correlations.Tails.ParameterMassMeasurability
public import DOZZ.Brownian.Reflection.MomentAssembly
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Distr} {P : Measure Ω} {Xc : Ω → ℂ → ℝ → ℝ}
  (hX : IsEquatorGFF P X) {A : Ω → ℝ} (hc : IsCircleAverage P X Xc) {x : ℝ} {J : Ω → ℝ≥0∞}
  {ν a : ℝ} (hA0 : ∀ ω, 0 ≤ A ω) (hJ : AEMeasurable J P) {γ r : ℝ} (hγ : 0 < γ) (p : ℝ) {η : ℝ}
  (hν : 0 < ν) {K b : ℝ} (hx : 0 < x) (hr : 0 < r) (hη : 0 < η) (ha : η < a)

/-- The power moment of a centered Gaussian Wick exponential with a positive amplitude. -/
theorem gaussian_wick_power_moment {U : Ω → ℝ} (hU : HasGaussianLaw U P) (hmean :  ∫ ω, U ω ∂P  = 0) (hK : 0 < K) :
     ∫ ω, (K * Real.exp (γ * U ω - γ ^ 2 * variance U P / 2)) ^ p ∂P  =
      K ^ p * Real.exp (γ ^ 2 * variance U P * (p ^ 2 - p) / 2) := by
  rw [show (fun ω =>
      (K * Real.exp _) ^ p) =
      fun ω =>  K ^ p * Real.exp (-p * γ ^ 2 * variance U P / 2)  *
        Real.exp ( p * γ  * U ω) by
      funext ω
      rw [Real.mul_rpow hK.le (by positivity), ← Real.exp_mul, show (γ * U ω - γ ^ 2 * variance .. / 2) * p =
        -p * γ ^ 2 * variance .. / 2 +  p * γ  * U ω by ring, Real.exp_add]
      ring, integral_const_mul, gaussian_centered_mgf _ hU hmean, mul_assoc, ← Real.exp_add]
  ring_nf

include hX hc in
theorem actual_prefactor_critical_moment {z : ℂ} (hz : 2 ≤ ‖z‖) (α : ℝ) {f : ℝ} (hγ : γ ≠ 0) (hf : 0 < f) :
    (∫⁻ ω, ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
      Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))^ reflectionExponent γ α  ∂P).toReal =
        ‖z‖^(-4*α*(Q γ-α))*f^ reflectionExponent γ α  := by
  have hN := offCenter_pin_law hX hc hz
  have hv : variance (fun ω => Xc ω z 0) P = 2*Real.log ‖z‖ := by
    simpa only [variance_id_gaussianReal,
      Real.coe_toNNReal _ (offCenter_pin_variance_pos z hz).le] using hN.variance_eq
  have hfinite' ω : ENNReal.ofReal (f*_^(-4 : ℝ)*
      Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfinite ω : ENNReal.ofReal _^ reflectionExponent γ α  < ⊤ :=
    (ENNReal.rpow_ne_top_of_ne_zero (hfinite' ω) ENNReal.ofReal_ne_top).lt_top
  rw [← integral_toReal (by fun_prop) (ae_of_all _ hfinite)]
  simp_rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (mul_nonneg
    (mul_nonneg hf.le (Real.rpow_nonneg (norm_nonneg _) _)) (Real.exp_nonneg _))]
  have hmoment :  ∫ ω, ( f * ‖z‖ ^ (-4 : ℝ)  * Real.exp (γ * (fun ω => Xc ω z 0) ω - γ ^ 2 * variance (fun ω => Xc ω z 0) P / 2)) ^  reflectionExponent γ α  ∂P  = ‖z‖ ^ (-4 * α * (Q γ - α)) * f ^  reflectionExponent γ α  := by
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp (by positivity))
      rw [gaussian_wick_power_moment (γ := γ) _ hN.hasGaussianLaw (by simpa using hN.integral_eq) (by positivity), hv,
        Real.mul_rpow hf.le (by positivity), ← Real.rpow_mul hn.le, Real.rpow_def_of_pos hn, Real.rpow_def_of_pos hn, mul_assoc, ← Real.exp_add]
      grind [Q, reflectionExponent]
  grind

include hJ in
theorem nonnegative_moment_version (hf : ∀ᵐ ω ∂P, J ω ≠ ⊤) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧
      f =ᵐ[P] (fun ω => (J ω).toReal) ∧
      ∀ p : ℝ, 0 ≤ p →  ∫⁻ ω, J ω^p ∂P  < ⊤ →
        Integrable (fun ω => f ω^p) P ∧
           ∫ ω, f ω^p ∂P  = (∫⁻ ω, J ω^p ∂P).toReal := by
  let g := hJ.ennreal_toReal.mk fun ω => (J ω).toReal
  let f ω := max (g ω) 0
  have hfg : f =ᵐ[P]  fun ω => (J ω).toReal  := by
    filter_upwards [hJ.ennreal_toReal.ae_eq_mk] with ω hω
    simp [f, g, ← hω]
  refine ⟨f,hJ.ennreal_toReal.measurable_mk.max measurable_const,fun ω => le_max_right ..,hfg,?_⟩
  intro p hp hmean
  have he : (fun ω => f ω^p) =ᵐ[P]  fun ω => (J ω^p).toReal  :=
    hfg.mono fun ω hω => by
      simp [hω, ENNReal.toReal_rpow]
  refine ⟨(integrable_mass_toReal_of_finite_expectation (hJ.pow_const p) (hf.mono fun ω hω => (ENNReal.rpow_lt_top_of_nonneg hp hω).ne) hmean).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_toReal (hJ.pow_const p)
    (hf.mono fun ω => ENNReal.rpow_lt_top_of_nonneg hp)]

include hx

theorem pareto_scalar_error_le (ha : 0 ≤ a) (hp : 0 < p) (hpr : p ≤ r) :
    |(if a ≤ 0 then 0 else if a ≤ x then (a/x)^p else 1)-(a/x)^p| ≤ (a/x)^r := by
  by_cases ha0 : a ≤ 0
  · simp only [le_antisymm ha0 ha, zero_div, Real.zero_rpow hp.ne', ite_eq_left le_rfl,
      sub_zero, abs_zero]
    positivity
  · rw [ite_eq_right ha0]
    by_cases hax : a ≤ x
    · rw [ite_eq_left hax, sub_self, abs_zero]
      positivity
    · rw [ite_eq_right hax]
      have hu  := (one_le_div hx).mpr (le_of_not_ge hax)
      have hv  := Real.one_le_rpow hu hp.le
      rw [abs_of_nonpos (by linarith)]
      linarith [Real.rpow_le_rpow_of_exponent_le hu hpr]

include hA0 hγ hν in
/-- The Pareto remainder in the one-insertion tail estimate uses only the indicated moments of the
independent amplitude. -/
theorem williams_pareto_tail_error [IsProbabilityMeasure P] (hA : Measurable A) (hpr : 2*ν/γ ≤ r) (hAp : Integrable (fun ω => A ω^(2*ν/γ)) P) (hAr : Integrable (fun ω => A ω^r) P) :
    |(((brownianMaximumReferenceLaw ν).prod P) {q  | x < A q.2*Real.exp (γ*q.1)}).toReal -
      x^(-(2*ν/γ)) * ∫ ω, A ω^(2*ν/γ) ∂P| ≤ x^(-r) * ∫ ω, A ω^r ∂P := by
  let p := 2*ν/γ
  have hp : 0 < p := by positivity
  let F (ω : Ω) := if A ω ≤ 0 then 0 else if A ω ≤ x then (A ω/x)^p else 1
  have hFb ω : 0 ≤ F ω ∧ F ω ≤ 1 := by
    dsimp [F]
    split_ifs with h0 hax
    · simp
    · exact ⟨Real.rpow_nonneg (div_nonneg (hA0 ω) hx.le) _,
        Real.rpow_le_one (div_nonneg (hA0 ω) hx.le) ((div_le_one hx).mpr hax) hp.le⟩
    simp
  have heq (a : ℝ) (ha : 0 ≤ a) (s : ℝ) : (a/x)^s = x^(-s)*a^s := by
    grind [Real.div_rpow, Real.rpow_neg]
  rw [show (((brownianMaximumReferenceLaw ν).prod P) _).toReal = ∫ ω,  if A ω ≤ 0 then 0 else if A ω ≤ x then (A ω/x)^(2*ν/γ) else 1  ∂P by
      let μ := brownianMaximumReferenceLaw ν
      let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
      have hs : MeasurableSet {q : ℝ × Ω | x < A q.2*_} :=
        measurableSet_lt measurable_const ((hA.comp measurable_snd).mul
          (measurable_fst.const_mul γ).exp)
      rw [Measure.prod_apply_symm hs, ← integral_toReal (measurable_measure_prodMk_right (μ := μ) hs).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top ..)]
      apply integral_congr_ae
      exact ae_of_all _ fun ω =>  show ((brownianMaximumReferenceLaw ν) {m | x <  A ω *Real.exp (γ*m)}).toReal = if  A ω  ≤ 0 then 0 else if  A ω  ≤ x then ( A ω /x)^(2*ν/γ) else 1 by
          by_cases ha0 :  A ω  ≤ 0
          · have he : {m  | x <  A ω *Real.exp (γ*m)} = ∅ := by
              ext m
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              exact not_lt.mpr ((mul_nonpos_of_nonpos_of_nonneg ha0 (Real.exp_nonneg _)).trans hx.le)
            simp_all
          · have ha  := lt_of_not_ge ha0
            have hy  := div_pos hx ha
            rw [show {m  | x <  A ω *Real.exp _} = Set.Ioi (Real.log (x/ A ω )/γ) by
                ext m
                simp [div_lt_iff₀ hγ, mul_comm .., Real.log_lt_iff_lt_exp hy, div_lt_iff₀ ha], show ∀ (u : ℝ), ((brownianMaximumReferenceLaw ν) _).toReal = if 0 ≤ u then Real.exp _ else 1 by
                intro u
                let : IsProbabilityMeasure (expMeasure (2*ν)) :=
                  isProbabilityMeasure_expMeasure (by positivity)
                have hsum := probReal_add_probReal_compl (μ := expMeasure (2*ν)) (s := Set.Iic u) measurableSet_Iic
                rw [Set.compl_Iic] at hsum
                have hc := cdf_expMeasure_eq (by positivity : 0 < 2*ν) u
                rw [cdf_eq_real, Measure.real_def] at hc
                rw [brownianMaximumReferenceLaw_eq_expMeasure]
                split_ifs with hu
                · rw [ite_eq_left hu] at hc
                  change ((expMeasure _) _).toReal + ((expMeasure _) _).toReal = 1 at hsum
                  linarith
                · rw [ite_eq_right hu] at hc
                  change ((expMeasure _) _).toReal + ((expMeasure _) _).toReal = 1 at hsum
                  linarith, ite_eq_right ha0]
            by_cases hax :  A ω  ≤ x
            · rw [ite_eq_left (div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hax)) hγ.le), ite_eq_left hax, Real.rpow_def_of_pos (div_pos ha hx),
                Real.log_div hx.ne' ha.ne', Real.log_div ha.ne' hx.ne']
              ring_nf
            · have hu  := div_neg_of_neg_of_pos
                (Real.log_neg hy ((div_lt_one ha).mpr (lt_of_not_ge hax))) hγ
              grind ]
  change |(∫ ω, F ω ∂P)-x^(-p)*(∫ ω, _^p ∂P)| ≤ _
  rw [← integral_const_mul]
  simp_rw [← heq _ (hA0 _) p]
  rw [← integral_sub ((integrable_const (1 : ℝ)).mono' (show Measurable F by
      apply Measurable.ite (measurableSet_le hA measurable_const) measurable_const
      exact Measurable.ite (measurableSet_le hA measurable_const)
        (by fun_prop) measurable_const).aestronglyMeasurable
(ae_of_all _ fun ω => by grind [Real.norm_eq_abs])) (by simpa only [heq _ (hA0 _) p] using hAp.const_mul (x^(-p)))]
  have hg : Integrable (fun ω => (A ω/x)^r) P := by
    simpa only [heq _ (hA0 _) r] using hAr.const_mul _
  have hb := norm_integral_le_of_norm_le hg (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact pareto_scalar_error_le p hx (hA0 ω) hp hpr)
  simp at hb
  simpa only [heq _ (hA0 _) r, integral_const_mul] using hb

omit hx

include hA0 hr in
theorem power_tail_le_moment [IsFiniteMeasure P] (hb : 0 < b) (hAi : Integrable (fun ω => A ω^r) P) :
    (P {ω | b < A ω}).toReal ≤ b^(-r) * ∫ ω, A ω^r ∂P := by
  have hbpow  := Real.rpow_pos_of_pos hb r
  have hle : (P {ω | b < A ω}).toReal ≤ (∫ ω, A ω^r ∂P)/ b^r  := by
    apply (le_div_iff₀ hbpow).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (by grind [Real.rpow_le_rpow]) ..) hbpow.le).trans (mul_meas_ge_le_integral_of_nonneg
                                                                               (ae_of_all P fun ω => Real.rpow_nonneg (hA0 ω) r) hAi _)
  grind [Real.rpow_neg]

include hγ hη ha

include hJ hν hr in
theorem williams_ennreal_model_tail_bound [IsProbabilityMeasure P] {A : ℝ × Ω → ℝ≥0∞} {Jc : ℝ → Ω → ℝ≥0∞} (hJcm : ∀ c, AEMeasurable (Jc c) P) (hJcle : ∀ c ω, Jc c ω ≤ J ω) {D : ℝ} (hpr : 2*ν/γ+η < (1-a)*r) (hD : 0 ≤ D) (hK : 0 ≤ K) (hJp :  ∫⁻ ω, J ω^(2*ν/γ) ∂P  < ⊤) (hJr :  ∫⁻ ω, J ω^r ∂P  < ⊤) (hJrK : (∫⁻ ω, J ω^r ∂P).toReal ≤ K) (hupper : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, A q ≤ J q.2) (hlower : ∀ c , 0 ≤ c →
      ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, c ≤ q.1 → Jc c q.2 ≤ A q) (hgap : ∀ c , 0 ≤ c → (∫⁻ ω, J ω^(2*ν/γ) ∂P).toReal-
      (∫⁻ ω, Jc c ω^(2*ν/γ) ∂P).toReal ≤ D*Real.exp (-γ*c)) :
    ∀ x , 1 ≤ x →
      |(((brownianMaximumReferenceLaw ν).prod P)
          {q | ENNReal.ofReal x < A q*ENNReal.ofReal (Real.exp (γ*q.1))}).toReal-
        x^(-(2*ν/γ))*(∫⁻ ω, J ω^(2*ν/γ) ∂P).toReal| ≤
          (D+3*K)*x^(-(2*ν/γ)-η) := by
  let μ := brownianMaximumReferenceLaw ν
  let  := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  have hp : 0 < 2*ν/γ := by positivity
  have hJf : ∀ᵐ ω ∂P, J ω ≠ ⊤ := by
    filter_upwards [ ae_lt_top' (hJ.pow_const r) hJr.ne ] with ω hω
    intro ht
    simp_all
  obtain ⟨f,hfm,hf0,hfe,hfMom⟩ := nonnegative_moment_version (P := P) (J := J) hJ hJf
  have hJcf (c : ℝ) : ∀ᵐ ω ∂P, Jc c ω ≠ ⊤ :=
    hJf.mono fun ω hω => ne_top_of_le_ne_top hω (hJcle c ω)
  choose fc hfcm hfc0 hfce hfcMom using
    fun c  => nonnegative_moment_version (P := P) (hJcm c) (hJcf c)
  have hJcMom (c s : ℝ) (hs : 0 ≤ s) :
      _ ≤ ∫⁻ ω, _ ∂P :=
    lintegral_mono fun ω => ENNReal.rpow_le_rpow (hJcle c ω) hs
  have hJcp c  :=
    (hJcMom c _ hp.le).trans_lt hJp
  have hJcr c  :=
    (hJcMom c r hr.le).trans_lt hJr
  have hfp := hfMom _ hp.le hJp
  have hfr := hfMom r hr.le hJr
  have hAfinite : ∀ᵐ q ∂μ.prod P, A q ≠ ⊤ := by
    filter_upwards [hupper, (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hJf ] with q hq hjq
    grind
  have hupper' : ∀ᵐ q ∂μ.prod P, (A q).toReal ≤ f q.2 := by
    filter_upwards [hupper, (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hJf , (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hfe ] with q hq hjq heq
    rw [heq]
    gcongr
  have hlower' c (hc : 0 ≤ c) :
      ∀ᵐ q ∂μ.prod P, c ≤ q.1 → fc c q.2 ≤ (A q).toReal := by
    filter_upwards [hlower c hc,hAfinite, (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae (hfce c) ] with q hq hAf heq
    intro hlevel
    rw [heq]
    exact ENNReal.toReal_mono hAf (hq hlevel)
  have hfcK c :  ∫ ω, fc c ω^r ∂P  ≤ K := by
    rw [(hfcMom c r hr.le (hJcr c)).2]
    exact (ENNReal.toReal_mono hJr.ne (hJcMom c r hr.le)).trans hJrK
  have hfgap c (hc : 0 ≤ c) :
       ∫ ω, f ω^(2*ν/γ) ∂P - ∫ ω, fc c ω^(2*ν/γ) ∂P  ≤ D*Real.exp (-γ*c) := by
    rw [hfp.2,(hfcMom c _ hp.le (hJcp c)).2]
    exact hgap c hc
  have hmodel : ∀ x : ℝ, 1 ≤ x → |(((brownianMaximumReferenceLaw ν).prod P) {q | x < ( fun q => (A q).toReal  : ℝ × Ω → ℝ) q*Real.exp (γ*q.1)}).toReal- x^(-(2*ν/γ))*(∫ ω, f ω^(2*ν/γ) ∂P)| ≤ (D+3*K)*x^(-(2*ν/γ)-η) := by
      intro x hx
      have hx0  := zero_lt_one.trans_le hx
      let c := a*Real.log x/γ
      have hc  := div_nonneg (mul_nonneg (hη.trans ha).le (Real.log_nonneg hx)) hγ.le
      have ht : |(((brownianMaximumReferenceLaw ν).prod P) {q | x < ( fun q => (A q).toReal  : ℝ × Ω → ℝ) q*Real.exp (γ*q.1)}).toReal - x^(-(2*ν/γ))*(∫ ω, f ω^(2*ν/γ) ∂P)| ≤ x^(-(2*ν/γ))*(D*Real.exp (-γ*c)) + x^(-r)*( ∫ ω, f ω^r ∂P + ∫ ω, ( fc c  : Ω → ℝ) ω^r ∂P ) + (x*Real.exp (-γ*c))^(-r)* ∫ ω, ( fc c  : Ω → ℝ) ω^r ∂P  := by
          have hJc  :=  (fun c x => hfcm c) c hc 
          have hJc0  :=  (fun c x => hfc0 c) c hc 
          have hpr : 2*ν/γ ≤ r :=  by nlinarith 
          have hJp  := hfp.1
          have hJcp : Integrable (fun ω => (fc c) ω^(2*ν/γ)) P :=  (fun c x => (hfcMom c (2 * ν / γ) (LT.lt.le hp) (hJcp c)).left) c hc 
          have hJr : Integrable (fun ω => f ω^r) P := hfr.1
          have hJcr : Integrable (fun ω => (fc c) ω^r) P :=  (fun c x => (hfcMom c r (LT.lt.le hr) (hJcr c)).left) c hc 
          have hlower : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, c ≤ q.1 → (fc c) q.2 ≤ ( fun q => (A q).toReal  : ℝ × Ω → ℝ) q :=  hlower' c hc 
          have hgap :  ∫ ω, f ω^(2*ν/γ) ∂P - ∫ ω, (fc c) ω^(2*ν/γ) ∂P  ≤ D*Real.exp (-γ*c) :=  hfgap c hc 
          let μ := brownianMaximumReferenceLaw ν
          let  := isProbabilityMeasure_brownianMaximumReferenceLaw hν
          have hs : (μ.prod P).real {q | x < ( fun q => (A q).toReal  : ℝ × Ω → ℝ) q*Real.exp (γ*q.1)} ≤ (μ.prod P).real {q | x < f q.2*Real.exp (γ*q.1)} ∧ (μ.prod P).real {q | x < ( fc c  : Ω → ℝ) q.2*Real.exp (γ*q.1)} - P.real {ω | x*Real.exp (-γ*c) < ( fc c  : Ω → ℝ) ω} ≤ (μ.prod P).real {q | x < ( fun q => (A q).toReal  : ℝ × Ω → ℝ) q*Real.exp (γ*q.1)} := by
              constructor
              · apply ENNReal.toReal_mono (by simp)
                apply measure_mono_ae
                filter_upwards [hupper'] with q hq
                intro he
                exact he.trans_le (mul_le_mul_of_nonneg_right hq (Real.exp_nonneg _))
              · let E := {q : ℝ × Ω | x < ( fun q => (A q).toReal  : ℝ × Ω → ℝ) q*Real.exp (γ*q.1)}
                let T := {ω | x*Real.exp (-γ*c) < ( fc c  : Ω → ℝ) ω}
                have hprob : (μ.prod P).real  {q : _ | x < _}  ≤ (μ.prod P).real (E ∪  Set.univ ×ˢ T ) :=
                  ENNReal.toReal_mono (by simp) (measure_mono_ae (by
                    filter_upwards [hlower] with q hq
                    intro he
                    by_cases hc : c ≤ q.1
                    · exact Or.inl (he.trans_le (mul_le_mul_of_nonneg_right (hq hc) (Real.exp_nonneg _)))
                    · have hh := mul_lt_mul_of_pos_right (he.trans_le
                      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                        (mul_le_mul_of_nonneg_left (lt_of_not_ge hc).le hγ.le)) (hJc0 q.2))) (Real.exp_pos (-γ*c))
                      rw [mul_assoc, ← Real.exp_add, show γ*c+ -γ*c  = 0 by ring, Real.exp_zero, mul_one] at hh
                      grind))
                have hu := measureReal_union_le (μ := μ.prod P) E (Set.univ ×ˢ T)
                have ht : (μ.prod P).real (Set.univ ×ˢ T) = P.real T := by
                  simp
                linarith
          have he := power_tail_le_moment (P := P) (A := ( fc c  : Ω → ℝ)) (r := r) (b := x*Real.exp (-γ*c)) hJc0 (by positivity) (by positivity) hJcr
          have hd := mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg hx0.le (-(2*ν/γ)))
          have hJi : 0 ≤ ∫ ω, f ω^r ∂P := integral_nonneg  fun ω => Real.rpow_nonneg (hf0 ω) r 
          have hJci : 0 ≤ ∫ ω, ( fc c  : Ω → ℝ) ω^r ∂P := integral_nonneg  fun ω => Real.rpow_nonneg (hJc0 ω) r 
          have hXr : 0 ≤ x^(-r) := Real.rpow_nonneg hx0.le _
          have hXc : 0 ≤ (x*Real.exp (-γ*c))^(-r) := Real.rpow_nonneg (by positivity) _
          have hXd : 0 ≤ x^(-(2*ν/γ))*(D*Real.exp (-γ*c)) := by positivity
          have h1 := (abs_le.mp (williams_pareto_tail_error (P := P) (A := f) (ν := ν) (γ := γ) (x := x) (r := r) hf0 hγ hν hx0 hfm hpr hJp hJr)).2
          have h2 := (abs_le.mp (williams_pareto_tail_error (P := P) (A := ( fc c  : Ω → ℝ)) (ν := ν) (γ := γ) (x := x) (r := r) hJc0 hγ hν hx0 hJc hpr hJcp hJcr)).1
          apply abs_le.mpr
          constructor
          · have hlower' := hs.2
            change  ((μ.prod P) _).toReal -
              (P _).toReal ≤
              ((μ.prod P) _).toReal at hlower'
            nlinarith
          · have hupper' := hs.1
            change ((μ.prod P) _).toReal ≤
              ((μ.prod P) _).toReal at hupper'
            nlinarith
      have hrate : x^(-( 2 * ν / γ  : ℝ))*(D*Real.exp (-γ*(a*Real.log x/γ))) + x^(-r)*(K+K) + (x*Real.exp (-γ*(a*Real.log x/γ)))^(-r)*K ≤ (D+K+2*K)*x^(-( 2 * ν / γ  : ℝ)-η) := by
          have hx0 : 0 < x := zero_lt_one.trans_le hx
          rw [show Real.exp (-γ*(a*Real.log x/γ)) = x^(-a) by
              grind [Real.rpow_def_of_pos]]
          have he1 : x^(-( 2 * ν / γ  : ℝ))*(D*x^(-a)) = D*x^(-( 2 * ν / γ  : ℝ)-a) := by
            simp [mul_left_comm, ← Real.rpow_add hx0, sub_eq_add_neg]
          have he2 : (x*x^(-a))^(-r) = x^(-(1-a)*r) := by
            nth_rw 1 [← Real.rpow_one x]
            rw [← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]
            congr 1
            ring
          rw [he1, he2]
          have hp1 : x^(-( 2 * ν / γ  : ℝ)-a) ≤ x^(-( 2 * ν / γ  : ℝ)-η) :=
            Real.rpow_le_rpow_of_exponent_le hx (by linarith)
          have ha0 : 0 < a := hη.trans ha
          have hp2 : x^(-r) ≤ x^(-( 2 * ν / γ  : ℝ)-η) :=
            Real.rpow_le_rpow_of_exponent_le hx (by nlinarith only [hpr,ha0,hr])
          have hp3 : x^(-(1-a)*r) ≤ x^(-( 2 * ν / γ  : ℝ)-η) :=
            Real.rpow_le_rpow_of_exponent_le hx (by linarith)
          have h1 := mul_le_mul_of_nonneg_left hp1 hD
          have h2 := mul_le_mul_of_nonneg_right hp2 (add_nonneg hK hK)
          have h3 := mul_le_mul_of_nonneg_right hp3 hK
          nlinarith only [h1,h2,h3]
      have hXr : 0 ≤ x^(-r) := Real.rpow_nonneg hx0.le _
      have hXc : 0 ≤ (x*Real.exp (-γ*c))^(-r) := Real.rpow_nonneg (by positivity) _
      have hjc := (fun c x => hfcK c) c hc
      nlinarith
  intro x hx
  have hevent : {q  | ENNReal.ofReal x < A q*ENNReal.ofReal (Real.exp (γ*q.1))}
      =ᵐ[μ.prod P] {q | x < (A q).toReal*Real.exp (γ*q.1)} := by
    filter_upwards [hAfinite] with q hq
    apply propext
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (ENNReal.mul_lt_top hq.lt_top ENNReal.ofReal_lt_top).ne,
      ENNReal.toReal_ofReal (zero_le_one.trans hx),ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [measure_congr hevent]
  grind

include hX hc

theorem source_williams_tail_uniform (hγ2 : γ < 2) {Kz : Set ℂ} (hKz : IsCompact Kz) (hz : ∀ z ∈ Kz, 2 ≤ ‖z‖) {Kα : Set ℝ} (hKα : IsCompact Kα) (hα : ∀ α ∈ Kα, γ/2 < α ∧ α < Q γ) {B : ℝ → Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hZ : IsLateralGMCOf P γ Z) (hData : ∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) {R : ℝ} (hb : 0 ≤ b) (hR : 0 < R) (hRbulk : R < 4/γ^2) {r : ℝ → ℝ} (hr : ∀ α ∈ Kα, 0 < r α ∧ r α ≤ R) (hpr : ∀ α ∈ Kα, reflectionExponent γ α+η < (1-a)*r α) :
    ∃ C , 0 ≤ C ∧ ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ f , 0 < f → f ≤ b →
      ∀ x , 1 ≤ x →
      |(((brownianMaximumReferenceLaw (Q γ-α)).prod (P.prod P))
        {q | ENNReal.ofReal x <
           ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2.2 z 0-γ^2*Real.log ‖z‖))*
            twoSidedReflectionCutMass γ q.1 (B α) Z q.2.1 *
              ENNReal.ofReal (Real.exp (γ*q.1))}).toReal -
          oneInsertionTailCoefficient γ α z f (reflectionBarR P γ α (B α) Z)*
            x^(-reflectionExponent γ α)| ≤ C*x^(-reflectionExponent γ α-η) := by
  let : IsProbabilityMeasure P := hX.1
  rcases Kα.eq_empty_or_nonempty with he | hn
  · grind
  obtain ⟨αlo,hαlo,hlo⟩ := hKα.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨αhi,hαhi,hhi⟩ := hKα.exists_isMaxOn hn continuous_id.continuousOn
  let ν₁ := Q γ-αhi
  let ν₂ := Q γ-αlo
  have hν₁ : 0 < ν₁ := sub_pos.mpr (hα αhi hαhi).2
  have hνrange (α : ℝ) (hαk : α ∈ Kα) : ν₁ ≤ Q γ-α ∧ Q γ-α ≤ ν₂ := by
    have h1 := hlo hαk
    have h2 := hhi hαk
    change αlo ≤ α at h1
    change α ≤ αhi at h2
    constructor <;> dsimp [ν₁,ν₂] <;> linarith only [h1,h2]
  let Kν := (fun α => Q γ-α) '' Kα
  let Kp := (fun α => reflectionExponent γ α) '' Kα
  have hKν : IsCompact Kν := hKα.image (continuous_const.sub continuous_id)
  have hKp : IsCompact Kp := hKα.image (by unfold reflectionExponent; fun_prop)
  let Bs := fun ν => B (Q γ-ν)
  have hBs (ν : ℝ) (hνk : ν ∈ Kν) :
      0 < ν ∧ IsTwoSidedConditionedBrownianProcess P (Bs ν) ν := by
    rcases hνk with ⟨α,hαk,rfl⟩
    refine ⟨sub_pos.mpr (hα α hαk).2,?_⟩
    simpa only [Bs,sub_sub_cancel] using (hData α hαk).1
  have hInd (ν : ℝ) (hνk : ν ∈ Kν) : IndepFun (Bs ν) Z P := by
    rcases hνk with ⟨α,hαk,rfl⟩
    simpa only [Bs,sub_sub_cancel] using (hData α hαk).2.2
  have hpK (p : ℝ) (hpk : p ∈ Kp) : 0 < p ∧ p < 4/γ^2 := by
    grind [residue_critical_order_bounds]
  obtain ⟨D,hD,hgap⟩ := reflectionMass_lastCut_bound hγ hγ2 Bs hZ hKν hKp hBs hInd hpK
  obtain ⟨L,hL,hPin⟩ := actual_prefactor_moment_uniform γ hc hX hKz hb hR hz
  obtain ⟨T,hT,hMass⟩ :=  show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ Kz, ∀ f : ℝ, 0 ≤ f → f ≤ b → ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ r : ℝ, 0 < r → r ≤ R → ∀ B : Ω → BrownianPath × BrownianPath, IsTwoSidedConditionedBrownianProcess P B ν → IndepFun B Z P →  ∫⁻ q : Ω × Ω, (ENNReal.ofReal (f*‖z‖^(-4 : ℝ)* Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*twoSidedReflectionMass γ B Z q.1)^r ∂P.prod P  ≤ C by
      let  := hX.1
      obtain ⟨L,hL,hPin⟩ := actual_prefactor_moment_uniform γ hc hX hKz hb hR hz
      obtain ⟨D,hD,hRef⟩ := twoSidedReflectionMass_rpow_lintegral_le_compact ν₂ hγ hR hν₁ hZ hRbulk
      refine ⟨D*L,ENNReal.mul_lt_top hD hL,?_⟩
      intro z hzk f hf hfb ν hνlo hνhi r hr hrR B hB hInd
      have hJbound := hRef ν hνlo hνhi r hr.le hrR B hB hInd
      change  ∫⁻ ω, _ ^ r ∂P  ≤ D at hJbound
      exact Eq.trans_le (by
              apply lintegral_congr
              intro q
              grind [ENNReal.mul_rpow_of_nonneg]) ((lintegral_prod_mul ((twoSidedReflectionMass_aemeasurable_of_lateral γ (aemeasurable_of_twoSidedConditioned hB) hZ).pow_const r) ((show Measurable _ by
          have hp : Measurable  fun ω => Xc ω z 0  :=
            (hc.1 0).comp (measurable_id.prodMk measurable_const)
          fun_prop).aemeasurable.pow_const r)).trans_le (mul_le_mul' hJbound (hPin z hzk f hf hfb r hr hrR))) 
  let C := L.toReal*D+3*T.toReal
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro z hzk α hαk f hf hfb x hx
  let p := reflectionExponent γ α
  let ν := Q γ-α
  have hν : 0 < ν := sub_pos.mpr (hα α hαk).2
  have hp : 0 < p := (hpK p ⟨α,hαk,rfl⟩).1
  have hrα := (hr α hαk).1
  have hpR : p ≤ R := by
    have ha0 := hη.trans ha
    have hprα := hpr α hαk
    have hrR := (hr α hαk).2
    nlinarith only [hprα,ha0,hη,hrα,hrR]
  let S := fun ω => ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
    Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))
  have hpin : Measurable  fun ω => Xc ω z 0  :=
    (hc.1 0).comp (measurable_id.prodMk measurable_const)
  have hS : Measurable S := (((hpin.const_mul γ).sub_const _).exp.const_mul _).ennreal_ofReal
  let J₀ := fun ω => twoSidedReflectionMass γ (B α) Z ω
  let Jc₀ := fun c ω => twoSidedReflectionCutMass γ c (B α) Z ω
  let J := fun q : Ω × Ω => S q.2*J₀ q.1
  let Jc := fun c (q : Ω × Ω) => S q.2*Jc₀ c q.1
  let A := fun q : ℝ ×  Ω × Ω  => Jc q.1 q.2
  have hB := aemeasurable_of_twoSidedConditioned (hData α hαk).1
  have hJ₀ : AEMeasurable J₀ P := twoSidedReflectionMass_aemeasurable_of_lateral γ hB hZ
  have hJc₀ (c : ℝ) : AEMeasurable (Jc₀ c) P :=
    twoSidedReflectionCutMass_aemeasurable (B α) Z γ c hB hZ.2.2.2.1 hZ.2.2.2.2.1
  have hJ : AEMeasurable J (P.prod P) :=
    (hS.aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving).mul
      (hJ₀.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving)
  have hJc (c : ℝ) : AEMeasurable (Jc c) (P.prod P) :=
    (hS.aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving).mul
      (by fun_prop)
  have hJcle (c : ℝ) (q : Ω × Ω) : Jc c q ≤ J q :=
    mul_le_mul' le_rfl (twoSidedReflectionCutMass_le_mass (B α) Z q.1 γ c)
  have hMom (s : ℝ) (hs : 0 < s) (hsR : s ≤ R) :  ∫⁻ q, J q^s ∂P.prod P  ≤ T :=
    hMass z hzk f hf.le hfb ν (hνrange α hαk).1 (hνrange α hαk).2 s hs hsR
      (B α) (hData α hαk).1 (hData α hαk).2.2
  have hJp :  ∫⁻ q, J q^p ∂P.prod P  < ⊤ := (hMom p hp hpR).trans_lt hT
  have hJr :  ∫⁻ q, J q^ r α  ∂P.prod P  < ⊤ := (hMom _ hrα (hr α hαk).2).trans_lt hT
  have hupper : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod (P.prod P), A q ≤ J q.2 :=
    ae_of_all _ fun q => hJcle q.1 q.2
  have hD₀ := (hData α hαk).1.2.1
  have hDL : HasLaw (fun ω => (B α ω).2) (P.map  fun ω => (B α ω).2 ) P := ⟨hD₀.1,rfl⟩
  have hDL' := hDL.comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
  have hD' : IsNegativeConditionedBrownianProcess (P.prod P) (fun q => (B α q.1).2) ν :=
    ⟨hDL'.aemeasurable,by
      change IsNegativeConditionedBrownianLaw ν
        ((P.prod P).map ((fun ω => (B α ω).2) ∘ Prod.fst))
      rw [hDL'.map_eq]
      exact hD₀.2⟩
  have hlower (c : ℝ) (_hc : 0 ≤ c) :
      ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod (P.prod P), c ≤ q.1 → Jc c q.2 ≤ A q := by
    filter_upwards [source_last_exit_mono_prod_ae c hν hD'] with q hq
    intro hcq
    exact mul_le_mul' le_rfl (reflection_cut_mass_le_of_last_exit_le q.2.1 γ Z (hq hcq))
  have hGap (c : ℝ) (hc0 : 0 ≤ c) :
      (∫⁻ q, J q^p ∂P.prod P).toReal-(∫⁻ q, Jc c q^p ∂P.prod P).toReal ≤
         L.toReal*D *Real.exp (-γ*c) := by
    have hSbound := ENNReal.toReal_mono hL.ne (hPin z hzk f hf.le hfb p hp hpR)
    have hG := (hgap ν ⟨α,hαk,rfl⟩ p ⟨α,hαk,rfl⟩ c hc0).2
    simp only [Bs,ν,sub_sub_cancel] at hG
    have hprod (A : Ω → ℝ≥0∞) (hA : AEMeasurable A P) :
        (∫⁻ q : Ω × Ω, (S q.2*A q.1)^p ∂P.prod P).toReal =
          (∫⁻ ω, S ω^p ∂P).toReal*(∫⁻ ω, A ω^p ∂P).toReal := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,mul_comm (S _ ^ p)]
      rw [lintegral_prod_mul (hA.pow_const p) (hS.aemeasurable.pow_const p),ENNReal.toReal_mul,mul_comm]
    rw [hprod J₀ hJ₀,hprod (Jc₀ c) (hJc₀ c),← mul_sub]
    calc
      _ ≤ (∫⁻ ω, S ω^p ∂P).toReal*(D*Real.exp (-γ*c)) :=
        mul_le_mul_of_nonneg_left hG ENNReal.toReal_nonneg
      _ ≤ L.toReal*(D*Real.exp (-γ*c)) :=
        mul_le_mul_of_nonneg_right hSbound (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hmodel := williams_ennreal_model_tail_bound hJ hγ hν hrα hη ha hJc hJcle (hpr α hαk) (by positivity) ENNReal.toReal_nonneg hJp hJr (ENNReal.toReal_mono hT.ne (hMom _ hrα (hr α hαk).2)) hupper hlower hGap x hx
  have hCoefficient : (∫⁻ q, J q^p ∂P.prod P).toReal =
      oneInsertionTailCoefficient γ α z f (reflectionBarR P γ α (B α) Z) := by
    have hprod :  ∫⁻ q, J q^p ∂P.prod P  =
        (∫⁻ ω, J₀ ω^p ∂P)* ∫⁻ ω, S ω^p ∂P  := by
      simp_rw [J,ENNReal.mul_rpow_of_nonneg _ _ hp.le,mul_comm (S _^p)]
      exact lintegral_prod_mul (hJ₀.pow_const p) (hS.aemeasurable.pow_const p)
    rw [hprod,ENNReal.toReal_mul,actual_prefactor_critical_moment hX hc (hz z hzk) α hγ.ne' hf]
    change  reflectionBarR P γ α (B α) Z *(‖z‖^(-4*α*(Q γ-α))*f^p) = _
    unfold oneInsertionTailCoefficient
    simp only [Real.rpow_eq_pow]
    dsimp only [p]
    ring
  change |(((brownianMaximumReferenceLaw ν).prod (P.prod P))
    {q | ENNReal.ofReal x < A q*ENNReal.ofReal (Real.exp (γ*q.1))}).toReal-
    x^(-p)*(∫⁻ q, J q^p ∂P.prod P).toReal| ≤ (L.toReal*D+3*T.toReal)*x^(-p-η) at hmodel
  grind

end DOZZ.Proofs

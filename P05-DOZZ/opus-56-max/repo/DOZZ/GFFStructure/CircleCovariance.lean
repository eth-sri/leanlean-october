module

public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GFFStructure.HolderVersions
import DOZZ.GFF.RadialEnergy
import DOZZ.GFFStructure.CirclePotential
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal Interval

namespace DOZZ.Proofs

variable {Ω : Type*} {d : ℝ} [MeasurableSpace Ω] {P : Measure Ω} (x z : ℂ) {X : Ω → Distr}
  {R a : ℝ} {Xc : Ω → ℂ → ℝ → ℝ} (y : ℂ) (hX : IsEquatorGFF P X) (r : ℝ) (hr : 0 ≤ r) {b : ℝ}
  (hc : IsCircleAverage P X Xc) {t : ℝ} (g : TestFn) (hb : 0 < b) (s : ℝ)

/-- Absolute logarithmic sections have a uniform bound for poles in a fixed planar ball. -/
theorem integral_abs_log_circle_le (hz : ‖z‖ ≤ R) :
     ∫ w, |Real.log ‖z - w‖| ∂circleMeasure x r  ≤
      2 * Real.log (max 1 (R + ‖x‖ + Real.exp (-r))) + r := by
  let _ := circleMeasure_isProbability x r
  let L := Real.log (max 1 (R + ‖x‖ + Real.exp (-r)))
  have hL : 0 ≤ L := Real.log_nonneg (by simp)
  have hi : Integrable (fun w => Real.log ‖z - w‖) (circleMeasure x r) := by
    simpa only [norm_sub_rev z] using integrable_log_norm_sub_circleMeasure ..
  have hup : ∀ᵐ w ∂circleMeasure x r, |Real.log ‖z - w‖| ≤ 2 * L - Real.log ‖z - w‖ := by
    filter_upwards [ae_norm_sub_center_circleMeasure ..] with w hw
    have hwbound : ‖w‖ ≤ ‖x‖ + Real.exp (-r) := by
      calc
        _ = ‖(w - x) + x‖ := by simp
        _ ≤ _ := (norm_add_le _ _).trans_eq (by grind)
    have hlog : Real.log ‖z - w‖ ≤ L := by
      by_cases hzero : ‖z - w‖ = 0
      · simp_all
      · exact Real.log_le_log (by positivity) ((norm_sub_le _ _).trans ((add_le_add hz hwbound).trans
                                                                            (by grind)))
    grind
  have hbound := integral_mono_ae hi.norm (by fun_prop) hup
  simp at hbound
  rw [integral_sub (by fun_prop) hi, integral_const, probReal_univ, one_smul,
    integral_log_norm_rev_sub_circleMeasure] at hbound
  have hlow := Real.log_le_log (Real.exp_pos _) (le_max_left (Real.exp (-r)) ‖x - z‖)
  grind [Real.log_exp]

/-- A smooth compact test times the circle kernel is absolutely product-integrable. -/
theorem integrable_test_circleKernel (f : TestFn) :
    Integrable (fun p  => f p.1 * gffKernel p.1 p.2)
      (volume.prod (circleMeasure x r)) := by
  let _ := circleMeasure_isProbability x r
  obtain ⟨R, _, hR⟩ := f.hasCompactSupport.isBounded.exists_pos_norm_le
  let C := 2 * Real.log (max 1 (R + ‖x‖ + Real.exp (-r))) + r +
    Real.log (max 1 R) +  ∫ w, Real.log (normPlus w) ∂circleMeasure x r 
  have hm : Measurable  fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2  := by
    fun_prop [gffKernel, normPlus]
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun z =>
   (integrable_gffKernel_circleMeasure ..).const_mul (f z), ?_⟩
  apply ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.mul_const |C|).mono' hm.norm.aestronglyMeasurable.integral_prod_right'
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hz : f z = 0
  · simp [hz]
  · exact (Eq.trans_le (by
simp_rw [norm_mul, Real.norm_eq_abs]
rw [integral_const_mul]) (mul_le_mul_of_nonneg_left ((show (∫ w, |gffKernel z w| ∂circleMeasure x r) ≤ 2 * Real.log (max 1 (R + ‖x‖ + Real.exp (-r))) + r + Real.log (max 1 R) + (∫ w, Real.log (normPlus w) ∂circleMeasure x r) by
        have hz := (hR z (subset_tsupport f hz))
        let _ := circleMeasure_isProbability x r
        have hlog : Integrable (fun w => Real.log ‖z - w‖) (circleMeasure x r) := by
          simpa only [norm_sub_rev z] using integrable_log_norm_sub_circleMeasure ..
        have hpin := integrable_log_normPlus_circleMeasure x r
        have hzc : Integrable (fun _ : ℂ => Real.log (normPlus z)) (circleMeasure x r) := integrable_const _
        have hpoint w : |gffKernel z w| ≤ |Real.log ‖z - w‖| + Real.log (normPlus z) +
            Real.log (normPlus w) := by
          grind [normPlus, gffKernel, Real.log_nonneg]
        have hbound := integral_mono_ae (integrable_gffKernel_circleMeasure ..).norm
          ((hlog.norm.add hzc).add hpin) (Filter.Eventually.of_forall hpoint)
        have hfirst := integral_add hlog.norm hzc
        have hsecond := integral_add (hlog.norm.add hzc) hpin
        simp only [Pi.add_apply, Real.norm_eq_abs] at hfirst hsecond hbound
        rw [hsecond, hfirst, integral_const, probReal_univ, one_smul] at hbound
        have hzlog : Real.log (normPlus z) ≤ Real.log (max 1 R) := by
          apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left ..))
          gcongr
        have hraw := integral_abs_log_circle_le x z r hz
        linarith).trans (le_abs_self C)) (abs_nonneg _))).trans_eq (by rfl)

/-- The pinned kernel is symmetric, including on its diagonal. -/
theorem gffKernel_comm (w : ℂ) : gffKernel z w = gffKernel w z := by
  grind [gffKernel, norm_sub_rev]

/-- Absolute integrability identifies the two mixed circle/test energy orders. -/
theorem circleCross_eq_integral_testKernel (f : TestFn) :
    circleCross x r f = ∫ w, ∫ z, gffKernel w z * f z ∂volume ∂circleMeasure x r := by
  let _ := circleMeasure_isProbability x r
  unfold circleCross
  calc
    _ = ∫ z, ∫ w, f z * gffKernel z w ∂circleMeasure x r := by simp_rw [integral_const_mul]
    _ = _ := (integral_integral_swap (integrable_test_circleKernel x r f)).trans (by
          grind [gffKernel_comm])

/-- The test covariance is integration of the continuous test potential against the first test. -/
theorem gffCov_eq_integral_testKernel (f : TestFn) :
    gffCov f g = ∫ z, f z *  ∫ w, gffKernel z w * g w  := by
  unfold gffCov
  simp_rw [← integral_const_mul]
  ring_nf

include hX hc

/-- Every mixed circle/test covariance is the mixed energy `DOZZ.circleCross`, on the given
probability space and for the original distribution-valued realization. -/
theorem circleAverage_test_covariance :
    covariance (fun ω => Xc ω x r) (fun ω => X ω g) P = circleCross x r g := by
  let _ := hX.1
  obtain ⟨f, hg, hw⟩ := exists_testFn_circleEnergyGap_and_integral_tendsto x r
  have hweak := hw _ (continuous_testKernelPotential g)
  simp_rw [← gffCov_eq_integral_testKernel] at hweak
  have hcov := tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX _) (fun _ => equatorGFF_test_memLp X hX g)
    (hc.2.1 x r) (equatorGFF_test_memLp X hX g) (hc.2.2 x r f hg) (by simp)
  simp_rw [equatorGFF_test_covariance X hX] at hcov
  rw [circleCross_eq_integral_testKernel]
  exact tendsto_nhds_unique hcov hweak

/-- All circle/circle covariances are the double-circle kernel energy, before evaluation of
its intersecting-circle Fourier series. -/
theorem circleAverage_covariance_integral :
    covariance (fun ω => Xc ω x r) (fun ω => Xc ω y s) P =
      ∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure x r := by
  let _ := hX.1
  obtain ⟨f, hg, hcross⟩ := exists_testFn_circleEnergyGap_and_cross_tendsto x r
  have hl := tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX _) (fun _ => hc.2.1 y s)
    (hc.2.1 x r) (hc.2.1 y s) (hc.2.2 x r f hg) (by simp)
  have hval n : covariance (fun ω => X ω (f n)) (fun ω => Xc ω y s) P = circleCross y s (f n) := by
    grind [covariance_comm, circleAverage_test_covariance]
  simp_rw [hval] at hl
  exact tendsto_nhds_unique hl (hcross ..)

omit hX hc in
include hr in
/-- Inner origin circles are orthogonal to tests supported outside the unit disk. -/
theorem circleCross_origin_exterior_eq_zero {f : TestFn} (hs : tsupport f ⊆ {w  | 1 ≤ ‖w‖}) : circleCross 0 r f = 0 := by
  unfold circleCross
  simp_rw [integral_gffKernel_circleMeasure]
  rw [integral_log_normPlus_circleMeasure_origin_eq_max, max_eq_left (neg_nonpos.mpr hr)]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hz : f z = 0
  · simp [hz]
  · have hn : 1 ≤ ‖z‖ := hs (subset_tsupport f hz)
    simp only [zero_sub, norm_neg, Pi.zero_apply, max_eq_right ((exp_neg_le_one _ hr).trans hn), normPlus, max_eq_right hn, neg_add_cancel,
      add_zero, mul_zero]

/-- Two independent radial finite-dimensional Brownian laws for every witness, and the inner path
independent of the exterior field on `{‖w‖ ≥ 1}` ([KRV, Remark 2.2]); used in [KRV, §10.2]. -/
theorem circleAverage_origin_preBrownian :
    IsPreBrownianReal (fun t  => fun ω => Xc ω 0 t) P ∧
    IsPreBrownianReal (fun t  => fun ω => Xc ω 0 (-t)) P ∧
    IndepFun (fun ω => fun t : ℝ≥0 => Xc ω 0 t)
      (fun ω => fun t : ℝ≥0 => Xc ω 0 (-t)) P ∧
    IndepFun (fun ω => fun t : ℝ≥0 => Xc ω 0 t)
      (fun ω => fun f : {f : TestFn // tsupport f ⊆ {w : ℂ | 1 ≤ ‖w‖}} => X ω f.val) P := by
  have hG := (circleAverage_isGaussianProcess P X Xc hX hc).1
  have hmean := (circleAverage_isGaussianProcess P X Xc hX hc).2
  refine ⟨preBrownian_of_gaussian_min_covariance _ (hG.comp_right fun t : ℝ≥0 => ((0 : ℂ), (t : ℝ))) (fun t => hmean ..) ?_,
    preBrownian_of_gaussian_min_covariance _ (hG.comp_right fun t : ℝ≥0 => ((0 : ℂ), -(t : ℝ))) (fun t => hmean ..) ?_, ?_, ?_⟩
  · intro t u
    rw [(fun x y r => circleAverage_covariance_integral x y hX r hc),
      integral_integral_gffKernel_origin_nonneg _ t.coe_nonneg u.coe_nonneg]
  · intro t u
    rw [(fun x y r => circleAverage_covariance_integral x y hX r hc),
      show (∫ z, ∫ w, gffKernel .. ∂circleMeasure .. ∂circleMeasure ..) = min (↑t) (↑u) by
        rw [integral_integral_gffKernel_origin, neg_neg, neg_neg,
          max_eq_right t.coe_nonneg, max_eq_right u.coe_nonneg]
        grind]
  · apply (show IsGaussianProcess
        (Sum.elim (fun t : ℝ≥0 => fun ω => Xc ω 0 t)
          fun t : ℝ≥0 => fun ω => Xc ω 0 (-(t : ℝ))) P by
        convert hG.comp_right (Sum.elim
          (fun t : ℝ≥0 => ((0 : ℂ), (t : ℝ)))
          fun t : ℝ≥0 => ((0 : ℂ), -(t : ℝ))) using 1
        grind).indepFun_of_covariance_eq_zero
      (fun t => (hc.2.1 0 t).aemeasurable)
      fun t => (hc.2.1 0 _).aemeasurable
    intro t u
    rw [(fun x y r => circleAverage_covariance_integral x y hX r hc),
      show (∫ z, ∫ w, gffKernel .. ∂circleMeasure .. ∂circleMeasure ..) = 0 by
        rw [integral_integral_gffKernel_origin, neg_neg, max_eq_left (neg_nonpos.mpr t.coe_nonneg),
          max_eq_right u.coe_nonneg, min_eq_right (le_trans (neg_nonpos.mpr u.coe_nonneg) t.coe_nonneg)]
        ring]
  · let E := {f : TestFn // tsupport f ⊆ {w  | 1 ≤ ‖w‖}}
    apply (show IsGaussianProcess
        (Sum.elim (fun t : ℝ≥0 => fun ω => Xc ω 0 t)
          fun f : E => fun ω => X ω f.val) P by
        convert (circleAverage_tests_isGaussianProcess X Xc hX hc).comp_right
          (Sum.elim (fun t : ℝ≥0 => Sum.inl ((0 : ℂ), (t : ℝ)))
            fun f : E => Sum.inr f.val) using 1
        grind).indepFun_of_covariance_eq_zero
      (fun t => (hc.2.1 0 t).aemeasurable)
      fun f => (equatorGFF_test_memLp X hX f.val).aemeasurable
    intro t f
    rw [(fun x r => circleAverage_test_covariance x hX r hc),
      circleCross_origin_exterior_eq_zero _ t.coe_nonneg f.property]

include hr

/-- The elementary exterior-center covariance is valid for the actual witness. -/
theorem circleAverage_covariance_exterior (hx : 2 ≤ ‖x‖) (hs : 0 ≤ s) :
    covariance (fun ω => Xc ω x r) (fun ω => Xc ω x s) P = min r s + 2 * Real.log ‖x‖ := by
  let _ := circleMeasure_isProbability x r
  rw [ fun x y r => circleAverage_covariance_integral x y hX r hc ]
  simp_rw [integral_gffKernel_circleMeasure, integral_log_normPlus_circleMeasure_exterior _ _ ((add_le_add le_rfl (exp_neg_le_one _ hs)).trans (by simpa only [one_add_one_eq_two] using hx))]
  rw [integral_congr_ae (by
      filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
      rw [norm_sub_rev, hz])]
  have hpin := integrable_log_normPlus_circleMeasure x r
  have hfirst := integral_add (integrable_const (-Real.log (max (Real.exp (-s)) (Real.exp (-r))))) hpin
  have hsecond := integral_add
    ((integrable_const (-Real.log (max (Real.exp (-s)) (Real.exp (-r))))).add hpin)
    (integrable_const (Real.log ‖x‖))
  simp only [Pi.add_apply] at hfirst hsecond
  rw [hsecond, hfirst, integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_log_normPlus_circleMeasure_exterior _ _ ((add_le_add le_rfl (exp_neg_le_one _ hr)).trans (by grind))]
  grind [integral_integral_log_norm_concentric_eq_neg_min, integral_integral_log_norm_concentric]

omit hX hc hr

/-- Integrating the continuous one-circle potential separates the two pinning terms. -/
theorem integral_integral_gffKernel_eq_logmax :
     ∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure x r  =
      - ∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r  +
         ∫ z, Real.log (normPlus z) ∂circleMeasure x r  +
         ∫ w, Real.log (normPlus w) ∂circleMeasure y s  := by
  let _ := circleMeasure_isProbability x r
  simp_rw [integral_gffKernel_circleMeasure]
  have hlog : Continuous  fun z : ℂ => Real.log (max (Real.exp (-s)) ‖y - z‖)  :=
    (continuous_const.max (by fun_prop)).log
      fun _ => ne_of_gt (by positivity)
  have hi := integrable_circleMeasure_of_circleIntegrable x r hlog.measurable hlog.continuousOn.circleIntegrable'
  have hp := integrable_log_normPlus_circleMeasure x r
  have hfirst := integral_add hi.neg hp
  have hsecond := integral_add (hi.neg.add hp)
    (integrable_const (∫ w, Real.log (normPlus w) ∂circleMeasure y s))
  simp_all [integral_neg]

/-- Rotating the parameter by the center displacement's argument removes its phase. -/
theorem norm_circleMap_sub_phase :
    ‖circleMap x a (t + Complex.arg (x-y)) - y‖ =
      ‖ ‖x-y‖ +a*Complex.exp (t*Complex.I)‖ := by
  have heq : circleMap x a (t+Complex.arg (x-y)) - y =
      Complex.exp ( Complex.arg (x-y) *Complex.I) *
        ( ‖x-y‖ +a*Complex.exp (t*Complex.I)) := by
    rw [circleMap]
    push_cast
    grind [add_mul, Complex.exp_add, Complex.norm_mul_exp_arg_mul_I]
  simp_all

/-- Reflection in the real axis preserves the canonical circle-distance norm. -/
theorem norm_circleLogSection_reflection :
    ‖d+a*Complex.exp ((2*Real.pi-t : ℝ)*Complex.I)‖ =
      ‖d+a*Complex.exp (t*Complex.I)‖ := by
  have h1 := norm_circleLogSection_sq (d := d) (a := a) (2*Real.pi-t)
  have h2 := norm_circleLogSection_sq (d := d) (a := a) t
  rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero] at h1
  nlinarith [norm_nonneg (d+a*Complex.exp ((2*Real.pi-t : ℝ)*Complex.I)),
    norm_nonneg (d+a*Complex.exp (t*Complex.I))]

include hb in
/-- The full canonical clipped circle integral is twice its upper-semicircle integral. -/
theorem integral_clipped_circleLog_full :
     ∫ t in 0..2*Real.pi, Real.log
      (max b ‖d+a*Complex.exp (t*Complex.I)‖)  =
      2* ∫ t in 0..Real.pi, Real.log
        (max b ‖d+a*Complex.exp (t*Complex.I)‖)  := by
  let f : ℝ → ℝ := fun t => Real.log
    (max b ‖d+(a : ℂ)*Complex.exp ((t : ℂ)*Complex.I)‖)
  have hf : Continuous f := by
    apply Continuous.log (by fun_prop)
    grind
  have hreflect t : f (2*Real.pi-t) = f t := by
    grind [norm_circleLogSection_reflection]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..)
    (hf.intervalIntegrable ..), show  ∫ t in Real.pi..2*Real.pi, f t  = ∫ t in 0..Real.pi, f t by
      have h := intervalIntegral.integral_comp_sub_left f (a := 0) (b := Real.pi) (2*Real.pi)
      simp only [show 2*Real.pi-Real.pi = Real.pi by ring, sub_zero, hreflect] at h
      grind]
  ring

/-- The distance to a pole on a circle is at most center distance plus radius. -/
theorem ae_norm_sub_le_center_add_circleMeasure :
    ∀ᵐ w ∂circleMeasure x r, ‖w-y‖ ≤ ‖x-y‖ + Real.exp (-r) := by
  filter_upwards [ae_norm_sub_center_circleMeasure ..] with w hw
  calc
    _ ≤ ‖w-x‖+‖x-y‖ := Eq.trans_le (by simp) (norm_add_le _ _)
    _ = _ := by grind

/-- Every clipped one-circle logarithmic potential agrees with the literal formula
`DOZZ.circleLogPotential`. -/
theorem integral_logmax_circleMeasure_eq_closed :
     ∫ w, Real.log (max b ‖w-y‖) ∂circleMeasure x r  =
      circleLogPotential ‖x-y‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ := by
  let _ := circleMeasure_isProbability x r
  by_cases hxy : x = y
  · subst y
    rw [sub_self, nnnorm_zero, circleLogPotential_zero]
    have heq : (fun w  => Real.log (max b ‖w-x‖)) =ᵐ[circleMeasure x r]
        fun _ => Real.log (max b (Real.exp (-r))) := by
      filter_upwards [ae_norm_sub_center_circleMeasure ..] with w hw
      grind
    simp [integral_congr_ae heq, max_comm]
  have hd : ‖x-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  by_cases hcontain : ‖x-y‖+Real.exp (-r) ≤ b
  · rw [circleLogPotential_of_add_le (d := ‖x-y‖₊)
      ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ hcontain]
    have heq : (fun w  => Real.log (max b ‖w-y‖)) =ᵐ[circleMeasure x r]
        fun _ => Real.log b := by
      filter_upwards [ae_norm_sub_le_center_add_circleMeasure x y r] with w hw
      grind
    simp [integral_congr_ae heq]
  by_cases hnon : b ≤ |‖x-y‖-Real.exp (-r)|
  · rw [circleLogPotential_of_le_abs_sub (d := ‖x-y‖₊)
      ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ hd hnon hcontain]
    have heq : (fun w  => Real.log (max b ‖w-y‖)) =ᵐ[circleMeasure x r]
        fun w => Real.log ‖w-y‖ := by
      filter_upwards [ show ∀ᵐ w ∂circleMeasure .., |‖x-y‖-Real.exp (-r)| ≤ ‖w-y‖ by
          filter_upwards [ae_norm_sub_center_circleMeasure ..] with w hw
          have h := abs_norm_sub_norm_le (x-y) (x-w)
          grind [norm_sub_rev] ] with w hw
      grind
    simp [integral_congr_ae heq, integral_log_norm_sub_circleMeasure, max_comm]
  · rw [show  ∫ w, Real.log _ ∂circleMeasure ..  =  1/Real.pi * ∫ t in 0..Real.pi, Real.log _  by
        rw [integral_circleMeasure_eq_circleAverage x r ((continuous_const.max (by fun_prop)).log
                                                           fun _ => (hb.trans_le (by simp)).ne').measurable,
          Real.circleAverage_eq_integral_add (Complex.arg (x-y))]
        simp_rw [norm_circleMap_sub_phase]
        rw [integral_clipped_circleLog_full hb, smul_eq_mul]
        ring,
      clipped_circleLog_integral_intersection (by positivity)
        (Real.exp_pos _) hb (lt_of_not_ge hcontain) (lt_of_not_ge hnon)]
    simp [circleLogPotential, hd, hcontain, hnon, circleLogSeriesTerm]

/-- The regular equator pin is the same clipped circle potential with unit clipping radius. -/
theorem integral_log_normPlus_circleMeasure_eq_closed :
     ∫ w, Real.log (normPlus w) ∂circleMeasure x r  =
      circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
  simpa only [sub_zero, normPlus] using
    integral_logmax_circleMeasure_eq_closed x 0 r zero_lt_one

include hX hc

/-- The exact all-center circle-average covariance, including intersecting and tangent circles. -/
theorem circleAverage_covariance :
    covariance (fun ω => Xc ω x r) (fun ω => Xc ω y s) P =
      -circleLogPotential ‖x - y‖₊
          ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨Real.exp (-s), Real.exp_pos _⟩ +
        circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ +
        circleLogPotential ‖y‖₊ ⟨Real.exp (-s), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
  rw [circleAverage_covariance_integral x y hX r hc s,
    integral_integral_gffKernel_eq_logmax]
  grind [norm_sub_rev, integral_logmax_circleMeasure_eq_closed, integral_log_normPlus_circleMeasure_eq_closed]

end DOZZ.Proofs

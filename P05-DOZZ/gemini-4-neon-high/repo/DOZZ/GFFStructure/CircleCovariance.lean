/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GFFStructure.CircleLogSeries

/-!
# Identification of circle covariances
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal Interval

namespace DOZZ.Proofs

/-- Absolute logarithmic sections have a uniform bound for poles in a fixed planar ball. -/
theorem integral_abs_log_circle_le (x z : ℂ) (r R : ℝ) (hz : ‖z‖ ≤ R) :
    (∫ w, |Real.log ‖z - w‖| ∂circleMeasure x r) ≤
      2 * Real.log (max 1 (R + ‖x‖ + Real.exp (-r))) + r := by
  let _ := circleMeasure_isProbability x r
  set L := Real.log (max 1 (R + ‖x‖ + Real.exp (-r)))
  have hL : 0 ≤ L := Real.log_nonneg (le_max_left _ _)
  have hi : Integrable (fun w => Real.log ‖z - w‖) (circleMeasure x r) := by
    simpa only [norm_sub_rev z] using integrable_log_norm_sub_circleMeasure x z r
  have hup : ∀ᵐ w ∂circleMeasure x r, |Real.log ‖z - w‖| ≤ 2 * L - Real.log ‖z - w‖ :=
    (ae_norm_sub_center_circleMeasure x r).mono fun w hw => by
      dsimp only at hw
      have hwbound : ‖w‖ ≤ ‖x‖ + Real.exp (-r) := by
        calc ‖w‖ = ‖(w - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - x‖ + ‖x‖ := norm_add_le _ _
          _ = _ := by rw [hw]; ring
      have hd : ‖z - w‖ ≤ max 1 (R + ‖x‖ + Real.exp (-r)) :=
        (norm_sub_le _ _).trans ((add_le_add hz hwbound).trans (by simpa only [add_assoc] using le_max_right 1 _))
      have hlog : Real.log ‖z - w‖ ≤ L := by
        by_cases h0 : ‖z - w‖ = 0
        · simpa only [h0, Real.log_zero] using hL
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hd
      rcases le_total 0 (Real.log ‖z - w‖) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
  have hbound := integral_mono_ae hi.norm ((integrable_const (2 * L)).sub hi) hup
  have hsub := integral_sub (integrable_const (2 * L)) hi
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hbound
  rw [hsub, integral_const, probReal_univ, one_smul, integral_log_norm_rev_sub_circleMeasure] at hbound
  have hlow := Real.log_le_log (Real.exp_pos (-r)) (le_max_left (Real.exp (-r)) ‖x - z‖)
  rw [Real.log_exp] at hlow
  linarith

/-- A smooth compact test times the circle kernel is absolutely product-integrable. -/
theorem integrable_test_circleKernel (x : ℂ) (r : ℝ) (f : TestFn) :
    Integrable (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2)
      ((volume : Measure ℂ).prod (circleMeasure x r)) := by
  let _ := circleMeasure_isProbability x r
  obtain ⟨R, _, hR⟩ := f.hasCompactSupport.isBounded.exists_pos_norm_le
  set C := 2 * Real.log (max 1 (R + ‖x‖ + Real.exp (-r))) + r +
    Real.log (max 1 R) + (∫ w, Real.log (normPlus w) ∂circleMeasure x r)
  have hm : Measurable (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2) := by fun_prop [gffKernel, normPlus]
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun z => (integrable_gffKernel_circleMeasure x z r).const_mul (f z), ?_⟩
  refine ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.mul_const |C|).mono'
    hm.norm.aestronglyMeasurable.integral_prod_right' (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  by_cases hz : f z = 0
  · simp [hz]
  · have hzR : ‖z‖ ≤ R := hR z (subset_tsupport f hz)
    have hlog : Integrable (fun w => Real.log ‖z - w‖) (circleMeasure x r) := by
      simpa only [norm_sub_rev z] using integrable_log_norm_sub_circleMeasure x z r
    have hpin := integrable_log_normPlus_circleMeasure x r
    have hzc : Integrable (fun _ : ℂ => Real.log (normPlus z)) (circleMeasure x r) := integrable_const _
    have hznon : 0 ≤ Real.log (normPlus z) := Real.log_nonneg (le_max_left _ _)
    have hb : (∫ w, |gffKernel z w| ∂circleMeasure x r) ≤ C := by
      have h1 := integral_mono_ae (integrable_gffKernel_circleMeasure x z r).norm ((hlog.norm.add hzc).add hpin)
        (ae_of_all _ fun w => by
          dsimp only [Pi.add_apply]
          have hwnon : 0 ≤ Real.log (normPlus w) := Real.log_nonneg (le_max_left _ _)
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          unfold gffKernel
          refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans_eq ?_)
          rw [abs_neg, abs_of_nonneg hznon, abs_of_nonneg hwnon])
      have ha1 := integral_add hlog.norm hzc
      have ha2 := integral_add (hlog.norm.add hzc) hpin
      simp only [Pi.add_apply, Real.norm_eq_abs] at ha1 ha2 h1
      rw [ha2, ha1, integral_const, probReal_univ, one_smul] at h1
      have hzlog : Real.log (normPlus z) ≤ Real.log (max 1 R) :=
        Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max le_rfl hzR)
      linarith [integral_abs_log_circle_le x z r R hzR]
    calc (∫ w, ‖f z * gffKernel z w‖ ∂circleMeasure x r)
        = |f z| * (∫ w, |gffKernel z w| ∂circleMeasure x r) := by
          simp_rw [norm_mul, Real.norm_eq_abs]; rw [integral_const_mul]
      _ ≤ |f z| * |C| := mul_le_mul_of_nonneg_left (hb.trans (le_abs_self C)) (abs_nonneg _)
      _ = ‖f z‖ * |C| := by rw [Real.norm_eq_abs]

/-- The pinned kernel is symmetric, including on its diagonal. -/
theorem gffKernel_comm (z w : ℂ) : gffKernel z w = gffKernel w z := by
  unfold gffKernel; rw [norm_sub_rev]; ring

/-- Absolute integrability identifies the two mixed circle/test energy orders. -/
theorem circleCross_eq_integral_testKernel (x : ℂ) (r : ℝ) (f : TestFn) :
    circleCross x r f = ∫ w, ∫ z, gffKernel w z * f z ∂volume ∂circleMeasure x r := by
  let _ := circleMeasure_isProbability x r
  unfold circleCross
  calc _ = ∫ z, ∫ w, f z * gffKernel z w ∂circleMeasure x r := by simp_rw [integral_const_mul]
    _ = ∫ w, ∫ z, f z * gffKernel z w ∂volume ∂circleMeasure x r := integral_integral_swap (integrable_test_circleKernel x r f)
    _ = _ := integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [gffKernel_comm z w, mul_comm]))

/-- The test covariance is integration of the continuous test potential against the first test. -/
theorem gffCov_eq_integral_testKernel (f g : TestFn) :
    gffCov f g = ∫ z, f z * (∫ w, gffKernel z w * g w) := by
  unfold gffCov; simp_rw [← integral_const_mul]; congr 1; funext z; congr 1; funext w; ring

/-- Every mixed circle/test covariance is the mixed energy `DOZZ.circleCross`, on the given
probability space and for the original distribution-valued realization. -/
theorem circleAverage_test_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) (g : TestFn) :
    covariance (fun ω => Xc ω x r) (fun ω => X ω g) P = circleCross x r g := by
  let _ := hX.1
  obtain ⟨f, hg, hw⟩ := exists_testFn_circleEnergyGap_and_integral_tendsto x r
  have hweak := hw _ (continuous_testKernelPotential g)
  simp_rw [← gffCov_eq_integral_testKernel] at hweak
  have hcov := tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX (f n)) (fun _ => equatorGFF_test_memLp X hX g)
    (hc.2.1 x r) (equatorGFF_test_memLp X hX g) (hc.2.2 x r f hg)
    (by simpa only [sub_self, ← Pi.zero_def, eLpNorm_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
  simp_rw [equatorGFF_test_covariance X hX] at hcov
  rw [circleCross_eq_integral_testKernel]
  exact tendsto_nhds_unique hcov hweak

/-- All circle/circle covariances are the double-circle kernel energy, before evaluation of
its intersecting-circle Fourier series. -/
theorem circleAverage_covariance_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x y : ℂ) (r s : ℝ) :
    covariance (fun ω => Xc ω x r) (fun ω => Xc ω y s) P =
      ∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure x r := by
  let _ := hX.1
  obtain ⟨f, hg, hcross⟩ := exists_testFn_circleEnergyGap_and_cross_tendsto x r
  have hl := tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX (f n)) (fun _ => hc.2.1 y s)
    (hc.2.1 x r) (hc.2.1 y s) (hc.2.2 x r f hg)
    (by simpa only [sub_self, ← Pi.zero_def, eLpNorm_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
  simp_rw [fun n => (covariance_comm _ _).trans (circleAverage_test_covariance P X Xc hX hc y s (f n))] at hl
  exact tendsto_nhds_unique hl (hcross y s)

/-- Two independent radial finite-dimensional Brownian laws for every witness, and the inner path
independent of the exterior field on `{‖w‖ ≥ 1}` ([KRV, Remark 2.2]); used in [KRV, §10.2]. -/
theorem circleAverage_origin_preBrownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsPreBrownianReal (fun t : ℝ≥0 => fun ω => Xc ω 0 t) P ∧
    IsPreBrownianReal (fun t : ℝ≥0 => fun ω => Xc ω 0 (-(t : ℝ))) P ∧
    IndepFun (fun ω => fun t : ℝ≥0 => Xc ω 0 t)
      (fun ω => fun t : ℝ≥0 => Xc ω 0 (-(t : ℝ))) P ∧
    IndepFun (fun ω => fun t : ℝ≥0 => Xc ω 0 t)
      (fun ω => fun f : {f : TestFn // tsupport f ⊆ {w : ℂ | 1 ≤ ‖w‖}} => X ω f.val) P := by
  let _ := hX.1
  obtain ⟨hG, hmean⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hG1 : IsGaussianProcess (fun t : ℝ≥0 => fun ω => Xc ω 0 t) P :=
    hG.comp_right (fun t : ℝ≥0 => ((0 : ℂ), (t : ℝ)))
  have hG2 : IsGaussianProcess (fun t : ℝ≥0 => fun ω => Xc ω 0 (-(t : ℝ))) P :=
    hG.comp_right (fun t : ℝ≥0 => ((0 : ℂ), -(t : ℝ)))
  refine ⟨preBrownian_of_gaussian_min_covariance _ hG1 (fun t => hmean 0 t)
      (fun t u => by rw [circleAverage_covariance_integral P X Xc hX hc,
        integral_integral_gffKernel_origin_nonneg t.coe_nonneg u.coe_nonneg]),
    preBrownian_of_gaussian_min_covariance _ hG2 (fun t => hmean 0 (-(t : ℝ)))
      (fun t u => by rw [circleAverage_covariance_integral P X Xc hX hc,
        integral_integral_gffKernel_origin_nonpos t.coe_nonneg u.coe_nonneg]), ?_, ?_⟩
  · refine (show IsGaussianProcess (Sum.elim (fun t : ℝ≥0 => fun ω => Xc ω 0 t)
        (fun t : ℝ≥0 => fun ω => Xc ω 0 (-(t : ℝ)))) P by
      convert hG.comp_right (Sum.elim (fun t : ℝ≥0 => ((0 : ℂ), (t : ℝ)))
        (fun t : ℝ≥0 => ((0 : ℂ), -(t : ℝ)))) using 1; funext q; cases q <;> rfl).indepFun_of_covariance_eq_zero
      (fun t => (hc.2.1 0 t).aemeasurable) (fun t => (hc.2.1 0 (-(t : ℝ))).aemeasurable) fun t u => by
        rw [circleAverage_covariance_integral P X Xc hX hc,
          integral_integral_gffKernel_origin_cross t.coe_nonneg u.coe_nonneg]
  · refine (show IsGaussianProcess (Sum.elim (fun t : ℝ≥0 => fun ω => Xc ω 0 t)
        (fun f : {f : TestFn // tsupport f ⊆ {w : ℂ | 1 ≤ ‖w‖}} => fun ω => X ω f.val)) P by
      convert (circleAverage_tests_isGaussianProcess X Xc hX hc).comp_right
        (Sum.elim (fun t : ℝ≥0 => Sum.inl ((0 : ℂ), (t : ℝ)))
          (fun f : {f : TestFn // tsupport f ⊆ {w : ℂ | 1 ≤ ‖w‖}} => Sum.inr f.val)) using 1
      funext q; cases q <;> rfl).indepFun_of_covariance_eq_zero
      (fun t => (hc.2.1 0 t).aemeasurable) (fun f => (equatorGFF_test_memLp X hX f.val).aemeasurable) fun t f => by
        rw [circleAverage_test_covariance P X Xc hX hc]
        unfold circleCross; simp_rw [integral_gffKernel_circleMeasure]
        rw [integral_log_normPlus_circleMeasure_origin_eq_max, max_eq_left (neg_nonpos.2 t.coe_nonneg)]
        refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
        by_cases hz : f.1 z = 0
        · simp [hz]
        · have hn : 1 ≤ ‖z‖ := f.2 (subset_tsupport f.1 hz)
          simp only [zero_sub, norm_neg, Pi.zero_apply, max_eq_right ((exp_neg_le_one t.coe_nonneg).trans hn),
            normPlus, max_eq_right hn, neg_add_cancel, add_zero, mul_zero]

/-- On a continuous witness the two radial processes are Brownian paths ([KRV, Remark 2.2]). Use
`exists_continuous_circleAverage` for arbitrary witnesses. -/
theorem circleAverage_origin_brownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    IsBrownianReal (fun t : ℝ≥0 => fun ω => Xc ω 0 t) P ∧
    IsBrownianReal (fun t : ℝ≥0 => fun ω => Xc ω 0 (-(t : ℝ))) P := by
  have hpre := circleAverage_origin_preBrownian P X Xc hX hc
  exact ⟨brownian_of_preBrownian_circle_path Xc (fun t : ℝ≥0 => ((0 : ℂ), (t : ℝ))) (by fun_prop) hpre.1 hcont,
    brownian_of_preBrownian_circle_path Xc (fun t : ℝ≥0 => ((0 : ℂ), -(t : ℝ))) (by fun_prop) hpre.2.1 hcont⟩

/-- The elementary exterior-center covariance is valid for the actual witness. -/
theorem circleAverage_covariance_exterior {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (x : ℂ) (hx : 2 ≤ ‖x‖) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    covariance (fun ω => Xc ω x r) (fun ω => Xc ω x s) P = min r s + 2 * Real.log ‖x‖ := by
  let _ := circleMeasure_isProbability x r
  have hpR := integral_log_normPlus_circleMeasure_exterior
    ((add_le_add le_rfl (exp_neg_le_one hr)).trans (by linarith))
  have hpS := integral_log_normPlus_circleMeasure_exterior
    ((add_le_add le_rfl (exp_neg_le_one hs)).trans (by linarith))
  rw [circleAverage_covariance_integral P X Xc hX hc]
  simp_rw [integral_gffKernel_circleMeasure, hpS]
  rw [integral_congr_ae ((ae_norm_sub_center_circleMeasure x r).mono fun z hz => by dsimp only at hz; rw [norm_sub_rev, hz])]
  have hpin := integrable_log_normPlus_circleMeasure x r
  have h1 := integral_add (integrable_const (-Real.log (max (Real.exp (-s)) (Real.exp (-r))))) hpin
  have h2 := integral_add ((integrable_const (-Real.log (max (Real.exp (-s)) (Real.exp (-r))))).add hpin)
    (integrable_const (Real.log ‖x‖))
  simp only [Pi.add_apply] at h1 h2
  rw [h2, h1, integral_const, integral_const, probReal_univ, one_smul, one_smul, hpR]
  have hraw := integral_integral_log_norm_concentric_eq_neg_min x s r
  rw [integral_integral_log_norm_concentric, min_comm] at hraw
  linarith

/-- The circle potential of an exterior origin pin has a simple global formula. -/
theorem integral_gffKernel_exterior_origin (R : ℝ) (hR : 1 < R) (z : ℂ) :
    (∫ w, gffKernel z w ∂circleMeasure 0 (-Real.log R)) =
      -Real.log (max R ‖z‖) + Real.log (normPlus z) + Real.log R := by
  rw [integral_gffKernel_circleMeasure, integral_log_normPlus_circleMeasure_origin,
    neg_neg, Real.exp_log (zero_lt_one.trans hR), max_eq_right hR.le]
  simp only [zero_sub, norm_neg]

/-- The self-energy of the exterior origin pin is `log R`. -/
theorem circleSelfEnergy_exterior_origin (R : ℝ) (hR : 1 < R) :
    circleSelfEnergy 0 (-Real.log R) = Real.log R := by
  rw [circleSelfEnergy_eq, integral_log_normPlus_circleMeasure_origin,
    neg_neg, Real.exp_log (zero_lt_one.trans hR), max_eq_right hR.le]; ring

/-- Exterior-pin covariance for global tests (see [KRV, (hatGformula)] and [KRV, (circleav)]). -/
theorem exteriorPinnedEvaluation_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (R : ℝ) (hR : 1 < R) (f g : TestFn) :
    MemLp (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω f) 2 P ∧
    covariance (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω f)
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω g) P =
      (∫ x : ℂ, f x * (∫ y : ℂ, exteriorPinnedKernel R (by linarith) x y * g y)) := by
  let _ := hX.1
  refine ⟨exteriorPinnedEvaluation_memLp X Xc hX hc R (zero_lt_one.trans hR) f, ?_⟩
  have hv : variance (fun ω => Xc ω 0 (-Real.log R)) P = Real.log R := by
    rw [← covariance_self (hc.2.1 0 (-Real.log R)).aemeasurable,
      circleAverage_covariance_self X Xc hX hc, circleSelfEnergy_exterior_origin R hR]
  rw [exteriorPinnedEvaluation_covariance_expansion X Xc hX hc R,
    covariance_comm (fun ω => X ω f), circleAverage_test_covariance P X Xc hX hc 0 (-Real.log R) f,
    circleAverage_test_covariance P X Xc hX hc 0 (-Real.log R) g, hv]
  set p : ℂ → ℝ := fun z => ∫ w, gffKernel z w ∂circleMeasure 0 (-Real.log R)
  have hp : Continuous p := continuous_circleKernelPotential 0 (-Real.log R)
  have hgi : Integrable g (volume : Measure ℂ) := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hfi : Integrable f (volume : Measure ℂ) := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hgp : Integrable (fun w => p w * g w) := (hp.mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  have hfp : Integrable (fun z => f z * p z) := (f.continuous.mul hp).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hA : Integrable (fun z => f z * (∫ w, gffKernel z w * g w)) :=
    (f.continuous.mul (continuous_testKernelPotential g)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hinner (z : ℂ) : (∫ w, (gffKernel z w - p z - p w + Real.log R) * g w) =
      (∫ w, gffKernel z w * g w) - p z * (∫ w, g w) - (∫ w, p w * g w) + Real.log R * (∫ w, g w) := by
    have hkg := integrable_testKernel_section g z
    rw [integral_congr_ae (ae_of_all _ fun w => show (gffKernel z w - p z - p w + Real.log R) * g w =
        ((gffKernel z w * g w - p z * g w) - p w * g w) + Real.log R * g w by ring)]
    have h1 := integral_sub hkg (hgi.const_mul (p z))
    have h2 := integral_sub (hkg.sub (hgi.const_mul (p z))) hgp
    have h3 := integral_add ((hkg.sub (hgi.const_mul (p z))).sub hgp) (hgi.const_mul (Real.log R))
    simp only [Pi.sub_apply] at h1 h2 h3
    rw [h3, h2, h1, integral_const_mul, integral_const_mul]
  have hsub : gffCov f g - (∫ z, f z * p z) * (∫ z, g z) - (∫ z, f z) * (∫ z, g z * p z) +
      (∫ z, f z) * (∫ z, g z) * Real.log R = ∫ z, f z * (∫ w, (gffKernel z w - p z - p w + Real.log R) * g w) := by
    simp_rw [hinner, mul_add, mul_sub, ← mul_assoc]
    have h1 := integral_sub hA (hfp.mul_const (∫ w, g w))
    have h2 := integral_sub (hA.sub (hfp.mul_const (∫ w, g w))) (hfi.mul_const (∫ w, p w * g w))
    have h3 := integral_add ((hA.sub (hfp.mul_const (∫ w, g w))).sub (hfi.mul_const (∫ w, p w * g w)))
      ((hfi.mul_const (Real.log R)).mul_const (∫ w, g w))
    simp only [Pi.sub_apply] at h1 h2 h3
    rw [h3, h2, h1, integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
      ← gffCov_eq_integral_testKernel, show (∫ w, p w * g w) = ∫ w, g w * p w by congr 1; funext w; ring]
    ring
  calc _ = ∫ z, f z * (∫ w, (gffKernel z w - p z - p w + Real.log R) * g w) := by
        rw [← hsub]; unfold circleCross; dsimp only [p]; ring
    _ = ∫ x : ℂ, f x * (∫ y : ℂ, exteriorPinnedKernel R (by linarith) x y * g y) :=
      integral_congr_ae (ae_of_all _ fun z => congrArg (f z * ·) <|
        integral_congr_ae (ae_of_all _ fun w => congrArg (· * g w) <| by
          dsimp only [p]; simp_rw [integral_gffKernel_exterior_origin R hR]
          unfold gffKernel exteriorPinnedKernel; rw [max_comm R ‖z‖, max_comm R ‖w‖]; ring))

/-- Integrating the continuous one-circle potential separates the two pinning terms. -/
theorem integral_integral_gffKernel_eq_logmax (x y : ℂ) (r s : ℝ) :
    (∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure x r) =
      -(∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r) +
        (∫ z, Real.log (normPlus z) ∂circleMeasure x r) +
        (∫ w, Real.log (normPlus w) ∂circleMeasure y s) := by
  let _ := circleMeasure_isProbability x r
  simp_rw [integral_gffKernel_circleMeasure]
  have hlog : Continuous (fun z : ℂ => Real.log (max (Real.exp (-s)) ‖y - z‖)) :=
    (continuous_const.max (continuous_const.sub continuous_id).norm).log
      fun _ => ((Real.exp_pos _).trans_le (le_max_left _ _)).ne'
  have hi := integrable_circleMeasure_of_circleIntegrable x r hlog.measurable hlog.continuousOn.circleIntegrable'
  have hp := integrable_log_normPlus_circleMeasure x r
  have h1 := integral_add hi.neg hp
  have h2 := integral_add (hi.neg.add hp) (integrable_const (∫ w, Real.log (normPlus w) ∂circleMeasure y s))
  simp only [Pi.add_apply, Pi.neg_apply] at h1 h2
  rw [h2, h1, integral_neg, integral_const, probReal_univ, one_smul]

/-- The distance to a pole on a circle is at most center distance plus radius. -/
theorem ae_norm_sub_le_center_add_circleMeasure (x y : ℂ) (r : ℝ) :
    ∀ᵐ w ∂circleMeasure x r, ‖w - y‖ ≤ ‖x - y‖ + Real.exp (-r) :=
  (ae_norm_sub_center_circleMeasure x r).mono fun w hw => by
    dsimp only at hw
    calc ‖w - y‖ = ‖(w - x) + (x - y)‖ := by congr 1; ring
      _ ≤ ‖w - x‖ + ‖x - y‖ := norm_add_le _ _
      _ = _ := by rw [hw]; ring

/-- Every clipped one-circle logarithmic potential agrees with the literal formula
`DOZZ.circleLogPotential`. -/
theorem integral_logmax_circleMeasure_eq_closed (x y : ℂ) (r : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ w, Real.log (max b ‖w - y‖) ∂circleMeasure x r) =
      circleLogPotential ‖x - y‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ := by
  let _ := circleMeasure_isProbability x r
  by_cases hxy : x = y
  · subst y
    rw [sub_self, nnnorm_zero, circleLogPotential_zero,
      integral_congr_ae <| (ae_norm_sub_center_circleMeasure x r).mono fun w hw => by dsimp only at hw; rw [hw],
      integral_const, probReal_univ, one_smul, max_comm]
  have hd : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  by_cases hcontain : ‖x - y‖ + Real.exp (-r) ≤ b
  · rw [circleLogPotential_of_add_le (d := ‖x - y‖₊) ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ hcontain,
      integral_congr_ae <| (ae_norm_sub_le_center_add_circleMeasure x y r).mono fun w hw => by
        rw [max_eq_left (hw.trans hcontain)],
      integral_const, probReal_univ, one_smul]
  by_cases hnon : b ≤ |‖x - y‖ - Real.exp (-r)|
  · rw [circleLogPotential_of_le_abs_sub (d := ‖x - y‖₊) ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ hd hnon hcontain,
      integral_congr_ae (g := fun w => Real.log ‖w - y‖) ((ae_norm_sub_center_circleMeasure x r).mono fun w hw => by
        dsimp only at hw ⊢
        have h := abs_norm_sub_norm_le (x - y) (x - w)
        rw [norm_sub_rev x w, hw, show (x - y) - (x - w) = w - y by ring] at h
        rw [max_eq_right (hnon.trans h)]),
      integral_log_norm_sub_circleMeasure, max_comm]; simp only [coe_nnnorm]
  · have hsemi : (∫ w, Real.log (max b ‖w - y‖) ∂circleMeasure x r) =
        (1 / Real.pi) * (∫ t in 0..Real.pi, Real.log (max b ‖(‖x - y‖ : ℂ) + (Real.exp (-r) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖)) := by
      have hf : Continuous (fun w : ℂ => Real.log (max b ‖w - y‖)) :=
        (continuous_const.max (continuous_id.sub continuous_const).norm).log fun _ => (hb.trans_le (le_max_left _ _)).ne'
      have hphase (t : ℝ) : ‖circleMap x (Real.exp (-r)) (t + Complex.arg (x - y)) - y‖ =
          ‖(‖x - y‖ : ℂ) + (Real.exp (-r) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
        have heq : circleMap x (Real.exp (-r)) (t + Complex.arg (x - y)) - y =
            Complex.exp ((Complex.arg (x - y) : ℂ) * Complex.I) *
              ((‖x - y‖ : ℂ) + (Real.exp (-r) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
          rw [circleMap, Complex.ofReal_add, add_mul, Complex.exp_add]
          have harg := Complex.norm_mul_exp_arg_mul_I (x - y)
          calc _ = (x - y) + (Real.exp (-r) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
                Complex.exp ((Complex.arg (x - y) : ℂ) * Complex.I) := by ring
            _ = (‖x - y‖ : ℂ) * Complex.exp ((Complex.arg (x - y) : ℂ) * Complex.I) +
                (Real.exp (-r) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
                Complex.exp ((Complex.arg (x - y) : ℂ) * Complex.I) := by rw [harg]
            _ = _ := by ring
        rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      set g : ℝ → ℝ := fun t => Real.log (max b ‖(‖x - y‖ : ℂ) + (Real.exp (-r) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖)
      have hg : Continuous g := Continuous.log (by fun_prop) fun _ => (hb.trans_le (le_max_left _ _)).ne'
      have hrefl (t : ℝ) : g (2 * Real.pi - t) = g t := by
        dsimp only [g]; congr 2
        have h1 := norm_circleLogSection_sq ‖x - y‖ (Real.exp (-r)) (2 * Real.pi - t)
        have h2 := norm_circleLogSection_sq ‖x - y‖ (Real.exp (-r)) t
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero] at h1
        nlinarith [norm_nonneg ((‖x - y‖ : ℂ) + (Real.exp (-r) : ℂ) * Complex.exp (((2 * Real.pi - t : ℝ) : ℂ) * Complex.I)),
          norm_nonneg ((‖x - y‖ : ℂ) + (Real.exp (-r) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))]
      have hi : (∫ t in Real.pi..2 * Real.pi, g t) = ∫ t in 0..Real.pi, g t := by
        have h := intervalIntegral.integral_comp_sub_left g (a := 0) (b := Real.pi) (2 * Real.pi)
        simp only [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero, hrefl] at h; exact h.symm
      rw [integral_circleMeasure_eq_circleAverage x r _ hf.measurable,
        Real.circleAverage_eq_integral_add (Complex.arg (x - y))]
      simp_rw [hphase]
      change (2 * Real.pi)⁻¹ • (∫ t in 0..2 * Real.pi, g t) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 Real.pi)
          (hg.intervalIntegrable Real.pi (2 * Real.pi)), hi, smul_eq_mul]
      field_simp [Real.pi_ne_zero]; ring
    rw [hsemi, clipped_circleLog_integral_intersection (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd))
        (Real.exp_pos _) hb (lt_of_not_ge hcontain) (lt_of_not_ge hnon)]
    simp only [circleLogPotential, coe_nnnorm, hd, hcontain, hnon, ↓reduceIte, circleLogSeriesTerm]

/-- The regular equator pin is the same clipped circle potential with unit clipping radius. -/
theorem integral_log_normPlus_circleMeasure_eq_closed (x : ℂ) (r : ℝ) :
    (∫ w, Real.log (normPlus w) ∂circleMeasure x r) =
      circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
  simpa only [sub_zero, normPlus] using integral_logmax_circleMeasure_eq_closed x 0 r zero_lt_one

/-- The exact all-center circle-average covariance, including intersecting and tangent circles. -/
theorem circleAverage_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (x y : ℂ) (r s : ℝ) :
    covariance (fun ω => Xc ω x r) (fun ω => Xc ω y s) P =
      -circleLogPotential ‖x - y‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨Real.exp (-s), Real.exp_pos _⟩ +
        circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ +
        circleLogPotential ‖y‖₊ ⟨Real.exp (-s), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
  rw [circleAverage_covariance_integral P X Xc hX hc x y r s, integral_integral_gffKernel_eq_logmax]
  simp_rw [norm_sub_rev y]
  rw [integral_logmax_circleMeasure_eq_closed x y r (Real.exp_pos _),
    integral_log_normPlus_circleMeasure_eq_closed x r, integral_log_normPlus_circleMeasure_eq_closed y s]

end DOZZ.Proofs

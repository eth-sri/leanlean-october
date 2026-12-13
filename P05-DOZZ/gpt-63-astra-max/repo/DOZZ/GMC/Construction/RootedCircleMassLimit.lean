/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.Construction.GMCWeightedBoxMass
public import DOZZ.GMC.Moments.WeightedDyadic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! An L¹ approximation preserves the expected mass of nonnegative observables. -/

/-- If nonnegative observables converge in expected absolute difference to a limit, their
extended expectations converge to the same value as the approximants' constant expectation. -/
theorem lintegral_ofReal_eq_of_tendsto_l1
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → Ω → ℝ) (G : Ω → ℝ) (c : ℝ≥0∞)
    (hFmeas : ∀ r, AEMeasurable (F r) P) (hGmeas : AEMeasurable G P)
    (hFnonneg : ∀ r ω, 0 ≤ F r ω) (hGnonneg : ∀ ω, 0 ≤ G ω)
    (hmean : ∀ r, ∫⁻ ω, ENNReal.ofReal (F r ω) ∂P = c)
    (hL1 : Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |F r ω - G ω| ∂P)
      atTop (𝓝 0)) :
    ∫⁻ ω, ENNReal.ofReal (G ω) ∂P = c := by
  let err : ℝ → ℝ≥0∞ := fun r => ∫⁻ ω, ENNReal.ofReal |F r ω - G ω| ∂P
  have herr : Tendsto err atTop (𝓝 0) := by
    assumption
  have hsplitF (r : ℝ) :
      ∫⁻ ω, ENNReal.ofReal (F r ω) + ENNReal.ofReal |F r ω - G ω| ∂P =
        (∫⁻ ω, ENNReal.ofReal (F r ω) ∂P) + err r := lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable (hFmeas r)) _
  have hsplitG (r : ℝ) :
      ∫⁻ ω, ENNReal.ofReal (G ω) + ENNReal.ofReal |F r ω - G ω| ∂P =
        (∫⁻ ω, ENNReal.ofReal (G ω) ∂P) + err r := lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable hGmeas) _
  have hmeanG_le (r : ℝ) :
      ∫⁻ ω, ENNReal.ofReal (G ω) ∂P ≤ c + err r := by
    have hpoint (ω : Ω) : ENNReal.ofReal (G ω) ≤
        ENNReal.ofReal (F r ω) + ENNReal.ofReal |F r ω - G ω| := by
      refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add (hFnonneg r ω) (abs_nonneg _))
      have habs : G ω - F r ω ≤ |F r ω - G ω| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    refine le_of_le_of_eq (lintegral_mono hpoint) ?_
    rw [hsplitF, hmean r]
  have hmean_le (r : ℝ) : c ≤
      (∫⁻ ω, ENNReal.ofReal (G ω) ∂P) + err r := by
    have hpoint (ω : Ω) : ENNReal.ofReal (F r ω) ≤
        ENNReal.ofReal (G ω) + ENNReal.ofReal |F r ω - G ω| := by
      rw [← ENNReal.ofReal_add (hGnonneg ω) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        have habs : F r ω - G ω ≤ |F r ω - G ω| := le_abs_self _
        linarith)
    refine le_of_eq_of_le (hmean r).symm ?_
    exact le_of_le_of_eq (lintegral_mono hpoint) (hsplitG r)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (by
    simpa using Tendsto.add (tendsto_const_nhds) herr) hmeanG_le) (le_of_tendsto_of_tendsto' tendsto_const_nhds (by
    simpa using Tendsto.add (tendsto_const_nhds
     ) herr) hmean_le)

/-- The reference measure has positive mass already on the unit disk. -/
theorem gmcReferenceMeasure_unitBall_pos :
    0 < gmcReferenceMeasure (Metric.ball 0 1) := by
  let B := Metric.ball (0 : ℂ) 1
  have hle : volume B ≤ gmcReferenceMeasure B := by
    rw [gmcReferenceMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet]
    refine le_of_eq_of_le ?_ (setLIntegral_mono (s := B) (f := fun _ => 1)
      (g := fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)))
      (by fun_prop [normPlus])
      (fun x hx => by
        have hxnorm : ‖x‖ < 1 := by
          simpa [B, Metric.mem_ball, dist_eq_norm] using hx
        have hplus : normPlus x = 1 := by
          simp [normPlus, max_eq_left hxnorm.le]
        simp [hplus]))
    simp
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num)) hle

/-- Exact expected intensity on all measurable sets rules out the zero GMC. -/
theorem equatorGFF_GMC_nontrivial_of_intensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (hIntensity : ∀ A : Set ℂ, MeasurableSet A →
      ∫⁻ ω, M ω A ∂P = gmcReferenceMeasure A) :
    ¬ ∀ᵐ ω ∂P, M ω = 0 := by
  intro hzero
  let B := Metric.ball (0 : ℂ) 1
  have hmass : ∫⁻ ω, M ω B ∂P = 0 := by
    trans ∫⁻ ω, (0 : ℝ≥0∞) ∂P
    · exact lintegral_congr_ae (by
        filter_upwards [hzero] with ω hω
        simp [hω])
    simp
  exact (gmcReferenceMeasure_unitBall_pos).ne' (hmass.symm ▸ (hIntensity B Metric.isOpen_ball.measurableSet).symm)

/-- Exact intensity on every measurable set follows once the cutoff set masses converge in L¹
on bounded sets. The unbounded case is monotone exhaustion by closed balls. -/
theorem equatorGFF_GMC_intensity_of_bounded_mass_l1
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hL1 : ∀ A : Set ℂ, MeasurableSet A → ∀ R : ℝ,
      A ⊆ Metric.closedBall 0 R →
      Tendsto (fun r => ∫⁻ ω,
        ENNReal.ofReal |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P)
        atTop (𝓝 0))
    (A : Set ℂ) (hA : MeasurableSet A) :
    ∫⁻ ω, M ω A ∂P = gmcReferenceMeasure A := by
  obtain ⟨N, hNmeas, _hNfinite, hMN⟩ :=
    equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  let ν : Measure ℂ := (P.map N).join
  have hνEval (B : Set ℂ) (hB : MeasurableSet B) :
      ν B = ∫⁻ ω, M ω B ∂P := by
    rw [Measure.join_apply hB,
      lintegral_map (Measure.measurable_coe hB) hNmeas]
    apply lintegral_congr_ae
    filter_upwards [hMN] with ω hω
    rw [hω]
  let B : ℕ → Set ℂ := fun n => A ∩ Metric.closedBall 0 (n + 1 : ℕ)
  have hBmeas (n : ℕ) : MeasurableSet (B n) :=
    hA.inter Metric.isClosed_closedBall.measurableSet
  have hBsubset (n : ℕ) : B n ⊆ Metric.closedBall 0 (n + 1 : ℕ) :=
    Set.inter_subset_right
  have hBintensity (n : ℕ) : ν (B n) = gmcReferenceMeasure (B n) := by
    /- Exact intensity on any measurable set follows from L¹ convergence of its cutoff mass. -/
    have equatorGFF_GMC_lintegral_mass_eq_reference_of_l1 (A : Set ℂ) (hA : MeasurableSet A)
        (hL1 : Tendsto (fun r => ∫⁻ ω,
          ENNReal.ofReal |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P)
          atTop (𝓝 0)) : ∫⁻ ω, M ω A ∂P = gmcReferenceMeasure A := by
      let F : ℝ → Ω → ℝ := fun r ω => (regularizedGMC P Xc γ r ω A).toReal
      let G : Ω → ℝ := fun ω => (M ω A).toReal
      have hFmeas : ∀ r, AEMeasurable (F r) P := by
        intro r
        exact ENNReal.measurable_toReal.comp_aemeasurable ((Measure.measurable_coe hA).comp
          (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable
      have hmean : ∀ r, ∫⁻ ω, ENNReal.ofReal (F r ω) ∂P = gmcReferenceMeasure A := by
        intro r
        refine Eq.trans ?_ (regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ r A hA)
        apply lintegral_congr_ae
        filter_upwards [(regularizedGMC_finite_ae P X hX Xc hXc γ r)] with ω hω
        exact ENNReal.ofReal_toReal
          (@MeasureTheory.measure_ne_top ℂ _ (regularizedGMC P Xc γ r ω) hω A)
      have h := lintegral_ofReal_eq_of_tendsto_l1 P F G (gmcReferenceMeasure A)
        hFmeas (ENNReal.measurable_toReal.comp_aemeasurable
          (gmc_set_mass_aemeasurable_of_isGMCOf
            P X hX γ hγ hγ2 M hM A hA)) (by
          intro r ω
          exact ENNReal.toReal_nonneg) (by
          intro ω
          exact ENNReal.toReal_nonneg) hmean (by assumption)
      convert h using 1
      symm
      apply lintegral_congr_ae
      filter_upwards [] with ω
      exact ENNReal.ofReal_toReal
        (@MeasureTheory.measure_ne_top ℂ _ (M ω) (hM.1 ω) A)
    exact hνEval (B n) (hBmeas n) ▸ equatorGFF_GMC_lintegral_mass_eq_reference_of_l1 (B n) (hBmeas n)
        (hL1 (B n) (hBmeas n) ((n + 1 : ℕ) : ℝ) (hBsubset n))
  have hBmono : Monotone B := by
    intro i j hij
    apply Set.inter_subset_inter_right
    exact Metric.closedBall_subset_closedBall (by gcongr)
  have hBunion : (⋃ n, B n) = A := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      apply Set.mem_iUnion.mpr
      refine ⟨n, ⟨hx, ?_⟩⟩
      change _ ≤ _
      simpa using hn.le.trans (by norm_num)
  have hνlim : Tendsto (fun n => ν (B n)) atTop (𝓝 (ν A)) := by
    exact hBunion.symm ▸ tendsto_measure_iUnion_atTop hBmono
  have hrefLim : Tendsto (fun n => gmcReferenceMeasure (B n)) atTop
      (𝓝 (gmcReferenceMeasure A)) := by
    exact hBunion.symm ▸ tendsto_measure_iUnion_atTop hBmono
  have hSeqEq :=
    funext hBintensity
  rw [← hνEval A hA]
  exact tendsto_nhds_unique hνlim (hSeqEq ▸ hrefLim)

/-! The finite-cutoff rooted identity for functionals of the field coordinates. -/

/-- The point-root covariance against a smooth test is a continuous function of the root. -/
theorem gffRootCovariance_continuous (f : TestFn) :
    Continuous (gffRootCovariance · f) := continuous_testKernelPotential f

/-! Point-root covariance is the small-radius limit of the circle-root covariance. -/

/-- As the circle shrinks to its center, its covariance with a smooth test converges to the
point-root covariance used in the rooted GMC identity. -/
theorem circleCross_tendsto_gffRootCovariance
    (u : ℂ) (f : TestFn) :
    Tendsto (circleCross u · f) atTop
      (𝓝 (gffRootCovariance u f)) := by
  let k : ℂ → ℝ := (gffRootCovariance · f)
  have hk : Continuous k := gffRootCovariance_continuous f
  have hcross (r : ℝ) : circleCross u r f =
      ∫ z, k z ∂circleMeasure u r := by
    rw [circleCross_eq_integral_testKernel]
    apply integral_congr_ae
    filter_upwards with z
    rfl
  have haverage (r : ℝ) := CirclePotential.integral_circleMeasure_eq_circleAverage hk.measurable u r
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero
  have havg : Tendsto (fun r => Real.circleAverage k u (Real.exp (-r))) atTop
      (𝓝 (Real.circleAverage k u 0)) := by
    exact (Real.Continuous.circleAverage hk).continuousAt.tendsto.comp hexp
  have hzero : Real.circleAverage k u 0 = k u := by simp
  simpa [k, hcross, haverage, hzero] using havg

/-! Convergence and domination for a single-circle root potential. -/

/-- A shrinking circle potential approaches the point potential away from the root. -/
theorem circleRootPotential_tendsto (u x : ℂ) (hxu : x ≠ u) :
    Tendsto (fun r => ∫ v, gffKernel x v ∂circleMeasure u r) atTop
      (𝓝 (gffKernel u x)) := by
  rw [gffKernel_comm u x]
  let k : ℂ → ℝ := fun z => Real.log (normPlus z)
  have hk : Continuous k := continuous_log_normPlus
  have haverage (r : ℝ) :=
    CirclePotential.integral_circleMeasure_eq_circleAverage hk.measurable u r
  have hexp :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hevent :=
    (hexp.eventually (Iio_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hxu.symm)))).mono fun _ h => h.le
  have hlim := (tendsto_const_nhds : Tendsto
    (fun _ : ℝ => -Real.log ‖u - x‖ + Real.log (normPlus x)) atTop
      (𝓝 (-Real.log ‖u - x‖ + Real.log (normPlus x)))).add (by
        have h : Tendsto (fun r => Real.circleAverage k u (Real.exp (-r))) atTop
            (𝓝 (Real.circleAverage k u 0)) :=
          (Real.Continuous.circleAverage hk).continuousAt.tendsto.comp hexp
        simpa only [← haverage, Real.circleAverage_zero] using h)
  have heq : (fun r => ∫ v, gffKernel x v ∂circleMeasure u r) =ᶠ[atTop]
      (-Real.log ‖u - x‖ + Real.log (normPlus x) +
        ∫ v, k v ∂circleMeasure u ·) := by
    filter_upwards [hevent] with r hr
    rw [integral_gffKernel_circleMeasure, max_eq_right hr]
  simpa [k, gffKernel, norm_sub_rev] using hlim.congr' heq.symm

/-- At nonnegative logarithmic scales, a circle root potential is bounded by the singular
point potential plus a universal pinning correction. -/
theorem circleRootPotential_le_point_add_log_two
    (u x : ℂ) (r : ℝ) (hr : 0 ≤ r) (hxu : x ≠ u) :
    (∫ v, gffKernel x v ∂circleMeasure u r) ≤ gffKernel u x + Real.log 2 := by
  let _ := circleMeasure_isProbability u r
  have hrad : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hplus : ∀ᵐ v ∂circleMeasure u r,
      Real.log (normPlus v) ≤ Real.log 2 + Real.log (normPlus u) := by
    filter_upwards [ae_mem_sphere_circleMeasure u r] with v hv
    have hnorm : ‖v‖ ≤ Real.exp (-r) + ‖u‖ := by
      conv_rhs => arg 1; equals ‖v - u‖ =>
        symm
        simpa using hv
      refine le_of_eq_of_le ?_ (norm_add_le _ _)
      ring
    have hvbound : normPlus v ≤ 2 * normPlus u := by
      unfold normPlus
      apply max_le
      · grind
      · grind
    exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hvbound).trans_eq
      (Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))
  have hpin : (∫ v, Real.log (normPlus v) ∂circleMeasure u r) ≤
      Real.log 2 + Real.log (normPlus u) := by
    simpa using integral_mono_ae (integrable_log_normPlus_circleMeasure u r)
      (integrable_const _) hplus
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hxu.symm)
  have hlog : Real.log ‖u - x‖ ≤ Real.log (max (Real.exp (-r)) ‖u - x‖) :=
    Real.log_le_log hd (le_max_right _ _)
  rw [integral_gffKernel_circleMeasure, gffKernel]
  linarith

/-! Joint measurability of inserted measures with a varying root. -/

/-- Integrating a jointly measurable function against a measurable family of finite measures
is measurable; the masses of the family need not have a common bound. -/
theorem measurable_lintegral_finite_family
    {U E : Type*} [MeasurableSpace U] [MeasurableSpace E]
    (μ : U → Measure E) (hμ : Measurable μ) (hfinite : ∀ u, IsFiniteMeasure (μ u))
    (f : U × E → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun u => ∫⁻ x, f (u, x) ∂μ u) := by
  let κ : Kernel U E := ⟨μ, hμ⟩
  let F := SimpleFunc.eapprox f
  have heq : ∀ u x, (⨆ n, F n (u, x)) = f (u, x) :=
    fun u x => SimpleFunc.iSup_eapprox_apply hf (u, x)
  simp_rw [← heq]
  have hi : ∀ u, (∫⁻ x, ⨆ n, F n (u, x) ∂μ u) =
      ⨆ n, ∫⁻ x, F n (u, x) ∂μ u := by
    intro u
    rw [lintegral_iSup]
    · fun_prop
    · exact fun i j hij x => SimpleFunc.monotone_eapprox f hij (u, x)
  simp_rw [hi]
  refine Measurable.iSup fun n => ?_
  refine SimpleFunc.induction
    (motive := fun g => Measurable (fun u => ∫⁻ x, g (u, x) ∂μ u)) ?_ ?_ _
  · intro c t ht
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      SimpleFunc.coe_zero, Set.piecewise_eq_indicator]
    rw [← Function.const_def]
    convert Measurable.const_mul
      (Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) ht hfinite) c using 1
    funext u
    exact lintegral_indicator_const_comp measurable_prodMk_left ht c
  · intro g₁ g₂ _ hm₁ hm₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    conv => rhs; equals (fun u => ∫⁻ x, g₁ (u, x) ∂μ u) + fun u => ∫⁻ x, g₂ (u, x) ∂μ u =>
      funext u
      exact lintegral_add_left (g₁.measurable.comp measurable_prodMk_left) _
    fun_prop

/-- A jointly measurable density preserves measurability of a finite random-measure family,
even when the inserted measures themselves have infinite mass. -/
theorem measurable_withDensity_finite_family
    {U E : Type*} [MeasurableSpace U] [MeasurableSpace E]
    (μ : U → Measure E) (hμ : Measurable μ) (hfinite : ∀ u, IsFiniteMeasure (μ u))
    (w : U × E → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun u => (μ u).withDensity (fun x => w (u, x))) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  exact measurable_lintegral_finite_family μ hμ hfinite
    _
    (hw.indicator (hA.preimage measurable_snd))

/-- The circle average of a measurable real function is measurable in its center. -/
theorem measurable_circleAverage_center
    (f : ℂ → ℝ) (hf : Measurable f) (R : ℝ) :
    Measurable (Real.circleAverage f · R) := by
  have hg : Measurable (fun q : ℂ × ℝ => f (circleMap q.1 R q.2)) := by
    apply hf.comp
    exact (show Continuous (fun q : ℂ × ℝ => circleMap q.1 R q.2) by
      fun_prop [circleMap]).measurable
  have hint : Measurable (fun u =>
      ∫ θ, f (circleMap u R θ) ∂volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hg.stronglyMeasurable.integral_prod_right.measurable
  simp only [Real.circleAverage_def, intervalIntegral.integral_of_le
    (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
  fun_prop

/-- The one-circle root potential is jointly measurable in root and spatial point. -/
theorem measurable_circleRootPotential (r : ℝ) :
    Measurable (fun q : ℂ × ℂ => ∫ v, gffKernel q.2 v ∂circleMeasure q.1 r) := by
  have hpin : Measurable (fun u =>
      ∫ v, Real.log (normPlus v) ∂circleMeasure u r) := by
    simpa only [CirclePotential.integral_circleMeasure_eq_circleAverage
      continuous_log_normPlus.measurable] using measurable_circleAverage_center _
        continuous_log_normPlus.measurable _
  simp_rw [integral_gffKernel_circleMeasure]
  exact ((Real.measurable_log.comp (measurable_const.max
    (measurable_fst.sub measurable_snd).norm)).neg.add (continuous_log_normPlus.measurable.comp measurable_snd)).add
    (hpin.comp measurable_fst)

/-- The point potential is jointly measurable, including its prescribed value on the diagonal. -/
theorem measurable_pointRootPotential :
    Measurable (fun q : ℂ × ℂ => gffKernel q.1 q.2) := by
  exact ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg.add
    (continuous_log_normPlus.measurable.comp measurable_fst)).add
      (continuous_log_normPlus.measurable.comp measurable_snd)

/-- The singular inserted measure is jointly measurable in root and sample. -/
theorem measurable_gmcRootedMeasure_family
    {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure ℂ) (hM : Measurable M) (hfinite : ∀ ω, IsFiniteMeasure (M ω))
    (γ : ℝ) : Measurable (fun q : ℂ × Ω => gmcRootedMeasure γ q.1 (M q.2)) := by
  apply measurable_withDensity_finite_family _
    (hM.comp measurable_snd) (hfinite ·.2)
    (fun q => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel q.1.1 q.2)))
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_pointRootPotential.comp
      (f := fun q : (ℂ × Ω) × ℂ => (q.1.1, q.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))

/-- A circle-root covariance with a test is measurable in the root. -/
theorem measurable_circleCross_center (r : ℝ) (f : TestFn) :
    Measurable (circleCross · r f) := by
  let k := (gffRootCovariance · f)
  have hk := (gffRootCovariance_continuous f).measurable
  have heq : (circleCross · r f) =
      (Real.circleAverage k · (Real.exp (-r))) := by
    funext u
    rw [circleCross_eq_integral_testKernel]
    exact CirclePotential.integral_circleMeasure_eq_circleAverage hk u r
  exact heq ▸ measurable_circleAverage_center k hk _

/-! Measurable marked random measures and their expected rectangle masses. -/

/-- Attaching a measurable sample mark to a finite random measure gives a measurable measure
family on the product. No uniform bound on its masses is required. -/
theorem measurable_markedMeasure_family
    {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (M : Ω → Measure U) (hM : Measurable M) (hfinite : ∀ ω, IsFiniteMeasure (M ω))
    (q : Ω → V) (hq : Measurable q) :
    Measurable (fun ω => Measure.map (fun u => (u, q ω)) (M ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hmap (ω : Ω) : Measurable (fun u : U => (u, q ω)) :=
    measurable_id.prodMk measurable_const
  conv => rhs; equals fun ω => ∫⁻ u, S.indicator (fun _ => (1 : ℝ≥0∞)) (u, q ω) ∂M ω =>
    funext ω
    rw [Measure.map_apply (hmap ω) hS]
    simpa only [one_mul] using (lintegral_indicator_const_comp (hmap ω) hS 1).symm
  apply measurable_lintegral_finite_family M hM hfinite
    (fun p => S.indicator (fun _ => 1) (p.2, q p.1))
  fun_prop

/-- The expected marked measure is finite whenever the expected total mass is finite. -/
theorem isFiniteMeasure_bind_markedMeasure
    {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure Ω) (M : Ω → Measure U) (hM : Measurable M)
    (hfinite : ∀ ω, IsFiniteMeasure (M ω)) (q : Ω → V) (hq : Measurable q)
    (hmean : (∫⁻ ω, M ω Set.univ ∂P) < ⊤) :
    IsFiniteMeasure (P.bind (fun ω => Measure.map (fun u => (u, q ω)) (M ω))) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ
    (measurable_markedMeasure_family M hM hfinite q hq).aemeasurable]
  have heq (ω : Ω) : Measure.map (fun u => (u, q ω)) (M ω) Set.univ = M ω Set.univ := by
    rw [Measure.map_apply (show Measurable (fun u => (u, q ω)) from
      measurable_id.prodMk measurable_const) MeasurableSet.univ,
      Set.preimage_univ]
  simpa [heq] using hmean

/-- Rectangle masses of the expected marked measure are the marked-law masses weighted by the
random mass of the root set. -/
theorem bind_markedMeasure_apply_prod
    {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure Ω) (M : Ω → Measure U) (hM : Measurable M)
    (hfinite : ∀ ω, IsFiniteMeasure (M ω)) (q : Ω → V) (hq : Measurable q)
    (A : Set U) (hA : MeasurableSet A) (D : Set V) (hD : MeasurableSet D) :
    P.bind (fun ω => Measure.map (fun u => (u, q ω)) (M ω)) (A ×ˢ D) =
      Measure.map q (P.withDensity (fun ω => M ω A)) D := by
  rw [Measure.bind_apply (hA.prod hD)
    (measurable_markedMeasure_family M hM hfinite q hq).aemeasurable,
    Measure.map_apply hq hD, withDensity_apply _ (hD.preimage hq),
    ← lintegral_indicator (hD.preimage hq)]
  apply lintegral_congr
  intro ω
  rw [Measure.map_apply (show Measurable (fun u : U => (u, q ω)) from
      measurable_id.prodMk measurable_const) (hA.prod hD)]
  by_cases hω : q ω ∈ D
  · rw [Set.indicator_of_mem (show ω ∈ q ⁻¹' D from hω)]
    congr 1
    grind
  · rw [Set.indicator_of_notMem (show ω ∉ q ⁻¹' D from hω)]
    conv_lhs => rhs; equals ∅ =>
      ext u
      simp only [Set.mem_preimage, Set.mem_prod, hω, and_false, Set.mem_empty_iff_false]
    rw [measure_empty]

/-! The vertex-insertion identity reduces to the general GMC chaos-tilt identity. -/

/-! Subunit weighted moments used by all-root construction.

This construction specialization uses the dyadic shell argument of
`SharpMoments/WeightedDyadicSum`, restricted to `0 < p ≤ 1`. It uses the existing subadditivity
lemma and avoids the higher-order Minkowski passage. The coefficient proof explicitly folds
`ENNReal.rpow` before applying the power multiplication rule.
-/

/-- For `0 < p ≤ 1`, a series of nonnegative terms whose `p`th moments are dominated by a finite
geometric sequence has a finite `p`th moment. -/
private theorem rooted_subunit_shell_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ n, AEMeasurable (f n) P) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {K q : ℝ≥0∞} (hK : K ≠ ⊤) (hq : q < 1)
    (hbound : ∀ n, ∫⁻ ω, f n ω ^ p ∂P ≤ K * q ^ n) :
    ∫⁻ ω, (∑' n, f n ω) ^ p ∂P < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ennreal_rpow_tsum_le_tsum_rpow _ hp hp1) ?_
  refine lt_of_eq_of_lt (lintegral_tsum (fun n =>
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hf n))) ?_
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top hK.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hq))

/-- Real-variable identity: the dyadic coefficient times the sharp bound at the dyadic radius is a
constant times the `n`th power of `(1/2) ^ (ξ - γ α p)`. -/
private theorem rooted_shell_geometric_factor (γ α p ξ C R : ℝ) (hR : 0 < R) (n : ℕ) :
    (R / 2 ^ (n + 1)) ^ (-γ * α * p) * (C * (R / 2 ^ n) ^ ξ) =
      (C * (R / 2) ^ (-γ * α * p) * R ^ ξ) * ((1 / 2) ^ (ξ - γ * α * p)) ^ n := by
  have hhalf : (1 / 2 : ℝ) ^ n = (2 ^ n)⁻¹ := by
    simp
  have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have h2 : R / 2 ^ n = R * (1 / 2) ^ n := by
    rw [hhalf, div_eq_mul_inv]
  have hmerge : ((1 / 2 : ℝ) ^ n) ^ (-γ * α * p) * ((1 / 2) ^ n) ^ ξ =
      ((1 / 2) ^ (ξ - γ * α * p)) ^ n := by
    rw [← Real.rpow_add hpos, Real.rpow_pow_comm (by norm_num)]
    congr 1
    ring
  conv_lhs => lhs; lhs; equals (R / 2) * (1 / 2) ^ n =>
    rw [pow_succ, hhalf]
    field_simp
  rw [h2, Real.mul_rpow (by positivity) hpos.le, Real.mul_rpow hR.le hpos.le]
  grind

/-- Sharp ball upper bounds with positive insertion exponent give a finite subunit weighted moment. -/
theorem rooted_local_moment_of_ball_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Ω → Measure ℂ)
    (hM : ∀ s : Set ℂ, MeasurableSet s → AEMeasurable (M · s) P)
    (γ α p ξ C R : ℝ) (z : ℂ) (hγ : 0 < γ) (hα : 0 < α) (hp : 0 < p) (hR : 0 < R)
    (hp1 : p ≤ 1) (hR1 : R ≤ 1) (he : 0 < ξ - γ * α * p)
    (hball : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
      gmcMassMoment P M (Metric.ball z ρ) p ≤ ENNReal.ofReal (C * ρ ^ ξ)) :
    weightedGmcBallMoment P M γ α z R p < ⊤ := by
  let qReal : ℝ := (1 / 2) ^ (ξ - γ * α * p)
  let shell : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.rpow (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) *
      M ω (Metric.ball z (R / 2 ^ n))
  have hqNonneg : 0 ≤ qReal := Real.rpow_nonneg (by norm_num) _
  have hqLt : qReal < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  have hshellMeas (n : ℕ) : AEMeasurable (shell n) P :=
    aemeasurable_const.mul (hM _ Metric.isOpen_ball.measurableSet)
  have hshellBound (n : ℕ) : ∫⁻ ω, shell n ω ^ p ∂P ≤
      ENNReal.ofReal (C * (R / 2) ^ (-γ * α * p) * R ^ ξ) * ENNReal.ofReal qReal ^ n := by
    /- The `p`th moment of the `n`th shell term is bounded by the sharp ball bound evaluated at the
dyadic radius, times the `p`th power of the coefficient. -/
    have rooted_shell_moment_bound :
        ∫⁻ ω, (ENNReal.rpow (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) *
            M ω (Metric.ball z (R / 2 ^ n))) ^ p ∂P ≤
          ENNReal.ofReal ((R / 2 ^ (n + 1)) ^ (-γ * α * p) *
            (C * (R / 2 ^ n) ^ ξ)) := by
      have hrad : 0 < R / 2 ^ (n + 1) := by positivity
      refine le_of_eq_of_le (b := (ENNReal.rpow (ENNReal.ofReal (R / (2 : ℝ) ^ (n + 1))) (-γ * α)) ^ p *
        gmcMassMoment P M (Metric.ball z (R / (2 : ℝ) ^ n)) p) ?_ ?_
      · rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        exact lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
          (hM _ Metric.isOpen_ball.measurableSet))
      refine le_of_le_of_eq (b := ENNReal.ofReal ((R / 2 ^ (n + 1)) ^ (-γ * α * p)) *
        ENNReal.ofReal (C * (R / 2 ^ n) ^ ξ)) ?_ ?_
      · erw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (by positivity)]
        bound
      exact (ENNReal.ofReal_mul (Real.rpow_nonneg hrad.le _)).symm
    refine (rooted_shell_moment_bound).trans ?_
    rw [rooted_shell_geometric_factor γ α p ξ C R hR n, ENNReal.ofReal_mul' (pow_nonneg hqNonneg n),
      ENNReal.ofReal_pow hqNonneg]
  exact lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.rpow_le_rpow
    (weightedGmcBallMass_le_dyadic_charge_center _ γ α R z hγ hα hR hR1) hp.le) (rooted_subunit_shell_sum shell hshellMeas hp hp1 ENNReal.ofReal_ne_top
    (ENNReal.ofReal_lt_one.2 hqLt) hshellBound)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Convergence of total cutoff masses under uniformly varying weights. -/

private theorem tendstoInMeasure_add_of_sub
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {l : Filter ι} (f g : ι → Ω → ℝ) (y : Ω → ℝ)
    (hfg : TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun _ => 0))
    (hgy : TendstoInMeasure P g l y) : TendstoInMeasure P f l y := by
  rw [tendstoInMeasure_iff_norm] at hfg hgy ⊢
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hgy' := hgy δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using Tendsto.add (by simpa using hfg δ hδ) hgy')
  · exact Filter.Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [] with i
    refine le_trans ?_ (MeasureTheory.measure_union_le _ _)
    apply measure_mono
    intro ω hω
    by_contra hnot
    rcases not_or.mp (by assumption) with ⟨h1, h2⟩
    exact (not_le_of_gt (by
      calc
        ‖f i ω - y ω‖ = ‖(f i ω - g i ω) + (g i ω - y ω)‖ := by ring
        _ ≤ ‖f i ω - g i ω‖ + ‖g i ω - y ω‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add (lt_of_not_ge h1) (lt_of_not_ge h2)
        _ = ε := by ring)) hω

/-- For an `IsGMCOf` limit, the total cutoff mass under a uniformly convergent family of
nonnegative bounded-continuous weights converges in measure to the limit mass under the fixed
limiting weight. -/
theorem regularizedGMC_varyingWithDensity_univ_mass_tendstoInMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (u : ℝ → BoundedContinuousFunction ℂ ℝ) (hu : ∀ r z, 0 ≤ u r z)
    (v : BoundedContinuousFunction ℂ ℝ) (hv : ∀ z, 0 ≤ v z)
    (hconv : TendstoUniformly (fun r z => u r z) v atTop) :
    TendstoInMeasure P
      (fun r ω => (((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (u r z))) Set.univ).toReal) atTop
      (fun ω => ((M ω).withDensity
        (fun z => ENNReal.ofReal (v z)) Set.univ).toReal) := by
  let f : ℝ → Ω → ℝ := fun r ω => (((regularizedGMC P Xc γ r ω).withDensity
    (fun z => ENNReal.ofReal (u r z))) Set.univ).toReal
  let g : ℝ → Ω → ℝ := fun r ω => (((regularizedGMC P Xc γ r ω).withDensity
    (fun z => ENNReal.ofReal (v z))) Set.univ).toReal
  let y : Ω → ℝ := fun ω => ((M ω).withDensity
    (fun z => ENNReal.ofReal (v z)) Set.univ).toReal
  exact tendstoInMeasure_add_of_sub P f g y (by
    simpa [f, g] using
      regularizedGMC_varyingWithDensity_univ_mass_diff_tendstoInMeasure
        P X hX Xc hXc γ u hu v hv hconv) (by
    simpa [g, y] using
      regularizedGMC_withDensity_univ_mass_tendstoInMeasure
        P X hX Xc hXc γ M hM v hv)

/-! Finite-dimensional coordinate laws for one regularized GMC cutoff. -/

/-- Sets indexing the total mass and rational lower-box masses of a planar measure. -/
def gmcTiltCoordinateSet : Option (ℚ × ℚ) → Set ℂ
  | none => Set.univ
  | some i => gmcLowerBox i

def gmcTiltCoordinateIndex := TestFn ⊕ Option (ℚ × ℚ)

/-- The joint coordinates of a test field and planar measure, with measure values converted
into real coordinates for convergence-in-measure arguments. -/
def gmcTiltCoordinatePath (q : TestFn → ℝ) (μ : Measure ℂ) :
    gmcTiltCoordinateIndex → ℝ
  | .inl f => q f
  | .inr i => (μ (gmcTiltCoordinateSet i)).toReal

/-- Restriction of the joint field/measure path to a finite coordinate set. -/
def gmcTiltFiniteCoordinatePath (s : Finset gmcTiltCoordinateIndex)
    (q : TestFn → ℝ) (μ : Measure ℂ) : ∀ _i : {i // i ∈ s}, ℝ :=
  fun i => gmcTiltCoordinatePath q μ i.1

theorem measurable_gmcTiltCoordinatePath : Measurable
    (fun p : (TestFn → ℝ) × Measure ℂ => gmcTiltCoordinatePath p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  cases i with
  | inl f => exact (measurable_pi_apply f).comp measurable_fst
  | inr j =>
      exact (ENNReal.measurable_toReal.comp
        (Measure.measurable_coe (by
          cases j with
          | none => exact MeasurableSet.univ
          | some j => exact gmcLowerBox_measurableSet j))).comp measurable_snd

theorem measurable_gmcTiltFiniteCoordinatePath (s : Finset gmcTiltCoordinateIndex) :
    Measurable (fun p : (TestFn → ℝ) × Measure ℂ =>
      gmcTiltFiniteCoordinatePath s p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  exact (measurable_pi_apply i.1).comp measurable_gmcTiltCoordinatePath

/-- At each fixed cutoff, the finite real coordinates of the test field and cutoff GMC have
the Cameron--Martin transported joint law. -/
theorem equatorGFF_tilted_finiteGmcCoordinate_law_at_cutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (s : Finset gmcTiltCoordinateIndex) (r : ℝ) :
      Measure.map (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f)
        (regularizedGMC P Xc γ r ω))
        (P.withDensity (fun ω => ENNReal.ofReal
          (Real.exp (L ω - gaussianVariance P L / 2)))) =
      Measure.map (fun ω => gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))))) P := by
  classical
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let field : Ω → TestFn → ℝ := fun ω f => X ω f
  let fieldShift : Ω → TestFn → ℝ := fun ω f => X ω f +
    gaussianCovariance P (fun ω' => X ω' f) L
  let leftPath : Ω → (∀ i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s (field ω) (regularizedGMC P Xc γ r ω)
  let rightPath : Ω → (∀ i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s (fieldShift ω)
      ((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal
        (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))))
  have hregMeas :=
    regularizedGMC_measurable P X hX Xc hXc γ r
  have hcovCont :=
    continuous_gaussianCovariance_circle_of_IsGaussianL2Limit P X hX Xc hXc L hL r
  have hleft : Measurable leftPath := (measurable_gmcTiltFiniteCoordinatePath s).comp
    (Measurable.prodMk (by
      rw [measurable_pi_iff]
      exact fun f => (hX.2 f).1) hregMeas)
  have hregWeighted : Measurable (fun ω =>
      (regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal
        (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L)))) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hEval : (fun ω => (regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))) A) =
        fun ω => ∫⁻ z, A.indicator (fun z => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))) z ∂regularizedGMC P Xc γ r ω := by
      funext ω
      rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    exact hEval ▸ (Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul hcovCont.measurable))).indicator hA)).comp hregMeas
  have hright : Measurable rightPath := by
    refine (measurable_gmcTiltFiniteCoordinatePath s).comp
      (Measurable.prodMk ?_ hregWeighted)
    rw [measurable_pi_iff]
    intro f
    exact ((hX.2 f).1).add measurable_const
  apply Measure.ext
  intro A hA
  let F : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun q μ =>
    if gmcTiltFiniteCoordinatePath s q μ ∈ A then 1 else 0
  have hF : Measurable (fun p : (TestFn → ℝ) × Measure ℂ => F p.1 p.2) := by
    exact Measurable.ite (hA.preimage (measurable_gmcTiltFiniteCoordinatePath s)) measurable_const measurable_const
  have hEqInt := equatorGFF_tilted_test_regularizedGMC_cutoff_lintegral
    P X hX Xc hXc γ r L hL F hF
  have hPreLeft : MeasurableSet (leftPath ⁻¹' A) := hA.preimage hleft
  have hPreRight := hA.preimage hright
  have hleftInt : (∫⁻ ω in leftPath ⁻¹' A, density ω ∂P) =
      ∫⁻ ω, density ω * F (field ω) (regularizedGMC P Xc γ r ω) ∂P := by
    rw [← lintegral_indicator hPreLeft]
    apply lintegral_congr_ae
    filter_upwards [] with ω
    by_cases hx : leftPath ω ∈ A <;> simp [Set.indicator, F, leftPath, field, hx]
  have hrightInt : (P (rightPath ⁻¹' A)) =
      ∫⁻ ω, F (fieldShift ω)
        ((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L)))) ∂P := by
    trans ∫⁻ ω, (rightPath ⁻¹' A).indicator (fun _ => 1) ω ∂P
    · symm
      simp [lintegral_indicator_const hPreRight 1]
    rfl
  rw [Measure.map_apply hleft hA, withDensity_apply density hPreLeft]
  refine Eq.trans hleftInt ?_
  exact Measure.map_apply hright hA ▸ Eq.trans hEqInt hrightInt.symm

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Exact first-moment intensity from the uniform compact-test L¹ construction. -/

private theorem integral_indicator_one_toReal
    (A : Set ℂ) (hA : MeasurableSet A) (μ : Measure ℂ) :
    ∫ x, A.indicator (fun _ => 1) x ∂μ = (μ A).toReal := by
  rw [integral_indicator_const 1 hA, Measure.real_def, smul_eq_mul, mul_one]

/-- Uniform `L¹` convergence for the singleton charge and the indicator of a bounded Borel set
implies the bounded-mass hypothesis in the general intensity bridge. -/
theorem equatorGFF_GMC_bounded_mass_l1_of_uniform_L1
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (A : Set ℂ) (hA : MeasurableSet A) (R : ℝ)
    (hAR : A ⊆ Metric.closedBall 0 R) :
    Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal
      |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P)
      atTop (𝓝 0) := by
  classical
  let I : Set ℝ := {γ}
  let K := Metric.closedBall (0 : ℂ) R
  have hExists : ∀ η ∈ Set.Ioo (0 : ℝ) 2, ∃ N : Ω → Measure ℂ,
      IsGMCOf P X η N := by
    intro η hη
    obtain ⟨_, N, _, hN⟩ :=
      equatorGFF_circle_average_GMC_exists P X hX η hη.1 hη.2
    exact ⟨N, hN⟩
  let Mfam : ℝ → Ω → Measure ℂ := fun η =>
    if hη : η ∈ Set.Ioo (0 : ℝ) 2 then Classical.choose (hExists η hη) else 0
  have hMfam : ∀ η ∈ Set.Ioo (0 : ℝ) 2, IsGMCOf P X η (Mfam η) := by
    intro η hη
    dsimp [Mfam]
    exact dite_eq_left hη ▸ Classical.choose_spec (hExists η hη)
  have hUnique :=
    equatorGFF_GMC_unique_ae P X hX γ M (Mfam γ) hM (hMfam γ ⟨hγ, hγ2⟩)
  let fA := A.indicator (fun _ => (1 : ℝ))
  have hRegIntegral (r : ℝ) : ∀ᵐ ω ∂P,
      ∫ x, fA x ∂regularizedGMC P Xc γ r ω =
        (regularizedGMC P Xc γ r ω A).toReal := by
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
    exact integral_indicator_one_toReal A hA _
  have hMIntegral : ∀ ω,
      ∫ x, fA x ∂M ω = (M ω A).toReal := by
    intro ω
    exact integral_indicator_one_toReal A hA (M ω)
  let S : ℝ → ℝ≥0∞ := fun r => ⨆ η ∈ I, ⨆ (f : ℂ → ℝ) (_ : Measurable f)
      (_ : ∀ x, |f x| ≤ 1) (_ : ∀ x ∉ K, f x = 0),
      ∫⁻ ω, ENNReal.ofReal
        |∫ x, f x ∂regularizedGMC P Xc η r ω - ∫ x, f x ∂Mfam η ω| ∂P
  have hS : Tendsto S atTop (𝓝 0) := by
    simpa [S, I, K] using equatorGFF_GMC_uniform_L1 P X hX Xc hXc Mfam hMfam
      I (by simp [I]) (by
        intro η hη
        have hη' : η = γ := by assumption
        simpa [hη'] using ⟨hγ, hγ2⟩) K (isCompact_closedBall _ _) 1
  have hbound (r : ℝ) :
      ∫⁻ ω, ENNReal.ofReal
        |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P ≤ S r := by
    have hEq :
        ∫⁻ ω, ENNReal.ofReal
          |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P =
        ∫⁻ ω, ENNReal.ofReal
          |∫ x, fA x ∂regularizedGMC P Xc γ r ω - ∫ x, fA x ∂Mfam γ ω| ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hRegIntegral r, hUnique] with ω hω hωM
      have hlim : ∫ x, fA x ∂Mfam γ ω = (M ω A).toReal := by
        exact hωM.symm ▸ hMIntegral ω
      simp [fA, hω, hlim]
    rw [hEq]
    refine le_iSup_of_le γ ?_
    refine le_iSup_of_le (show γ ∈ I by simp [I]) ?_
    refine le_iSup_of_le fA ?_
    refine le_iSup_of_le (measurable_const.indicator hA) ?_
    refine le_iSup_of_le (by
      intro x
      by_cases hx : x ∈ A <;> simp [fA, hx]) ?_
    exact le_iSup_of_le (by
      intro x hxK
      by_cases hxA : x ∈ A
      · exact (hxK (hAR hxA)).elim
      · simp [fA, hxA]) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
    (fun r => zero_le) hbound

/-- Exact expected GMC mass on every measurable set. -/
theorem equatorGFF_GMC_intensity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (A : Set ℂ) (hA : MeasurableSet A) :
    ∫⁻ ω, M ω A ∂P = gmcReferenceMeasure A := by
  obtain ⟨Xc, hXc, _⟩ := hM.2
  refine equatorGFF_GMC_intensity_of_bounded_mass_l1 P X hX γ hγ hγ2 M hM Xc hXc
    (fun B hB R hBR => ?_) A hA
  exact equatorGFF_GMC_bounded_mass_l1_of_uniform_L1 P X hX γ hγ hγ2 M hM
    Xc hXc B hB R hBR

/-- The exact intensity forces the limiting chaos to be nonzero almost surely. -/
theorem _root_.DOZZ.equatorGFF_GMC_nontrivial
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) :
    ¬ ∀ᵐ ω ∂P, M ω = 0 := by
  apply equatorGFF_GMC_nontrivial_of_intensity P M
  intro A hA
  exact equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM A hA

/-! The single-circle inserted measure converges to the singular rooted measure. -/

/-- Exact intensity rules out an atom at every fixed deterministic root. -/
theorem gmc_atomless_at_root_of_isGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (u : ℂ) :
    ∀ᵐ ω ∂P, M ω {u} = 0 := by
  exact (lintegral_eq_zero_iff' (gmc_set_mass_aemeasurable_of_isGMCOf
    P X hX γ hγ hγ2 M hM {u} (measurableSet_singleton u))).mp
    ((equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM {u}
      (measurableSet_singleton u)).trans ((withDensity_absolutelyContinuous volume
        (fun x : ℂ => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)))) (measure_singleton u)))

/-- Finiteness of the point insertion and absence of a root atom give convergence of every
measurable-set mass of the circle insertion. The chaos measure itself is fixed throughout. -/
theorem circleRootedMeasure_mass_tendsto
    (γ : ℝ) (u : ℂ) (μ : Measure ℂ) (hAtom : μ {u} = 0)
    (hRoot : IsFiniteMeasure (gmcRootedMeasure γ u μ))
    (A : Set ℂ) (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ =>
      (μ.withDensity (fun x => ENNReal.ofReal
        (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n)))) A)
      atTop (𝓝 (gmcRootedMeasure γ u μ A)) := by
  let w : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x))
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * Real.log 2))
  let F : ℕ → ℂ → ℝ≥0∞ := fun n x => A.indicator (fun x => ENNReal.ofReal
    (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n))) x
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (CirclePotential.measurable_gffKernel u)))
  have hF (n : ℕ) : Measurable (F n) := by
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_circleKernelPotential u (n : ℝ)).measurable))).indicator hA
  have hne : ∀ᵐ x ∂μ, x ≠ u := by
    apply ae_iff.mpr
    simpa using hAtom
  have hbound (n : ℕ) : F n ≤ᵐ[μ] fun x => C * w x := by
    filter_upwards [hne] with x hxu
    have hpot := circleRootPotential_le_point_add_log_two u x (n : ℝ)
      (Nat.cast_nonneg n) hxu
    have he : ENNReal.ofReal
        (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u (n : ℝ))) ≤ C * w x := by
      have h := ENNReal.ofReal_le_ofReal (by
        calc
          _ ≤ Real.exp (γ ^ 2 * (gffKernel u x + Real.log 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpot (sq_nonneg γ))
          _ = _ := by rw [mul_add, Real.exp_add, mul_comm])
      simpa only [ENNReal.ofReal_mul (Real.exp_nonneg _), C, w] using h
    by_cases hx : x ∈ A
    · simpa [F, hx] using he
    · simp [F, hx]
  have hfin : (∫⁻ x, C * w x ∂μ) ≠ ⊤ := by
    let _ := hRoot
    refine lintegral_const_mul C hw ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have h := measure_ne_top (gmcRootedMeasure γ u μ) Set.univ
    simpa only [gmcRootedMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, w] using h
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (A.indicator w x)) := by
    filter_upwards [hne] with x hxu
    have hpot := (circleRootPotential_tendsto u x hxu).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    have h : Tendsto (fun n : ℕ => ENNReal.ofReal
        (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u (n : ℝ)))) atTop
        (𝓝 (w x)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hpot.const_mul (γ ^ 2)))
    by_cases hx : x ∈ A
    · simpa [F, Set.indicator_of_mem hx, w] using h
    · simp only [F, Set.indicator_of_notMem hx]
      exact tendsto_const_nhds
  have ht := tendsto_lintegral_of_dominated_convergence (fun x => C * w x) hF hbound hfin hlim
  simpa only [F, gmcRootedMeasure, withDensity_apply _ hA,
    ← lintegral_indicator hA, w] using ht

/-! Bounded marks preserve the L1 limit of the root mass. -/

/-- A fixed bounded measurable mark can multiply an L1-convergent density. -/
theorem integral_bounded_mul_tendsto_of_l1
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ) (G φ : Ω → ℝ)
    (hF : ∀ n, Integrable (F n) P) (hG : Integrable G P)
    (hφ : AEStronglyMeasurable φ P) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ ω, |φ ω| ≤ B)
    (hL1 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal |F n ω - G ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, φ ω * F n ω ∂P) atTop
      (𝓝 (∫ ω, φ ω * G ω ∂P)) := by
  have hφnorm : ∀ᵐ ω ∂P, ‖φ ω‖ ≤ B := ae_of_all _ fun ω => by
    bound
  refine tendsto_integral_of_L1 _
    (hG.bdd_mul hφ hφnorm).1 (Eventually.of_forall fun n => (hF n).bdd_mul hφ hφnorm) ?_
  have hscale : Tendsto (ENNReal.ofReal B *
      ∫⁻ ω, ENNReal.ofReal |F · ω - G ω| ∂P) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hL1 (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
    (fun _ => zero_le) (fun n => ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  change ‖φ ω * F n ω - φ ω * G ω‖ₑ ≤
    _ * _
  rw [← mul_sub, Real.enorm_eq_ofReal_abs, abs_mul]
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hbound ω) (abs_nonneg _))).trans_eq
      (ENNReal.ofReal_mul hB)

/-- A finite expected nonnegative mass has an integrable real representative. -/
theorem integrable_mass_toReal_of_finite_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → ℝ≥0∞)
    (ha : AEMeasurable a P) (haFinite : ∀ᵐ ω ∂P, a ω ≠ ⊤)
    (hmean : (∫⁻ ω, a ω ∂P) < ⊤) : Integrable (fun ω => (a ω).toReal) P := by
  refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable ha).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact (lintegral_congr_ae (by
    filter_upwards [haFinite] with ω hω
    exact ENNReal.ofReal_toReal hω)).trans_lt hmean

/-- A bounded nonnegative sample mark preserves convergence of extended expected set masses. -/
theorem regularizedGMC_bounded_mass_mark_lintegral_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (A : Set ℂ) (hA : MeasurableSet A) (R : ℝ)
    (hAR : A ⊆ Metric.closedBall 0 R)
    (φ : Ω → ℝ) (hφ : AEStronglyMeasurable φ P)
    (hφpos : ∀ ω, 0 ≤ φ ω) (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ ω, |φ ω| ≤ B) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (φ ω) *
      regularizedGMC P Xc γ (n : ℝ) ω A ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (φ ω) * M ω A ∂P)) := by
  /- Bounded observables of the sample, including any fixed field/chaos cylinder, can multiply
the bounded-set cutoff mass while retaining convergence of its expected value. -/
  have regularizedGMC_bounded_mass_mark_integral_tendsto :
      Tendsto (fun n : ℕ => ∫ ω, φ ω *
        (regularizedGMC P Xc γ (n : ℝ) ω A).toReal ∂P) atTop
        (𝓝 (∫ ω, φ ω * (M ω A).toReal ∂P)) := by
    have href :=
      lt_of_le_of_lt (measure_mono (Set.subset_univ A)) gmcReferenceMeasure_univ_ne_top.lt_top
    have hcut (n : ℕ) : Integrable (fun ω =>
        (regularizedGMC P Xc γ (n : ℝ) ω A).toReal) P := by
      apply integrable_mass_toReal_of_finite_expectation
      · exact ((Measure.measurable_coe hA).comp
          (regularizedGMC_measurable P X hX Xc hXc γ n)).aemeasurable
      · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ (n : ℝ)] with ω hω
        finiteness
      · exact regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ (n : ℝ) A hA ▸ href
    exact integral_bounded_mul_tendsto_of_l1 P _ _ φ hcut (by
      apply integrable_mass_toReal_of_finite_expectation
      · exact gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM A hA
      · exact ae_of_all _ fun ω => @measure_ne_top ℂ _ _ (hM.1 ω) A
      · exact equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM A hA ▸ href) hφ B hB hbound
      ((equatorGFF_GMC_bounded_mass_l1_of_uniform_L1
        P X hX γ hγ hγ2 M hM Xc hXc A hA R hAR).comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have href :=
    lt_of_le_of_lt (measure_mono (Set.subset_univ A)) gmcReferenceMeasure_univ_ne_top.lt_top
  have hmark (a : Ω → ℝ≥0∞) (ha : AEMeasurable a P)
      (hafin : ∀ᵐ ω ∂P, a ω ≠ ⊤) (hmean : (∫⁻ ω, a ω ∂P) < ⊤) :
      ENNReal.ofReal (∫ ω, φ ω * (a ω).toReal ∂P) =
        ∫⁻ ω, ENNReal.ofReal (φ ω) * a ω ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal ((integrable_mass_toReal_of_finite_expectation P a ha hafin hmean).bdd_mul hφ (ae_of_all _ fun ω => by
      bound))
      (ae_of_all _ fun ω => mul_nonneg (hφpos ω) ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [hafin] with ω hω
    rw [ENNReal.ofReal_mul (hφpos ω), ENNReal.ofReal_toReal hω]
  have hcut (n : ℕ) : ENNReal.ofReal (∫ ω, φ ω *
      (regularizedGMC P Xc γ (n : ℝ) ω A).toReal ∂P) =
      ∫⁻ ω, ENNReal.ofReal (φ ω) * regularizedGMC P Xc γ (n : ℝ) ω A ∂P := by
    apply hmark
    · exact ((Measure.measurable_coe hA).comp
        (regularizedGMC_measurable P X hX Xc hXc γ n)).aemeasurable
    · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ (n : ℝ)] with ω hω
      finiteness
    · exact regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ (n : ℝ) A hA ▸ href
  have hlim : ENNReal.ofReal (∫ ω, φ ω * (M ω A).toReal ∂P) =
      ∫⁻ ω, ENNReal.ofReal (φ ω) * M ω A ∂P := by
    apply hmark
    · exact gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM A hA
    · exact ae_of_all _ fun ω => @measure_ne_top ℂ _ _ (hM.1 ω) A
    · exact equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM A hA ▸ href
  simpa only [Function.comp_def, hcut, hlim] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (regularizedGMC_bounded_mass_mark_integral_tendsto)

end DOZZ.Proofs

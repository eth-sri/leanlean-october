/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.Moments.RhoCoulomb
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace
open scoped Distributions _root_.ENNReal Topology

/-- The change in the equator pinning potential under the swap of zero and one. -/
def symmetryReflectionPotential (x : ℂ) : ℝ :=
  Real.log (normPlus (1 - x)) - Real.log (normPlus x)

/-- Reflection is involutive. -/
theorem symmetryReflection_involutive : Function.Involutive (fun x : ℂ => 1 - x) := by
  intro x
  ring

/-- The potential reverses sign under reflection. -/
theorem symmetryReflectionPotential_reflect (x : ℂ) :
    symmetryReflectionPotential (1 - x) = -symmetryReflectionPotential x := by
  unfold symmetryReflectionPotential
  ring
/-- The two compactifying norms are comparable under reflection. -/
theorem normPlus_reflection_le (x : ℂ) : normPlus (1 - x) ≤ 2 * normPlus x := by
  have h1 : 1 ≤ normPlus x := le_max_left _ _
  have hx : ‖x‖ ≤ normPlus x := le_max_right _ _
  apply max_le
  · linarith
  · have h := norm_sub_le 1 x
    rw [norm_one] at h
    linarith

/-- The affine re-pinning potential is continuous on the plane. -/
theorem symmetryReflectionPotential_continuous : Continuous symmetryReflectionPotential := by
  have hn : Continuous normPlus := continuous_const.max continuous_norm
  have hp (x : ℂ) :=
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)).ne'
  exact ((hn.comp (continuous_const.sub continuous_id)).log (fun x => hp _)).sub
    (hn.log hp)

/-- The change of pinning is uniformly bounded, including at infinity. -/
theorem symmetryReflectionPotential_bound (x : ℂ) :
    |symmetryReflectionPotential x| ≤ Real.log 2 := by
  have hu (y : ℂ) : symmetryReflectionPotential y ≤ Real.log 2 := by
    have hp : 0 < normPlus y := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hq : 0 < normPlus (1 - y) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    unfold symmetryReflectionPotential
    rw [← Real.log_div hq.ne' hp.ne']
    apply Real.log_le_log (div_pos hq hp)
    exact (div_le_iff₀ hp).mpr (normPlus_reflection_le y)
  apply abs_le.mpr
  constructor
  · have h := hu (1 - x)
    rw [symmetryReflectionPotential_reflect] at h
    linarith
  · exact hu x

/-- A bounded continuous representative of the affine pinning potential for Gaussian tilt. -/
def symmetryReflectionPotentialBCF : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup symmetryReflectionPotential
    symmetryReflectionPotential_continuous (Real.log 2) (fun x => by
      simpa only [Real.norm_eq_abs] using symmetryReflectionPotential_bound x)

/-- The affine interchange of the two finite insertions as a homeomorphism. -/
def symmetryReflectionHomeomorph : ℂ ≃ₜ ℂ where
  toFun x := 1 - x
  invFun x := 1 - x
  left_inv := symmetryReflection_involutive
  right_inv := symmetryReflection_involutive
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

/-- Pullback of a test density through the unit-Jacobian reflection. -/
def symmetryReflectionTest (f : TestFn) : TestFn :=
  ⟨fun x => f (1 - x), f.contDiff.comp (contDiff_const.sub contDiff_id),
    f.hasCompactSupport.comp_homeomorph symmetryReflectionHomeomorph, subset_univ _⟩

/-- Reflection preserves every uniform derivative norm. -/
theorem norm_iteratedFDeriv_symmetryReflection (f : ℂ → ℝ) (i : ℕ) (x : ℂ) :
    ‖iteratedFDeriv ℝ i (fun y => f (1 - y)) x‖ = ‖iteratedFDeriv ℝ i f (1 - x)‖ := by
  have hn := (LinearIsometryEquiv.neg ℝ : ℂ ≃ₗᵢ[ℝ] ℂ).norm_iteratedFDeriv_comp_right (fun y => f (1 + y)) x i
  simp only [LinearIsometryEquiv.coe_neg] at hn
  conv at hn => rhs; rhs; equals iteratedFDeriv ℝ i f (1 - x) =>
    simp only [← iteratedFDerivWithin_univ]
    simpa only [vadd_eq_add, image_add_left, add_univ, vadd_set_univ, sub_eq_add_neg] using
      iteratedFDerivWithin_comp_add_left (s := univ) i 1 _
  assumption

/-- Pullback on a fixed compact support, with its derivative seminorm bounds. -/
def symmetryReflectionSupportedCLM (K : Compacts ℂ) :
    𝓓_{K}(ℂ, ℝ) →L[ℝ] 𝓓_{K.map symmetryReflectionHomeomorph symmetryReflectionHomeomorph.continuous}(ℂ, ℝ) := by
  apply ContDiffMapSupportedIn.mkCLM ℝ (fun f x => f (1 - x))
  · intro f g x; rfl
  · intro c f x; rfl
  · intro f; exact f.contDiff.comp (contDiff_const.sub contDiff_id)
  · intro f x hx
    apply f.zero_on_compl
    intro h
    apply hx
    exact ⟨1 - x, h, symmetryReflection_involutive x⟩
  · intro i _hi
    refine ⟨{i}, 1, zero_le_one, fun f x _hx => ?_⟩
    rw [norm_iteratedFDeriv_symmetryReflection]
    simpa only [Finset.sup_singleton, one_mul] using
      ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top (𝕜 := ℝ)
        (f := f) (x := 1 - x)

/-- The test pullback is continuous for the actual test-function topology. -/
def symmetryReflectionTestCLM : TestFn →L[ℝ] TestFn := by
  apply TestFunction.mkCLM ℝ symmetryReflectionTest
  · intro f g; ext x; rfl
  · intro c f; ext x; rfl
  · intro K hK
    have he : symmetryReflectionTest ∘ TestFunction.ofSupportedIn hK =
        TestFunction.ofSupportedIn (subset_univ _) ∘ symmetryReflectionSupportedCLM K := by
      funext f
      ext x
      rfl
    rw [he]
    exact (TestFunction.continuous_ofSupportedIn (subset_univ _)).comp
      (symmetryReflectionSupportedCLM K).continuous

/-- The canonical density picks up precisely the charge times the pinning change. -/
theorem rho_reflection_density (γ α₁ α₂ α₃ : ℝ) (x : ℂ) :
    normPlus (1 - x) ^ (γ * (α₁ + α₂ + α₃)) /
      (‖1 - x‖ ^ (γ * α₁) * ‖(1 - x) - 1‖ ^ (γ * α₂)) =
    Real.exp (γ * (α₁ + α₂ + α₃) * symmetryReflectionPotential x) *
      (normPlus x ^ (γ * (α₂ + α₁ + α₃)) /
        (‖x‖ ^ (γ * α₂) * ‖x - 1‖ ^ (γ * α₁))) := by
  have hn (y : ℂ) : 0 < normPlus y := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have he (t : ℝ) : normPlus (1 - x) ^ t =
      Real.exp (t * symmetryReflectionPotential x) * normPlus x ^ t := by
    rw [Real.rpow_def_of_pos (hn _), Real.rpow_def_of_pos (hn x), ← Real.exp_add]
    congr 1
    unfold symmetryReflectionPotential
    ring
  rw [norm_sub_rev, show (1 - x) - 1 = -x by ring, norm_neg, he]
  ring

/-- The Lebesgue mass of a test density, as a continuous distribution. -/
def symmetryTestIntegralCLM : TestFn →L[ℝ] ℝ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ)
    volume (fun _ : ℂ => (1 : ℝ))

/-- The continuous mass functional has its intended integral value. -/
theorem symmetryTestIntegralCLM_apply (f : TestFn) :
    symmetryTestIntegralCLM f = ∫ x, f x := by
  rw [symmetryTestIntegralCLM,
    TestFunction.integralAgainstBilinCLM_eq_integral
      ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn univ)]
  simp

/-- Actual correlated affine re-pinning on the original probability space. -/
def symmetryRepinnedField
    {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (ω : Ω) : Distr :=
  { toFun := fun f => X ω (symmetryReflectionTestCLM f) - L ω * symmetryTestIntegralCLM f
    map_add' := by
      intro f g
      rw [map_add, map_add, map_add]
      ring
    map_smul' := by
      intro c f
      rw [map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, RingHom.id_apply]
      ring
    cont := ((X ω).continuous.comp symmetryReflectionTestCLM.continuous).sub
      (continuous_const.mul symmetryTestIntegralCLM.continuous) }

/-- Every re-pinned evaluation retains the correlated scalar subtraction. -/
theorem symmetryRepinnedField_apply
    {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (ω : Ω) (f : TestFn) :
    symmetryRepinnedField X L ω f = X ω (symmetryReflectionTest f) - L ω * ∫ x, f x := by
  change X ω (symmetryReflectionTestCLM f) - L ω * symmetryTestIntegralCLM f = _
  rw [symmetryTestIntegralCLM_apply]
  rfl

/-- A finite correlated scalar preserves convergence in probability. No independence is used. -/
theorem tendstoInMeasure_mul_same_space
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {l : Filter ι} (f : ι → Ω → ℝ) (g W : Ω → ℝ)
    (hW : Measurable W) (hfg : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω => W ω * f i ω) l (fun ω => W ω * g ω) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  let T : ℕ → Set Ω := fun n => {ω | n < |W ω|}
  have hTmeas n : MeasurableSet (T n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hW)
  have hTanti : Antitone T := by
    intro n m hnm ω hω
    change _ < _ at hω
    exact lt_of_le_of_lt (by exact_mod_cast hnm) hω
  have hTinter : (⋂ n, T n) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨n, hn⟩ := exists_nat_gt |W ω|
    exact (not_lt_of_ge hn.le) (h n)
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (by
    simpa only [hTinter, measure_empty, Function.comp_def] using tendsto_measure_iInter_atTop (μ := P) (s := T)
      (fun n => (hTmeas n).nullMeasurableSet) hTanti ⟨0, measure_ne_top P _⟩)) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)
  let K := (N : ℝ) + 1
  have hK : 0 < K := by positivity
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hfg) (ε / K) (div_pos hε hK))) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)] with i hi
  have hsubset : {ω | ε ≤ ‖W ω * f i ω - W ω * g ω‖} ⊆
      {ω | K < |W ω|} ∪ {ω | ε / K ≤ ‖f i ω - g ω‖} := by
    intro ω hω
    by_contra hnot
    have hnot' := not_or.mp hnot
    have hh : ‖W ω * f i ω - W ω * g ω‖ < ε := by
      rw [← mul_sub, norm_mul, Real.norm_eq_abs]
      refine lt_of_lt_of_eq ?_ (mul_div_cancel₀ ε hK.ne')
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_not_gt hnot'.1) (norm_nonneg _)) (mul_lt_mul_of_pos_left (lt_of_not_ge hnot'.2) hK)
    exact (not_le_of_gt hh) hω
  refine le_trans (measure_mono hsubset) ?_
  refine le_of_le_of_eq ?_ (ENNReal.add_halves δ)
  exact le_trans (measure_union_le _ _) (add_le_add (by
    simpa [T, K, Nat.cast_add, Nat.cast_one] using hN (N + 1) (by omega)) hi)

/-- Correlated real differences preserve convergence in probability. -/
theorem tendstoInMeasure_sub_same_space
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    (f g : ι → Ω → ℝ) (F G : Ω → ℝ)
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun ω => F ω - G ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hhalf := half_pos hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (𝓝 0)) (by simpa using (hf _ hhalf).add (hg _ hhalf)) (fun _ => bot_le)
  intro i
  refine le_trans ?_ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  by_contra hnot
  have hn := not_or.mp hnot
  have h1 : ‖f i ω - F ω‖ < ε / 2 := lt_of_not_ge hn.1
  have h2 : ‖g i ω - G ω‖ < ε / 2 := lt_of_not_ge hn.2
  have heq : (f i ω - g i ω) - (F ω - G ω) =
      (f i ω - F ω) - (g i ω - G ω) := by ring
  have hb := norm_sub_le (f i ω - F ω) (g i ω - G ω)
  change ε ≤ ‖(f i ω - g i ω) - (F ω - G ω)‖ at hω
  rw [heq] at hω
  linarith

/-- Reflection preserves planar Lebesgue integrals, with the actual affine substitution. -/
theorem symmetryReflection_integral (f : ℂ → ℝ) :
    (∫ x, f (1 - x)) = ∫ x, f x :=
  (Measure.measurePreserving_sub_left volume 1).integral_comp
    symmetryReflectionHomeomorph.measurableEmbedding f

/-- The finite-energy scalar normalization of reflection. -/
def symmetryReflectionKappa : ℝ :=
  ∫ w, Real.log (normPlus w) ∂circleMeasure 1 0

/-- The mixed point/circle potential contains both the pinning change and its circle average. -/
theorem reflection_source_circle_potential (x : ℂ) :
    (∫ w, gffKernel (1 - x) w ∂circleMeasure 1 0) =
      symmetryReflectionPotential x + symmetryReflectionKappa := by
  simp [integral_gffKernel_circleMeasure, neg_zero, Real.exp_zero,
    show 1 - (1 - x) = x by ring]
  unfold symmetryReflectionPotential symmetryReflectionKappa normPlus
  ring

/-- Actual cross covariance of a reflected test with the source normalization circle. -/
theorem reflection_test_circle_cross (f : TestFn) :
    circleCross 1 0 (symmetryReflectionTest f) =
      ∫ x, f x * (symmetryReflectionPotential x + symmetryReflectionKappa) := by
  unfold circleCross
  have he : (fun y => symmetryReflectionTest f y *
      ∫ w, gffKernel y w ∂circleMeasure 1 0) =
      fun y => (fun x : ℂ => f x * (symmetryReflectionPotential x + symmetryReflectionKappa))
        (1 - y) := by
    funext y
    have hp := reflection_source_circle_potential (1 - y)
    conv at hp => lhs; rhs; ring
    rw [hp]
    rfl
  exact he ▸ symmetryReflection_integral (fun x => f x * (symmetryReflectionPotential x + symmetryReflectionKappa))

/-- The normalization circle has variance twice the pinning constant. -/
theorem reflection_normalization_variance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) :
    gaussianVariance P (fun ω => Xc ω 1 0) = 2 * symmetryReflectionKappa := by
  unfold gaussianVariance
  rw [isCircleAverage_covariance P X hX Xc hXc]
  change circleSelfEnergy 1 0 = _
  simp [circleSelfEnergy_eq, zero_add, symmetryReflectionKappa]

/-- The reflection pullback preserves test mass. -/
theorem symmetryReflection_testMass (f : TestFn) :
    testMass (symmetryReflectionTest f) = testMass f :=
  symmetryReflection_integral f

/-- Translation and negation preserve the logarithmic part of the test pairing. -/
theorem symmetryReflection_logPairing (f g : TestFn) :
    testFnLogPairing (symmetryReflectionTest f) (symmetryReflectionTest g) =
      testFnLogPairing f g := by
  rw [testFnLogPairing_eq_complex, testFnLogPairing_eq_complex]
  convert ((Measure.measurePreserving_sub_left volume 1).prod
    (Measure.measurePreserving_sub_left volume 1)).integral_comp
    (symmetryReflectionHomeomorph.prodCongr symmetryReflectionHomeomorph).measurableEmbedding (fun p => f p.1 * g p.2 * (-Real.log ‖p.1 - p.2‖)) using 1
  · congr 1
    funext p
    change f (1 - p.1) * g (1 - p.2) * (-Real.log ‖p.1 - p.2‖) =
      f (1 - p.1) * g (1 - p.2) * (-Real.log ‖(1 - p.1) - (1 - p.2)‖)
    conv_rhs => arg 2; arg 1; arg 1; arg 1; equals -(p.1 - p.2) => ring
    rw [norm_neg]

/-- Replacing the pinning potential adds exactly its bounded difference. -/
theorem symmetryReflection_testPotential (f : TestFn) :
    testFnPotential (symmetryReflectionTest f) = testFnPotential f +
      ∫ x, f x * symmetryReflectionPotential x := by
  rw [testFnPotential_eq_complex_logPlus, testFnPotential_eq_complex_logPlus]
  have h := symmetryReflection_integral (fun x => f x * Real.log (normPlus (1 - x)))
  conv at h => lhs; rhs; equals fun x => f (1 - x) * Real.log (normPlus x) =>
    funext x
    conv_lhs => arg 2; arg 1; arg 1; equals x => ring
  change (∫ x, f (1 - x) * Real.log (normPlus x)) =
    (∫ x, f x * Real.log (normPlus x)) + ∫ x, f x * symmetryReflectionPotential x
  rw [h]
  have hi : Integrable (fun x => f x * Real.log (normPlus x)) volume := by
    exact (f.continuous.mul ((continuous_const.max continuous_norm).log
      (fun x => (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'))).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hd : Integrable (fun x => f x * symmetryReflectionPotential x) volume :=
    (f.continuous.mul symmetryReflectionPotential_continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  rw [← integral_add hi hd]
  congr 1
  funext x
  unfold symmetryReflectionPotential
  ring

/-- The covariance form carries the two correlated pinning corrections. -/
theorem gffCov_symmetryReflectionTest (f g : TestFn) :
    gffCov (symmetryReflectionTest f) (symmetryReflectionTest g) = gffCov f g +
      (∫ x, f x * symmetryReflectionPotential x) * testMass g +
      testMass f * (∫ x, g x * symmetryReflectionPotential x) := by
  rw [gffCov_eq_equatorLogEnergy, gffCov_eq_equatorLogEnergy,
    symmetryReflection_testMass, symmetryReflection_testMass,
    symmetryReflection_testPotential, symmetryReflection_testPotential,
    symmetryReflection_logPairing]
  ring

/-- Reflection sends each uniform circle to the reflected uniform circle. -/
theorem symmetryReflection_circle_integral (f : ℂ → ℝ) (hf : Measurable f) (x : ℂ) (r : ℝ) :
    (∫ z, f (1 - z) ∂circleMeasure x r) = ∫ z, f z ∂circleMeasure (1 - x) r := by
  have hφ : Measurable (fun z : ℂ => 1 - z) := measurable_const.sub measurable_id
  have hφf : Measurable (fun z => f (1 - z)) := hf.comp hφ
  rw [integral_circleMeasure_eq_circleAverage x r _ hφf,
    integral_circleMeasure_eq_circleAverage (1 - x) r f hf]
  trans Real.circleAverage (fun z => f (-Real.exp (-r) * z + (1 - x))) 0 1
  · rw [Real.circleAverage_eq_circleAverage_zero_one]
    ring
  refine Eq.trans ?_ Real.circleAverage_neg_radius
  simpa only [Complex.ofReal_neg] using
  (Real.circleAverage_eq_circleAverage_zero_one
    (R := -Real.exp (-r))).symm

/-- The reflection potential's circle mean is the difference of the two pinning means. -/
theorem symmetryReflection_circle_potential (x : ℂ) (r : ℝ) :
    (∫ z, symmetryReflectionPotential z ∂circleMeasure x r) =
      (∫ z, Real.log (normPlus z) ∂circleMeasure (1 - x) r) -
        (∫ z, Real.log (normPlus z) ∂circleMeasure x r) := by
  have hmeas := continuous_log_normPlus.measurable
  have hcont : Continuous (fun z => Real.log (normPlus (1 - z))) :=
    continuous_log_normPlus.comp (continuous_const.sub continuous_id)
  erw [integral_sub (integrable_circleMeasure_of_circleIntegrable x r hcont.measurable
    hcont.continuousOn.circleIntegrable') (integrable_log_normPlus_circleMeasure x r),
    symmetryReflection_circle_integral _ hmeas]

/-- The mixed reflected circle potential has exactly the two pinning corrections. -/
theorem symmetryReflection_circle_kernel (x z : ℂ) (r : ℝ) :
    (∫ w, gffKernel (1 - z) w ∂circleMeasure (1 - x) r) =
      (∫ w, gffKernel z w ∂circleMeasure x r) + symmetryReflectionPotential z +
        (∫ w, symmetryReflectionPotential w ∂circleMeasure x r) := by
  rw [integral_gffKernel_circleMeasure, integral_gffKernel_circleMeasure,
    symmetryReflection_circle_potential]
  conv_lhs => lhs; lhs; rhs; rhs; rhs; equals ‖x - z‖ =>
    conv_lhs => arg 1; equals -(x - z) => ring
    rw [norm_neg]
  unfold symmetryReflectionPotential
  ring

/-- The mixed energy transforms with both pinning corrections. -/
theorem reflection_circle_cross (x : ℂ) (r : ℝ) (f : TestFn) :
    circleCross (1 - x) r (symmetryReflectionTest f) = circleCross x r f +
      (∫ z, f z * symmetryReflectionPotential z) +
      testMass f * (∫ z, symmetryReflectionPotential z ∂circleMeasure x r) := by
  have hc : Continuous (fun z => ∫ w, gffKernel z w ∂circleMeasure x r) := by
    simp_rw [integral_gffKernel_circleMeasure]
    exact (((continuous_const.max (continuous_const.sub continuous_id).norm).log
      (fun z => (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne')).neg.add continuous_log_normPlus).add continuous_const
  have hi : Integrable (fun z => f z * ∫ w, gffKernel z w ∂circleMeasure x r) :=
    (f.continuous.mul hc).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hd : Integrable (fun z => f z * symmetryReflectionPotential z) :=
    (f.continuous.mul symmetryReflectionPotential_continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  unfold circleCross
  rw [← symmetryReflection_integral (fun z => symmetryReflectionTest f z *
    ∫ w, gffKernel z w ∂circleMeasure (1 - x) r)]
  change (∫ z, f (1 - (1 - z)) *
    ∫ w, gffKernel (1 - z) w ∂circleMeasure (1 - x) r) = _
  simp only [show ∀ z : ℂ, 1 - (1 - z) = z from symmetryReflection_involutive]
  simp_rw [symmetryReflection_circle_kernel, mul_add]
  have ho := integral_add (hi.add hd)
    ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).mul_const (∫ w, symmetryReflectionPotential w ∂circleMeasure x r))
  have hin := integral_add hi hd
  simp only [Pi.add_def] at ho hin
  rw [ho, hin, integral_mul_const]
  rfl

/-- Circle self-energy transforms by twice the mean pinning correction. -/
theorem reflection_circle_self (x : ℂ) (r : ℝ) :
    circleSelfEnergy (1 - x) r = circleSelfEnergy x r +
      2 * (∫ z, symmetryReflectionPotential z ∂circleMeasure x r) := by
  rw [circleSelfEnergy_eq, circleSelfEnergy_eq, symmetryReflection_circle_potential]
  ring

/-- Reflection preserves the zero-gap limit for normalized weak circle approximations. -/
theorem reflection_circle_energy_gap (x : ℂ) (r : ℝ) (f : TestFn) :
    circleEnergyGap (1 - x) r (symmetryReflectionTest f) = circleEnergyGap x r f +
      2 * (testMass f - 1) * ((∫ z, f z * symmetryReflectionPotential z) -
        (∫ z, symmetryReflectionPotential z ∂circleMeasure x r)) := by
  unfold circleEnergyGap
  rw [gffCov_symmetryReflectionTest, reflection_circle_cross, reflection_circle_self]
  ring

/-- The reflected and re-pinned test variable has precisely the original covariance diagonal. -/
theorem reflection_repinned_variance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (f : TestFn) :
    variance (fun ω => symmetryRepinnedField X (Xc · 1 0) ω f) P = gffCov f f := by
  let : IsProbabilityMeasure P := hX.1
  let L := (Xc · 1 0)
  let A := (X · (symmetryReflectionTest f))
  let m := testMass f
  have hA : MemLp A 2 P := equatorGFF_test_memLp X hX (symmetryReflectionTest f)
  have hL : MemLp L 2 P := hXc.2.1 1 0
  have hm := hL.const_mul m
  have hAmean : ∫ ω, A ω ∂P = 0 := equatorGFF_test_integral X hX (symmetryReflectionTest f)
  have hLmean : ∫ ω, L ω ∂P = 0 := (circleAverage_isGaussianProcess P X Xc hX hXc).2 1 0
  have hvarL : variance L P = 2 * symmetryReflectionKappa := by
    simp [variance_eq_integral hL.aemeasurable, hLmean, sub_zero, pow_two]
    exact reflection_normalization_variance P X hX Xc hXc
  have hcov : covariance A L P =
      ∫ x, f x * (symmetryReflectionPotential x + symmetryReflectionKappa) := by
    have he : covariance A L P = gaussianCovariance P A L := by
      simp [covariance, hAmean, hLmean, sub_zero, gaussianCovariance]
    exact he ▸ (by
        rw [isCircleAverage_cross_covariance P X hX Xc hXc,
          reflection_test_circle_cross])
  have hd : Integrable (fun x => f x * symmetryReflectionPotential x) volume :=
    (f.continuous.mul symmetryReflectionPotential_continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  conv_lhs => arg 1; equals fun ω => A ω - m * L ω =>
    funext ω
    rw [symmetryRepinnedField_apply]
    dsimp [A, L, m, testMass]
    ring
  rw [variance_fun_sub hA hm, equatorGFF_test_variance X hX, covariance_const_mul_right,
    variance_const_mul, hvarL, hcov]
  conv_lhs => lhs; rhs; rhs; rhs; equals (∫ x, f x * symmetryReflectionPotential x) + symmetryReflectionKappa * m =>
    simp_rw [mul_add]
    simp only [integral_add hd ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).mul_const symmetryReflectionKappa),
      integral_mul_const, m, testMass]
    ring
  rw [gffCov_symmetryReflectionTest]
  ring

/-- Correlated affine re-pinning produces a genuine equator GFF on the same probability space. -/
theorem isEquatorGFF_symmetryRepinnedField
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) :
    IsEquatorGFF P (symmetryRepinnedField X (fun ω => Xc ω 1 0)) := by
  let : IsProbabilityMeasure P := hX.1
  have hLm : Measurable (fun ω => Xc ω 1 0) :=
    (hXc.1 0).comp (measurable_id.prodMk measurable_const)
  refine ⟨hX.1, fun f => ?_⟩
  /- Re-pinned test evaluations are measurable whenever the source field and scalar are. -/
  have hmeas : Measurable (fun ω => symmetryRepinnedField X (fun ω => Xc ω 1 0) ω f) := by
    exact ((hX.2 (symmetryReflectionTest f)).1).sub (hLm.mul_const _)
  refine ⟨hmeas, ?_⟩
  let a : Option (Fin 1) → ℝ := fun i => match i with
    | none => -(∫ x, f x)
    | some _ => 1
  obtain ⟨_hmem, v, hv⟩ := (equatorGFF_finite_evaluations_with_L_jointly_gaussian P X hX
    _ (isCircleAverage_isGaussianL2Limit P X hX Xc hXc 1 0)
    (fun _ => symmetryReflectionTest f)).2.2 a
  conv at hv => lhs; lhs; equals fun ω => symmetryRepinnedField X (Xc · 1 0) ω f =>
    funext ω
    simp only [Fintype.sum_option, a, Fin.sum_univ_one, one_mul, neg_mul,
      symmetryRepinnedField_apply]
    ring
  have hlaw : HasLaw (fun ω => symmetryRepinnedField X (Xc · 1 0) ω f)
      (gaussianReal 0 v) P := ⟨hmeas.aemeasurable, hv⟩
  refine ⟨v, ?_, hv⟩
  have hh := hlaw.variance_eq
  rw [variance_id_gaussianReal, reflection_repinned_variance P X hX Xc hXc f] at hh
  exact hh.symm

/-- The correlated normalization is also in the re-pinned field's Gaussian closure. -/
theorem reflection_normalization_in_repinned_closure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) :
    IsGaussianL2Limit P (symmetryRepinnedField X (fun ω => Xc ω 1 0))
      (fun ω => Xc ω 1 0) := by
  let : IsProbabilityMeasure P := hX.1
  let L := (Xc · 1 0)
  have hL := hXc.2.1 1 0
  obtain ⟨f, hgap, hint⟩ := exists_testFn_circleEnergyGap_and_integral_tendsto 0 0
  have hmass : Tendsto (fun n => testMass (f n)) atTop (𝓝 1) := by
    have h := hint (fun _ => (1 : ℝ)) continuous_const
    let := circleMeasure_isProbability 0 0
    simpa [testMass] using h
  have hsource : Tendsto (fun n => eLpNorm (X · (f n)) 2 P) atTop (𝓝 0) := by
    have h := hXc.2.2 0 0 f hgap
    have he n : eLpNorm (fun ω => X ω (f n) - Xc ω 0 0) 2 P =
        eLpNorm (X · (f n)) 2 P := by
      apply eLpNorm_congr_ae
      filter_upwards [circleAverage_equator_ae_eq_zero X Xc hXc] with ω hω
      simp only [hω, Pi.zero_apply, sub_zero]
    simpa only [he] using h
  have hc : Tendsto (fun n => ‖1 - testMass (f n)‖ₑ) atTop (𝓝 0) := by
    have hm : Tendsto (fun n => 1 - testMass (f n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ => (1 : ℝ)) atTop (𝓝 1)).sub hmass
    simpa only [enorm_zero, Function.comp_def] using (continuous_enorm.tendsto 0).comp hm
  have hscalar : Tendsto (fun n => eLpNorm ((1 - testMass (f n)) * L ·) 2 P) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const hc (Or.inr hL.eLpNorm_ne_top)
    simp only [zero_mul] at h
    have he n : eLpNorm ((1 - testMass (f n)) * L ·) 2 P =
        ‖1 - testMass (f n)‖ₑ * eLpNorm L 2 P := eLpNorm_const_smul (1 - testMass (f n)) L 2 P
    simpa only [he] using h
  let g := fun n => -symmetryReflectionTest (f n)
  refine ⟨hL, g, ?_⟩
  have he n : (fun ω => L ω - symmetryRepinnedField X L ω (g n)) =
      fun ω => X ω (f n) + (1 - testMass (f n)) * L ω := by
    funext ω
    rw [symmetryRepinnedField_apply, show symmetryReflectionTest (g n) = -f n by
      ext x
      change -f n _ = -f n x
      conv_lhs => arg 1; arg 2; equals x => ring, show (∫ x, g n x) = -testMass (f n) by
      change (∫ x, -symmetryReflectionTest (f n) x) = _
      rw [integral_neg]
      exact congrArg Neg.neg (symmetryReflection_testMass _),
      map_neg]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    (by simpa only [zero_add] using hsource.add hscalar)
    (fun _ => bot_le)
  intro n
  change eLpNorm (fun ω => L ω - symmetryRepinnedField X L ω (g n)) 2 P ≤ _
  rw [he]
  simpa only [Pi.add_def] using eLpNorm_add_le
    (by norm_num)

/-- The ordinary circles of the correlated re-pinning are the reflected source circles
minus their equator normalization. -/
theorem isCircleAverage_symmetryRepinned
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) :
    IsCircleAverage P (symmetryRepinnedField X (fun ω => Xc ω 1 0))
      (fun ω x r => Xc ω (1 - x) r - Xc ω 1 0) := by
  let L := (Xc · 1 0)
  let Y := symmetryRepinnedField X L
  let Z := fun ω x r => Xc ω (1 - x) r - L ω
  have hY : IsEquatorGFF P Y := isEquatorGFF_symmetryRepinnedField P X hX Xc hXc
  obtain ⟨Yc, hYc⟩ := exists_equatorGFF_circle_average_witness Y hY
  have hLmeas : Measurable L := (hXc.1 0).comp (measurable_id.prodMk measurable_const)
  have hL : MemLp L 2 P := hXc.2.1 1 0
  apply isCircleAverage_of_ae_eq P Y Yc Z hYc
  · intro r
    exact ((hXc.1 r).comp (measurable_fst.prodMk
      (measurable_const.sub measurable_snd))).sub (hLmeas.comp measurable_fst)
  intro x r
  obtain ⟨f, hgap, hint⟩ := exists_testFn_circleEnergyGap_and_integral_tendsto x r
  let D := ∫ z, symmetryReflectionPotential z ∂circleMeasure x r
  have hm : Tendsto (fun n => testMass (f n)) atTop (𝓝 1) := by
    let := circleMeasure_isProbability x r
    simpa [testMass] using hint (fun _ => 1) continuous_const
  have hd : Tendsto (fun n => ∫ z, f n z * symmetryReflectionPotential z) atTop (𝓝 D) :=
    hint _ symmetryReflectionPotential_continuous
  have ha := hXc.2.2 (1 - x) r (fun n => symmetryReflectionTest (f n)) (by
    simp_rw [reflection_circle_energy_gap]
    have h := hgap.add (((hm.sub_const 1).const_mul 2).mul (hd.sub_const D))
    simpa only [sub_self, mul_zero, zero_mul, add_zero] using h)
  have hc : Tendsto (fun n => ‖1 - testMass (f n)‖ₑ) atTop (𝓝 0) := by
    have h : Tendsto (fun n => 1 - testMass (f n)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds : Tendsto (fun _ => (1 : ℝ)) atTop (𝓝 1)).sub hm
    simpa only [enorm_zero, Function.comp_def] using
      (continuous_enorm.tendsto 0).comp h
  have hb : Tendsto (fun n => eLpNorm ((1 - testMass (f n)) * L ·) 2 P)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const hc (Or.inr hL.eLpNorm_ne_top)
    simp only [zero_mul] at h
    have he n : eLpNorm ((1 - testMass (f n)) * L ·) 2 P =
        ‖1 - testMass (f n)‖ₑ * eLpNorm L 2 P := by
      simpa only [Pi.smul_def, smul_eq_mul] using
        eLpNorm_const_smul (1 - testMass (f n)) L 2 P
    simpa only [he] using h
  have he n : (fun ω => Y ω (f n) - Z ω x r) =
      (fun ω => X ω (symmetryReflectionTest (f n)) - Xc ω (1 - x) r) +
        ((1 - testMass (f n)) * L ·) := by
    funext ω
    simp [Y, Z, symmetryRepinnedField_apply]
    dsimp [testMass]
    ring
  have hz : Tendsto (fun n => eLpNorm (fun ω => Y ω (f n) - Z ω x r) 2 P)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      (by simpa only [zero_add] using ha.add hb) (fun _ => bot_le)
    intro n
    change eLpNorm _ 2 P ≤ _
    rw [he]
    exact eLpNorm_add_le (by norm_num)
  have hcanon := hYc.2.2 x r f hgap
  have hzm : TendstoInMeasure P (fun n ω => Y ω (f n)) atTop (Z · x r) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by assumption)
  have hym : TendstoInMeasure P (fun n ω => Y ω (f n)) atTop (Yc · x r) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by assumption)
  exact tendstoInMeasure_ae_unique hzm hym

/-- Reflection's circle pinning error is uniformly at most twice its radius. -/
theorem symmetryReflection_circle_potential_error (x : ℂ) (r : ℝ) :
    |(∫ z, symmetryReflectionPotential z ∂circleMeasure x r) -
      symmetryReflectionPotential x| ≤ 2 * Real.exp (-r) := by
  rw [symmetryReflection_circle_potential]
  unfold symmetryReflectionPotential
  have h (z : ℂ) := integral_circleMeasure_eq_circleAverage z r _ continuous_log_normPlus.measurable ▸ CirclePotential.abs_circleAverage_log_normPlus_sub_le z (Real.exp_pos _)
  grind

/-- Circle integration can be expressed on a fixed origin circle. -/
theorem symmetryReflection_circle_translate (f : ℂ → ℝ) (hf : Measurable f) (x : ℂ) (r : ℝ) :
    (∫ z, f z ∂circleMeasure x r) = ∫ z, f (z + x) ∂circleMeasure 0 r := by
  have hfx : Measurable (fun z => f (z + x)) := hf.comp (measurable_id.add_const x)
  rw [integral_circleMeasure_eq_circleAverage x r f hf,
    integral_circleMeasure_eq_circleAverage 0 r _ hfx,
    Real.circleAverage_eq_circleAverage_zero_one,
    Real.circleAverage_eq_circleAverage_zero_one (f := fun z => f (z + x))
      (c := 0) (R := Real.exp (-r))]
  ring

/-- The bounded continuous circle mean of reflection's pinning potential. -/
def symmetryCirclePotentialMean (r : ℝ) : BoundedContinuousFunction ℂ ℝ := by
  let F : ℂ → ℝ := fun x => ∫ z, symmetryReflectionPotential z ∂circleMeasure x r
  have hF : Continuous F := by
    have he : F = fun x => ∫ z, symmetryReflectionPotential (z + x) ∂circleMeasure 0 r := by
      funext x
      exact symmetryReflection_circle_translate _ symmetryReflectionPotential_continuous.measurable x r
    rw [he]
    let := circleMeasure_isProbability (0 : ℂ) r
    rw [continuous_iff_continuousAt]
    intro x
    apply continuousAt_of_dominated (bound := fun _ => Real.log 2)
    · exact .of_forall (fun y =>
        (symmetryReflectionPotential_continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    · exact .of_forall (fun y => ae_of_all _ (fun z => by
        rw [Real.norm_eq_abs]
        exact symmetryReflectionPotential_bound (z + y)))
    · exact integrable_const _
    · exact ae_of_all _ (fun z =>
        (symmetryReflectionPotential_continuous.comp (continuous_const.add continuous_id)).continuousAt)
  have hbound (x : ℂ) : |F x| ≤ Real.log 2 := by
    let := circleMeasure_isProbability x r
    have hi : Integrable (fun z => symmetryReflectionPotential z) (circleMeasure x r) :=
      integrable_circleMeasure_of_circleIntegrable x r symmetryReflectionPotential_continuous.measurable
        symmetryReflectionPotential_continuous.continuousOn.circleIntegrable'
    calc
      _ ≤ ∫ z, |symmetryReflectionPotential z| ∂circleMeasure x r := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℂ, Real.log 2 ∂circleMeasure x r :=
        integral_mono hi.norm (integrable_const _) (symmetryReflectionPotential_bound)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  exact BoundedContinuousFunction.mkOfBound ⟨F, hF⟩ (2 * Real.log 2) (fun x y => by
    change dist (F x) (F y) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hbound x, hbound y]))

theorem symmetryCirclePotentialMean_apply (r : ℝ) (x : ℂ) :
    symmetryCirclePotentialMean r x = ∫ z, symmetryReflectionPotential z ∂circleMeasure x r := rfl

theorem symmetryCirclePotentialMean_bound (r : ℝ) (x : ℂ) :
    |symmetryCirclePotentialMean r x| ≤ Real.log 2 := by
  let := circleMeasure_isProbability x r
  refine le_trans abs_integral_le_integral_abs ?_
  refine le_of_le_of_eq (integral_mono (integrable_circleMeasure_of_circleIntegrable x r symmetryReflectionPotential_continuous.measurable
    symmetryReflectionPotential_continuous.continuousOn.circleIntegrable').norm (integrable_const _) symmetryReflectionPotential_bound) ?_
  simp

/-- Exponentiation of a bounded continuous real potential. -/
def symmetryExponentialBCF (f : BoundedContinuousFunction ℂ ℝ) :
    BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => Real.exp (f x), Real.continuous_exp.comp f.continuous⟩
    (2 * Real.exp ‖f‖) (fun x y => by
      change dist (Real.exp (f x)) (Real.exp (f y)) ≤ _
      rw [Real.dist_eq]
      have hx : |Real.exp (f x)| ≤ Real.exp ‖f‖ := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm x))
      have hy : |Real.exp (f y)| ≤ Real.exp ‖f‖ := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm y))
      exact (abs_sub _ _).trans (by linarith only [hx, hy]))

theorem symmetryExponentialBCF_apply (f : BoundedContinuousFunction ℂ ℝ) (x : ℂ) :
    symmetryExponentialBCF f x = Real.exp (f x) := rfl

/-- The deterministic finite-cutoff density after reflection and re-pinning. -/
def symmetryReflectionCutoffWeight (γ r : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  symmetryExponentialBCF (γ ^ 2 • symmetryCirclePotentialMean r + (4 : ℝ) • symmetryReflectionPotentialBCF)

/-- The limiting deterministic density after reflection and re-pinning. -/
def symmetryReflectionLimitWeight (γ : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  symmetryExponentialBCF ((γ ^ 2 + 4) • symmetryReflectionPotentialBCF)

theorem symmetryReflectionCutoffWeight_apply (γ r : ℝ) (x : ℂ) :
    symmetryReflectionCutoffWeight γ r x = Real.exp (γ ^ 2 * symmetryCirclePotentialMean r x +
      4 * symmetryReflectionPotential x) := by
  rfl

theorem symmetryReflectionLimitWeight_apply (γ : ℝ) (x : ℂ) :
    symmetryReflectionLimitWeight γ x = Real.exp ((γ ^ 2 + 4) * symmetryReflectionPotential x) := rfl

/-- The entire deterministic Wick correction converges uniformly, including at infinity. -/
theorem symmetryReflectionCutoffWeight_uniform (γ : ℝ) :
    TendstoUniformly (fun r x => symmetryReflectionCutoffWeight γ r x)
      (symmetryReflectionLimitWeight γ) atTop := by
  let B := (γ ^ 2 + 4) * Real.log 2
  have h : TendstoUniformly (fun r x => γ ^ 2 * symmetryCirclePotentialMean r x +
      4 * symmetryReflectionPotential x) (fun x => (γ ^ 2 + 4) * symmetryReflectionPotential x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have he := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2 |>.const_mul (γ ^ 2)
    simp only [mul_zero, Function.comp_def] at he
    filter_upwards [he.eventually (gt_mem_nhds hε)] with r hr x
    rw [Real.dist_eq]
    conv_lhs => equals γ ^ 2 * |symmetryCirclePotentialMean r x - symmetryReflectionPotential x| =>
      conv_lhs => arg 1; equals -(γ ^ 2 * (symmetryCirclePotentialMean r x - symmetryReflectionPotential x)) =>
        ring
      rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg γ)]
    rw [symmetryCirclePotentialMean_apply]
    exact (mul_le_mul_of_nonneg_left (symmetryReflection_circle_potential_error x r)
      (sq_nonneg γ)).trans_lt hr
  have he := UniformContinuousOn.comp_tendstoUniformly (s := Icc (-B) B)
    (fun r x => abs_le.mp (by
      refine le_trans (abs_add_le _ _) ?_
      refine le_of_le_of_eq (b := γ ^ 2 * Real.log 2 + 4 * Real.log 2) ?_ ?_
      · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg γ), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact add_le_add (mul_le_mul_of_nonneg_left (symmetryCirclePotentialMean_bound r x) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (symmetryReflectionPotential_bound x) (by norm_num))
      ring)) (fun x => abs_le.mp (by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ ^ 2 + 4)]
      exact mul_le_mul_of_nonneg_left (symmetryReflectionPotential_bound x) (by positivity)))
    (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn) h
  assumption

/-- The raw second moment used by Wick normalization is the exact circle self-energy. -/
theorem reflection_circle_square_energy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (x : ℂ) (r : ℝ) : (∫ ω, Xc ω x r ^ 2 ∂P) = circleSelfEnergy x r := by
  have hc := circleAverage_covariance_self X Xc hX hXc x r
  simp only [ProbabilityTheory.covariance, (circleAverage_isGaussianProcess P X Xc hX hXc).2, sub_zero] at hc
  simpa [pow_two] using hc

/-- The finite reflected Wick cutoff includes the scalar normalization and both deterministic
pinning corrections. This is an equality of measures on the original probability space. -/
theorem regularizedGMC_symmetryRepinned
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (ω : Ω) :
    regularizedGMC P (fun ω x r => Xc ω (1 - x) r - Xc ω 1 0) γ r ω =
      ((regularizedGMC P Xc γ r ω).map (fun x : ℂ => 1 - x)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-γ * Xc ω 1 0 +
          γ ^ 2 * symmetryCirclePotentialMean r x + 4 * symmetryReflectionPotential x))) := by
  let : IsProbabilityMeasure P := hX.1
  let Z := fun ω x r => Xc ω (1 - x) r - Xc ω 1 0
  have hZ := isCircleAverage_symmetryRepinned P X hX Xc hXc
  have hY := isEquatorGFF_symmetryRepinnedField P X hX Xc hXc
  have hvar : Measurable (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) := by
    have hq : Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) :=
      ((hXc.1 r).comp measurable_swap).pow_const 2
    exact hq.stronglyMeasurable.integral_prod_right.measurable
  have hnp : Measurable normPlus :=
    (continuous_const.max continuous_norm).measurable
  have hd : Measurable (fun x => ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
        normPlus x ^ (-4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      (((hXc.1 r).comp (measurable_const.prodMk measurable_id)).const_mul γ |>.sub
        (hvar.const_mul _))).mul (hnp.pow_const _))
  have hw : Measurable (fun x => ENNReal.ofReal (Real.exp (-γ * Xc ω 1 0 +
      γ ^ 2 * symmetryCirclePotentialMean r x + 4 * symmetryReflectionPotential x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.add ((symmetryCirclePotentialMean r).continuous.measurable.const_mul _)).add
        (symmetryReflectionPotential_continuous.measurable.const_mul _)))
  have hφ : Measurable (fun x : ℂ => 1 - x) := measurable_const.sub measurable_id
  have hdφ : Measurable (fun x => ENNReal.ofReal
      (Real.exp (γ * Xc ω (1 - x) r - γ ^ 2 / 2 * ∫ ω', Xc ω' (1 - x) r ^ 2 ∂P) *
        normPlus (1 - x) ^ (-4 : ℝ))) := hd.comp hφ
  unfold regularizedGMC
  rw [measurePreserving_involutive_map_withDensity _ _
    (Measure.measurePreserving_sub_left volume 1)
    symmetryReflection_involutive _ hd, ← withDensity_mul _ hdφ hw]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  have hx : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hψ : 0 < normPlus (1 - x) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [reflection_circle_square_energy P _ hY _ hZ,
    reflection_circle_square_energy P X hX Xc hXc, reflection_circle_self,
    ← symmetryCirclePotentialMean_apply, ← ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg hψ.le _))]
  congr 1
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hψ, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  unfold symmetryReflectionPotential
  ring

/-- Bounded continuous densities preserve finiteness. -/
theorem symmetry_bcf_withDensity_finite (μ : Measure ℂ) [IsFiniteMeasure μ]
    (w : BoundedContinuousFunction ℂ ℝ) :
    IsFiniteMeasure (μ.withDensity (fun z => ENNReal.ofReal (w z))) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (w.norm_coe_le_norm z)))) ?_
  rw [lintegral_const]
  finiteness

/-- The real total mass of a nonnegative bounded density is its Bochner integral. -/
theorem symmetry_weighted_total_eq_integral (μ : Measure ℂ) [IsFiniteMeasure μ]
    (w : BoundedContinuousFunction ℂ ℝ) (hw : ∀ z, 0 ≤ w z) :
    ((μ.withDensity (fun z => ENNReal.ofReal (w z))) univ).toReal = ∫ z, w z ∂μ := by
  let := symmetry_bcf_withDensity_finite μ w
  have hm : Measurable (fun z => ENNReal.ofReal (w z)) :=
    ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hf : ∀ᵐ z ∂μ, ENNReal.ofReal (w z) < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have h := integral_withDensity_eq_integral_toReal_smul hm hf (fun _ : ℂ => (1 : ℝ))
  simp only [integral_const, Measure.real_def, smul_eq_mul, mul_one] at h
  rw [h]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    exact ENNReal.toReal_ofReal (hw z))

/-- Uniformly convergent nonnegative weights give convergence of actual real integrals. -/
theorem regularizedGMC_varying_bcf_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (u : ℝ → BoundedContinuousFunction ℂ ℝ) (hu : ∀ r x, 0 ≤ u r x)
    (v : BoundedContinuousFunction ℂ ℝ) (hv : ∀ x, 0 ≤ v x)
    (hconv : TendstoUniformly (fun r x => u r x) v atTop) :
    TendstoInMeasure P (fun r ω => ∫ x, u r x ∂regularizedGMC P Xc γ r ω) atTop
      (fun ω => ∫ x, v x ∂M ω) := by
  apply TendstoInMeasure.congr _ _ (regularizedGMC_varyingWithDensity_univ_mass_tendstoInMeasure
    P X hX Xc hXc γ M hM u hu v hv hconv)
  · intro r
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
    let := hω
    exact symmetry_weighted_total_eq_integral _ _ (hu r)
  · exact ae_of_all _ (fun ω => by
      let := hM.1 ω
      exact symmetry_weighted_total_eq_integral _ v hv)

/-- The coupled chaos measure obtained by reflection and correlated equator re-pinning. -/
def symmetryRepinnedChaos {Ω : Type*} (γ : ℝ) (M : Ω → Measure ℂ)
    (L : Ω → ℝ) (ω : Ω) : Measure ℂ :=
  ENNReal.ofReal (Real.exp (-γ * L ω)) •
    ((M ω).map (fun x : ℂ => 1 - x)).withDensity
      (fun x => ENNReal.ofReal (symmetryReflectionLimitWeight γ x))

theorem symmetryRepinnedChaos_finite {Ω : Type*} (γ : ℝ) (M : Ω → Measure ℂ)
    (L : Ω → ℝ) (hM : ∀ ω, IsFiniteMeasure (M ω)) (ω : Ω) :
    IsFiniteMeasure (symmetryRepinnedChaos γ M L ω) := by
  let := hM ω
  let := symmetry_bcf_withDensity_finite ((M ω).map (fun x : ℂ => 1 - x))
    (symmetryReflectionLimitWeight γ)
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- Real test integrals of a reflected weighted measure use the literal affine pullback. -/
theorem symmetry_reflection_weighted_integral (μ : Measure ℂ)
    (w f : BoundedContinuousFunction ℂ ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∫ x, f x ∂(μ.map (1 - ·)).withDensity
      (fun x => ENNReal.ofReal (w x))) = ∫ x, f (1 - x) * w (1 - x) ∂μ := by
  have hW : Measurable (fun x => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hfinite : ∀ᵐ x ∂μ.map (1 - ·), ENNReal.ofReal (w x) < ∞ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hW hfinite]
  have he : (fun x => (ENNReal.ofReal (w x)).toReal • f x) = fun x => f x * w x := by
    funext x
    rw [ENNReal.toReal_ofReal (hw x), smul_eq_mul, mul_comm]
  exact he ▸ integral_map (measurable_const.sub measurable_id).aemeasurable
    (f.continuous.mul w.continuous).aestronglyMeasurable

theorem symmetryRepinnedChaos_integral {Ω : Type*} (γ : ℝ) (M : Ω → Measure ℂ)
    (L : Ω → ℝ) (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ x, f x ∂symmetryRepinnedChaos γ M L ω) = Real.exp (-γ * L ω) *
      ∫ x, f (1 - x) * symmetryReflectionLimitWeight γ (1 - x) ∂M ω := by
  rw [symmetryRepinnedChaos, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
    symmetry_reflection_weighted_integral _ _ f
      (fun x => by rw [symmetryReflectionLimitWeight_apply]; positivity)]

/-- A constant shift cancels after integration against a bounded continuous weight. -/
theorem symmetry_integral_shift_cancel (μ : Measure ℂ) [IsFiniteMeasure μ]
    (g w : BoundedContinuousFunction ℂ ℝ) (c : ℝ) :
    (∫ x, (g x + c) * w x ∂μ) - (∫ x, c * w x ∂μ) = ∫ x, g x * w x ∂μ := by
  have hi : Integrable (fun x => g x * w x) μ := (g * w).integrable μ
  have hc : Integrable (c * w ·) μ := (w.integrable μ).const_mul c
  conv_lhs => arg 1; arg 2; equals fun x => g x * w x + c * w x =>
    funext x
    ring
  rw [integral_add hi hc, add_sub_cancel_right]

/-- Reflection and correlated re-pinning identify the ordinary limiting chaos on the same
probability space, rather than just identifying its marginal law. -/
theorem isGMCOf_symmetryRepinnedChaos
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    IsGMCOf P (symmetryRepinnedField X (fun ω => Xc ω 1 0)) γ
      (symmetryRepinnedChaos γ M (fun ω => Xc ω 1 0)) := by
  have regularizedGMC_symmetryRepinned_integral (γ r : ℝ) (ω : Ω)
      (f : BoundedContinuousFunction ℂ ℝ) :
      (∫ x, f x ∂regularizedGMC P (fun ω x r => Xc ω (1 - x) r - Xc ω 1 0) γ r ω) =
        Real.exp (-γ * Xc ω 1 0) *
          ∫ x, f (1 - x) * symmetryReflectionCutoffWeight γ r (1 - x)
            ∂regularizedGMC P Xc γ r ω := by
    rw [regularizedGMC_symmetryRepinned P X hX Xc hXc]
    have hW : Measurable (fun x => ENNReal.ofReal (symmetryReflectionCutoffWeight γ r x)) :=
      ENNReal.measurable_ofReal.comp (symmetryReflectionCutoffWeight γ r).continuous.measurable
    conv_lhs => arg 1; arg 2; equals ENNReal.ofReal (Real.exp (-γ * Xc ω 1 0)) •
      (fun x => ENNReal.ofReal (symmetryReflectionCutoffWeight γ r x)) =>
      funext x
      simp only [Pi.smul_apply]
      rw [symmetryReflectionCutoffWeight_apply, smul_eq_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [withDensity_smul _ hW, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, symmetry_reflection_weighted_integral _ _ f
      (fun x => by rw [symmetryReflectionCutoffWeight_apply]; positivity)]
  let : IsProbabilityMeasure P := hX.1
  refine ⟨symmetryRepinnedChaos_finite γ M _ hM.1,
    (fun ω x r => Xc ω (1 - x) r - Xc ω 1 0),
    isCircleAverage_symmetryRepinned P X hX Xc hXc, ?_⟩
  intro f
  let φ : ContinuousMap ℂ ℂ := ⟨(1 - ·), continuous_const.sub continuous_id⟩
  let g := f.compContinuous φ
  let C := BoundedContinuousFunction.const ℂ ‖f‖
  let w : ℝ → BoundedContinuousFunction ℂ ℝ := fun r =>
    (symmetryReflectionCutoffWeight γ r).compContinuous φ
  let v := (symmetryReflectionLimitWeight γ).compContinuous φ
  have hw (r : ℝ) (x : ℂ) : 0 ≤ w r x := by
    exact (Real.exp_pos _).le
  have hv (x : ℂ) : 0 ≤ v x := by
    exact (Real.exp_pos _).le
  have hg (x : ℂ) : 0 ≤ (g + C) x := by
    change 0 ≤ f (1 - x) + ‖f‖
    have h := f.norm_coe_le_norm (1 - x)
    rw [Real.norm_eq_abs] at h
    linarith only [neg_abs_le (f (1 - x)), h]
  have hwconv : Tendsto w atTop (𝓝 v) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      ((symmetryReflectionCutoffWeight_uniform γ).comp _)
  have hA := regularizedGMC_varying_bcf_integral P X hX Xc hXc γ M hM
    (fun r => (g + C) * w r) (fun r x => by
      change 0 ≤ (g + C) x * w r x
      bound)
    ((g + C) * v) (fun x => by
      exact mul_nonneg (hg x) (hv x))
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (tendsto_const_nhds.mul hwconv))
  have hB := regularizedGMC_varying_bcf_integral P X hX Xc hXc γ M hM
    (fun r => C * w r) (fun r x => by
      change 0 ≤ ‖f‖ * w r x
      bound)
    (C * v) (fun x => by
      change 0 ≤ ‖f‖ * v x
      exact mul_nonneg (norm_nonneg _) (hv x))
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (tendsto_const_nhds.mul hwconv))
  have hsub := tendstoInMeasure_sub_same_space _ _ _ _ hA hB
  have hsigned : TendstoInMeasure P
      (fun r ω => ∫ x, f (1 - x) * symmetryReflectionCutoffWeight γ r (1 - x)
        ∂regularizedGMC P Xc γ r ω) atTop
      (fun ω => ∫ x, f (1 - x) * symmetryReflectionLimitWeight γ (1 - x) ∂M ω) := by
    apply TendstoInMeasure.congr _ _ hsub
    · intro r
      filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
      let := hω
      exact symmetry_integral_shift_cancel _ g _ _
    · exact ae_of_all _ (fun ω => by
        let := hM.1 ω
        exact symmetry_integral_shift_cancel _ g v _)
  have hLmeas : Measurable (fun ω => Real.exp (-γ * Xc ω 1 0)) :=
    Real.measurable_exp.comp (((hXc.1 0).comp
      (measurable_id.prodMk measurable_const)).const_mul _)
  simpa only [regularizedGMC_symmetryRepinned_integral,
    symmetryRepinnedChaos_integral] using tendstoInMeasure_mul_same_space _ _ _ hLmeas hsigned

/-- Scalar multiplication preserves the Gaussian closure on the same field. -/
theorem IsGaussianL2Limit_const_mul_symmetry
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) (t : ℝ) :
    IsGaussianL2Limit P X (fun ω => t * L ω) := by
  obtain ⟨hmem, f, hf⟩ := hL
  refine ⟨hmem.const_mul t, (t • f ·), ?_⟩
  have he n : (fun ω => t * L ω - X ω (t • f n)) =
      t • (fun ω => L ω - X ω (f n)) := by
    funext ω
    simp
    ring
  have hnorm n : eLpNorm (fun ω => t * L ω - X ω (t • f n)) 2 P =
      ‖t‖ₑ * eLpNorm (fun ω => L ω - X ω (f n)) 2 P := by
    rw [he, eLpNorm_const_smul]
  simp only [hnorm]
  simpa using ENNReal.Tendsto.const_mul hf (Or.inr enorm_ne_top)

theorem symmetry_gaussianCovariance_mul_right
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A L : Ω → ℝ) (t : ℝ) :
    gaussianCovariance P A (fun ω => t * L ω) = t * gaussianCovariance P A L := by
  unfold gaussianCovariance
  conv_lhs => rhs; equals fun ω => t * (A ω * L ω) => funext ω; ring
  rw [integral_const_mul]

theorem symmetry_gaussianVariance_mul
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : Ω → ℝ) (t : ℝ) :
    gaussianVariance P (fun ω => t * L ω) = t ^ 2 * gaussianVariance P L := by
  unfold gaussianVariance gaussianCovariance
  conv_lhs => rhs; equals fun ω => t ^ 2 * (L ω * L ω) => funext ω; ring
  rw [integral_const_mul]

/-- The bounded correlation potential for the scaled normalization. -/
def symmetryTiltPotential (t : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  t • (symmetryReflectionPotentialBCF - BoundedContinuousFunction.const ℂ symmetryReflectionKappa)

theorem symmetryTiltPotential_apply (t : ℝ) (x : ℂ) :
    symmetryTiltPotential t x = t * (symmetryReflectionPotential x - symmetryReflectionKappa) := rfl

/-- All scaled correlated normalizations supply the literal uniform covariance premise of tilt. -/
theorem symmetryTiltPotential_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (t : ℝ) :
    TendstoUniformly (fun r x => gaussianCovariance P
      (fun ω => Xc ω (1 - x) r - Xc ω 1 0) (fun ω => t * Xc ω 1 0))
      (symmetryTiltPotential t) atTop := by
  /- The normalization retains its precise correlation with every re-pinned circle. -/
  have repinned_circle_normalization_covariance (x : ℂ) (r : ℝ) :
      gaussianCovariance P (fun ω => Xc ω (1 - x) r - Xc ω 1 0)
        (fun ω => Xc ω 1 0) =
        (∫ z, symmetryReflectionPotential z ∂circleMeasure x r) - symmetryReflectionKappa := by
    let : IsProbabilityMeasure P := hX.1
    let := circleMeasure_isProbability (1 - x) r
    let L := (Xc · 1 0)
    conv_lhs => equals gaussianCovariance P (fun ω => Xc ω (1 - x) r) L - gaussianVariance P L =>
      unfold gaussianCovariance gaussianVariance
      simp_rw [sub_mul]
      exact integral_sub ((hXc.2.1 (1 - x) r).integrable_mul (hXc.2.1 1 0)) ((hXc.2.1 1 0).integrable_mul (hXc.2.1 1 0))
    rw [reflection_normalization_variance P X hX Xc hXc,
      isCircleAverage_covariance P X hX Xc hXc]
    have he (z : ℂ) : (∫ w, gffKernel z w ∂circleMeasure 1 0) =
        symmetryReflectionPotential (1 - z) + symmetryReflectionKappa := by
      simpa only [show 1 - (1 - z) = z from symmetryReflection_involutive z] using
        reflection_source_circle_potential (1 - z)
    simp_rw [he]
    have hd : Integrable (fun z => symmetryReflectionPotential (1 - z))
        (circleMeasure (1 - x) r) :=
      integrable_circleMeasure_of_circleIntegrable _ r
        (symmetryReflectionPotential_continuous.comp (continuous_const.sub continuous_id)).measurable
        (symmetryReflectionPotential_continuous.comp
          (continuous_const.sub continuous_id)).continuousOn.circleIntegrable'
    rw [integral_add hd (integrable_const _), integral_const, probReal_univ, one_smul,
      symmetryReflection_circle_integral _ symmetryReflectionPotential_continuous.measurable]
    ring
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have he := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2 |>.const_mul |t|
  simp only [mul_zero, Function.comp_def] at he
  filter_upwards [he.eventually (gt_mem_nhds hε)] with r hr x
  rw [symmetry_gaussianCovariance_mul_right, repinned_circle_normalization_covariance,
    symmetryTiltPotential_apply, Real.dist_eq, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (by
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
    exact symmetryReflection_circle_potential_error x r) (abs_nonneg t)).trans_lt hr

/-- The reflected canonical mass before correlated Gaussian tilt removes its pinning weight. -/
def symmetryCorrectedRho (γ a b c : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (γ ^ 2 * sExp γ a b c * symmetryReflectionPotential x) *
    (normPlus x ^ (γ * (b + a + c)) / (‖x‖ ^ (γ * b) * ‖x - 1‖ ^ (γ * a)))) ∂μ

theorem symmetryCorrectedRho_density_measurable (γ a b c : ℝ) :
    Measurable (fun x => ENNReal.ofReal
      (Real.exp (γ ^ 2 * sExp γ a b c * symmetryReflectionPotential x) *
        (normPlus x ^ (γ * (b + a + c)) / (‖x‖ ^ (γ * b) * ‖x - 1‖ ^ (γ * a))))) := by
  unfold symmetryReflectionPotential normPlus
  fun_prop

theorem symmetryCorrectedRho_measurable (γ a b c : ℝ) :
    Measurable (symmetryCorrectedRho γ a b c) :=
  Measure.measurable_lintegral (symmetryCorrectedRho_density_measurable γ a b c)

/-- Finite positive exponential factors commute with every extended real power. -/
theorem symmetry_exp_mul_rpow (t p : ℝ) (A : ℝ≥0∞) :
    (ENNReal.ofReal (Real.exp t) * A) ^ p = ENNReal.ofReal (Real.exp (t * p)) * A ^ p := by
  rw [ENNReal.mul_rpow_eq_ite]
  simp only [(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top, false_and, false_or, ite_false]
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

/-- The coupled corrected mass is the original canonical mass times the correlated scalar. -/
theorem symmetryCorrectedRho_repinned {Ω : Type*} (γ a b c : ℝ) (hγ : γ ≠ 0)
    (M : Ω → Measure ℂ) (L : Ω → ℝ) (ω : Ω) :
    symmetryCorrectedRho γ a b c (symmetryRepinnedChaos γ M L ω) =
      ENNReal.ofReal (Real.exp (-γ * L ω)) * rho γ (M ω) a b c := by
  unfold symmetryCorrectedRho symmetryRepinnedChaos
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hW : Measurable (fun x => ENNReal.ofReal (symmetryReflectionLimitWeight γ x)) :=
    ENNReal.measurable_ofReal.comp (symmetryReflectionLimitWeight γ).continuous.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hW
    (symmetryCorrectedRho_density_measurable γ a b c)]
  have hF : Measurable (fun x => ENNReal.ofReal (symmetryReflectionLimitWeight γ x) *
      ENNReal.ofReal (Real.exp (γ ^ 2 * sExp γ a b c * symmetryReflectionPotential x) *
        (normPlus x ^ (γ * (b + a + c)) / (‖x‖ ^ (γ * b) * ‖x - 1‖ ^ (γ * a))))) :=
    hW.mul (symmetryCorrectedRho_density_measurable γ a b c)
  simp only [Pi.mul_def]
  have hφ : Measurable (fun x : ℂ => 1 - x) := measurable_const.sub measurable_id
  rw [lintegral_map hF hφ]
  apply lintegral_congr_ae
  exact ae_of_all _ (fun x => by
    simp only [symmetryReflectionLimitWeight_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← mul_assoc, ← Real.exp_add]
    rw [← add_mul, add_comm, show γ ^ 2 * sExp γ a b c + (γ ^ 2 + 4) = γ * (a + b + c) by
        have h1 : γ * (a + b + c) - 2 * γ * Q γ = γ ^ 2 * sExp γ a b c := by
          unfold sExp
          field_simp
        /- The Wick and reference-density correction has exponent twice gamma Q. -/
        have h2 : γ ^ 2 + 4 = 2 * γ * Q γ := by
          unfold Q
          field_simp
          ring
        linarith,
      ← rho_reflection_density γ a b c (1 - x)]
    simp)

/-- Spatial Cameron--Martin cancellation leaves only the scalar normalization. -/
theorem symmetryCorrectedRho_tilt (γ a b c : ℝ) (μ : Measure ℂ) :
    symmetryCorrectedRho γ a b c
      (μ.withDensity (fun x => ENNReal.ofReal
        (Real.exp (γ * symmetryTiltPotential (-γ * sExp γ a b c) x)))) =
      ENNReal.ofReal (Real.exp (γ ^ 2 * sExp γ a b c * symmetryReflectionKappa)) *
        rho γ μ b a c := by
  have hW : Measurable (fun x => ENNReal.ofReal
      (Real.exp (γ * symmetryTiltPotential (-γ * sExp γ a b c) x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((symmetryTiltPotential _).continuous.measurable.const_mul γ))
  unfold symmetryCorrectedRho rho
  rw [lintegral_withDensity_eq_lintegral_mul _ hW
    (symmetryCorrectedRho_density_measurable γ a b c), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [Pi.mul_def]
  apply lintegral_congr_ae
  exact ae_of_all _ (fun x => by
    dsimp only
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, symmetryTiltPotential_apply,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring)

/-- The canonical three-root density exchanges zero and infinity under inversion. -/
theorem rho_inversion_density (γ α₁ α₂ α₃ : ℝ) (x : ℂ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    normPlus x⁻¹ ^ (γ * (α₁ + α₂ + α₃)) /
      (‖x⁻¹‖ ^ (γ * α₁) * ‖x⁻¹ - 1‖ ^ (γ * α₂)) =
    normPlus x ^ (γ * (α₃ + α₂ + α₁)) /
      (‖x‖ ^ (γ * α₃) * ‖x - 1‖ ^ (γ * α₂)) := by
  have hn : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h0 := norm_pos_iff.mpr hx0
  rw [normPlus_inv_identity hx0, norm_inv, inversion_distance hx0, one_mul, norm_sub_rev,
    Real.div_rpow hn.le h0.le, Real.inv_rpow h0.le, Real.div_rpow (norm_pos_iff.mpr (sub_ne_zero.mpr hx1)).le h0.le]
  rw [show α₃ + α₂ + α₁ = α₁ + α₂ + α₃ by ring,
    show γ * (α₁ + α₂ + α₃) = γ * α₁ + γ * α₂ + γ * α₃ by ring, Real.rpow_add h0,
    Real.rpow_add h0]
  field_simp

/-- Canonical mass after pushing a root-atomless measure through inversion. -/
theorem rho_map_inversion (γ α₁ α₂ α₃ : ℝ) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    rho γ (μ.map (fun x => x⁻¹)) α₁ α₂ α₃ = rho γ μ α₃ α₂ α₁ := by
  unfold rho
  rw [lintegral_map (by
    unfold normPlus
    fun_prop) measurable_inv]
  have ha0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using h0
  have ha1 : ∀ᵐ x ∂μ, x ≠ 1 := by
    rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using h1
  apply lintegral_congr_ae
  filter_upwards [ha0, ha1] with x hx0 hx1
  rw [rho_inversion_density γ α₁ α₂ α₃ x hx0 hx1]

/-- The rho mass is a measurable functional of its measure argument. -/
theorem rho_measure_measurable (γ α₁ α₂ α₃ : ℝ) :
    Measurable (rho γ · α₁ α₂ α₃) := by
  apply Measure.measurable_lintegral
  unfold normPlus
  fun_prop

/-- The GMC inversion law `DOZZ.equatorGFF_GMC_inversion_law` proves the exchange of the first and
third charges. -/
theorem unitVolumeStructureConstant_swap13
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    unitVolumeStructureConstant P M γ α₁ α₂ α₃ =
      unitVolumeStructureConstant P M γ α₃ α₂ α₁ := by
  have hmass := gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM
  have he : (∫⁻ ω, ENNReal.rpow
      (rho γ ((M ω).map (fun x => x⁻¹)) α₁ α₂ α₃) (-sExp γ α₁ α₂ α₃) ∂P) =
      ∫⁻ ω, ENNReal.rpow (rho γ (M ω) α₃ α₂ α₁) (-sExp γ α₁ α₂ α₃) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hmass 0, hmass 1] with ω h0 h1
    rw [rho_map_inversion γ α₁ α₂ α₃ (M ω) h0 h1]
  unfold unitVolumeStructureConstant
  rw [show sExp γ α₃ α₂ α₁ = sExp γ α₁ α₂ α₃ by unfold sExp; ring]
  congr 2
  exact (he.symm.trans (equatorGFF_GMC_inversion_law P X hX γ hγ hγ2 M hM
    (fun μ => ENNReal.rpow (rho γ μ α₁ α₂ α₃) (-sExp γ α₁ α₂ α₃)) (by
      simpa only [ENNReal.rpow_eq_pow, Function.comp_def] using
        ENNReal.continuous_rpow_const.measurable.comp (rho_measure_measurable γ α₁ α₂ α₃)))).symm

/-- Reflection exchanges the first two charges through correlated re-pinning and Gaussian tilt.
The identity holds for extended nonnegative moments, without a finiteness premise. -/
theorem rho_moment_swap12
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ a b c : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    (∫⁻ ω, rho γ (M ω) a b c ^ (-sExp γ a b c) ∂P) =
      ∫⁻ ω, rho γ (M ω) b a c ^ (-sExp γ a b c) ∂P := by
  obtain ⟨Xc, hXc, _⟩ := hM.2
  let L := fun ω => Xc ω 1 0
  let Y := symmetryRepinnedField X L
  let N := symmetryRepinnedChaos γ M L
  let Z := fun ω x r => Xc ω (1 - x) r - L ω
  let s := sExp γ a b c
  let t := -γ * s
  let A := γ ^ 2 * s ^ 2 * symmetryReflectionKappa
  let E := ENNReal.ofReal (Real.exp (-A))
  have hY := isEquatorGFF_symmetryRepinnedField P X hX Xc hXc
  have hN := isGMCOf_symmetryRepinnedChaos P X hX Xc hXc γ M hM
  let H := fun (_ : TestFn → ℝ) μ => symmetryCorrectedRho γ a b c μ ^ (-s)
  have htilt := DOZZ.equatorGFF_GMC_tilt P Y hY γ hγ hγ2 N hN Z (isCircleAverage_symmetryRepinned P X hX Xc hXc)
    (fun ω => t * L ω) (IsGaussianL2Limit_const_mul_symmetry P Y L
      (reflection_normalization_in_repinned_closure P X hX Xc hXc) t) (symmetryTiltPotential t)
    (symmetryTiltPotential_uniform P X hX Xc hXc t) H (by
      simpa only [ENNReal.rpow_eq_pow, Function.comp_def] using
        (ENNReal.continuous_rpow_const.measurable.comp
          ((symmetryCorrectedRho_measurable γ a b c).comp measurable_snd)))
  have hleft (ω : Ω) : ENNReal.ofReal
      (Real.exp (t * L ω - gaussianVariance P (fun ω => t * L ω) / 2)) *
        H (fun f => Y ω f) (N ω) = E * rho γ (M ω) a b c ^ (-s) := by
    unfold H
    conv_lhs => lhs; rhs; rhs; rhs; equals A =>
      rw [symmetry_gaussianVariance_mul, reflection_normalization_variance P X hX Xc hXc]
      ring
    rw [symmetryCorrectedRho_repinned γ a b c hγ.ne', symmetry_exp_mul_rpow, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    rw [show t * L ω - A + (-γ * L ω) * (-s) = -A by
      ring]
  have hright (ω : Ω) :
      H (fun f => Y ω f + gaussianCovariance P (fun ω => Y ω f) (fun ω => t * L ω))
        ((N ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * symmetryTiltPotential t x)))) =
      E * rho γ (N ω) b a c ^ (-s) := by
    unfold H
    rw [symmetryCorrectedRho_tilt, symmetry_exp_mul_rpow]
    conv_lhs => arg 1; arg 1; arg 1; equals -A =>
      dsimp [A, s]
      ring
  have ht := lintegral_congr_ae (ae_of_all _ (fun ω => (hleft ω).symm)) ▸ Eq.trans htilt (lintegral_congr_ae (ae_of_all _ hright))
  have hE0 : E ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hEt : E ≠ ∞ := ENNReal.ofReal_ne_top
  have hcancel := congrArg (fun v : ℝ≥0∞ => E⁻¹ * v) ht
  rw [lintegral_const_mul' _ _ hEt, lintegral_const_mul' _ _ hEt,
    ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hE0 hEt, one_mul, one_mul] at hcancel
  exact hcancel.trans (DOZZ.equatorGFF_GMC_law_transport P Y hY P X hX γ hγ hγ2 N hN M hM
    (fun _ μ => rho γ μ b a c ^ (-s)) ((ENNReal.continuous_rpow_const.measurable.comp (rho_measure_measurable γ b a c)).comp measurable_snd))

theorem unitVolumeStructureConstant_swap12
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ a b c : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    unitVolumeStructureConstant P M γ a b c = unitVolumeStructureConstant P M γ b a c := by
  unfold unitVolumeStructureConstant
  rw [show sExp γ b a c = sExp γ a b c by unfold sExp; ring,
    rho_moment_swap12 P X M γ a b c hγ hγ2 hX hM]

/-- Extended-domain permutation symmetry, with affine re-pinning and correlated Gaussian tilt
for the first--second swap, and the inversion law `DOZZ.equatorGFF_GMC_inversion_law` for the
first--third swap. -/
theorem _root_.DOZZ.unitVolumeStructureConstant_symmetric_extended
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hα : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    unitVolumeStructureConstant P M γ α₁ α₂ α₃ = unitVolumeStructureConstant P M γ α₂ α₁ α₃ ∧
      unitVolumeStructureConstant P M γ α₁ α₂ α₃ = unitVolumeStructureConstant P M γ α₁ α₃ α₂ ∧
      unitVolumeStructureConstant P M γ α₁ α₂ α₃ = unitVolumeStructureConstant P M γ α₃ α₂ α₁ := by
  rcases hα with ⟨_, _, _, _⟩
  have h13 := unitVolumeStructureConstant_swap13 P X M γ α₁ α₂ α₃ hγ hγ2 hX hM
  refine ⟨unitVolumeStructureConstant_swap12 P X M γ α₁ α₂ α₃ hγ hγ2 hX hM, ?_, h13⟩
  exact h13.trans ((unitVolumeStructureConstant_swap12 P X M γ α₃ α₂ α₁ hγ hγ2 hX hM).trans
    (unitVolumeStructureConstant_swap13 P X M γ α₂ α₃ α₁ hγ hγ2 hX hM))

end DOZZ.Proofs

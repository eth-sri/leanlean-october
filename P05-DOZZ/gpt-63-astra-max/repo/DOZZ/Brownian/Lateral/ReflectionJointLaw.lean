/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.AnnularMeasureLaw

@[expose] public noncomputable section

namespace DOZZ.Proofs

open DOZZ.Assembly Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal Topology

/-- Inversion reverses the radial covariance coordinate. -/
theorem originRadialCovariance_inversion (s : ℝ) (x : ℂ) :
    originRadialCovariance (-s) x⁻¹ = originRadialCovariance s x := by
  simp only [originRadialCovariance, norm_inv, Real.log_inv, neg_neg]
  grind

/-- Inverted tests have exactly the reversed concentric source pairing. -/
theorem circleCross_origin_inversionTest (s : ℝ) (f : TestFn)
    (hf : tsupport f ⊆ inversionChart) :
    circleCross 0 (-s) (inversionTest f hf) = circleCross 0 s f := by
  rw [circleCross_inversionTest]
  change _ = ∫ x, f x * ∫ w, gffKernel x w ∂circleMeasure 0 s
  simp_rw [CirclePotential.integral_gffKernel_circleMeasure]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne 0] with x hx
  rw [← CirclePotential.integral_gffKernel_circleMeasure,
    ← CirclePotential.integral_gffKernel_circleMeasure,
    origin_circleKernelPotential_eq _ _ (inv_ne_zero hx),
    origin_circleKernelPotential_eq _ _ hx, originRadialCovariance_inversion]

/-- The actual coupled inverted concentric circle is the source circle with its
logarithmic radius reversed. This supplies the joint radial input, not just its marginal law. -/
theorem inversionCircle_origin_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (s : ℝ) (Z : Ω → ℝ) (hZ : MemLp Z 2 P)
    (f : ℕ → TestFn) (hf : ∀ n, tsupport (f n) ⊆ inversionChart)
    (hgap : Tendsto (fun n => circleEnergyGap 0 s (f n)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f n) (hf n)) - Z ω) 2 P) atTop (𝓝 0)) :
    Z =ᵐ[P] (Xc · 0 (-s)) := by
  let : IsProbabilityMeasure P := hX.1
  let U := (Xc · 0 (-s))
  let V := (Xc · 0 s)
  have hU : MemLp U 2 P := hc.2.1 _ _
  have hV : MemLp V 2 P := hc.2.1 _ _
  have hinv := tendsto_covariance_of_eLpNorm_sub
    (fun _ => hU) (fun n => equatorGFF_test_memLp X hX (inversionTest (f n) (hf n)))
    hU hZ (by simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]; exact tendsto_const_nhds) hlim
  have hsrc := tendsto_covariance_of_eLpNorm_sub
    (fun _ => hV) (fun n => equatorGFF_test_memLp X hX (f n))
    hV hV (by simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]; exact tendsto_const_nhds) (hc.2.2 0 s f hgap)
  have he n : covariance U (fun ω => X ω (inversionTest _ (hf n))) P =
      covariance V (X · (f n)) P := by
    rw [circleAverage_test_covariance P X Xc hX hc,
      circleAverage_test_covariance P X Xc hX hc, circleCross_origin_inversionTest]
  have hselfV : covariance V V P = |s| := by
    rw [circleAverage_covariance_integral P X Xc hX hc,
      integral_integral_gffKernel_origin, origin_circle_variance_algebra]
  have hmeanZ := integral_eq_zero_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX _) hZ
    (fun n => equatorGFF_test_integral X hX _) hlim
  obtain ⟨_, hmean⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hs := congrArg (fun μ : Measure (Fin 1 → ℝ) => ∫ v, (v 0) ^ 2 ∂μ) (inversionCircle_fdd_law P X hX P X hX Xc hc
    (fun _ : Fin 1 => (0, s)) (fun _ => Z) (fun _ => hZ)
    (fun _ => f) (fun _ => hf) (fun _ => hgap) (fun _ => hlim))
  rw [integral_map (AEMeasurable.of_eval fun _ => hZ.aemeasurable) ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable,
    integral_map (AEMeasurable.of_eval fun _ => hV.aemeasurable) ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable] at hs
  have hselfZ : covariance Z Z P = |s| := by
    simpa only [covariance, hmeanZ, hmean, sub_zero, ← pow_two, V] using hs.trans
      (by simpa [covariance, hmean, sub_zero, ← pow_two, V] using hselfV)
  have hD := hZ.sub hU
  have hDmean : (∫ ω, Z ω - U ω ∂P) = 0 := by
    rw [integral_sub (hZ.integrable (by norm_num)) (hU.integrable (by norm_num)), hmeanZ]
    rw [hmean, sub_zero]
  have hDcov : covariance (fun ω => Z ω - U ω) (fun ω => Z ω - U ω) P = 0 := by
    rw [covariance_fun_sub_fun_sub hZ hU hZ hU, covariance_comm Z U,
      tendsto_nhds_unique (hinv.congr' (Eventually.of_forall he)) hsrc, hselfZ]
    conv_lhs => rhs; rw [circleAverage_covariance_integral P X Xc hX hc,
      integral_integral_gffKernel_origin, origin_circle_variance_algebra, abs_neg]
    rw [hselfV]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (by
    have ht : Integrable (fun ω => (Z ω - U ω) * (Z ω - U ω)) P := hD.integrable_mul hD
    simpa only [pow_two] using ht)).mp (by
    simpa [covariance, hDmean, sub_zero, ← pow_two] using hDcov)
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Finite-reference spatial law transfer retains arbitrary auxiliary finite coordinates.
The normalization argument preserves their coupling to the whole sampled field. -/
theorem spatialIntegral_joint_vector_law_of_fdd_finite
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S] [Nonempty S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : FiniteMeasure S) {k m : ℕ} (X : Ω → S → ℝ) (Y : Ω' → S → ℝ)
    (V : Ω → Fin k → ℝ) (V' : Ω' → Fin k → ℝ)
    (hV : Measurable V) (hV' : Measurable V')
    (z : Fin m → S → ℝ → ℝ)
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hY : Measurable (fun p : Ω' × S => Y p.1 p.2))
    (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2))
    (hintX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => z j x (X ω x)) (ν : Measure S))
    (hintY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => z j x (Y ω x)) (ν : Measure S))
    (hFDD : ∀ n (xs : Fin n → S), P.map (fun ω => (V ω, fun i => X ω (xs i))) =
      P'.map (fun ω => (V' ω, fun i => Y ω (xs i)))) :
    P.map (fun ω => (V ω, fun j => ∫ x, z j x (X ω x) ∂(ν : Measure S))) =
      P'.map (fun ω => (V' ω, fun j => ∫ x, z j x (Y ω x) ∂(ν : Measure S))) := by
  classical
  let z' : Fin m → S → ℝ → ℝ := fun j x t => (ν.mass : ℝ) * z j x t
  have hmeasure : (ν : Measure S) = (ν.mass : ℝ≥0) • (ν.normalize : Measure S) :=
    congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) ν.self_eq_mass_smul_normalize
  have hiX j : ∀ᵐ ω ∂P, Integrable (fun x => z' j x (X ω x)) (ν.normalize : Measure S) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun ω => by simp only [z', hm, NNReal.coe_zero, zero_mul]; fun_prop
    · filter_upwards [hintX j] with ω hω
      rw [hmeasure] at hω
      have ht : Integrable (fun x => z j x (X ω x)) (ν.normalize : Measure S) :=
        (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp hω
      exact ht.const_mul _
  have hiY j : ∀ᵐ ω ∂P', Integrable (fun x => z' j x (Y ω x)) (ν.normalize : Measure S) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun ω => by simp only [z', hm, NNReal.coe_zero, zero_mul]; fun_prop
    · filter_upwards [hintY j] with ω hω
      rw [hmeasure] at hω
      have ht : Integrable (fun x => z j x (Y ω x)) (ν.normalize : Measure S) :=
        (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp hω
      exact ht.const_mul _
  have he := (chaosLawFDD_of_integrable (ν.normalize : Measure S) X Y V V' z'
    hV hV' hX hY
    (fun j => measurable_const.mul (hz j)) hiX hiY hFDD
    (0 : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ)).1
  have hmass (a : S → ℝ) : (∫ x, (ν.mass : ℝ) * a x ∂(ν.normalize : Measure S)) =
      ∫ x, a x ∂(ν : Measure S) := by
    rw [hmeasure, integral_smul_nnreal_measure, integral_const_mul]
    rfl
  simpa [z', hmass] using he

/-- Appending a fixed random coordinate preserves convergence in measure exactly. -/
theorem tendstoInMeasure_pair_with_fixed
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]
    (P : Measure Ω) (V : Ω → E) (f : ℕ → Ω → F) (g : Ω → F)
    (h : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω => (V ω, f n ω)) atTop (fun ω => (V ω, g ω)) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  simpa using h

/-- Passing finite chaos test laws to the limit preserves their coupling to fixed
auxiliary coordinates on each probability space. -/
theorem gmc_limit_joint_test_vector_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {k m : ℕ} (V : Ω → Fin k → ℝ) (V' : Ω' → Fin k → ℝ)
    (hV : AEMeasurable V P) (hV' : AEMeasurable V' P')
    (cutoffX : ℕ → Ω → Fin m → ℝ) (cutoffY : ℕ → Ω' → Fin m → ℝ)
    (limitX : Ω → Fin m → ℝ) (limitY : Ω' → Fin m → ℝ)
    (hcutoffX : ∀ n, AEMeasurable (cutoffX n) P)
    (hcutoffY : ∀ n, AEMeasurable (cutoffY n) P')
    (hlimitX : AEMeasurable limitX P) (hlimitY : AEMeasurable limitY P')
    (hlaw : ∀ n, P.map (fun ω => (V ω, cutoffX n ω)) =
      P'.map (fun ω => (V' ω, cutoffY n ω)))
    (hconvX : ∀ j, TendstoInMeasure P (fun n ω => cutoffX n ω j) atTop (limitX · j))
    (hconvY : ∀ j, TendstoInMeasure P' (fun n ω => cutoffY n ω j) atTop (limitY · j)) :
    P.map (fun ω => (V ω, limitX ω)) = P'.map (fun ω => (V' ω, limitY ω)) := by
  apply map_eq_of_seq_map_eq_of_tendstoInMeasure
    (fun n ω => (V ω, cutoffX n ω)) (fun n ω => (V' ω, cutoffY n ω))
    _ _
  · exact fun n => hV.prodMk (hcutoffX n)
  · exact fun n => hV'.prodMk (hcutoffY n)
  · fun_prop
  · fun_prop
  · exact hlaw
  · exact tendstoInMeasure_pair_with_fixed P V cutoffX limitX
      (tendstoInMeasure_pi_finite P cutoffX limitX hconvX)
  · exact tendstoInMeasure_pair_with_fixed P' V' cutoffY limitY
      (tendstoInMeasure_pi_finite P' cutoffY limitY hconvY)

/-- Compatible cutoff laws pass to limiting chaos jointly with their auxiliary coordinates. -/
theorem admissibleLogChaos_limit_joint_vector_law_of_fdd
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (Z : Ω' → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P' U dens ε₁ Z)
    [IsFiniteMeasure (logRegularizationReference U dens)]
    (γ : ℝ) (M : Ω → Measure ℂ) (N : Ω' → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P U dens Y γ M)
    (hN : IsAdmissibleGMCVersion P' U dens Z γ N)
    {k : ℕ} (V : Ω → Fin k → ℝ) (V' : Ω' → Fin k → ℝ)
    (hV : Measurable V) (hV' : Measurable V')
    (hfdd : ∀ ε, 0 < ε → ε ≤ min ε₀ ε₁ → ∀ n (xs : Fin n → ℂ),
      P.map (fun ω => (V ω, fun i => Y ω ε (xs i))) =
      P'.map (fun ω => (V' ω, fun i => Z ω ε (xs i))))
    {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hfc : ∀ j, HasCompactSupport (f j))
    (hfU : ∀ j, tsupport (f j) ⊆ U) :
    P.map (fun ω => (V ω, fun j => ∫ x, f j x ∂M ω)) =
      P'.map (fun ω => (V' ω, fun j => ∫ x, f j x ∂N ω)) := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hT).eventually (gt_mem_nhds (lt_min hY.cutoffPositive hZ.cutoffPositive)))
  let t : ℕ → ℝ := fun n => (L + n : ℕ)
  have ht : Tendsto t atTop atTop := by
    simpa [t, Nat.add_comm, Function.comp_def] using hT.comp (tendsto_add_atTop_nat L)
  have hb n := (hL _ (Nat.le_add_right L n)).le
  have hmY r j : Measurable (fun ω => regularizedLogChaosTestMass P U dens Y γ r ω (f j)) :=
    admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r (f j) (f j).continuous.measurable
  have hmZ r j : Measurable (fun ω => regularizedLogChaosTestMass P' U dens Z γ r ω (f j)) :=
    admissibleCutoffIntegral_measurable P' U dens ε₁ Z hZ γ r (f j) (f j).continuous.measurable
  apply gmc_limit_joint_test_vector_law V V' hV.aemeasurable hV'.aemeasurable
    (fun n ω j => regularizedLogChaosTestMass P U dens Y γ (t n) ω (f j))
    (fun n ω j => regularizedLogChaosTestMass P' U dens Z γ (t n) ω (f j))
    _ _
  · fun_prop
  · fun_prop
  · apply AEMeasurable.of_eval
    intro j
    exact ((hM.2.2.2 (f j) (hfc j) (hfU j)).aestronglyMeasurable
      (fun r => (hmY r j).aestronglyMeasurable)).aemeasurable
  · apply AEMeasurable.of_eval
    intro j
    exact ((hN.2.2.2 (f j) (hfc j) (hfU j)).aestronglyMeasurable
      (fun r => (hmZ r j).aestronglyMeasurable)).aemeasurable
  · have admissibleLogChaos_cutoff_joint_vector_law_of_fdd (γ r : ℝ) (hrY : Real.exp (-r) ≤ ε₀)
        (hrZ : Real.exp (-r) ≤ ε₁)
        (hfdd : ∀ n (xs : Fin n → ℂ),
          P.map (fun ω => (V ω, fun i => Y ω (Real.exp (-r)) (xs i))) =
          P'.map (fun ω => (V' ω, fun i => Z ω (Real.exp (-r)) (xs i)))) :
        P.map (fun ω => (V ω, fun j => regularizedLogChaosTestMass P U dens Y γ r ω (f j))) =
          P'.map (fun ω => (V' ω, fun j => regularizedLogChaosTestMass P' U dens Z γ r ω (f j))) := by
      let ε := Real.exp (-r)
      have hv (x : ℂ) : (∫ ω, Y ω ε x ^ 2 ∂P) = ∫ ω, Z ω ε x ^ 2 ∂P' := by
        have hMY : Measurable (fun ω => (V ω, fun (_ : Fin 1) => Y ω ε x)) :=
          hV.prodMk (measurable_pi_iff.mpr (fun _ => (hY.measurableAtScale ε).comp
            (measurable_id.prodMk measurable_const)))
        have hMZ : Measurable (fun ω => (V' ω, fun (_ : Fin 1) => Z ω ε x)) :=
          hV'.prodMk (measurable_pi_iff.mpr (fun _ => (hZ.measurableAtScale ε).comp
            (measurable_id.prodMk measurable_const)))
        have ht := congrArg (fun μ => ∫ v, v.2 0 ^ 2 ∂μ)
          (hfdd 1 (fun _ => x))
        have hφ : Measurable (fun v : (Fin k → ℝ) × (Fin 1 → ℝ) => v.2 0 ^ 2) := by fun_prop
        rw [integral_map hMY.aemeasurable hφ.aestronglyMeasurable,
          integral_map hMZ.aemeasurable hφ.aestronglyMeasurable] at ht
        exact ht
      let variance : ℂ → ℝ := fun x => ∫ ω, Y ω ε x ^ 2 ∂P
      have hvariance : Measurable variance := by
        have ht := admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY ε
        simpa only [variance, gaussianVariance, gaussianCovariance, pow_two] using ht
      let ν : FiniteMeasure ℂ := ⟨logRegularizationReference U dens, inferInstance⟩
      let z : Fin m → ℂ → ℝ → ℝ := fun j x t => f j x *
        Real.exp (γ * t - γ ^ 2 / 2 * variance x)
      have hz j : Measurable (fun p : ℂ × ℝ => z j p.1 p.2) := ((f j).continuous.measurable.comp measurable_fst).mul
        ((measurable_const.mul measurable_snd).sub
          (measurable_const.mul (hvariance.comp measurable_fst))).exp
      have hiY j := admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY
          (tsupport (f j : ℂ → ℝ)) (hfc j) (hfU j) γ r hrY ‖f j‖ (f j)
          (f j).continuous.measurable
          (fun x => (f j).norm_coe_le_norm x)
          (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      have hiZ j : ∀ᵐ ω ∂P', Integrable (fun x => z j x (Z ω ε x)) ν := by
        simpa only [z, variance, hv, ε, ν, FiniteMeasure.toMeasure_mk] using admissibleCutoff_integrand_integrable_ae P' U dens ε₁ Z hZ
          (tsupport (f j : ℂ → ℝ)) (hfc j) (hfU j) γ r hrZ ‖f j‖ (f j)
          (f j).continuous.measurable
          (fun x => (f j).norm_coe_le_norm x)
          (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      simpa [z, variance, ν, ε, FiniteMeasure.toMeasure_mk, regularizedLogChaosTestMass, hv] using spatialIntegral_joint_vector_law_of_fdd_finite ν
        _ _ V V' hV hV' z
        (hY.measurableAtScale ε) (hZ.measurableAtScale ε) hz hiY hiZ hfdd
    intro n
    exact admissibleLogChaos_cutoff_joint_vector_law_of_fdd γ (t n) ((hb n).trans (min_le_left _ _))
      ((hb n).trans (min_le_right _ _))
      (hfdd _ (Real.exp_pos _) (hb n))
  · intro j
    exact (hM.2.2.2 (f j) (hfc j) (hfU j)).comp ht
  · intro j
    exact (hN.2.2.2 (f j) (hfc j) (hfU j)).comp ht

/-- Inverted cutoffs retain the reversed source radial coordinates in their full joint
finite-dimensional law. All circles come from one coupled inverted-test construction. -/
theorem inversionCircle_radial_joint_fdd_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (Z : Ω → ℂ → ℝ → ℝ) (f : (ℂ × ℝ) → ℕ → TestFn)
    (hf : ∀ p n, tsupport (f p n) ⊆ inversionChart)
    (hgap : ∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0))
    (hmem : ∀ x r, MemLp (fun ω => Z ω x r) 2 P)
    (hlim : ∀ p, Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0))
    {k m : ℕ} (s : Fin k → ℝ) (q : Fin m → ℂ × ℝ) :
    P.map (fun ω => (fun i => Xc ω 0 (-s i), fun j => Z ω (q j).1 (q j).2)) =
      P.map (fun ω => (fun i => Xc ω 0 (s i), fun j => Xc ω (q j).1 (q j).2)) := by
  let Q := Fin.append (fun i => (0, s i)) q
  have hv := inversionCircle_fdd_law P X hX P X hX Xc hc Q
    (fun i ω => Z ω (Q i).1 (Q i).2) (fun i => hmem _ _)
    (fun i => f (Q i)) (fun i => hf (Q i)) (fun i => hgap (Q i)) (fun i => hlim (Q i))
  let L : (Fin (k + m) → ℝ) → (Fin k → ℝ) × (Fin m → ℝ) := fun v =>
    (fun i => v (Fin.castAdd m i), fun j => v (Fin.natAdd k j))
  have hL : Measurable L := by fun_prop
  have hp := congrArg (fun μ => μ.map L) hv
  rw [AEMeasurable.map_map_of_aemeasurable hL.aemeasurable (AEMeasurable.of_eval fun i => (hmem _ _).aemeasurable),
    AEMeasurable.map_map_of_aemeasurable hL.aemeasurable (AEMeasurable.of_eval fun i => (hc.2.1 _ _).aemeasurable)] at hp
  simp only [Function.comp_def, L, Q, Fin.append_left, Fin.append_right] at hp
  refine Eq.trans ?_ hp
  apply Measure.map_congr
  filter_upwards [(ae_all_iff.mpr fun i => inversionCircle_origin_ae_eq P X Xc hX hc (s i)
    (fun ω => Z ω 0 (s i)) (hmem _ _) (f (0, s i)) (hf _) (hgap _) (hlim _))] with ω hω
  exact Prod.ext (funext fun i => (hω i).symm) rfl

/-- Reverse the logarithmic-radius parameter of a continuous radial path. -/
def originReversedRadialPath (A : TwoSidedPath) : TwoSidedPath :=
  A.comp ⟨fun s : ℝ => -s, continuous_neg⟩

/-- Reversal preserves measurability up to a null event of the entire radial path. -/
theorem originReversedRadialPath_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → TwoSidedPath) (hA : AEMeasurable A P) :
    AEMeasurable (fun ω => originReversedRadialPath (A ω)) P := by
  apply aemeasurable_twoSidedPath_of_eval
  intro s
  exact (ContinuousMap.measurable_eval (-s)).comp_aemeasurable hA

/-- Inversion of the measure and reversal of its coupled radial path commute with
radial removal. This identity retains their coupling sample by sample. -/
theorem originRadialRemovedGMC_inversion_commutes
    (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) :
    (M.map (fun x => x⁻¹)).withDensity (lateralRadialWeight γ (originReversedRadialPath A)) =
      (M.withDensity (lateralRadialWeight γ A)).map (fun x => x⁻¹) := by
  have harg : Measurable (fun x : ℂ => ((γ, originReversedRadialPath A), x)) :=
    measurable_const.prodMk measurable_id
  have hw : Measurable (lateralRadialWeight γ (originReversedRadialPath A)) :=
    measurable_lateralRadialWeight.comp harg
  apply Measure.ext
  intro S hS
  rw [withDensity_apply _ hS, Measure.map_apply measurable_inv hS,
    withDensity_apply _ (hS.preimage measurable_inv), setLIntegral_map hS hw measurable_inv]
  apply setLIntegral_congr_fun (hS.preimage measurable_inv)
  intro x _
  /- The radial removal weight reverses exactly under complex inversion,
including at its stipulated zero value at the origin. -/
  simp only [lateralRadialWeight, norm_inv, inv_eq_zero, Real.log_inv,
    originReversedRadialPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    neg_neg, abs_neg]

/-- The actual polar projection `DOZZ.lateralProjectedGMC` turns simultaneous
source inversion and radial reversal into reflection of the whole cylinder
measure. -/
theorem lateralProjectedGMC_reversed_inversion
    (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) :
    lateralProjectedGMC γ (originReversedRadialPath A) (M.map (fun x => x⁻¹)) =
      (lateralProjectedGMC γ A M).map (fun s => -s) := by
  change ((M.map (fun x => x⁻¹)).withDensity
    (lateralRadialWeight γ (originReversedRadialPath A))).map _ = _
  rw [originRadialRemovedGMC_inversion_commutes, logRadiusProjection_inversion]
  rfl

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal Topology

/-- Annular inversion of the actual GMC retains its joint law with the reversed
concentric source coordinates. -/
theorem gmc_inversion_annular_joint_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] {k l : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (U : Set ℂ) (hUopen : IsOpen U) {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hU : ∀ x ∈ U, 2 * m ≤ ‖x‖ ∧ ‖x‖ ≤ R)
    (s : Fin l → ℝ) (f : Fin k → BoundedContinuousFunction ℂ ℝ)
    (hfc : ∀ j, HasCompactSupport (f j))
    (hfU : ∀ j, tsupport (f j) ⊆ U) :
    P.map (fun ω => (fun i => Xc ω 0 (-s i), fun j => ∫ x, f j x ∂(M ω).map
      (fun z => z⁻¹))) =
      P.map (fun ω => (fun i => Xc ω 0 (s i), fun j => ∫ x, f j x ∂M ω)) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨g, hg, Z, N, hgap, hmem, hlim, hZ, hN, hNae⟩ :=
    isGMCOf_inversion_annular_version P X hX γ hγ hγ2 M hM Xc hc U hUopen hm hR hU
  obtain ⟨A, hA, _hAfin, hAae⟩ :=
    isGMCOf_restrict_admissible_version P X hX γ hγ hγ2 M hM Xc hc U hUopen
  let : IsFiniteMeasure gmcReferenceMeasure := ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
  let : IsFiniteMeasure (logRegularizationReference U (normPlus · ^ (-4 : ℝ))) := by
    rw [show logRegularizationReference U (normPlus · ^ (-4 : ℝ)) =
      gmcReferenceMeasure.restrict U by
      rw [logRegularizationReference_restrict_of_subset univ U
        (fun x => normPlus x ^ (-4 : ℝ)) hUopen.measurableSet (subset_univ _)]
      simp only [logRegularizationReference, Measure.restrict_univ, gmcReferenceMeasure]]; infer_instance
  have hfdd ε (_hε : 0 < ε) (_hεb : ε ≤ min (min (m / 2) 1) 1) n (xs : Fin n → ℂ) :=
    inversionCircle_radial_joint_fdd_law P X Xc hX hc Z g hg hgap hmem hlim
      s (fun i => (xs i, Real.log (1 / ε)))
  have hlaw := admissibleLogChaos_limit_joint_vector_law_of_fdd P P U
    (normPlus · ^ (-4 : ℝ)) (min (m / 2) 1) 1
    (fun ω ε x => Z ω x (Real.log (1 / ε)))
    (fun ω ε x => Xc ω x (Real.log (1 / ε))) hZ (isCircleAverage_admissible P X hX Xc hc U hUopen) γ N A hN hA (fun ω i => Xc ω 0 (-s i)) (fun ω i => Xc ω 0 (s i)) (measurable_pi_iff.mpr fun i =>
      (hc.1 (-s i)).comp (measurable_id.prodMk measurable_const)) (measurable_pi_iff.mpr fun i =>
      (hc.1 (s i)).comp (measurable_id.prodMk measurable_const)) hfdd f hfc hfU
  have heq (μ : Measure ℂ) (j : Fin k) :=
    integral_restrict_eq_integral_of_zero_on_compl μ U hUopen.measurableSet _
      (boundedContinuousFunction_eq_zero_off_tsupport_subset _ U (hfU j))
  exact (Measure.map_congr (by
    filter_upwards [hNae] with ω hω
    apply Prod.ext
    · rfl
    · simp [hω, heq])).symm.trans (hlaw.trans (Measure.map_congr (by
    filter_upwards [hAae] with ω hω
    apply Prod.ext
    · rfl
    · funext j
      dsimp [Prod.snd]
      rw [← hω, heq])))

private abbrev RadialReflectionOpen := {U : Set ℂ // IsOpen U}
private abbrev RadialReflectionOutput := TwoSidedPath × FiniteMeasure ℂ
private def radialReflectionOutputCode (q : RadialReflectionOutput) :
    (ℚ → ℝ) × (RadialReflectionOpen → ℝ≥0∞) :=
  (radialRationalCode q.1, fun U => (q.2 : Measure ℂ) U.1)

/-- Finite radial evaluations and open masses determine the joint law of an ENTIRE
continuous radial path and finite random measure. Null-event measurability suffices. -/
theorem finite_random_radial_measure_law_of_open_fdd
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Ω → TwoSidedPath) (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (M N : Ω → Measure ℂ) (hM : AEMeasurable M P) (hN : AEMeasurable N P)
    (hMf : ∀ ω, IsFiniteMeasure (M ω)) (hNf : ∀ ω, IsFiniteMeasure (N ω))
    (hfdd : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (s : ι → ℚ)
      (U : κ → Set ℂ), (∀ j, IsOpen (U j)) →
      P.map (fun ω => (fun i => A ω (s i : ℝ), fun j => M ω (U j))) =
      P.map (fun ω => (fun i => B ω (s i : ℝ), fun j => N ω (U j)))) :
    P.map (β := TwoSidedPath × FiniteMeasure ℂ) (fun ω => (A ω, (⟨M ω, hMf ω⟩ : FiniteMeasure ℂ))) =
      P.map (β := TwoSidedPath × FiniteMeasure ℂ) (fun ω => (B ω, (⟨N ω, hNf ω⟩ : FiniteMeasure ℂ))) := by
  classical
  let outM : Ω → RadialReflectionOutput := fun ω => (A ω, ⟨M ω, hMf ω⟩)
  let outN : Ω → RadialReflectionOutput := fun ω => (B ω, ⟨N ω, hNf ω⟩)
  let mStd : MeasurableSpace RadialReflectionOutput := inferInstance
  have homStd : AEMeasurable outM P := hA.prodMk
    (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ M P hM _ hMf)
  have honStd : AEMeasurable outN P := hB.prodMk
    (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ N P hN _ hNf)
  have hcodeStd : Measurable radialReflectionOutputCode :=
    (measurable_radialRationalCode.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun U => (Measure.measurable_coe U.2.measurableSet).comp
        (measurable_subtype_coe.comp measurable_snd))
  let mTarget : MeasurableSpace ((ℚ → ℝ) × (RadialReflectionOpen → ℝ≥0∞)) := inferInstance
  let mOutput := mTarget.comap radialReflectionOutputCode
  let : MeasurableSpace RadialReflectionOutput := mOutput
  have hto : @Measurable RadialReflectionOutput RadialReflectionOutput mStd mOutput id := by
    exact hcodeStd.comap_le
  have hom : AEMeasurable outM P := @Measurable.comp_aemeasurable Ω
    RadialReflectionOutput RadialReflectionOutput _ mOutput P mStd outM id hto homStd
  have hon : AEMeasurable outN P := @Measurable.comp_aemeasurable Ω
    RadialReflectionOutput RadialReflectionOutput _ mOutput P mStd outN id hto honStd
  let Cr := measurableCylinders (fun _ : ℚ => ℝ)
  let Cm := measurableCylinders (fun _ : RadialReflectionOpen => ℝ≥0∞)
  let Crect := Set.image2 (· ×ˢ ·) Cr Cm
  have hrgen : MeasurableSpace.generateFrom Cr = MeasurableSpace.pi := generateFrom_measurableCylinders
  have hmgen : MeasurableSpace.generateFrom Cm = MeasurableSpace.pi := generateFrom_measurableCylinders
  have hrspan : IsCountablySpanning Cr := by
    refine ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, ?_⟩
    ext x; simp
  have hmspan : IsCountablySpanning Cm := by
    refine ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, ?_⟩
    ext x; simp
  have hrectgen : MeasurableSpace.generateFrom Crect = mTarget :=
    generateFrom_eq_prod hrgen hmgen hrspan hmspan
  have hrectpi : IsPiSystem Crect := isPiSystem_measurableCylinders.prod isPiSystem_measurableCylinders
  let Cout := Set.preimage radialReflectionOutputCode '' Crect
  have hgen : mOutput = MeasurableSpace.generateFrom Cout := by
    simp [mOutput, Cout, ← hrectgen, MeasurableSpace.comap_generateFrom]
  have hpi : IsPiSystem Cout := by
    intro S hS T hT hST
    rcases hS with ⟨S', hS', rfl⟩
    rcases hT with ⟨T', hT', rfl⟩
    refine ⟨S' ∩ T', hrectpi S' hS' T' hT' ?_, ?_⟩
    · rcases hST with ⟨q, hq⟩
      exact ⟨radialReflectionOutputCode q, hq⟩
    · simp
  have hcode : Measurable radialReflectionOutputCode := Measurable.of_comap_le le_rfl
  have hforgetM : Measurable (fun q : RadialReflectionOutput => (q.2 : Measure ℂ)) := by
    let : ∀ q : RadialReflectionOutput, IsFiniteMeasure (q.2 : Measure ℂ) := (·.2.2)
    apply Measurable.measure_of_isPiSystem (by rfl) isPiSystem_isOpen
    · intro S hS
      change IsOpen S at hS
      simpa only [Function.comp_apply, radialReflectionOutputCode] using
        (measurable_pi_iff.mp (measurable_snd.comp hcode)) ⟨S, hS⟩
    · simpa only [Function.comp_apply, radialReflectionOutputCode] using
        (measurable_pi_iff.mp (measurable_snd.comp hcode)) ⟨univ, isOpen_univ⟩
  have hforgetA : Measurable (fun q : RadialReflectionOutput => q.1) := by
    have h := measurable_radialPathFromRationalCode.comp (measurable_fst.comp hcode)
    change Measurable (fun q : RadialReflectionOutput =>
      radialPathFromRationalCode (radialRationalCode q.1)) at h
    simpa only [radialPathFromRationalCode_code] using h
  have hforget : @Measurable RadialReflectionOutput RadialReflectionOutput mOutput mStd id :=
    hforgetA.prodMk hforgetM.subtype_mk
  have hLaw : P.map outM = P.map outN := by
    apply MeasureTheory.ext_of_generate_finite Cout hgen hpi
    · intro S hS
      rcases hS with ⟨R, hR, rfl⟩
      rcases hR with ⟨Ar, hAr, Am, hAm, rfl⟩
      rcases (mem_measurableCylinders Ar).mp hAr with ⟨sr, Br, hBr, rfl⟩
      rcases (mem_measurableCylinders Am).mp hAm with ⟨sm, Bm, hBm, rfl⟩
      let vm := fun ω => (fun i : sr => A ω (i.1 : ℝ), fun j : sm => M ω j.1.1)
      let vn := fun ω => (fun i : sr => B ω (i.1 : ℝ), fun j : sm => N ω j.1.1)
      have hm : AEMeasurable vm P :=
        (AEMeasurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp_aemeasurable hA).prodMk
          (AEMeasurable.of_eval fun j =>
            (Measure.measurable_coe j.1.2.measurableSet).comp_aemeasurable hM)
      have hn : AEMeasurable vn P :=
        (AEMeasurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp_aemeasurable hB).prodMk
          (AEMeasurable.of_eval fun j =>
            (Measure.measurable_coe j.1.2.measurableSet).comp_aemeasurable hN)
      have hv := hfdd sr sm (fun i => i.1) _ (·.1.2)
      have hs : MeasurableSet (radialReflectionOutputCode ⁻¹'
          (cylinder sr Br ×ˢ cylinder sm Bm)) := by
        apply hcode
        rw [← hrectgen]
        apply MeasurableSpace.measurableSet_generateFrom
        exact Set.mem_image2_of_mem
          (cylinder_mem_measurableCylinders (α := fun _ => ℝ) sr Br hBr)
          (cylinder_mem_measurableCylinders (α := fun _ => ℝ≥0∞) sm Bm hBm)
      rw [Measure.map_apply_of_aemeasurable hom hs, Measure.map_apply_of_aemeasurable hon hs]
      have h := congrArg (· (Br ×ˢ Bm)) hv
      rw [Measure.map_apply_of_aemeasurable hm (hBr.prod hBm),
        Measure.map_apply_of_aemeasurable hn (hBr.prod hBm)] at h
      exact h
    · simp
  have h := congrArg (fun μ => @Measure.map RadialReflectionOutput RadialReflectionOutput
    mOutput mStd id μ) hLaw
  have hfm := @Measurable.aemeasurable RadialReflectionOutput RadialReflectionOutput
    mOutput mStd id (P.map outM) hforget
  have hfn := @Measurable.aemeasurable RadialReflectionOutput RadialReflectionOutput
    mOutput mStd id (P.map outN) hforget
  have heM := @AEMeasurable.map_map_of_aemeasurable Ω RadialReflectionOutput
    RadialReflectionOutput _ mOutput mStd P id outM hfm hom
  have heN := @AEMeasurable.map_map_of_aemeasurable Ω RadialReflectionOutput
    RadialReflectionOutput _ mOutput mStd P id outN hfn hon
  rw [heM, heN] at h
  assumption

/-- Inversion preserves finite vectors of open masses jointly with reversed radial
coordinates, on the original probability space. -/
theorem gmc_inversion_joint_open_mass_fintype_law
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (s : ι → ℝ) (U : κ → Set ℂ) (hU : ∀ j, IsOpen (U j)) :
    P.map (fun ω => (fun i => Xc ω 0 (-s i), fun j => (M ω).map
      (fun z : ℂ => z⁻¹) (U j))) =
      P.map (fun ω => (fun i => Xc ω 0 (s i), fun j => M ω (U j))) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let eι := (Fintype.equivFin ι).symm
  let eκ := (Fintype.equivFin κ).symm
  let N := fun ω => (M ω).map (fun z : ℂ => z⁻¹)
  have hMm := equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM
  have hNm := (Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm
  have hNfin : ∀ ω, IsFiniteMeasure (N ω) := fun ω => by let := hM.1 ω; infer_instance
  let V := fun ω i => Xc ω 0 (-s (eι i))
  let V' := fun ω i => Xc ω 0 (s (eι i))
  have hV : AEMeasurable V P := AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable
  have hV' : AEMeasurable V' P := AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable
  let q := fun n j => gmcOpenApprox _ (hU (eκ j)) n
  let A := fun ω j => (N ω (U (eκ j))).toReal
  let B := fun ω j => (M ω (U (eκ j))).toReal
  have hA : AEMeasurable A P := AEMeasurable.of_eval fun j =>
    ((Measure.measurable_coe (hU (eκ j)).measurableSet).comp_aemeasurable hNm).ennreal_toReal
  have hB : AEMeasurable B P := AEMeasurable.of_eval fun j =>
    ((Measure.measurable_coe (hU (eκ j)).measurableSet).comp_aemeasurable hMm).ennreal_toReal
  have hqn n j := finiteMeasure_bcf_integral_aemeasurable P N hNm hNfin (q n j)
  have hqm n j := finiteMeasure_bcf_integral_aemeasurable P M hMm hM.1 (q n j)
  have hlaw : P.map (fun ω => (V ω, A ω)) = P.map (fun ω => (V' ω, B ω)) := by
    apply gmc_limit_joint_test_vector_law V V' hV hV'
      (fun n ω j => ∫ x, q n j x ∂N ω) (fun n ω j => ∫ x, q n j x ∂M ω) A B
    · exact fun n => AEMeasurable.of_eval (hqn n)
    · exact fun n => AEMeasurable.of_eval (hqm n)
    · exact hA
    · exact hB
    · have gmc_inversion_joint_test_vector_law (s : Fin (Fintype.card ι) → ℝ)
          (f : Fin (Fintype.card κ) → BoundedContinuousFunction ℂ ℝ) :
          P.map (fun ω => (fun i => Xc ω 0 (-s i), fun j => ∫ x, f j x ∂(M ω).map
            (fun z => z⁻¹))) =
            P.map (fun ω => (fun i => Xc ω 0 (s i), fun j => ∫ x, f j x ∂M ω)) := by
        let : IsProbabilityMeasure P := hX.1
        let N := fun ω => (M ω).map (fun z => z⁻¹)
        have hMm := equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM
        have hNm := (Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm
        have hNfin : ∀ ω, IsFiniteMeasure (N ω) := fun ω => by let := hM.1 ω; infer_instance
        let q := fun n j => f j * gmcInversionCutoff n
        have hqm n j := finiteMeasure_bcf_integral_aemeasurable P M hMm hM.1 (q n j)
        have hqn n j := finiteMeasure_bcf_integral_aemeasurable P N hNm hNfin (q n j)
        have hzero := gmc_atomless_at_zero_of_isGMCOf P X hX γ hγ hγ2 M hM
        apply gmc_limit_joint_test_vector_law _ _ (AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable) (AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable)
          (fun n ω j => ∫ x, q n j x ∂N ω) (fun n ω j => ∫ x, q n j x ∂M ω)
          (fun ω j => ∫ x, f j x ∂N ω) (fun ω j => ∫ x, f j x ∂M ω)
        · exact fun n => AEMeasurable.of_eval (hqn n)
        · exact fun n => AEMeasurable.of_eval (hqm n)
        · exact AEMeasurable.of_eval fun j => finiteMeasure_bcf_integral_aemeasurable P N hNm hNfin _
        · exact AEMeasurable.of_eval fun j => finiteMeasure_bcf_integral_aemeasurable P M hMm hM.1 _
        · intro n
          let U := {x : ℂ | 1 / (2 * (n + 2)) < ‖x‖ ∧ ‖x‖ < n + 3}
          apply gmc_inversion_annular_joint_test_vector_law P X hX Xc hc γ hγ hγ2 M hM U
            (isOpen_lt continuous_const continuous_norm |>.inter
              (isOpen_lt continuous_norm continuous_const))
            (m := 1 / (4 * (n + 2))) (R := n + 3)
            (by positivity) (by positivity)
          · intro x hx
            constructor
            · have he : 2 * (1 / (4 * ((n : ℝ) + 2))) = 1 / (2 * (n + 2)) := by
                field_simp; norm_num
              exact he ▸ hx.1.le
            · exact hx.2.le
          · exact fun j => (gmcInversionCutoff_test_annular n _).1
          · exact fun j => (gmcInversionCutoff_test_annular n _).2
        · intro j
          apply tendstoInMeasure_of_tendsto_ae (fun n => (hqn n j).aestronglyMeasurable)
          filter_upwards [(by
            filter_upwards [hzero] with ω hω
            change (M ω).map (fun z => z⁻¹) {0} = 0
            rw [Measure.map_apply measurable_inv (measurableSet_singleton 0)]
            simpa only [preimage, mem_singleton_iff, inv_eq_zero, ofPred_eq_eq_singleton] using hω)] with ω hω
          let := hNfin ω
          exact inversion_cutoff_integral_tendsto _ hω _
        · intro j
          apply tendstoInMeasure_of_tendsto_ae (fun n => (hqm n j).aestronglyMeasurable)
          filter_upwards [hzero] with ω hω
          let := hM.1 ω
          exact inversion_cutoff_integral_tendsto _ hω _
      intro n
      exact gmc_inversion_joint_test_vector_law _ _
    · intro j
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hqn n j).aestronglyMeasurable)
      exact ae_of_all _ fun ω => by
        let := hNfin ω
        exact gmcOpenApprox_integral_tendsto _ _ _
    · intro j
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hqm n j).aestronglyMeasurable)
      exact ae_of_all _ fun ω => by
        let := hM.1 ω
        exact gmcOpenApprox_integral_tendsto _ (U (eκ j)) (hU (eκ j))
  let post := fun v : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card κ) → ℝ) =>
    (fun i : ι => v.1 (eι.symm i), fun j : κ => ENNReal.ofReal (v.2 (eκ.symm j)))
  have hp : Measurable post := by fun_prop
  trans (P.map (fun ω => (V ω, A ω))).map post
  · rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hV.prodMk hA), show post ∘ (fun ω => (V ω, A ω)) =
      fun ω => (fun i => Xc ω 0 (-s i), fun j => N ω (U j)) by
      funext ω
      apply Prod.ext
      · grind
      · simp [post, A, Function.comp_apply, Equiv.apply_symm_apply]]
  refine Eq.trans (congrArg _ hlaw) ?_
  rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hV'.prodMk hB)]
  congr 1
  funext ω
  apply Prod.ext
  · grind
  · funext j
    simp only [post, B, Function.comp_apply, Equiv.apply_symm_apply]
    let := hM.1 ω
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Reflection preserves the law of the ENTIRE actual polar projection
`DOZZ.lateralProjectedGMC`. Its proof uses simultaneous radial/GMC inversion,
retaining their source coupling. -/
theorem lateralProjectedGMC_reflection_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    P.map (fun ω => (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map
      (fun s : ℝ => -s)) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) := by
  /- The entire radial path and the actual finite GMC have the simultaneous
radial-reversal/complex-inversion joint law. -/
  have originRadialGMC_inversion_joint_law :
      P.map (β := TwoSidedPath × FiniteMeasure ℂ) (fun ω => (originReversedRadialPath (originRadialPath Xc ω),
          FiniteMeasure.map (⟨M ω, hM.1 ω⟩ : FiniteMeasure ℂ) (fun x : ℂ => x⁻¹))) =
        P.map (β := TwoSidedPath × FiniteMeasure ℂ) (fun ω => (originRadialPath Xc ω, (⟨M ω, hM.1 ω⟩ : FiniteMeasure ℂ))) := by
    let : IsProbabilityMeasure P := hX.1
    let A := originRadialPath Xc
    have hMm := equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM
    have hA := originRadialPath_aemeasurable P X Xc hc hcont
    apply finite_random_radial_measure_law_of_open_fdd P
      _ A (originReversedRadialPath_aemeasurable P A hA) hA (fun ω => (M ω).map (fun x => x⁻¹)) M ((Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm) hMm _ _
    intro ι κ _ _ s U hU
    trans P.map (fun ω => (fun i => Xc ω 0 (s i : ℝ), fun j => M ω (U j)))
    · refine Eq.trans ?_ (gmc_inversion_joint_open_mass_fintype_law P X hX Xc hc γ hγ hγ2 M hM
        _ U hU)
      apply Measure.map_congr
      filter_upwards [originRadialPath_eval_ae hcont] with ω hω
      apply Prod.ext
      · funext i
        exact hω _
      · rfl
    apply Measure.map_congr
    filter_upwards [originRadialPath_eval_ae hcont] with ω hω
    apply Prod.ext
    · funext i
      exact (hω (s i)).symm
    · rfl
  let T : TwoSidedPath × FiniteMeasure ℂ → Measure ℝ := fun q =>
    lateralProjectedGMC γ q.1 (q.2 : Measure ℂ)
  have hT : Measurable T := by
    change Measurable ((fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      lateralProjectedGMC p.1.1 p.1.2 (p.2 : Measure ℂ)) ∘
      fun q : TwoSidedPath × FiniteMeasure ℂ => ((γ, q.1), q.2))
    exact measurable_lateralProjectedGMC_finite.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hMm := equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have h := (AEMeasurable.map_map_of_aemeasurable hT.aemeasurable ((originReversedRadialPath_aemeasurable P _ hA).prodMk (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ _ P ((Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm) _ (fun ω =>
    (FiniteMeasure.map ⟨M ω, hM.1 ω⟩ (fun x => x⁻¹)).2)))).symm.trans
    ((congrArg (fun μ => μ.map T) (originRadialGMC_inversion_joint_law)).trans
      (AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (hA.prodMk (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ M P hMm _ hM.1))))
  change P.map (fun ω => lateralProjectedGMC γ (originReversedRadialPath (originRadialPath Xc ω))
    ((M ω).map (fun x : ℂ => x⁻¹))) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) at h
  simpa [lateralProjectedGMC_reversed_inversion] using h

/-- The actual equator GMC has its complete two-sided radial/lateral
decomposition, including whole-measure stationarity and reflection. -/
theorem _root_.DOZZ.equatorGFF_lateral_GMC_decomposition
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ A : Ω → TwoSidedPath,
      (∃ Xc : Ω → ℂ → ℝ → ℝ, IsCircleAverage P X Xc ∧
        ∀ s : ℝ, ∀ᵐ ω ∂P, A ω s = Xc ω 0 s) ∧
      AEMeasurable A P ∧ (∀ᵐ ω ∂P, A ω 0 = 0) ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω t) P ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω (-t)) P ∧
        IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
          (fun ω => fun t : ℝ≥0 => A ω (-t)) P ∧
        AEMeasurable (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        IndepFun (fun ω => A ω) (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        IsLateralGMCOf P γ (fun ω =>
          lateralProjectedGMC γ (A ω) (M ω)) := by
  obtain ⟨Xc, hc, hm, hcont, hSource, hfin⟩ :=
    equatorGFF_exists_sourceLateralProjection P X hX γ hγ hγ2 M hM
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hB := originRadialPath_isBrownian P X Xc hX hc hcont
  have hZ := lateralProjectedGMC_aemeasurable P γ A hA M
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1
  refine ⟨A, ⟨Xc, hc, ?_⟩, hA, originRadialPath_zero_ae P X Xc hc hcont,
    hB.1, hB.2, originRadialPath_halves_indep P X Xc hX hc hcont, hZ, lateralProjectedGMC_indep P X Xc hX hc hm hcont γ hγ hγ2 M hM, ?_⟩
  · intro s
    exact (originRadialPath_eval_ae hcont).mono (fun ω hω => hω s)
  · refine ⟨hγ, hγ2, hX.1, hZ, hfin, ?_, ?_, ?_, ⟨X, M, hSource⟩⟩
    · exact lateralProjectedGMC_translation_law P X Xc hX hc hm hcont
        γ hγ hγ2 M hM
    · exact lateralProjectedGMC_reflection_law P X Xc hX hc hcont γ hγ hγ2 M hM
    · exact fun a b _hab => lateralProjectedGMC_interval_intensity P X Xc hX hc hm hcont
        γ hγ hγ2 M hM a b

end DOZZ.Proofs

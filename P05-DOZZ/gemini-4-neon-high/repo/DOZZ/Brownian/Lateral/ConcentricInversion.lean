/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Lateral.AnnularMeasureLaw
public import DOZZ.GMC.Moments.InversionAdmissibleLaw
@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Distributions ENNReal NNReal
open DOZZ.Assembly
namespace DOZZ.Proofs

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
    (hconvX : ∀ j, TendstoInMeasure P (fun n ω => cutoffX n ω j) atTop (fun ω => limitX ω j))
    (hconvY : ∀ j, TendstoInMeasure P' (fun n ω => cutoffY n ω j) atTop (fun ω => limitY ω j)) :
    P.map (fun ω => (V ω, limitX ω)) = P'.map (fun ω => (V' ω, limitY ω)) := by
  have hpair {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
      (Q : Measure α) (W : α → E) (f : ℕ → α → F) (g : α → F) (h : TendstoInMeasure Q f atTop g) :
      TendstoInMeasure Q (fun n ω => (W ω, f n ω)) atTop (fun ω => (W ω, g ω)) := by
    rw [tendstoInMeasure_iff_norm] at h ⊢
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _)] using h
  exact map_eq_of_seq_map_eq_of_tendstoInMeasure
    (fun n ω => (V ω, cutoffX n ω)) (fun n ω => (V' ω, cutoffY n ω))
    (fun ω => (V ω, limitX ω)) (fun ω => (V' ω, limitY ω))
    (fun n => hV.prodMk (hcutoffX n)) (fun n => hV'.prodMk (hcutoffY n))
    (hV.prodMk hlimitX) (hV'.prodMk hlimitY) hlaw
    (hpair P V cutoffX limitX (tendstoInMeasure_pi_finite P cutoffX limitX hconvX))
    (hpair P' V' cutoffY limitY (tendstoInMeasure_pi_finite P' cutoffY limitY hconvY))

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
    (hfc : ∀ j, HasCompactSupport (f j : ℂ → ℝ))
    (hfU : ∀ j, tsupport (f j : ℂ → ℝ) ⊆ U) :
    P.map (fun ω => (V ω, fun j => ∫ x, f j x ∂M ω)) =
      P'.map (fun ω => (V' ω, fun j => ∫ x, f j x ∂N ω)) := by
  classical
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hT).eventually
    (gt_mem_nhds (lt_min hY.cutoffPositive hZ.cutoffPositive)))
  let t : ℕ → ℝ := fun n => ((L + n : ℕ) : ℝ)
  have ht : Tendsto t atTop atTop := by simpa only [t, Nat.add_comm, Function.comp_def] using hT.comp (tendsto_add_atTop_nat L)
  have hb n : Real.exp (-t n) ≤ min ε₀ ε₁ := (hL (L + n) (Nat.le_add_right L n)).le
  have hmY r j : Measurable (fun ω => regularizedLogChaosTestMass P U dens Y γ r ω (f j)) :=
    admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r (f j) (f j).continuous.measurable
  have hmZ r j : Measurable (fun ω => regularizedLogChaosTestMass P' U dens Z γ r ω (f j)) :=
    admissibleCutoffIntegral_measurable P' U dens ε₁ Z hZ γ r (f j) (f j).continuous.measurable
  refine gmc_limit_joint_test_vector_law V V' hV.aemeasurable hV'.aemeasurable
    (fun n ω j => regularizedLogChaosTestMass P U dens Y γ (t n) ω (f j))
    (fun n ω j => regularizedLogChaosTestMass P' U dens Z γ (t n) ω (f j))
    (fun ω j => ∫ x, f j x ∂M ω) (fun ω j => ∫ x, f j x ∂N ω)
    (fun n => (measurable_pi_iff.mpr fun j => hmY (t n) j).aemeasurable)
    (fun n => (measurable_pi_iff.mpr fun j => hmZ (t n) j).aemeasurable)
    (AEMeasurable.of_eval fun j => ((hM.2.2.2 (f j) (hfc j) (hfU j)).aestronglyMeasurable
      fun r => (hmY r j).aestronglyMeasurable).aemeasurable)
    (AEMeasurable.of_eval fun j => ((hN.2.2.2 (f j) (hfc j) (hfU j)).aestronglyMeasurable
      fun r => (hmZ r j).aestronglyMeasurable).aemeasurable)
    (fun n => ?_) (fun j => (hM.2.2.2 (f j) (hfc j) (hfU j)).comp ht)
    (fun j => (hN.2.2.2 (f j) (hfc j) (hfU j)).comp ht)
  -- Cutoff joint vector law at scale `t n`
  set ε := Real.exp (-t n)
  have hεY : ε ≤ ε₀ := (hb n).trans (min_le_left _ _)
  have hεZ : ε ≤ ε₁ := (hb n).trans (min_le_right _ _)
  have hfn := hfdd ε (Real.exp_pos _) (hb n)
  have hv (x : ℂ) : (∫ ω, Y ω ε x ^ 2 ∂P) = ∫ ω, Z ω ε x ^ 2 ∂P' := by
    have hMY : Measurable (fun ω => (V ω, fun (_ : Fin 1) => Y ω ε x)) :=
      hV.prodMk (measurable_pi_iff.mpr fun _ => (hY.measurableAtScale ε).comp (measurable_id.prodMk measurable_const))
    have hMZ : Measurable (fun ω => (V' ω, fun (_ : Fin 1) => Z ω ε x)) :=
      hV'.prodMk (measurable_pi_iff.mpr fun _ => (hZ.measurableAtScale ε).comp (measurable_id.prodMk measurable_const))
    have h1 := congrArg (fun μ : Measure ((Fin k → ℝ) × (Fin 1 → ℝ)) => ∫ v, (v.2 0) ^ 2 ∂μ) (hfn 1 fun _ => x)
    rw [integral_map hMY.aemeasurable (by fun_prop : Measurable fun v : (Fin k → ℝ) × (Fin 1 → ℝ) => (v.2 0) ^ 2).aestronglyMeasurable,
      integral_map hMZ.aemeasurable (by fun_prop : Measurable fun v : (Fin k → ℝ) × (Fin 1 → ℝ) => (v.2 0) ^ 2).aestronglyMeasurable] at h1
    exact h1
  let ν : FiniteMeasure ℂ := ⟨logRegularizationReference U dens, inferInstance⟩
  have hmeas : (ν : Measure ℂ) = (ν.mass : ℝ≥0) • (ν.normalize : Measure ℂ) :=
    congrArg (fun μ : FiniteMeasure ℂ => (μ : Measure ℂ)) ν.self_eq_mass_smul_normalize
  have hvarM : Measurable (fun x : ℂ => ∫ ω, Y ω ε x ^ 2 ∂P) := by
    simpa only [gaussianVariance, gaussianCovariance, pow_two] using
      admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY ε
  let z : Fin m → ℂ → ℝ → ℝ := fun j x s => (ν.mass : ℝ) * (f j x * Real.exp (γ * s - γ ^ 2 / 2 * ∫ ω, Y ω ε x ^ 2 ∂P))
  have hnormInt {α : Type*} [MeasurableSpace α] {Q : Measure α} {F : α → ℂ → ℝ} {j : Fin m}
      (h : ∀ᵐ ω ∂Q, Integrable (fun x => f j x * Real.exp (γ * F ω x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)) (ν : Measure ℂ)) :
      ∀ᵐ ω ∂Q, Integrable (fun x => z j x (F ω x)) (ν.normalize : Measure ℂ) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun _ => by simp only [z, hm, NNReal.coe_zero, zero_mul]; exact integrable_zero _ _ _
    · exact h.mono fun ω hω => ((integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp
        (hmeas ▸ hω)).const_mul _
  have he := (chaosLawFDD_of_integrable (ν.normalize : Measure ℂ) (fun ω x => Y ω ε x) (fun ω x => Z ω ε x)
    V V' z hV hV' (hY.measurableAtScale ε) (hZ.measurableAtScale ε)
    (fun j => measurable_const.mul (((f j).continuous.measurable.comp measurable_fst).mul
      ((measurable_const.mul measurable_snd).sub (measurable_const.mul (hvarM.comp measurable_fst))).exp))
    (fun j => hnormInt (admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY (tsupport (f j : ℂ → ℝ))
      (hfc j) (hfU j) γ (t n) hεY ‖f j‖ (f j) (f j).continuous.measurable
      (fun x => by simpa only [← Real.norm_eq_abs] using (f j).norm_coe_le_norm x)
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx)))
    (fun j => hnormInt (by
      simpa only [hv] using admissibleCutoff_integrand_integrable_ae P' U dens ε₁ Z hZ (tsupport (f j : ℂ → ℝ))
        (hfc j) (hfU j) γ (t n) hεZ ‖f j‖ (f j) (f j).continuous.measurable
        (fun x => by simpa only [← Real.norm_eq_abs] using (f j).norm_coe_le_norm x)
        (fun _ hx => image_eq_zero_of_notMem_tsupport hx)))
    hfn (0 : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ)).1
  have hmass (a : ℂ → ℝ) : (∫ x, (ν.mass : ℝ) * a x ∂(ν.normalize : Measure ℂ)) = ∫ x, a x ∂(ν : Measure ℂ) := by
    rw [hmeas, integral_smul_nnreal_measure, integral_const_mul]; rfl
  simpa only [z, hmass, ν, ε, FiniteMeasure.toMeasure_mk, regularizedLogChaosTestMass, hv] using he

/-- Inverted cutoffs retain the reversed source radial coordinates in their full joint
finite-dimensional law. All circles come from one coupled inverted-test construction. -/
theorem inversionCircle_radial_joint_fdd_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (Z : Ω → ℂ → ℝ → ℝ) (f : (ℂ × ℝ) → ℕ → TestFn)
    (hf : ∀ p n, tsupport (f p n : ℂ → ℝ) ⊆ inversionChart)
    (hgap : ∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0))
    (hmem : ∀ x r, MemLp (fun ω => Z ω x r) 2 P)
    (hlim : ∀ p, Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0))
    {k m : ℕ} (s : Fin k → ℝ) (q : Fin m → ℂ × ℝ) :
    P.map (fun ω => (fun i => Xc ω 0 (-s i), fun j => Z ω (q j).1 (q j).2)) =
      P.map (fun ω => (fun i => Xc ω 0 (s i), fun j => Xc ω (q j).1 (q j).2)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let Q : Fin (k + m) → ℂ × ℝ := Fin.append (fun i => (0, s i)) q
  let L : (Fin (k + m) → ℝ) → (Fin k → ℝ) × (Fin m → ℝ) := fun v =>
    (fun i => v (Fin.castAdd m i), fun j => v (Fin.natAdd k j))
  have hp := congrArg (fun μ => μ.map L) (inversionCircle_fdd_law P X hX P X hX Xc hc Q
    (fun i ω => Z ω (Q i).1 (Q i).2) (fun i => hmem _ _)
    (fun i => f (Q i)) (fun i => hf (Q i)) (fun i => hgap (Q i)) (fun i => hlim (Q i)))
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop : Measurable L).aemeasurable
      (AEMeasurable.of_eval fun i => (hmem _ _).aemeasurable),
    AEMeasurable.map_map_of_aemeasurable (by fun_prop : Measurable L).aemeasurable
      (AEMeasurable.of_eval fun i => (hc.2.1 _ _).aemeasurable)] at hp
  simp only [Function.comp_def, L, Q, Fin.append_left, Fin.append_right] at hp
  obtain ⟨_, hmean⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have he : ∀ᵐ ω ∂P, ∀ i, Z ω 0 (s i) = Xc ω 0 (-s i) := ae_all_iff.mpr fun i => by
    let U := fun ω => Xc ω 0 (-s i); let V := fun ω => Xc ω 0 (s i); let W := fun ω => Z ω 0 (s i)
    have hU := hc.2.1 0 (-s i); have hV := hc.2.1 0 (s i); have hW := hmem 0 (s i)
    have hz {A : Ω → ℝ} : Tendsto (fun _ : ℕ => eLpNorm (fun ω => A ω - A ω) 2 P) atTop (𝓝 0) := by
      simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]; exact tendsto_const_nhds
    have hcross (n : ℕ) : circleCross 0 (-s i) (inversionTest (f (0, s i) n) (hf _ n)) =
        circleCross 0 (s i) (f (0, s i) n) := by
      rw [circleCross_inversionTest]; change _ = ∫ x, f (0, s i) n x * ∫ w, gffKernel x w ∂circleMeasure 0 (s i)
      simp_rw [CirclePotential.integral_gffKernel_circleMeasure]
      refine integral_congr_ae (((volume : Measure ℂ).ae_ne 0).mono fun x hx => ?_)
      rw [← CirclePotential.integral_gffKernel_circleMeasure, ← CirclePotential.integral_gffKernel_circleMeasure,
        origin_circleKernelPotential_eq _ _ (inv_ne_zero hx), origin_circleKernelPotential_eq _ _ hx]
      congr 1; simp only [originRadialCovariance, norm_inv, Real.log_inv, neg_neg, min_def, max_def]
      split_ifs <;> linarith
    have hmix : covariance U W P = covariance V V P := tendsto_nhds_unique
      ((tendsto_covariance_of_eLpNorm_sub (fun _ => hU) (fun n => equatorGFF_test_memLp X hX _) hU hW hz (hlim (0, s i))).congr'
        (Eventually.of_forall fun n => by
          rw [circleAverage_test_covariance P X Xc hX hc, circleAverage_test_covariance P X Xc hX hc, hcross n]))
      (tendsto_covariance_of_eLpNorm_sub (fun _ => hV) (fun n => equatorGFF_test_memLp X hX _) hV hV hz
        (hc.2.2 0 (s i) (f (0, s i)) (hgap (0, s i))))
    have hselfV : covariance V V P = |s i| := by
      rw [circleAverage_covariance_integral P X Xc hX hc, integral_integral_gffKernel_origin, origin_circle_variance_algebra]
    have hselfU : covariance U U P = |s i| := by
      rw [circleAverage_covariance_integral P X Xc hX hc, integral_integral_gffKernel_origin, origin_circle_variance_algebra, abs_neg]
    have hmeanW : (∫ ω, W ω ∂P) = 0 := integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX _) hW (fun n => equatorGFF_test_integral X hX _) (hlim (0, s i))
    have hsq := congrArg (fun μ : Measure (Fin 1 → ℝ) => ∫ v, (v 0) ^ 2 ∂μ)
      (inversionCircle_fdd_law P X hX P X hX Xc hc (fun _ : Fin 1 => (0, s i)) (fun _ => W) (fun _ => hW)
        (fun _ => f (0, s i)) (fun _ => hf (0, s i)) (fun _ => hgap (0, s i)) (fun _ => hlim (0, s i)))
    rw [integral_map (AEMeasurable.of_eval fun _ => hW.aemeasurable) ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable,
      integral_map (AEMeasurable.of_eval fun _ => hV.aemeasurable) ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable] at hsq
    have hselfW : covariance W W P = |s i| := by
      simpa only [covariance, hmeanW, hmean, sub_zero, ← pow_two, V] using
        hsq.trans (by simpa only [covariance, hmean, sub_zero, ← pow_two, V] using hselfV)
    have hDmean : (∫ ω, W ω - U ω ∂P) = 0 := by
      rw [integral_sub (hW.integrable one_le_two) (hU.integrable one_le_two), hmeanW]; change 0 - ∫ ω, Xc ω 0 (-s i) ∂P = 0
      rw [hmean, sub_zero]
    have hDsq : (∫ ω, (W ω - U ω) ^ 2 ∂P) = 0 := by
      have hc0 : covariance (fun ω => W ω - U ω) (fun ω => W ω - U ω) P = 0 := by
        rw [covariance_fun_sub_fun_sub hW hU hW hU, covariance_comm W U, hmix, hselfW, hselfU, hselfV]; ring
      simpa only [covariance, hDmean, sub_zero, ← pow_two] using hc0
    have hi : Integrable (fun ω => (W ω - U ω) ^ 2) P := by simpa only [pow_two] using (hW.sub hU).integrable_mul (hW.sub hU)
    exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi).mp hDsq).mono fun _ hω =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  exact (Measure.map_congr (he.mono fun _ hω => Prod.ext (funext fun i => (hω i).symm) rfl)).trans hp

/-- Reverse the logarithmic-radius parameter of a continuous radial path. -/
def originReversedRadialPath (A : TwoSidedPath) : TwoSidedPath :=
  A.comp ⟨fun s : ℝ => -s, continuous_neg⟩

/-- Reversal preserves measurability up to a null event of the entire radial path. -/
theorem originReversedRadialPath_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → TwoSidedPath) (hA : AEMeasurable A P) :
    AEMeasurable (fun ω => originReversedRadialPath (A ω)) P :=
  aemeasurable_twoSidedPath_of_eval P _ fun s => (ContinuousMap.measurable_eval (-s)).comp_aemeasurable hA

/-- The actual polar projection `DOZZ.lateralProjectedGMC` turns simultaneous
source inversion and radial reversal into reflection of the whole cylinder measure. -/
theorem lateralProjectedGMC_reversed_inversion
    (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) :
    lateralProjectedGMC γ (originReversedRadialPath A) (M.map (fun x : ℂ => x⁻¹)) =
      (lateralProjectedGMC γ A M).map (fun s : ℝ => -s) := by
  have hcomm : (M.map (fun x : ℂ => x⁻¹)).withDensity (lateralRadialWeight γ (originReversedRadialPath A)) =
      (M.withDensity (lateralRadialWeight γ A)).map (fun x : ℂ => x⁻¹) := Measure.ext fun S hS => by
    rw [withDensity_apply _ hS, Measure.map_apply measurable_inv hS,
      withDensity_apply _ (hS.preimage measurable_inv),
      setLIntegral_map hS (measurable_lateralRadialWeight.comp (measurable_const.prodMk measurable_id)) measurable_inv]
    exact setLIntegral_congr_fun (hS.preimage measurable_inv) fun x _ => by
      simp only [lateralRadialWeight, norm_inv, inv_eq_zero, Real.log_inv, originReversedRadialPath,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_neg, abs_neg]
  change ((M.map (fun x : ℂ => x⁻¹)).withDensity
    (lateralRadialWeight γ (originReversedRadialPath A))).map (fun x => -Real.log ‖x‖) = _
  rw [hcomm, logRadiusProjection_inversion]; rfl

end DOZZ.Proofs

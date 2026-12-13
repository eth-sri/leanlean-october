/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.CovarianceSymmetry
public import DOZZ.Brownian.Lateral.LocalIntensity
public import DOZZ.GMC.Moments.AffineVolume
public import DOZZ.GMC.Moments.InversionSpatialLaw
public import DOZZ.GMC.Moments.ChaosLawFDDLimit

/-! Dilation transport for the actual radial-removed chaos. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open DOZZ.Assembly
open scoped ENNReal NNReal

namespace DOZZ.Proofs

private lemma originLateralReference_dilation (ρ c : ℝ) (hc : 0 < c) :
    (logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity).map
      (fun x : ℂ => (c : ℂ) * x) =
    logRegularizationReference (originLateralChart (c * ρ)) originLateralPlaneDensity := by
  have hm : Measurable (fun x : ℂ => (c : ℂ) * x) := by fun_prop
  have hs := (isOpen_originLateralChart (c * ρ)).measurableSet
  have hflat : ((volume : Measure ℂ).withDensity (fun x => ENNReal.ofReal (originLateralPlaneDensity x))).map
      (fun x : ℂ => (c : ℂ) * x) =
      (volume : Measure ℂ).withDensity (fun x => ENNReal.ofReal (originLateralPlaneDensity x)) := by
    let d : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (originLateralPlaneDensity x)
    have hd : Measurable d := by dsimp [d, originLateralPlaneDensity]; fun_prop
    have hv : (volume : Measure ℂ).map (fun x : ℂ => (c : ℂ) * x) =
        ENNReal.ofReal ((c ^ 2)⁻¹) • volume := by
      simpa only [Complex.real_smul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hc))] using
        complexVolume_map_smul hc.ne'
    ext S hS
    have hS' : Measurable (S.indicator (1 : ℂ → ℝ≥0∞)) := measurable_const.indicator hS
    rw [← lintegral_indicator_one hS, lintegral_map hS' hm,
      lintegral_withDensity_eq_lintegral_mul _ hd (hS'.comp hm),
      ← lintegral_indicator_one hS, lintegral_withDensity_eq_lintegral_mul _ hd hS']
    calc ∫⁻ x : ℂ, d x * S.indicator 1 ((c : ℂ) * x)
        = ENNReal.ofReal (c ^ 2) * ∫⁻ x : ℂ, d ((c : ℂ) * x) * S.indicator 1 ((c : ℂ) * x) := by
          rw [← lintegral_const_mul _ ((hd.comp hm).mul (hS'.comp hm))]
          refine lintegral_congr fun x => by
            rw [← mul_assoc]; congr 1
            dsimp [d]
            rw [originLateralPlaneDensity_dilation c hc, Real.rpow_neg hc.le, Real.rpow_two,
              ← ENNReal.ofReal_mul (sq_nonneg c), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), one_mul]
      _ = ENNReal.ofReal (c ^ 2) * ∫⁻ x : ℂ, d x * S.indicator 1 x ∂(volume : Measure ℂ).map (fun x : ℂ => (c : ℂ) * x) := by
          rw [lintegral_map (hd.mul hS') hm]
      _ = _ := by
          rw [hv, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg c),
            mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), ENNReal.ofReal_one, one_mul]
  unfold logRegularizationReference
  rw [← restrict_withDensity (isOpen_originLateralChart ρ).measurableSet, ← restrict_withDensity hs, ← hflat,
    Measure.restrict_map hm hs, show (fun x : ℂ => (c : ℂ) * x) ⁻¹' originLateralChart (c * ρ) =
      originLateralChart ρ from Set.ext (originLateralChart_dilation_mem ρ c hc)]

private lemma originRadialRemovedGMC_test_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ γ : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ))
    (hfU : tsupport (f : ℂ → ℝ) ⊆ originLateralChart ρ) :
    TendstoInMeasure P
      (fun r ω => regularizedLogChaosTestMass P (originLateralChart ρ) originLateralPlaneDensity
        (originLateralCircleRegularization Xc ρ) γ r ω f) atTop
      (fun ω => ∫ x, f x ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) := by
  obtain ⟨N, hN, _, hid⟩ := exists_originLateralChartGMC_radial_removed_identity
    P X Xc hX hc hm hcont ρ γ hρ hγ hγ2 M hM
  refine TendstoInMeasure.congr_right ?_ (hN.2.2.2 f hfc hfU)
  filter_upwards [hid] with ω hω
  rw [hω, ← integral_indicator (isOpen_originLateralChart ρ).measurableSet]
  exact integral_congr_ae <| ae_of_all _ fun x => by
    by_cases hx : x ∈ originLateralChart ρ
    · exact indicator_of_mem hx _
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun hf => hx (hfU hf))]

/-- The exact dilation law of every finite compact test vector passes to the actual
radial-removed GMC on the original probability space. -/
theorem originRadialRemovedGMC_dilation_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ c γ : ℝ) (hρ : 0 < ρ) (hcpos : 0 < c) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ)
    {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hfc : ∀ j, HasCompactSupport (f j : ℂ → ℝ))
    (hfV : ∀ j, tsupport (f j : ℂ → ℝ) ⊆ originLateralChart (c * ρ))
    (hzero : ∀ j x, x ∉ K → f j (c * x) = 0)
    (hgc : ∀ j, HasCompactSupport (fun x : ℂ => f j (c * x)))
    (hgU : ∀ j, tsupport (fun x : ℂ => f j (c * x)) ⊆ originLateralChart ρ) :
    P.map (fun ω j => ∫ x, f j x
      ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) =
    P.map (fun ω j => ∫ x, f j (c * x)
      ∂(M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let scale : ℂ → ℂ := fun x => (c : ℂ) * x
  have hscale : Measurable scale := by fun_prop
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hemb : MeasurableEmbedding scale := hscale.measurableEmbedding fun _ _ h => mul_left_cancel₀ hcn h
  let g : Fin m → BoundedContinuousFunction ℂ ℝ := fun j => (f j).compContinuous ⟨scale, by fun_prop⟩
  let Y := originLateralCircleRegularization Xc ρ
  let Z := originLateralCircleRegularization Xc (c * ρ)
  let T := fun r ω j => regularizedLogChaosTestMass P (originLateralChart (c * ρ)) originLateralPlaneDensity Z γ r ω (f j)
  let S := fun r ω j => regularizedLogChaosTestMass P (originLateralChart ρ) originLateralPlaneDensity Y γ r ω (g j)
  have hY := originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ
  have hZ := originLateralCircleRegularization_admissible P X Xc hX hc hm (c * ρ) (mul_pos hcpos hρ)
  have hmT r j : Measurable (fun ω => T r ω j) :=
    admissibleCutoffIntegral_measurable P _ _ _ _ hZ γ r (f j) (f j).continuous.measurable
  have hmS r j : Measurable (fun ω => S r ω j) :=
    admissibleCutoffIntegral_measurable P _ _ _ _ hY γ r (g j) (g j).continuous.measurable
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (lt_min (lt_min hρ zero_lt_one) (div_pos (lt_min (mul_pos hcpos hρ) zero_lt_one) hcpos))))
  let t : ℕ → ℝ := fun n => ((L + n : ℕ) : ℝ)
  have ht : Tendsto t atTop atTop := by
    simpa only [t, Nat.add_comm, Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat L)
  have htt : Tendsto (fun n => t n - Real.log c) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-Real.log c) ht).congr fun _ => by ring
  have hlimT j := (originRadialRemovedGMC_test_limit P X Xc hX hc hm hcont (c * ρ) γ (mul_pos hcpos hρ) hγ hγ2 M hM (f j) (hfc j) (hfV j)).comp htt
  have hlimS j := (originRadialRemovedGMC_test_limit P X Xc hX hc hm hcont ρ γ hρ hγ hγ2 M hM (g j) (hgc j) (hgU j)).comp ht
  refine gmc_limit_test_vector_law (fun n ω j => T (t n - Real.log c) ω j) (fun n ω j => S (t n) ω j) _ _
    (fun n => (measurable_pi_iff.mpr (hmT _)).aemeasurable)
    (fun n => (measurable_pi_iff.mpr (hmS _)).aemeasurable)
    (AEMeasurable.of_eval fun j => ((hlimT j).aestronglyMeasurable fun n => (hmT _ j).aestronglyMeasurable).aemeasurable)
    (AEMeasurable.of_eval fun j => ((hlimS j).aestronglyMeasurable fun n => (hmS _ j).aestronglyMeasurable).aemeasurable)
    (fun n => ?_) hlimT hlimS
  let r := t n; let ε := Real.exp (-r)
  have hb := (hL (L + n) (Nat.le_add_right L n)).le
  have hr : ε ≤ min ρ 1 := hb.trans (min_le_left _ _)
  have hrc : c * ε ≤ min (c * ρ) 1 := by
    simpa only [ε, r, t, mul_comm] using (le_div_iff₀ hcpos).mp (hb.trans (min_le_right _ _))
  have hexp : Real.exp (-(r - Real.log c)) = c * ε := by
    rw [show -(r - Real.log c) = Real.log c + -r by ring, Real.exp_add, Real.exp_log hcpos]
  let ν : Measure ℂ := (logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity).restrict K
  have hKmeas := hK.measurableSet
  have hν : IsFiniteMeasure ν := ⟨by
    dsimp [ν]; rw [Measure.restrict_apply_univ]
    exact (admissible_logRegularization_reference_measure_ne_top P _ _ _ Y hY K hK hKU).lt_top⟩
  let _ : IsFiniteMeasure ν := hν
  let variance : ℂ → ℝ := fun x => gaussianVariance P (fun ω => Y ω ε x)
  have hv : Measurable variance := admissibleLogRegularization_variance_measurable P _ _ _ Y hY ε
  let W : Ω → ℂ → ℝ := fun ω x => K.indicator (fun x => Y ω ε x) x
  let W' : Ω → ℂ → ℝ := fun ω x => K.indicator (fun x => Z ω (c * ε) (c * x)) x
  let z : Fin m → ℂ → ℝ → ℝ := fun j x s => f j (c * x) * Real.exp (γ * s - γ ^ 2 / 2 * variance x)
  have hW : Measurable (fun p : Ω × ℂ => W p.1 p.2) :=
    (hY.measurableAtScale ε).indicator (hKmeas.preimage measurable_snd)
  have hW' : Measurable (fun p : Ω × ℂ => W' p.1 p.2) :=
    ((hZ.measurableAtScale (c * ε)).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))).indicator
      (hKmeas.preimage measurable_snd)
  have hiW j : ∀ᵐ ω ∂P, Integrable (fun x => z j x (W ω x)) ν :=
    (admissibleCutoff_integrand_integrable_ae P _ _ _ Y hY K hK hKU γ r hr ‖f j‖ (fun x => f j (c * x))
      (by fun_prop) (fun x => by simpa only [← Real.norm_eq_abs] using (f j).norm_coe_le_norm (c * x))
      (hzero j)).mono fun ω hω => hω.restrict.congr <| (ae_restrict_mem hKmeas).mono fun x hx => by
        simp only [z, W, indicator_of_mem hx, variance, ε, gaussianVariance, gaussianCovariance, pow_two]
  have hiW' j : ∀ᵐ ω ∂P, Integrable (fun x => z j x (W' ω x)) ν :=
    (admissibleCutoff_integrand_integrable_ae P _ _ _ Z hZ (scale '' K) (hK.image (by fun_prop))
      (by rintro x ⟨y, hy, rfl⟩; exact (originLateralChart_dilation_mem ρ c hcpos y).mpr (hKU hy))
      γ (r - Real.log c) (by rw [hexp]; exact hrc) ‖f j‖ (f j) (f j).continuous.measurable
      (fun x => by simpa only [← Real.norm_eq_abs] using (f j).norm_coe_le_norm x)
      (fun x hx => by
        have hxy : scale ((c : ℂ)⁻¹ * x) = x := by dsimp [scale]; rw [← mul_assoc, mul_inv_cancel₀ hcn, one_mul]
        simpa only [← hxy] using hzero j ((c : ℂ)⁻¹ * x) fun hy => hx ⟨_, hy, hxy⟩)).mono fun ω hω => by
      rw [hexp, ← originLateralReference_dilation ρ c hcpos] at hω
      refine (hemb.integrable_map_iff.mp hω).restrict.congr <| (ae_restrict_mem hKmeas).mono fun x hx => ?_
      have hvx := originLateralCircleRegularization_dilation_variance P X Xc hX hc hm
        ρ c ε hρ hcpos (Real.exp_pos _) (hr.trans (min_le_left _ _)) x (hKU hx)
      simp only [Function.comp_apply, scale, z, W', indicator_of_mem hx, variance]
      rw [show (∫ η, Z η (c * ε) (c * x) ^ 2 ∂P) = gaussianVariance P (fun η => Y η ε x) by
        simpa only [gaussianVariance, gaussianCovariance, pow_two] using hvx]
  have hfdd (k : ℕ) (xs : Fin k → ℂ) : P.map (fun ω i => W ω (xs i)) = P.map (fun ω i => W' ω (xs i)) := by
    let x₀ : ℂ := (3 * ρ : ℝ)
    have hx₀ : x₀ ∈ originLateralChart ρ := by
      change 2 * ρ < ‖((3 * ρ : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    let ys : Fin k → ℂ := fun i => if xs i ∈ K then xs i else x₀
    let mask : (Fin k → ℝ) → (Fin k → ℝ) := fun u i => if xs i ∈ K then u i else 0
    have hmask : Measurable mask := measurable_pi_iff.mpr fun i => by
      dsimp [mask]; split <;> [exact measurable_pi_apply i; exact measurable_const]
    have h := congrArg (fun μ => μ.map mask)
      (originLateralCircleRegularization_dilation_fdd_law P X Xc hX hc hm
        ρ c ε hρ hcpos (Real.exp_pos _) (hr.trans (min_le_left _ _)) k ys fun i => by
          dsimp [ys]; split <;> [exact hKU ‹_›; exact hx₀])
    rw [Measure.map_map hmask (measurable_pi_iff.mpr fun i =>
          (originLateralCircleRegularization_measurableAtScale Xc hm (c * ρ) (mul_pos hcpos hρ) (c * ε)).comp
            (measurable_id.prodMk measurable_const)),
        Measure.map_map hmask (measurable_pi_iff.mpr fun i =>
          (originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ ε).comp
            (measurable_id.prodMk measurable_const))] at h
    convert h.symm using 2 <;> funext ω i <;> by_cases hi : xs i ∈ K <;> simp [mask, ys, W, W', Y, Z, hi]
  have hlaw := spatialIntegral_vector_law_of_fdd_finite ⟨ν, hν⟩ W W' z hW hW' (fun j => by dsimp [z]; fun_prop) hiW hiW' hfdd
  have hleft ω j : (∫ x, z j x (W ω x) ∂ν) = S r ω j := by
    dsimp only [ν, S]; rw [← integral_indicator hKmeas]; unfold regularizedLogChaosTestMass
    exact integral_congr_ae <| ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · simp [W, z, variance, ε, scale, g, hx, gaussianVariance, gaussianCovariance, pow_two]
      · simp [hx, hzero j x hx, scale, g]
  have hright ω j : (∫ x, z j x (W' ω x) ∂ν) = T (r - Real.log c) ω j := by
    dsimp only [T]; unfold regularizedLogChaosTestMass; rw [hexp]
    rw [(MeasurePreserving.integral_comp ⟨hscale, originLateralReference_dilation ρ c hcpos⟩ hemb _).symm]
    dsimp only [ν]; rw [← integral_indicator hKmeas]
    exact integral_congr_ae <| ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · simp only [indicator_of_mem hx, W', z, variance, scale, gaussianVariance, gaussianCovariance, pow_two]
        have hvx := originLateralCircleRegularization_dilation_variance P X Xc hX hc hm
          ρ c ε hρ hcpos (Real.exp_pos _) (hr.trans (min_le_left _ _)) x (hKU hx)
        simp only [gaussianVariance, gaussianCovariance, pow_two] at hvx
        rw [hvx]
      · simp only [indicator_of_notMem hx, z, hzero j x hx, zero_mul]
  change P.map (fun ω j => ∫ x, z j x (W ω x) ∂ν) = P.map (fun ω j => ∫ x, z j x (W' ω x) ∂ν) at hlaw
  simp_rw [hleft, hright] at hlaw
  exact hlaw.symm

end DOZZ.Proofs

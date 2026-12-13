/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Reflected.GlobalCompactMass

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! # The literal outer mass and its subcritical limiting rho -/

/-- The zero-kernel integral is the literal rho with effective charge `α₁-γ/2`. -/
theorem reflected_zero_kernel_integral_eq_rho (γ α₁ α₂ α₃ : ℝ) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ) =
      rho γ μ (α₁ - γ / 2) α₂ α₃ := by
  have ha0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using h0
  have ha1 : ∀ᵐ x ∂μ, x ≠ 1 := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using h1
  apply lintegral_congr_ae
  filter_upwards [ha0, ha1] with x hx0 hx1
  exact congrArg ENNReal.ofReal (reflected_zero_kernel_weight γ α₁ α₂ α₃ x hx0 hx1)

/-- The moving root is absent from the retained region, so no atom assumption at `z` is needed. -/
theorem reflected_outerMass_eq_kernel_integral (γ α₁ α₂ α₃ ξ : ℝ) (z : ℂ)
    (μ : Measure ℂ) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hz : ‖z‖ < ‖z‖ ^ (1 - ξ)) :
    gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ =
      ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hzD : z ∉ D := not_le.mpr hz
  have hzr : (μ.restrict D) {z} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton z),
      singleton_inter_of_notMem hzD, measure_empty]
  exact (gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z _ hzr (by
    apply le_zero_iff.mp
    simpa using (measure_mono inter_subset_left).trans_eq h0) (by
    apply le_zero_iff.mp
    simpa using (measure_mono inter_subset_left).trans_eq h1)).symm

/-- The literal retained mass tends to its rho, including when the first bare charge is above Q. -/
theorem reflected_outerMass_tendsto (γ α₁ α₂ α₃ ξ : ℝ) (μ : Measure ℂ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hfin : rho γ μ (α₁ - γ / 2) α₂ α₃ ≠ ⊤) :
    Tendsto (gammaHalfOuterMass γ α₁ α₂ α₃ μ · ξ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0})
      (nhds (rho γ μ (α₁ - γ / 2) α₂ α₃)) := by
  have heq := reflected_zero_kernel_integral_eq_rho γ α₁ α₂ α₃ μ h0 h1
  have ht := reflected_outer_kernel_integral_tendsto γ α₁ α₂ α₃ ξ μ hξ hξ₁ h0
    (by exact heq ▸ hfin)
  rw [heq] at ht
  have hn : Tendsto (‖·‖)
      (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
  exact (reflected_outerMass_eq_kernel_integral γ α₁ α₂ α₃ ξ z μ h0 h1 (by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.mpr hz0) hz
      (by linarith : 1 - ξ < 1))).symm

/-! # A fixed disk retained by the reflected outer mass -/

/-- The same positive disk weight works for every moving root and every retained radius at most one. -/
theorem reflected_outerMass_fixed_disk_lower (γ α₁ α₂ α₃ ξ : ℝ) (μ : Measure ℂ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (hr : ‖z‖ ^ (1 - ξ) ≤ 1) :
    ENNReal.ofReal (2 ^ (-∑ i : Fin 3, |γ * (![-γ / 2, α₁, α₂]) i|) *
      4 ^ (-|γ * α₃|)) * μ (Metric.ball (3 : ℂ) (1 / 8)) ≤
        gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hy : ∀ i : Fin 3, ‖(![z, 0, 1] : Fin 3 → ℂ) i‖ ≤ 1 := by
    intro i
    fin_cases i
    · exact hz
    · simp
    · simp
  have h := coulombMass_fixed_disk_lower γ (μ.restrict D)
    (![-γ / 2, α₁, α₂] : Fin 3 → ℝ) _ α₃ hy
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (by
    intro x hx
    have hdist : ‖x - 3‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hh := norm_sub_norm_le 3 x
    conv at hh => lhs; lhs; norm_num
    rw [norm_sub_rev] at hh
    exact le_trans hr (by linarith))] at h
  exact h

/-- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
theorem reflected_outerMass_inverse_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ : ℝ), ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 →
      (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P) ≤
        ENNReal.ofReal C := by
  let w := (2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-γ / 2, α₁, α₂]) i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  have hw : 0 < w := by positivity
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  let C := w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ * (-q) - γ ^ 2 * (-q) ^ 2 / 2))
  refine ⟨C, (by positivity), ?_⟩
  intro z ξ hz hr
  have hb (ω : Ω) : gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball 3 (1 / 8)) ^ (-q) := by
    have hanti : gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (reflected_outerMass_fixed_disk_lower γ α₁ α₂ α₃ ξ _ z hz hr) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      let _ := hM.1 ω
      exact measure_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos hw] at hanti
  refine le_trans (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
  exact mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2

/-! # Dominated convergence of the actual reflected outer inverse moments -/

/-- Every inverse order converges, with a fixed exterior disk providing an integrable majorant. -/
theorem reflected_outerMass_inverse_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ ξ q : ℝ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hq : 0 ≤ q)
    (hα₁ : α₁ - γ / 2 < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    Tendsto (fun z => ∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P)
      (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0})
      (nhds (∫⁻ ω, rho γ (M ω) (α₁ - γ / 2) α₂ α₃ ^ (-q) ∂P)) := by
  let l := nhdsWithin 0 {z : ℂ | z ≠ 0}
  let w := (2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-γ / 2, α₁, α₂]) i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  let G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (w ^ (-q)) *
    M ω (Metric.ball 3 (1 / 8)) ^ (-q)
  have hn : Tendsto (‖·‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hgeom : ∀ᶠ z in l, ‖z‖ ≤ 1 ∧ ‖z‖ ^ (1 - ξ) ≤ 1 ∧ ‖z‖ < ‖z‖ ^ (1 - ξ) := by
    filter_upwards [(hn.eventually (gt_mem_nhds zero_lt_one)), self_mem_nhdsWithin] with z hz hz0
    have hs := Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.mpr hz0) hz
      (by linarith : 1 - ξ < 1)
    exact ⟨hz.le, by simpa using Real.rpow_le_rpow (norm_nonneg z) hz.le (sub_nonneg.mpr hξ₁.le),
      by simpa using hs⟩
  have hfinite : (∫⁻ ω, G ω ∂P) ≠ ⊤ := by
    obtain ⟨C, _, hb⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
      (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2)
  have hmeas : ∀ᶠ z in l, AEMeasurable
      (fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q)) P := by
    obtain ⟨M', hM', _, heq⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ₂ M hM
    filter_upwards [hgeom] with z hz
    let f := {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}.indicator
      (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x))
    apply (((Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
      (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z)).indicator
      (isClosed_le continuous_const continuous_norm).measurableSet)).comp hM').pow_const (-q)).aemeasurable.congr
    filter_upwards [heq,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω he h0 h1
    simp [Function.comp_def, ← he,
      reflected_outerMass_eq_kernel_integral γ α₁ α₂ α₃ ξ z (M ω) h0 h1 hz.2.2]
    rw [lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]
  refine tendsto_lintegral_filter_of_dominated_convergence' G hmeas ?_ hfinite (by
    /- Almost-sure convergence of the actual retained GMC mass in the reflected chart. -/
    have reflected_outerMass_ae_tendsto :
        ∀ᵐ ω ∂P, Tendsto (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) · ξ)
          (nhdsWithin 0 {z : ℂ | z ≠ 0})
          (nhds (rho γ (M ω) (α₁ - γ / 2) α₂ α₃)) := by
      filter_upwards [gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1,
        reflected_rho_ae_finite P X hX γ hγ hγ₂ M hM (α₁ - γ / 2) α₂ α₃
          hα₁ hα₂ hα₃] with ω h0 h1 hf
      exact reflected_outerMass_tendsto γ α₁ α₂ α₃ ξ _ hξ hξ₁ h0 h1 hf.ne
    filter_upwards [reflected_outerMass_ae_tendsto] with ω ht
    exact ENNReal.continuous_rpow_const.tendsto _ |>.comp ht)
  filter_upwards [hgeom] with z hz
  apply Eventually.of_forall
  intro ω
  have hh : gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ≤
      (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (reflected_outerMass_fixed_disk_lower γ α₁ α₂ α₃ ξ _ z hz.1 hz.2.1) hq)
  have hf : M ω (Metric.ball 3 (1 / 8)) ≠ ⊤ := by
    let _ := hM.1 ω
    exact measure_ne_top _ _
  rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hf,
    ENNReal.ofReal_rpow_of_pos (by positivity)] at hh

/-! Removing the deterministic circle boundary from the literal retained region. -/

/-- Every fixed circle has zero mass for the supplied equator chaos almost surely. -/
theorem reflected_gmc_sphere_null
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (c : ℂ) (r : ℝ) :
    ∀ᵐ ω ∂P, M ω (Metric.sphere c r) = 0 := by
  have hint := equatorGFF_GMC_intensity P X hX γ hγ hγ₂ M hM
    (Metric.sphere c r) Metric.isClosed_sphere.measurableSet
  have href : gmcReferenceMeasure (Metric.sphere c r) = 0 := withDensity_absolutelyContinuous _ _ (MeasureTheory.Measure.addHaar_sphere volume c r)
  rw [href] at hint
  exact (lintegral_eq_zero_iff'
    (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ₂ M hM
      _ Metric.isClosed_sphere.measurableSet)).mp hint

/-- Closed and open exteriors agree for every nonnegative weight when the circle is null. -/
theorem reflected_exterior_integral_open (μ : Measure ℂ) (r : ℝ)
    (hcircle : μ (Metric.sphere 0 r) = 0) (f : ℂ → ℝ≥0∞) :
    (∫⁻ x in {x : ℂ | r ≤ ‖x‖}, f x ∂μ) =
      ∫⁻ x in {x : ℂ | r < ‖x‖}, f x ∂μ := by
  have he : {x : ℂ | r ≤ ‖x‖} =ᵐ[μ] {x : ℂ | r < ‖x‖} := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hcircle)] with x hx
    have hne : ‖x‖ ≠ r := by simpa using hx
    exact propext ⟨(lt_of_le_of_ne · hne.symm), fun h => h.le⟩
  rw [Measure.restrict_congr_set he]

/-- Removing the fixed root at one gives the open region used by lateral comparison. -/
theorem reflected_open_exterior_remove_roots (μ : Measure ℂ) (r : ℝ) (hr : 0 < r)
    (h1 : μ {1} = 0) (f : ℂ → ℝ≥0∞) :
    (∫⁻ x in {x : ℂ | r < ‖x‖}, f x ∂μ) =
      ∫⁻ x in {x : ℂ | r < ‖x‖} ∩ ({0, 1})ᶜ, f x ∂μ := by
  have he : {x : ℂ | r < ‖x‖} =ᵐ[μ]
      {x : ℂ | r < ‖x‖} ∩ ({0, 1})ᶜ := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem.mp h1)] with x hx
    apply propext
    constructor
    · intro h
      have hx0 : x ≠ 0 := by
        intro hh
        simp only [hh, norm_zero, not_lt_of_ge hr.le] at h
      grind
    · grind
  rw [Measure.restrict_congr_set he]

/-- The retained mass `gammaHalfOuterMass` is exactly the full open region required by
comparison. -/
theorem reflected_outerMass_eq_comparison_region (γ α₁ α₂ α₃ ξ : ℝ) (z : ℂ)
    (μ : Measure ℂ) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hz : ‖z‖ < ‖z‖ ^ (1 - ξ))
    (hs : μ (Metric.sphere 0 (‖z‖ ^ (1 - ξ))) = 0) :
    gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ =
      ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) < ‖x‖} ∩ ({0, 1})ᶜ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
  exact (by
      exact reflected_outerMass_eq_kernel_integral γ α₁ α₂ α₃ ξ z μ h0 h1 hz ▸ reflected_exterior_integral_open μ _ hs _) ▸ reflected_open_exterior_remove_roots μ _ ((norm_nonneg z).trans_lt hz) h1 _

/-- The supplied ordinary GMC has precisely the open retained mass almost surely. -/
theorem reflected_source_outerMass_eq_comparison_region
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ ξ : ℝ) (z : ℂ) (hz : ‖z‖ < ‖z‖ ^ (1 - ξ)) :
    ∀ᵐ ω ∂P, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ =
      ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) < ‖x‖} ∩ ({0, 1})ᶜ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω := by
  filter_upwards [reflected_gmc_sphere_null P X hX γ hγ hγ₂ M hM 0 0,
    reflected_gmc_sphere_null P X hX γ hγ hγ₂ M hM 1 0,
    reflected_gmc_sphere_null P X hX γ hγ hγ₂ M hM 0 (‖z‖ ^ (1 - ξ))]
      with ω h0 h1 hs
  simp only [Metric.sphere_zero] at h0 h1
  exact reflected_outerMass_eq_comparison_region γ α₁ α₂ α₃ ξ z _ h0 h1 hz hs

/-! The compact guard used in spatial cutoff removal has actual GMC inverse moments. -/

/-- A closed disk about three retains the same lower mass as the fixed exterior open disk. -/
theorem reflected_spatial_guard_lower (γ α₁ α₂ α₃ : ℝ) (μ : Measure ℂ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ENNReal.ofReal (2^(-∑ i : Fin 3, |γ*(![-γ/2, α₁, α₂]) i|)*
      4^(-|γ*α₃|))*μ (Metric.ball (3 : ℂ) (1/8)) ≤
      ∫⁻ x in Metric.closedBall (3 : ℂ) (1/8),
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
  let D := Metric.closedBall (3 : ℂ) (1/8)
  have hn (y : ℂ) (hy : ‖y‖ ≤ 1) : y ∉ D := by
    intro hd
    have hh := norm_sub_norm_le (3 : ℂ) y
    conv at hh => lhs; lhs; norm_num
    rw [norm_sub_rev] at hh
    have hd' := hd
    simp [D, Metric.mem_closedBall, dist_eq_norm] at hd'
    linarith
  have ha (y : ℂ) (hy : ‖y‖ ≤ 1) : (μ.restrict D) {y} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton y),
      singleton_inter_of_notMem (hn y hy), measure_empty]
  have hl := coulombMass_fixed_disk_lower γ (μ.restrict D)
    (![-γ/2, α₁, α₂] : Fin 3 → ℝ) ![z, 0, 1] α₃ (by
      intro i
      fin_cases i
      · exact hz
      · simp
      · simp)
  rw [Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr Metric.ball_subset_closedBall, ← gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z (μ.restrict D)
      (ha z hz) (ha 0 (by simp)) (ha 1 (by simp))] at hl
  exact hl

/-- The compact guard inverse moment is finite for every nonnegative order, uniformly for
moving roots in the unit disk, directly from the ball moment bound. -/
theorem reflected_spatial_guard_inverse_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫⁻ ω, (∫⁻ x in Metric.closedBall 3 (1/8),
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P) < ⊤ := by
  let w := (2 : ℝ)^(-∑ i : Fin 3, |γ*(![-γ/2, α₁, α₂]) i|)*
    (4 : ℝ)^(-|γ*α₃|)
  obtain ⟨C, _, hb⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  have hpoint (ω : Ω) :
      (∫⁻ x in Metric.closedBall 3 (1/8),
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ≤
      ENNReal.ofReal (w^(-q))*M ω (Metric.ball 3 (1/8))^(-q) := by
    have hanti : (∫⁻ x in Metric.closedBall 3 (1/8),
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ≤
        (ENNReal.ofReal w*M ω (Metric.ball 3 (1/8)))^(-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (reflected_spatial_guard_lower γ α₁ α₂ α₃ _ z hz) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      let _ := hM.1 ω
      exact measure_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hanti
  apply lt_of_le_of_lt (lintegral_mono hpoint)
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top ▸ lt_of_le_of_lt (mul_le_mul' le_rfl (hb 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-! Passing the two-region comparison through a guarded spatial exhaustion. -/

/-- A retained guard controls inverse expectation limits even if the exhausted masses
can be infinite. Only the guard inverse moment must be integrable. -/
theorem reflected_guarded_inverse_expectation_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ≥0∞) (L G : Ω → ℝ≥0∞) (q : ℝ) (hq : 0 ≤ q)
    (hF : ∀ n, Measurable (F n)) (hlim : ∀ ω, Tendsto (F · ω) atTop (𝓝 (L ω)))
    (hguard : ∀ n ω, G ω ≤ F n ω) (hfinite : (∫⁻ ω, G ω^(-q) ∂P) ≠ ⊤) :
    Tendsto (fun n => ∫⁻ ω, F n ω^(-q) ∂P) atTop (𝓝 (∫⁻ ω, L ω^(-q) ∂P)) := by
  refine tendsto_lintegral_of_dominated_convergence _
    (fun n => (hF n).pow_const _) ?_ hfinite ?_
  · intro n
    exact ae_of_all P fun ω => by
      simp only [ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (hguard n ω) hq)
  · exact ae_of_all P fun ω => ENNReal.continuous_rpow_const.tendsto _ |>.comp (hlim ω)

/-- The same guard passes both comparison directions to full masses on the original and
independent-region models. These are limits of nonnegative expectations, without taking
an unsigned difference of realizations. -/
theorem reflected_two_region_inverse_limit
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (Q : Measure A) (P : Measure Ω) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (I₀ I₁ : ℕ → A × Ω → ℝ≥0∞) (L₀ L₁ G : A × Ω → ℝ≥0∞)
    (hI₀ : ∀ n, Measurable (I₀ n)) (hI₁ : ∀ n, Measurable (I₁ n)) (hG : Measurable G)
    (hl₀ : ∀ p, Tendsto (I₀ · p) atTop (𝓝 (L₀ p)))
    (hl₁ : ∀ p, Tendsto (I₁ · p) atTop (𝓝 (L₁ p)))
    (hguard : ∀ n p, G p ≤ I₁ n p) (q : ℝ) (hq : 0 ≤ q)
    (hfinite : (∫⁻ a, ∫⁻ ω, G (a, ω)^(-q) ∂P ∂Q) ≠ ⊤)
    (m : ℝ≥0∞) (hm : m ≠ ⊤)
    (hcmp : ∀ n,
      (∫⁻ p, (I₀ n p+I₁ n p)^(-q) ∂Q.prod P) ≤
        m*(∫⁻ p : A × (Ω × Ω), (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q)
          ∂Q.prod (P.prod P)) ∧
      (∫⁻ p : A × (Ω × Ω), (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q)
          ∂Q.prod (P.prod P)) ≤ m*(∫⁻ p, (I₀ n p+I₁ n p)^(-q) ∂Q.prod P)) :
    (∫⁻ p, (L₀ p+L₁ p)^(-q) ∂Q.prod P) ≤
      m*(∫⁻ p : A × (Ω × Ω), (L₀ (p.1, p.2.1)+L₁ (p.1, p.2.2))^(-q)
        ∂Q.prod (P.prod P)) ∧
    (∫⁻ p : A × (Ω × Ω), (L₀ (p.1, p.2.1)+L₁ (p.1, p.2.2))^(-q)
        ∂Q.prod (P.prod P)) ≤ m*(∫⁻ p, (L₀ p+L₁ p)^(-q) ∂Q.prod P) := by
  have hfin₀ : (∫⁻ p, G p^(-q) ∂Q.prod P) ≠ ⊤ := by
    rwa [lintegral_prod _ (hG.pow_const (-q)).aemeasurable]
  have hproj₀ : Measurable (fun p : A × (Ω × Ω) => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hproj₁ : Measurable (fun p : A × (Ω × Ω) => (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hfin₁ : (∫⁻ p : A × (Ω × Ω), G (p.1, p.2.2)^(-q) ∂Q.prod (P.prod P)) ≠ ⊤ := by
    rw [lintegral_prod (fun p : A × (Ω × Ω) => G (p.1, p.2.2)^(-q))
      ((hG.comp hproj₁).pow_const (-q)).aemeasurable]
    have he (a : A) : (∫⁻ p : Ω × Ω, G (a, p.2)^(-q) ∂P.prod P) =
        ∫⁻ ω, G (a, ω)^(-q) ∂P := by
      rw [lintegral_prod (fun p : Ω × Ω => G (a, p.2)^(-q))
        ((hG.comp (measurable_const.prodMk measurable_snd)).pow_const (-q)).aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
    simp_rw [he]
    exact hfinite
  have ht₀ := reflected_guarded_inverse_expectation_limit (Q.prod P)
    (fun n p => I₀ n p+I₁ n p) (fun p => L₀ p+L₁ p) G q hq
    (fun n => (hI₀ n).add (hI₁ n))
    (fun p => (hl₀ p).add (hl₁ p))
    (fun n p => (hguard n p).trans (le_add_left le_rfl)) hfin₀
  have ht₁ := reflected_guarded_inverse_expectation_limit (Q.prod (P.prod P))
    (fun n p => I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))
    (fun p => L₀ (p.1, p.2.1)+L₁ (p.1, p.2.2))
    (fun p => G (p.1, p.2.2)) q hq
    (fun n => ((hI₀ n).comp hproj₀).add ((hI₁ n).comp hproj₁))
    (fun p => (hl₀ (p.1, p.2.1)).add (hl₁ _))
    (fun n p => (hguard n _).trans (le_add_left le_rfl)) hfin₁
  exact ⟨le_of_tendsto_of_tendsto ht₀ ((ENNReal.continuous_const_mul hm).tendsto _ |>.comp ht₁)
      (Eventually.of_forall fun n => (hcmp n).1),
    le_of_tendsto_of_tendsto ht₁ ((ENNReal.continuous_const_mul hm).tendsto _ |>.comp ht₀)
      (Eventually.of_forall fun n => (hcmp n).2)⟩

/-! The spatial exhaustion applies samplewise to the true random radial weights. -/

/-- A compact test supported in a measurable region has the same weighted mass on that
region and on the whole plane, for arbitrary nonnegative weights. -/
theorem reflected_supported_test_lintegral (μ : Measure ℂ) (U : Set ℂ) (hU : MeasurableSet U)
    (f : BoundedContinuousFunction ℂ ℝ) (hfU : tsupport f ⊆ U)
    (w : ℂ → ℝ≥0∞) :
    (∫⁻ x in U, ENNReal.ofReal (f x)*w x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x)*w x ∂μ := by
  rw [← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · simp [image_eq_zero_of_notMem_tsupport (fun hs => hx (hfU hs)), ENNReal.ofReal_zero, zero_mul]

/-- The constructed unweighted spatial convergence transfers to each actual radial path
and lateral sample by changing the measure. No finiteness assumption on the full mass is needed. -/
theorem reflected_global_spatial_mass_limit (γ : ℝ) (a : TwoSidedPath) (μ : Measure ℂ)
    (U : Set ℂ) (hU : MeasurableSet U) (w : ℂ → ℝ) (hw : Measurable w)
    (g : ℕ → BoundedContinuousFunction ℂ ℝ) (hgU : ∀ n, tsupport (g n) ⊆ U)
    (hlim : ∀ ν : Measure ℂ, Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂ν) atTop
      (𝓝 (∫⁻ x in U, ENNReal.ofReal (w x) ∂ν))) :
    Tendsto (fun n => ∫⁻ x in U, ENNReal.ofReal (g n x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ) atTop
      (𝓝 (∫⁻ x in U, ENNReal.ofReal (w x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ)) := by
  let W : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)
  have hW : Measurable W := ((reflected_global_reinsertionWeight_measurable γ).comp
    (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have he (f : ℂ → ℝ≥0∞) (hf : Measurable f) : (∫⁻ x in U, f x*W x ∂μ) =
      ∫⁻ x in U, f x ∂μ.withDensity W := by
    rw [restrict_withDensity hU]
    have ht := lintegral_withDensity_eq_lintegral_mul (μ.restrict U) hW hf
    simp only [Pi.mul_apply, mul_comm] at ht
    exact ht.symm
  have hn (n : ℕ) : (∫⁻ x, ENNReal.ofReal (g n x) ∂μ.withDensity W) =
      ∫⁻ x in U, ENNReal.ofReal (g n x)*W x ∂μ := by
    rw [he _ (g n).continuous.measurable.ennreal_ofReal]
    simpa only [mul_one] using (reflected_supported_test_lintegral
      _ U hU _ (hgU n) (fun _ => 1)).symm
  simpa [hn, ← he _ hw.ennreal_ofReal] using hlim (μ.withDensity W)

/-! Both compact comparison directions for literal extended-real global masses. -/

theorem reflected_global_compact_mass_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ γ : ℝ) (hρ : 0 < ρ) (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
      (originLateralCircleRegularization Xc ρ) γ (fun ω => (N ω).restrict (originLateralChart ρ)))
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ)
    (hfin : ∀ ω, N ω K < ⊤) (A : Set ℂ) (hA : MeasurableSet A)
    (R r η : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ 1/2) (hr : 0 < r) (hη : 0 < η)
    (hinner : ∀ x ∈ K, x ∈ A → ‖x‖ ≤ R*r)
    (houter : ∀ x ∈ K, x ∉ A → r ≤ ‖x‖)
    (f₀ f₁ : BoundedContinuousFunction ℂ ℝ) (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₁ : ∀ x, 0 ≤ f₁ x)
    (hf₀K : tsupport f₀ ⊆ K) (hf₁K : tsupport f₁ ⊆ K)
    (hf₀A : tsupport f₀ ⊆ A) (hf₁A : tsupport f₁ ⊆ Aᶜ)
    (q : ℝ) (hq : 0 < q) (a : TwoSidedPath) :
    let J := fun f ω =>
      ∫⁻ x in K, ENNReal.ofReal (f x)*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
    let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
    (∫⁻ ω, (J f₀ ω+J f₁ ω)^(-q) ∂P) ≤
      m*(∫⁻ ω : Ω × Ω, (J f₀ ω.1+J f₁ ω.2)^(-q) ∂P.prod P) ∧
    (∫⁻ ω : Ω × Ω, (J f₀ ω.1+J f₁ ω.2)^(-q) ∂P.prod P) ≤
      m*(∫⁻ ω, (J f₀ ω+J f₁ ω)^(-q) ∂P) := by
  /- Both limiting compact comparisons apply to the global carrier, with the unclamped
radial path weights and the exact common-Gaussian factor. -/
  have reflected_global_compact_chaos_comparison :
      let W := reflected_global_reinsertionWeight γ
        let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
        ∀ a : TwoSidedPath,
          (∫⁻ ω, ENNReal.ofReal (∫ x, (f₀ x+f₁ x)*W a x ∂N ω)^(-q) ∂P) ≤
            m*(∫⁻ ω : Ω × Ω, ENNReal.ofReal
              ((∫ x, f₀ x*W a x ∂N ω.1)+(∫ x, f₁ x*W a x ∂N ω.2))^(-q) ∂P.prod P) ∧
          (∫⁻ ω : Ω × Ω, ENNReal.ofReal
              ((∫ x, f₀ x*W a x ∂N ω.1)+(∫ x, f₁ x*W a x ∂N ω.2))^(-q) ∂P.prod P) ≤
            m*(∫⁻ ω, ENNReal.ofReal (∫ x, (f₀ x+f₁ x)*W a x ∂N ω)^(-q) ∂P) := by
    have hfc₀ : HasCompactSupport f₀ :=
      hK.of_isClosed_subset (isClosed_tsupport _) hf₀K
    have hfc₁ : HasCompactSupport f₁ :=
      hK.of_isClosed_subset (isClosed_tsupport _) hf₁K
    dsimp only
    intro a
    have hb := reflected_lateral_compact_chaos_comparison P X Xc hX hc hm ρ hρ γ
      (fun ω => (N ω).restrict (originLateralChart ρ)) hN K hK hKU A hA
      R r η hR0 hR hr hη hinner houter
      (originRadialWeightedTest ρ γ hρ a f₀ hfc₀)
      (originRadialWeightedTest ρ γ hρ a f₁ hfc₁)
      (fun x => mul_nonneg (hf₀ x) (Real.exp_pos _).le)
      (fun x => mul_nonneg (hf₁ x) (Real.exp_pos _).le)
      ((tsupport_originRadialWeightedTest_subset ρ γ hρ a f₀ hfc₀).trans hf₀K)
      ((tsupport_originRadialWeightedTest_subset ρ γ hρ a f₁ hfc₁).trans hf₁K)
      ((tsupport_originRadialWeightedTest_subset ρ γ hρ a f₀ hfc₀).trans hf₀A)
      ((tsupport_originRadialWeightedTest_subset ρ γ hρ a f₁ hfc₁).trans hf₁A) q hq
    simp only [originRadialWeightedTest_apply, BoundedContinuousFunction.add_apply, ← add_mul] at hb
    have hfU : tsupport (f₀+f₁ : ℂ → ℝ) ⊆ originLateralChart ρ :=
      (tsupport_add (f := f₀) (g := f₁)).trans
        ((union_subset hf₀K hf₁K).trans hKU)
    have hsum (μ : Measure ℂ) :
        (∫ x, (f₀ x+f₁ x)*originRadialReinsertionWeight ρ γ a x
          ∂μ.restrict (originLateralChart ρ)) =
          ∫ x, (f₀ x+f₁ x)*reflected_global_reinsertionWeight γ a x ∂μ := by
      simpa only [BoundedContinuousFunction.add_apply] using
        reflected_global_radial_test_integral ρ γ hρ a (f₀+f₁) hfU μ
    simpa only [hsum,
      reflected_global_radial_test_integral ρ γ hρ a f₀ (hf₀K.trans hKU),
      reflected_global_radial_test_integral ρ γ hρ a f₁ (hf₁K.trans hKU),
      BoundedContinuousFunction.add_apply] using hb
  have hK0 : K ⊆ ({0})ᶜ := by
    intro x hx
    have hh : 2*ρ < ‖x‖ := hKU hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (by linarith))
    simpa using hx0
  have hsum (ω : Ω) :
      ENNReal.ofReal (∫ x, (f₀ x+f₁ x)*reflected_global_reinsertionWeight γ a x ∂N ω) =
      (∫⁻ x in K, ENNReal.ofReal (f₀ x)*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω) +
      (∫⁻ x in K, ENNReal.ofReal (f₁ x)*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω) := by
    have ht := reflected_global_compact_test_ofReal γ a _ K hK hK0 (hfin ω)
      (f₀+f₁) (fun x => add_nonneg (hf₀ x) (hf₁ x))
      ((tsupport_add f₀ f₁).trans (union_subset hf₀K hf₁K))
    simp only [BoundedContinuousFunction.add_apply] at ht
    rw [ht]
    simp_rw [ENNReal.ofReal_add (hf₀ _) (hf₁ _), add_mul]
    exact lintegral_add_left (f₀.continuous.measurable.ennreal_ofReal.mul ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal) _
  have hcopy (ω : Ω × Ω) :
      ENNReal.ofReal ((∫ x, f₀ x*reflected_global_reinsertionWeight γ a x ∂N ω.1)+
        (∫ x, f₁ x*reflected_global_reinsertionWeight γ a x ∂N ω.2)) =
      (∫⁻ x in K, ENNReal.ofReal (f₀ x)*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω.1)+
      (∫⁻ x in K, ENNReal.ofReal (f₁ x)*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω.2) := by
    rw [ENNReal.ofReal_add
      (integral_nonneg fun x => mul_nonneg (hf₀ x) (reflected_global_reinsertionWeight_nonneg γ a x))
      (integral_nonneg fun x => mul_nonneg (hf₁ x) (reflected_global_reinsertionWeight_nonneg γ a x)),
      reflected_global_compact_test_ofReal γ a _ K hK hK0 (hfin ω.1) f₀ hf₀ hf₀K,
      reflected_global_compact_test_ofReal γ a (N ω.2) K hK hK0 (hfin ω.2) f₁ hf₁ hf₁K]
  simpa only [hsum, hcopy] using reflected_global_compact_chaos_comparison a

/-! The compact conditional comparison extends to full separated spatial regions. -/

/-- Compare a common field on separated regions with two independent fields. The only input
specific to the insertion is a nonnegative weight continuous off the two roots, with a finite
inverse moment on the guard disk. This works for both the γ/2 and the dual kernel. -/
theorem full_spatial_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (γ : ℝ) {k : ℂ → ℝ} (hk : Measurable k) (hkn : ∀ x, 0 ≤ k x)
    (hkc : ContinuousOn k ({0, 1})ᶜ)
    (N : Ω → Measure ℂ) (hNm : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
      (fun ω => (N ω).restrict (originLateralChart ρ)))
    (Q : Measure TwoSidedPath) [IsProbabilityMeasure Q]
    (U₀ U₁ : Set ℂ) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hroot₀ : U₀ ⊆ ({0, 1})ᶜ) (hroot₁ : U₁ ⊆ ({0, 1})ᶜ)
    (A : Set ℂ) (hA : MeasurableSet A) (hU₀A : U₀ ⊆ A) (hU₁A : U₁ ⊆ Aᶜ)
    (R r η : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ 1/2) (hr : 0 < r) (hη : 0 < η)
    (hn₀ : ∀ x ∈ U₀, ‖x‖ ≤ R*r) (hn₁ : ∀ x ∈ U₁, r ≤ ‖x‖)
    (hD : Metric.closedBall 3 (1/8) ⊆ U₁) (q : ℝ) (hq : 0 < q)
    (hguard : (∫⁻ a, ∫⁻ ω, (∫⁻ x in Metric.closedBall 3 (1/8),
      ENNReal.ofReal (k x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω)^(-q) ∂P ∂Q) ≠ ⊤) :
    let J := fun U p => ∫⁻ x in U,
      ENNReal.ofReal (k x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
    let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
    (∫⁻ p, (J U₀ p+J U₁ p)^(-q) ∂Q.prod P) ≤
      m*(∫⁻ p : TwoSidedPath × (Ω × Ω),
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ∧
    (∫⁻ p : TwoSidedPath × (Ω × Ω),
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ≤
      m*(∫⁻ p, (J U₀ p+J U₁ p)^(-q) ∂Q.prod P) := by
  let _ : IsProbabilityMeasure P := hX.1
  let D := Metric.closedBall (3 : ℂ) (1/8)
  obtain ⟨g₀, _, hgc₀, hgU₀, hgn₀, hlim₀⟩ := reflected_open_weighted_mass_approximation
    U₀ hU₀ ∅ isCompact_empty (empty_subset _) k
    (hkc.mono hroot₀) hk hkn
  obtain ⟨g₁, hgD, hgc₁, hgU₁, hgn₁, hlim₁⟩ := reflected_open_weighted_mass_approximation
    U₁ hU₁ D (isCompact_closedBall _ _) hD k
    (hkc.mono hroot₁) hk hkn
  let W : TwoSidedPath × ℂ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 p.2)
  have hW : Measurable W := (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal
  have hU₀0 : U₀ ⊆ ({0})ᶜ := fun x hx => by
    have hh := hroot₀ hx
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (show x ≠ 0 from fun he => hh (by simp [he]))
  have hU₁0 : U₁ ⊆ ({0} : Set ℂ)ᶜ := fun x hx => by
    have hh := hroot₁ hx
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (show x ≠ 0 from fun he => hh (by simp [he]))
  let I₀ : ℕ → TwoSidedPath × Ω → ℝ≥0∞ := fun n p =>
    ∫⁻ x in U₀, ENNReal.ofReal (g₀ n x)*W (p.1, x) ∂N p.2
  let I₁ : ℕ → TwoSidedPath × Ω → ℝ≥0∞ := fun n p =>
    ∫⁻ x in U₁, ENNReal.ofReal (g₁ n x)*W (p.1, x) ∂N p.2
  let L₀ : TwoSidedPath × Ω → ℝ≥0∞ := fun p => ∫⁻ x in U₀,
    ENNReal.ofReal (k x)*W (p.1, x) ∂N p.2
  let L₁ : TwoSidedPath × Ω → ℝ≥0∞ := fun p => ∫⁻ x in U₁,
    ENNReal.ofReal (k x)*W (p.1, x) ∂N p.2
  let G : TwoSidedPath × Ω → ℝ≥0∞ := fun p => ∫⁻ x in D,
    ENNReal.ofReal (k x)*W (p.1, x) ∂N p.2
  have hi₀ (n : ℕ) : Measurable (I₀ n) := reflected_chart_parameter_mass_measurable
    U₀ hU₀ N hNm (fun ω K hK hKU => hfin ω K hK (hKU.trans hU₀0)) _
    (((g₀ n).continuous.measurable.ennreal_ofReal.comp measurable_snd).mul hW)
  have hi₁ (n : ℕ) : Measurable (I₁ n) := reflected_chart_parameter_mass_measurable
    U₁ hU₁ N hNm (fun ω K hK hKU => hfin ω K hK (hKU.trans hU₁0)) _
    (((g₁ n).continuous.measurable.ennreal_ofReal.comp measurable_snd).mul hW)
  have hG : Measurable G := by
    have ht := reflected_chart_parameter_mass_measurable U₁ hU₁ N hNm
      (fun ω K hK hKU => hfin ω K hK (hKU.trans hU₁0))
      (fun p => D.indicator (fun x => ENNReal.ofReal (k x)*W (p.1, x)) p.2)
      (((hk.ennreal_ofReal.comp measurable_snd).mul hW).indicator
        (measurableSet_closedBall.preimage measurable_snd))
    have he (a : TwoSidedPath) (μ : Measure ℂ) :
        (∫⁻ x in U₁, D.indicator (fun x => ENNReal.ofReal (k x)*W (a, x)) x ∂μ) =
        ∫⁻ x in D, ENNReal.ofReal (k x)*W (a, x) ∂μ := by
      rw [setLIntegral_indicator measurableSet_closedBall, inter_eq_left.mpr hD]
    simpa only [he] using ht
  have hl₀ (p : TwoSidedPath × Ω) : Tendsto (fun n => I₀ n p) atTop (𝓝 (L₀ p)) :=
    reflected_global_spatial_mass_limit γ _ _ U₀ hU₀.measurableSet k hk g₀ hgU₀ hlim₀
  have hl₁ (p : TwoSidedPath × Ω) : Tendsto (I₁ · p) atTop (𝓝 (L₁ p)) :=
    reflected_global_spatial_mass_limit γ _ (N p.2) U₁ hU₁.measurableSet k hk g₁ hgU₁ hlim₁
  have hgl (n : ℕ) (p : TwoSidedPath × Ω) : G p ≤ I₁ n p := by
    have he : (∫⁻ x in D, ENNReal.ofReal (k x)*W (p.1, x) ∂N p.2) =
        ∫⁻ x in D, ENNReal.ofReal (g₁ n x)*W (p.1, x) ∂N p.2 := by
      apply setLIntegral_congr_fun measurableSet_closedBall
      intro x hx
      simp [hgD n hx]
    simp [I₁, G, he]
    exact lintegral_mono_set hD
  let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
  have hcmp (n : ℕ) :
      (∫⁻ p, (I₀ n p+I₁ n p)^(-q) ∂Q.prod P) ≤
        m*(∫⁻ p : TwoSidedPath × (Ω × Ω),
          (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ∧
      (∫⁻ p : TwoSidedPath × (Ω × Ω),
          (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ≤
        m*(∫⁻ p, (I₀ n p+I₁ n p)^(-q) ∂Q.prod P) := by
    let K := tsupport (g₀ n) ∪ tsupport (g₁ n)
    have hK : IsCompact K := (hgc₀ n).union (hgc₁ n)
    have hg₀K : tsupport (g₀ n) ⊆ K := subset_union_left
    have hg₁K : tsupport (g₁ n) ⊆ K := subset_union_right
    have hK0 : K ⊆ ({0})ᶜ := union_subset
      ((hgU₀ n).trans hU₀0) ((hgU₁ n).trans hU₁0)
    have hmono : Monotone (fun j => originLateralChart (originLateralChartRadius j)) :=
      fun _ _ h => originLateralChart_antitone (originLateralChartRadius_antitone h)
    obtain ⟨j, hKj⟩ := hK.elim_directed_cover
      _
      (fun j => isOpen_originLateralChart _) (by rwa [originLateralChart_exhaustion]) hmono.directed_le
    have hnK₀ : ∀ x ∈ K, x ∈ A → ‖x‖ ≤ R*r := by
      intro x hx hxA
      rcases hx with hx | hx
      · exact hn₀ x (hgU₀ n hx)
      · exact False.elim (hU₁A (hgU₁ n hx) hxA)
    have hnK₁ : ∀ x ∈ K, x ∉ A → r ≤ ‖x‖ := by
      intro x hx hxA
      rcases hx with hx | hx
      · exact False.elim (hxA (hU₀A (hgU₀ n hx)))
      · exact hn₁ x (hgU₁ n hx)
    have hb (a : TwoSidedPath) := reflected_global_compact_mass_comparison
      P X Xc hX hc hm (originLateralChartRadius j) γ (originLateralChartRadius_pos j)
      N (hNa _ (originLateralChartRadius_pos j)) K hK hKj (fun ω => hfin ω K hK hK0)
      A hA R r η hR0 hR hr hη hnK₀ hnK₁ (g₀ n) (g₁ n) (hgn₀ n) (hgn₁ n)
      hg₀K hg₁K ((hgU₀ n).trans hU₀A) ((hgU₁ n).trans hU₁A) q hq a
    have he₀ (a : TwoSidedPath) (ω : Ω) :
        (∫⁻ x in K, ENNReal.ofReal (g₀ n x)*W (a, x) ∂N ω) = I₀ n (a, ω) := by
      exact (reflected_supported_test_lintegral _ K hK.measurableSet _ hg₀K _).trans
        (reflected_supported_test_lintegral _ U₀ hU₀.measurableSet _ (hgU₀ n) _).symm
    have he₁ (a : TwoSidedPath) (ω : Ω) :
        (∫⁻ x in K, ENNReal.ofReal (g₁ n x)*W (a, x) ∂N ω) = I₁ n (a, ω) := by
      exact (reflected_supported_test_lintegral _ K hK.measurableSet _ hg₁K _).trans
        (reflected_supported_test_lintegral _ U₁ hU₁.measurableSet _ (hgU₁ n) _).symm
    dsimp only at hb
    dsimp only [W] at he₀ he₁
    simp_rw [he₀, he₁] at hb
    have hO : Measurable (fun p => (I₀ n p+I₁ n p)^(-q)) := ((hi₀ n).add (hi₁ n)).pow_const _
    have hC : Measurable (fun p : TwoSidedPath × (Ω × Ω) =>
        (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q)) :=
      (((hi₀ n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
        ((hi₁ n).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).pow_const _
    rw [lintegral_prod _ hO.aemeasurable, lintegral_prod _ hC.aemeasurable]
    constructor
    · exact le_of_le_of_eq (lintegral_mono fun a => (hb a).1) (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    · exact le_of_le_of_eq (lintegral_mono fun a => (hb a).2) (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  exact reflected_two_region_inverse_limit Q P I₀ I₁ L₀ L₁ G hi₀ hi₁ hG hl₀ hl₁ hgl
    q hq.le hguard m ENNReal.ofReal_ne_top hcmp

/-! Literal separated inner and outer regions for conditional lateral comparison. -/

/-- The inner region excludes the radial singularity. -/
def reflected_innerRegion (s : ℝ) : Set ℂ := {x | 0 < ‖x‖ ∧ ‖x‖ < s}
/-- The exterior excludes the fixed insertion roots. -/
def reflected_outerRegion (r : ℝ) : Set ℂ := {x | r < ‖x‖} ∩ ({0, 1} : Set ℂ)ᶜ

/-- Every geometric hypothesis of the full comparison holds on these literal regions. -/
theorem reflected_separated_region_geometry (s r : ℝ) (_hs : 0 < s) (hr : 0 < r)
    (hr1 : r ≤ 1) (hsep : s/r ≤ 1/2) :
    IsOpen (reflected_innerRegion s) ∧ IsOpen (reflected_outerRegion r) ∧
    reflected_innerRegion s ⊆ ({0, 1})ᶜ ∧
    reflected_outerRegion r ⊆ ({0, 1})ᶜ ∧
    reflected_innerRegion s ⊆ Metric.ball 0 r ∧
    reflected_outerRegion r ⊆ (Metric.ball 0 r)ᶜ ∧
    (∀ x ∈ reflected_innerRegion s, ‖x‖ ≤ (s/r)*r) ∧
    (∀ x ∈ reflected_outerRegion r, r ≤ ‖x‖) ∧
    Metric.closedBall 3 (1/8) ⊆ reflected_outerRegion r := by
  have hsr : s ≤ r/2 := by
    have h := (div_le_iff₀ hr).mp hsep
    linarith only [h]
  have hs1 : s < 1 := by linarith
  refine ⟨?_, ?_, ?_, inter_subset_right, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isClosed_singleton.union isClosed_singleton).isOpen_compl
  · intro x hx
    have hx1 : x ≠ 1 := by
      intro hh
      have h := hx.2
      simp only [hh, norm_one] at h
      exact (not_lt_of_ge hs1.le) h
    simp [norm_pos_iff.mp hx.1, hx1]
  · intro x hx
    simpa using hx.2.trans_le (by linarith only [hsr, hr])
  · intro x hx hh
    have hn : ‖x‖ < r := by simpa using hh
    exact (not_lt_of_ge hx.1.le) hn
  · intro x hx
    rw [div_mul_cancel₀ s hr.ne']
    exact hx.2.le
  · exact fun x hx => hx.1.le
  · intro x hx
    have hd := hx
    simp [Metric.mem_closedBall, dist_eq_norm] at hd
    have hn := norm_sub_norm_le 3 x
    rw [norm_sub_rev] at hn
    conv at hn => lhs; lhs; norm_num
    have hxnorm : 1 < ‖x‖ := by linarith
    refine ⟨hr1.trans_lt hxnorm, ?_⟩
    have hx1 : x ≠ 1 := by intro hh; simp [hh] at hxnorm
    simp [norm_pos_iff.mp (zero_lt_one.trans hxnorm), hx1]

/-! Conditional lateral comparison on a fixed, globally admissible source carrier. -/

/-- The actual source comparison retains a specified carrier and its complete radial/mass
observable law. These properties are all supplied by `reflected_copied_radial_plane_observable`.
In particular the carrier can be chosen before the insertion point or separation radii. -/
theorem separated_moments_on_carrier
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (M : Ω → Measure ℂ)
    (N : Ω → Measure ℂ) (hN : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (hwhole : ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∀ G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞, Measurable G →
      (∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω) ∂P) =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in ({0})ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P)
    (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
      (fun ω => (N ω).restrict (originLateralChart ρ)))
    {K : ℂ → ℝ} (hK : Measurable K) (hkn : ∀ x, 0 ≤ K x) (hkc : ContinuousOn K ({0, 1})ᶜ)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) (hsep : s/r ≤ 1/2)
    (q : ℝ) (hq : 0 < q)
    (hguard : (∫⁻ ω, (∫⁻ x in Metric.closedBall 3 (1/8),
      ENNReal.ofReal (K x) ∂M ω)^(-q) ∂P) < ⊤) :
    let U₀ := reflected_innerRegion s
    let U₁ := reflected_outerRegion r
    let J := fun (U : Set ℂ) (p : TwoSidedPath × Ω) => ∫⁻ x in U,
        ENNReal.ofReal (K x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
    let original := ∫⁻ ω,
        ((∫⁻ x in U₀, ENNReal.ofReal (K x) ∂M ω)+
         (∫⁻ x in U₁, ENNReal.ofReal (K x) ∂M ω))^(-q) ∂P
    let copied := ∫⁻ p : TwoSidedPath × (Ω × Ω),
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂(P.map (originRadialPath Xc)).prod (P.prod P)
    let m := ENNReal.ofReal (Real.exp (γ^2*(3*(s/r))/2*(q^2+q)))
    original ≤ m*copied ∧ copied ≤ m*original := by
  let _ := hX.1
  let Ar := originRadialPath Xc
  let k (x : ℂ) := ENNReal.ofReal (K x)
  let W (p : TwoSidedPath × ℂ) := ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 p.2)
  have hk : Measurable k := hK.ennreal_ofReal
  -- Transfer the law on any region away from zero. Use this both for the guard and for the union.
  have transfer (E : Set ℂ) (hmE : MeasurableSet E) (hE : E ⊆ ({0})ᶜ) :
      (∫⁻ ω, (∫⁻ x in E, k x ∂M ω)^(-q) ∂P) =
      ∫⁻ a, ∫⁻ ω, (∫⁻ x in E, k x*W (a, x) ∂N ω)^(-q) ∂P ∂P.map Ar := by
    have h := (hwhole (E.indicator k) (hk.indicator hmE)
        (fun p => p.2^(-q)) (measurable_snd.pow_const (-q))).trans
      (reflected_global_mass_iterated P Ar (originRadialPath_aemeasurable P X Xc hc hcont)
        γ N hN hfin _ (hk.indicator hmE) (-q))
    have hind (a : TwoSidedPath) : (fun x => E.indicator k x*W (a, x)) =
        E.indicator (fun x => k x*W (a, x)) := by
      funext x
      by_cases hx : x ∈ E <;> simp [hx]
    dsimp only [W] at hind ⊢
    simpa only [hind, setLIntegral_indicator hmE, inter_eq_left.mpr hE] using h
  let U₀ := reflected_innerRegion s
  let U₁ := reflected_outerRegion r
  obtain ⟨ho₀, ho₁, hroot₀, hroot₁, hin, hout, hn₀, hn₁, hD⟩ :=
    reflected_separated_region_geometry s r hs hr hr1 hsep
  have hb := full_spatial_comparison P X Xc hX hc hm γ hK hkn hkc N hN hfin hNa
    (P.map Ar) U₀ U₁ ho₀ ho₁ hroot₀ hroot₁ (Metric.ball 0 r) Metric.isOpen_ball.measurableSet
    hin hout (s/r) r (s/r) (div_pos hs hr).le hsep hr (div_pos hs hr) hn₀ hn₁ hD q hq (by
      have ht := transfer (Metric.closedBall 3 (1/8)) measurableSet_closedBall (by
        rintro x hx hx0
        have : x = 0 := hx0
        subst x
        norm_num [Metric.mem_closedBall, dist_eq_norm] at hx)
      exact (ht.symm.trans_lt hguard).ne)
  have hu := transfer (U₀ ∪ U₁) (ho₀.measurableSet.union ho₁.measurableSet)
    (fun _ hx h => (union_subset hroot₀ hroot₁) hx (Or.inl (show _ = (0 : ℂ) from h)))
  have hd : Disjoint U₀ U₁ := disjoint_left.mpr fun _ h₀ h₁ => hout h₁ (hin h₀)
  simp only [lintegral_union (A := U₀) (B := U₁) ho₁.measurableSet hd] at hu
  have hp (U : Set ℂ) (ho : IsOpen U) (h0 : U ⊆ ({0})ᶜ) :
      Measurable (fun p : TwoSidedPath × Ω => ∫⁻ x in U, k x*W (p.1, x) ∂N p.2) :=
    reflected_chart_parameter_mass_measurable U ho N hN (fun ω _ hc h => hfin ω _ hc (h.trans h0))
      (fun p => k p.2*W p)
      ((hk.comp measurable_snd).mul (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
  have he : 2*(s/r)+s/r = 3*(s/r) := by ring
  have hm₀ := hp U₀ ho₀ (fun _ hx h => hroot₀ hx (Or.inl h))
  have hm₁ := hp U₁ ho₁ (fun _ hx h => hroot₁ hx (Or.inl h))
  have hprod := lintegral_prod _ (((hm₀.add hm₁).pow_const (-q)).aemeasurable)
    (μ := P.map Ar) (ν := P)
  dsimp only at hb ⊢
  dsimp only [k, W, Ar, Pi.add_apply] at hu hprod hb
  rw [he, hprod, ← hu] at hb
  exact hb

/-! The actual two-sided moment comparison gives a signed scalar error bound. -/

/-- Finite moments with two-sided multiplicative comparison differ by the comparison error.
Only the original moment needs a finiteness bound; the copied one inherits it. -/
theorem reflected_moment_comparison_error (a b : ℝ≥0∞) (m : ℝ) (hm : 1 ≤ m)
    (ha : a ≠ ⊤) (hab : a ≤ ENNReal.ofReal m*b) (hba : b ≤ ENNReal.ofReal m*a) :
    b ≠ ⊤ ∧ |a.toReal-b.toReal| ≤ (m-1)*m*a.toReal := by
  have hm0 := zero_le_one.trans hm
  have hb := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hba
  have hab' : a.toReal ≤ m*b.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) hab
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0] using h
  have hba' : b.toReal ≤ m*a.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0] using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hba
  have hbound := mul_le_mul_of_nonneg_left hba' (sub_nonneg.mpr hm)
  have hma := le_mul_of_one_le_left (ENNReal.toReal_nonneg (a := a)) hm
  refine ⟨hb, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith
  · trans (m-1)*a.toReal
    · linarith
    bound

/-! Signed decorrelation error for the literal separated source and copied masses. -/

/-- Inverse moment of the sum of the literal inner and exterior source masses. -/
def reflected_source_separatedMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (s r q : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ((∫⁻ x in reflected_innerRegion s,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)+
    (∫⁻ x in reflected_outerRegion r,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω))^(-q) ∂P

/-- The same moment with two independent lateral copies and one common radial path. -/
def reflected_copied_separatedMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (N : Ω → Measure ℂ)
    (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (s r q : ℝ) : ℝ≥0∞ :=
  let J := fun (U : Set ℂ) (p : TwoSidedPath × Ω) => ∫⁻ x in U,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
  ∫⁻ p : TwoSidedPath × (Ω × Ω),
    (J (reflected_innerRegion s) (p.1,p.2.1)+
     J (reflected_outerRegion r) (p.1,p.2.2))^(-q)
    ∂(P.map (originRadialPath Xc)).prod (P.prod P)

/-- A specified actual source carrier gives a uniform finite error bound. No copied moment
bound is assumed: the copied moment's finiteness follows from the source comparison. -/
theorem reflected_source_separated_moment_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (hwhole : ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∀ G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞, Measurable G →
      (∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω) ∂P) =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in ({0})ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P)
    (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
      (fun ω => (N ω).restrict (originLateralChart ρ)))
    (α₁ α₂ α₃ q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ s : ℝ),
      ‖z‖ ≤ 1 → ‖z‖ < ‖z‖^(1-ξ) →
      0 < ‖z‖^(1-ξ) → ‖z‖^(1-ξ) ≤ 1 →
      0 < s → s/‖z‖^(1-ξ) ≤ 1/2 →
      let original := reflected_source_separatedMoment P M γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) q
      let copied := reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) q
      let m := Real.exp (γ^2*(3*(s/‖z‖^(1-ξ)))/2*(q^2+q))
      original ≠ ⊤ ∧ copied ≠ ⊤ ∧
        |original.toReal-copied.toReal| ≤ (m-1)*m*C := by
  obtain ⟨C,hC,hCbound⟩ := reflected_outerMass_inverse_moment_uniform
    P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ q hq.le
  refine ⟨C,hC,?_⟩
  intro z ξ s hz hzsep hr hr1 hs hsep
  let r := ‖z‖^(1-ξ)
  have hb := separated_moments_on_carrier P X Xc hX hc hm hcont γ M N hN hfin hwhole hNa
    (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z) (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z)
    (reflected_spatial_kernel_continuousOn γ α₁ α₂ α₃ z) s r hs hr hr1 hsep q hq
    (reflected_spatial_guard_inverse_finite P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ q hq.le z hz)
  let original := reflected_source_separatedMoment P M γ α₁ α₂ α₃ z s r q
  let copied := reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z s r q
  let m := Real.exp (γ^2*(3*(s/r))/2*(q^2+q))
  have ho : original ≤ ENNReal.ofReal C := by
    refine le_trans ?_ (hCbound z ξ hz hr1)
    apply lintegral_mono_ae
    filter_upwards [reflected_source_outerMass_eq_comparison_region
      P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ ξ z hzsep] with ω hω
    exact hω ▸ ennreal_rpow_antitone_of_nonpos (le_add_left le_rfl) (neg_nonpos.mpr hq.le)
  have hoFin : original ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ho
  have hm1 : 1 ≤ m := Real.one_le_exp (by
    positivity)
  obtain ⟨hcFin,herr⟩ := reflected_moment_comparison_error original copied m hm1 hoFin hb.1 hb.2
  have hoReal : original.toReal ≤ C := by
    simpa [ENNReal.toReal_ofReal hC.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ho
  refine ⟨hoFin,hcFin,herr.trans ?_⟩
  gcongr

end DOZZ.Proofs

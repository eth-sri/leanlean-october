/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Fusion.InterpolatedInverseMoments
public import DOZZ.FourPoint.TaylorIntermediate

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Signed rooting of Coulomb inverse moments with an integrable spatial observable -/

/-- The uniform inverse moments `fusion_rootedMass_inverse_moment_uniform` supply the
absolute-integrability condition in complex rooting. All insertion points are in the unit chart. -/
theorem fusion_rooted_coulomb_complex_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (αinf s : ℝ) (hs : s < 0)
    (hmfin : ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf < ⊤)
    (f : ℂ → ℂ) (hf : Measurable f) (hfi : Integrable f gmcReferenceMeasure) :
    (∀ᵐ ω ∂P, Integrable f (M ω)) ∧
    Integrable (fun ω => (coulombMass γ (M ω) α z αinf ^ s).toReal *
      (∫ u, f u ∂M ω)) P ∧
    Integrable (fun u => f u *
      (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ u (M ω)) α z αinf ^ s ∂P).toReal)
      gmcReferenceMeasure ∧
    (∫ ω, (coulombMass γ (M ω) α z αinf ^ s).toReal * (∫ u, f u ∂M ω) ∂P) =
      ∫ u, f u *
        (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ u (M ω)) α z αinf ^ s ∂P).toReal
        ∂gmcReferenceMeasure := by
  let G := (coulombMass γ · α z αinf ^ s)
  have hG := (fusion_measurable_coulombMass γ α z αinf).pow_const s
  obtain ⟨C, hC, hbound⟩ := fusion_rootedMass_inverse_moment_uniform P X hX γ hγ hγ2 M hM
    α αinf s hs.le
  have hb : (∫⁻ u, ENNReal.ofReal ‖f u‖ *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) ∂gmcReferenceMeasure) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun u => mul_le_mul' le_rfl (hbound u z hz)) ?_
    refine lt_of_eq_of_lt (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hf.norm)) ?_
    exact ENNReal.mul_lt_top ((hasFiniteIntegral_iff_norm _).mp hfi.hasFiniteIntegral) hC
  have hfM := fusion_rooted_spatial_integrable P X hX γ hγ hγ2 M hM f hf G hG (by
    filter_upwards [hmfin] with ω hω
    intro he
    rcases ENNReal.rpow_eq_zero_iff.mp he with ⟨_, hp⟩ | ⟨ht, _⟩
    · exact (not_lt_of_ge hs.le) hp
    · exact hω.ne ht) hb
  exact ⟨hfM, fusion_rooted_complex_integral P X hX γ hγ hγ2 M hM f hf hfM G hG hb⟩

/-! # Rooting the local mixed second derivative contribution -/

/-- The literal local `r₂` spatial integral equals its rooted reference-measure integral. -/
theorem fusion_localR2_rooting {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (s : ℝ) (hs : s < 0)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    (∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal : ℂ) *
      (∫ x in Metric.ball (0 : ℂ) (1 / 2),
        (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω) ∂P) =
      ∫ x in Metric.ball 0 (1 / 2),
        gammaHalfKernel γ α₁ α₂ α₃ z x / (‖x - z‖ ^ 2 : ℝ) *
        ((∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
          ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal : ℂ) := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)
  have heq : (fun x : ℂ => (‖B.indicator
      (fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2) x‖ : ℂ)) =
      B.indicator f := by
    funext x
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, fusion_secondKernel_norm, f, Complex.ofReal_div]
    · simp [Set.indicator_of_notMem hx, norm_zero, Complex.ofReal_zero]
  have hfi := heq ▸ (fusion_localSecondKernel_integrable γ α₁ α₂ α₃ (by positivity) hβ (by have h := (lt_div_iff₀ hγ).mp hα₁; nlinarith) z hz).norm.ofReal
  have hz1 : z ≠ 1 := by
    intro he
    rw [he, norm_one] at hz4
    norm_num at hz4
  have hzinj : Function.Injective (![z, 0, 1]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hmfin := fusion_coulombMass_finite_ae P X hX γ hγ hγ2 M hM ![-γ / 2, α₁, α₂]
    ![z, 0, 1] hzinj α₃ (by
      intro j
      fin_cases j
      · change -γ / 2 < _
        unfold Q
        have : 0 < 2 / γ := by positivity
        linarith
      · change α₁ < _
        unfold Q
        linarith
      · exact hα₂) hα₃
  have h := (fusion_rooted_coulomb_complex_integral P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] ![z, 0, 1] (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      · simp) α₃ s hs hmfin (B.indicator f)
    (((Complex.measurable_ofReal.comp
      ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
        (measurable_const.prodMk measurable_id))).div (Complex.measurable_ofReal.comp ((measurable_id.sub_const z).norm.pow_const 2))).indicator Metric.isOpen_ball.measurableSet) hfi).2.2.2
  conv at h => rhs; rhs; equals B.indicator (fun x => f x *
    ((∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
      ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal : ℂ)) =>
    funext x
    by_cases hx : x ∈ B
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, zero_mul]
  rw [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] at h
  rw [gmcReferenceMeasure_restrict_unit_chart B Metric.isOpen_ball.measurableSet
    (fun x hx => by
      have hx' := hx
      simp [B, Metric.mem_ball, dist_zero_right] at hx'
      linarith)] at h
  simpa only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] using h

/-! # Rooting the local pure second derivative contribution -/

/-- The literal local `r₁` spatial integral equals its rooted reference-measure integral. -/
theorem fusion_localR1_rooting {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (s : ℝ) (hs : s < 0)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    (∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal *
      (∫ x in Metric.ball 0 (1 / 2),
        gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 ∂M ω) ∂P) =
      ∫ x in Metric.ball 0 (1 / 2),
        gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 *
        ((∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
          ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal : ℂ) := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let f := fun x => gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2
  have hz1 : z ≠ 1 := by
    intro he
    rw [he, norm_one] at hz4
    norm_num at hz4
  have hzinj : Function.Injective (![z, 0, 1]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hmfin := fusion_coulombMass_finite_ae P X hX γ hγ hγ2 M hM ![-γ / 2, α₁, α₂]
    ![z, 0, 1] hzinj α₃ (by
      intro j
      fin_cases j
      · change -γ / 2 < _
        unfold Q
        have : 0 < 2 / γ := by positivity
        linarith
      · change α₁ < _
        unfold Q
        linarith
      · exact hα₂) hα₃
  have h := (fusion_rooted_coulomb_complex_integral P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] ![z, 0, 1] (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      · simp) α₃ s hs hmfin (B.indicator f)
    (((Complex.measurable_ofReal.comp
      ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
        (measurable_const.prodMk measurable_id))).div ((measurable_id.sub_const z).pow_const 2)).indicator Metric.isOpen_ball.measurableSet) (fusion_localSecondKernel_integrable γ α₁ α₂ α₃ (by positivity) hβ (by have h := (lt_div_iff₀ hγ).mp hα₁; nlinarith) z hz)).2.2.2
  conv at h => rhs; rhs; equals B.indicator (fun x => f x *
    (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
      ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal) =>
    funext x
    by_cases hx : x ∈ B
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, zero_mul]
  rw [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] at h
  rw [gmcReferenceMeasure_restrict_unit_chart B Metric.isOpen_ball.measurableSet
    (fun x hx => by
      have hx' := hx
      simp [B, Metric.mem_ball, dist_zero_right] at hx'
      linarith)] at h
  simpa only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] using h

/-! # Dominated time integration of the scaled rooted spatial observable -/

/-- The time weight in the Taylor integral has its exact elementary value. -/
theorem fusion_time_weight_integral (e : ℝ) (he : -1 < e) :
    IntegrableOn (fun t : ℝ => (1 - t) * t ^ e) (Icc 0 1) volume ∧
      (∫ t in Icc 0 1, (1 - t) * t ^ e) = 1 / ((e + 1) * (e + 2)) := by
  obtain ⟨h1, hv1⟩ := time_rpow_integral e he
  obtain ⟨h2, hv2⟩ := time_rpow_integral (e + 1) (by linarith)
  have heq : (fun t : ℝ => t ^ e - t ^ (e + 1)) =ᵐ[volume.restrict (Icc 0 1)]
      (fun t => (1 - t) * t ^ e) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with t ht ht0
    rw [Real.rpow_add (lt_of_le_of_ne ht.1 (Ne.symm ht0)), Real.rpow_one]
    ring
  refine ⟨(h1.sub h2).congr heq, ?_⟩
  rw [← integral_congr_ae heq, integral_sub h1 h2, hv1, hv2]
  grind

/-- The spatial domination is uniform in time, leaving the integrable weight `t^e`. -/
theorem fusionScaledTimeIntegral_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (s : ℝ) (hs : s < 0)
    (K : ℂ → ℂ) (hKm : Measurable K) (hK : Integrable K volume)
    (e : ℝ) (he : -1 < e) :
    Tendsto (fun z : ℂ => ∫ t in Icc (0 : ℝ) 1, ((1 - t) * t ^ e : ℝ) *
      (∫ y : ℂ, K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y ((t : ℂ) * z) : ℂ)))
      (nhds 0) (nhds ((1 / ((e + 1) * (e + 2)) : ℝ) *
        ((∫ y : ℂ, K y) *
          (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal))) := by
  obtain ⟨B, hB, hb⟩ := fusionScaledFactor_uniform_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs.le
  let D := (∫ y : ℂ, ‖K y‖) * B
  have hspacebound : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖∫ y : ℂ, K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y w : ℂ)‖ ≤ D := by
    intro w hw
    refine le_of_le_of_eq (norm_integral_le_of_norm_le (hK.norm.mul_const B)
      (ae_of_all _ fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        bound)) ?_
    exact integral_mul_const _ _
  have hdom : ∀ᶠ z : ℂ in nhds 0, ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1),
      ‖((1 - t) * t ^ e : ℝ) *
        (∫ y : ℂ, K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y ((t : ℂ) * z) : ℂ))‖ ≤ t ^ e * D := by
    have hz : ∀ᶠ z : ℂ in nhds 0, ‖z‖ ≤ 1 :=
      ((continuous_norm.tendsto 0).eventually_lt_const (by simp)).mono fun _ h => h.le
    filter_upwards [hz] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (Real.rpow_nonneg ht.1 _))]
    exact mul_le_mul (mul_le_of_le_one_left (Real.rpow_nonneg ht.1 _) (by linarith only [ht.1])) (hspacebound _ (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      refine le_trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) ?_
      simpa using hz)) (norm_nonneg _) (Real.rpow_nonneg ht.1 _)
  have hlim : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), Tendsto
      (fun z : ℂ => ((1 - t) * t ^ e : ℝ) *
        (∫ y : ℂ, K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y ((t : ℂ) * z) : ℂ)))
      (nhds 0) (nhds (((1 - t) * t ^ e : ℝ) *
        ((∫ y : ℂ, K y) *
          (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal))) := by
    /- An arbitrary integrable planar kernel can be multiplied by the uniformly bounded rooted
factor. This includes its signed real and complex components. -/
    have fusionScaledIntegral_tendsto :
        Tendsto (fun z : ℂ => ∫ y : ℂ, K y *
          (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) (nhds 0)
          (nhds ((∫ y : ℂ, K y) *
            (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal)) := by
      obtain ⟨B, hB, hbound⟩ := fusionScaledFactor_uniform_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs.le
      have hF : ∀ᶠ z : ℂ in nhds 0, AEStronglyMeasurable
          (fun y => K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) volume := by
        apply Eventually.of_forall
        intro z
        exact hK.aestronglyMeasurable.mul
          (Complex.measurable_ofReal.comp ((fusionScaledFactor_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      have hlim : ∀ᵐ y : ℂ ∂volume, Tendsto
          (fun z : ℂ => K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) (nhds 0)
          (nhds (K y * ((∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal : ℂ))) := by
        filter_upwards [Measure.ae_ne volume 0] with y hy
        have hf := fusionScaledFactor_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃
          hα hα₁ hα₂ hα₃ y hy s hs
        have he : (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P) =
            ∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P := by
          simp [fusionPairMass, fusionPairKernel, mul_zero]
        rw [he] at hf
        exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hf)
      simpa [integral_mul_const] using tendsto_integral_filter_of_dominated_convergence _
        hF (by
          have hz : ∀ᶠ z : ℂ in nhds 0, ‖z‖ ≤ 1 := ((continuous_norm.tendsto 0).eventually_lt_const (by simp)).mono fun z h => h.le
          filter_upwards [hz] with z hz
          exact ae_of_all _ fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            bound) (hK.norm.mul_const B) hlim
    apply ae_of_all
    intro t
    exact tendsto_const_nhds.mul ((fusionScaledIntegral_tendsto).comp (by
      have hc : Continuous ((t : ℂ) * ·) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hc.tendsto 0))
  have h := tendsto_integral_filter_of_dominated_convergence _
    (by
      /- Joint measurability makes the spatial integral a measurable function of the moving point. -/
      have fusionScaledIntegral_measurable :
          Measurable (fun z : ℂ => ∫ y : ℂ, K y *
            (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) := by
        exact ((hKm.comp measurable_fst).mul (Complex.measurable_ofReal.comp (fusionScaledFactor_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s))).stronglyMeasurable.integral_prod_left'.measurable
      apply Eventually.of_forall
      intro z
      exact ((Complex.measurable_ofReal.comp ((measurable_const.sub measurable_id).mul (measurable_id.pow_const e))).mul
        ((fusionScaledIntegral_measurable).comp (Complex.measurable_ofReal.mul_const z))).aestronglyMeasurable) hdom ((time_rpow_integral e he).1.mul_const D) hlim
  simpa only [integral_mul_const, integral_complex_ofReal, (fusion_time_weight_integral e he).2] using h

/-! # Exact scaling of the local pure derivative kernel -/

/-- The pure derivative contributes the phase `z⁻²` in addition to its real scaling degree. -/
theorem fusion_localR1_kernel_scaled (γ α₁ α₂ α₃ : ℝ) (y z : ℂ)
    (hz : z ≠ 0) (hlocal : ‖y * z‖ < 1 / 2) :
    gammaHalfKernel γ α₁ α₂ α₃ z (y * z) / (y * z - z) ^ 2 =
      (‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2 *
        planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
          (‖y * z - 1‖ ^ (-γ * α₂) : ℝ) := by
  /- The local real kernel has scaling degree `γ²/2 - γ*α₁`. -/
  conv_lhs => lhs; rhs; equals ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) *
    (‖y - 1‖ ^ (γ ^ 2 / 2) / ‖y‖ ^ (γ * α₁)) *
      ‖y * z - 1‖ ^ (-γ * α₂) =>
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hn : normPlus (y * z) = 1 := max_eq_left (by linarith)
    have h1 : 0 < ‖y * z - 1‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (y * z)
      rw [norm_one, norm_sub_rev] at h
      linarith
    have hsub : y * z - z = (y - 1) * z := by ring
    unfold gammaHalfKernel
    rw [hn, Real.one_rpow, mul_one, hsub, norm_mul, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.rpow_sub hr, neg_mul γ α₂, Real.rpow_neg h1.le]
    ring
  unfold planarWirtingerKernel
  rw [show y * z - z = (y - 1) * z by ring]
  conv_rhs => lhs; rhs; rhs; lhs; equals (y - 1) ^ 2 => ring
  push_cast
  grind

/-! # The literal signed KRV mass difference kernel -/

def fusionDifferenceKernel (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) : ℝ :=
  gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x
/-- The difference kernel is jointly measurable. -/
theorem fusionDifferenceKernel_measurable (γ α₁ α₂ α₃ : ℝ) :
    Measurable (fun q : ℂ × ℂ => fusionDifferenceKernel γ α₁ α₂ α₃ q.1 q.2) :=
  (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).sub
    ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp (measurable_const.prodMk measurable_snd))
/-- In the local chart the difference has exactly the first-subtracted planar kernel. -/
theorem fusion_difference_kernel_local (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hx : ‖x‖ < 1 / 2) :
    fusionDifferenceKernel γ α₁ α₂ α₃ z x =
      planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) z x * ‖x - 1‖ ^ (-γ * α₂) := by
  have hn : normPlus x = 1 := max_eq_left (by linarith)
  have h1 : 0 < ‖x - 1‖ := by
    have h := norm_sub_norm_le 1 x
    rw [norm_one, norm_sub_rev] at h
    linarith
  unfold fusionDifferenceKernel gammaHalfKernel planarDifferenceKernel
  rw [hn, Real.one_rpow, mul_one, mul_one, sub_zero, neg_mul γ α₂, Real.rpow_neg h1.le]
  ring
/-- The local signed difference is absolutely integrable against the reference measure. -/
theorem fusion_difference_local_integrable (γ α₁ α₂ α₃ : ℝ)
    (hk : 0 < γ ^ 2 / 2) (hβ : γ ^ 2 / 2 + 1 < γ * α₁) (hβ2 : γ * α₁ < 2)
    (z : ℂ) (_hz : z ≠ 0) :
    Integrable ((Metric.ball (0 : ℂ) (1 / 2)).indicator
      (fusionDifferenceKernel γ α₁ α₂ α₃ z)) gmcReferenceMeasure := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  have hf : Measurable (fusionDifferenceKernel γ α₁ α₂ α₃ z) := by
    have hp : Measurable (fun x : ℂ => (z, x)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp hp
  have hdom := (planar_difference_integral (γ ^ 2 / 2) (γ * α₁) hk hβ hβ2 z).1.norm.const_mul ((2 : ℝ) ^ |γ * α₂|)
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
  unfold MeasureTheory.IntegrableOn
  rw [gmcReferenceMeasure_restrict_unit_chart B Metric.isOpen_ball.measurableSet
    (fun x hx => by
      have hx' := hx
      simp [B, Metric.mem_ball, dist_zero_right] at hx'
      linarith)]
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp
  apply hdom.mono' (hf.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, fusion_difference_kernel_local γ α₁ α₂ α₃ z x
        (by simpa [B, Metric.mem_ball, dist_zero_right] using hx), norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have h := fusion_oneRoot_factor_bound x (by
        have hx' : ‖x‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
        exact hx'.le) (γ * α₂)
      rw [← Real.rpow_neg (norm_nonneg _), ← neg_mul] at h
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_comm _ _)
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity

/-! # Finite masses as signed real spatial integrals -/

/-- Finite Coulomb masses give integrability and the real integral of the displayed kernel. -/
theorem fusion_gammaHalfKernel_integral (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (μ : Measure ℂ)
    (hz : μ {z} = 0) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hf : coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ ⊤) :
    Integrable (gammaHalfKernel γ α₁ α₂ α₃ z) μ ∧
      (∫ x, gammaHalfKernel γ α₁ α₂ α₃ z x ∂μ) =
        (coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).toReal := by
  have hm : Measurable (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)) := by
    exact ENNReal.measurable_ofReal.comp
      ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp (f := fun x => (z, x)) (measurable_const.prodMk measurable_id))
  rw [fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z μ hz h0 h1] at hf ⊢
  have he : (fun x => (ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)).toReal) =
      gammaHalfKernel γ α₁ α₂ α₃ z := by
    funext x
    exact ENNReal.toReal_ofReal (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x)
  constructor
  · simpa [he] using integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  · simpa only [he] using integral_toReal hm.aemeasurable
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)
/-- The signed kernel difference integrates to the difference of the two finite masses. -/
theorem fusion_difference_mass_integral (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (μ : Measure ℂ)
    (hz : μ {z} = 0) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hfz : coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ ⊤)
    (hf0 : coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ≠ ⊤) :
    Integrable (fusionDifferenceKernel γ α₁ α₂ α₃ z) μ ∧
      (∫ x, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂μ) =
        (coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).toReal -
        (coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃).toReal := by
  obtain ⟨hiz, hez⟩ := fusion_gammaHalfKernel_integral γ α₁ α₂ α₃ z μ hz h0 h1 hfz
  obtain ⟨hi0, he0⟩ := fusion_gammaHalfKernel_integral γ α₁ α₂ α₃ 0 μ h0 h0 h1 hf0
  exact ⟨hiz.sub hi0, by simp [fusionDifferenceKernel, integral_sub hiz hi0, hez, he0]⟩

/-! # The exact rescaled rooted local spatial integral -/

/-- Change variables in the rooted local integral, retaining the full signed complex kernel. -/
theorem fusion_localR2_reference_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (z : ℂ) (hz : z ≠ 0) :
    (∫ x in Metric.ball 0 (1 / 2),
      gammaHalfKernel γ α₁ α₂ α₃ z x / (‖x - z‖ ^ 2 : ℝ) *
      ((∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
        ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal : ℂ)) =
      (‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *
        (∫ y : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ) *
          (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := B.indicator (fun x : ℂ =>
    (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) *
      ((∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
        ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal : ℂ))
  have hscale := fusion_integral_mul_complex F z hz
  conv at hscale => rhs; rhs; equals ((‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) / ‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) *
    (∫ y : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ) *
      (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) =>
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume 1] with y hy0 hy1
    by_cases hyz : ‖y * z‖ < 1 / 2
    · have fusion_localR2_kernel_scaled :
          (gammaHalfKernel γ α₁ α₂ α₃ z (y * z) : ℂ) / (‖y * z - z‖ ^ 2 : ℝ) =
            ((‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) / ‖z‖ ^ 2 : ℝ) : ℂ) *
              planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
                (‖y * z - 1‖ ^ (-γ * α₂) : ℝ) := by
        have h := congrArg norm (fusion_localR1_kernel_scaled γ α₁ α₂ α₃ y z hz hyz)
        rw [fusion_secondKernel_norm, norm_mul, norm_mul, norm_div,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), norm_pow,
          norm_planarWirtingerKernel_eq _ _ _ _ hy0 hy1,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h
        simpa [Complex.ofReal_div, Complex.ofReal_mul, planarMixedKernel] using congrArg Complex.ofReal h
      have hyB : y * z ∈ B := by simpa [B, Metric.mem_ball, dist_zero_right] using hyz
      simp only [F, Set.indicator_of_mem hyB,
        fusion_localR2_kernel_scaled]
      have he : (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ (y * z) (M ω))
          ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P) =
          ∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y z (M ω) ^ s ∂P := by
        apply lintegral_congr_ae
        filter_upwards [fusionPairMass_eq_rooted_ae true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y z]
          with ω hω
        simp [hω, fusionInsertion]
      simp only [he, fusionScaledFactor, ite_eq_left hyz, Complex.ofReal_mul]
      ring
    · have hyB : y * z ∉ B := by simpa [B, Metric.mem_ball, dist_zero_right] using hyz
      simp only [F, Set.indicator_of_notMem hyB, fusionScaledFactor, ite_eq_right hyz,
        Complex.ofReal_zero, mul_zero]
  refine Eq.trans (integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)).symm ?_
  refine Eq.trans hscale ?_
  rw [← mul_assoc, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (pow_ne_zero 2 (norm_pos_iff.mpr hz).ne')]

/-! # The exact rescaled rooted local spatial integral -/

/-- Change variables in the rooted local integral, retaining the full signed complex kernel. -/
theorem fusion_localR1_reference_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (z : ℂ) (hz : z ≠ 0) :
    (∫ x in Metric.ball 0 (1 / 2),
      gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 *
      (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
        ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal) =
      (‖z‖ ^ (2 + γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2 *
        (∫ y : ℂ, planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
          (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := B.indicator (fun x =>
    gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 *
      ((∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
        ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal : ℂ))
  have hpoint : ∀ y : ℂ, F (y * z) =
      (‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2 *
        (planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
          (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) := by
    intro y
    by_cases hyz : ‖y * z‖ < 1 / 2
    · have hyB : y * z ∈ B := by simpa [B, Metric.mem_ball, dist_zero_right] using hyz
      simp only [F, Set.indicator_of_mem hyB, fusion_localR1_kernel_scaled γ α₁ α₂ α₃ y z hz hyz]
      have he : (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ (y * z) (M ω))
          ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P) =
          ∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y z (M ω) ^ s ∂P := by
        apply lintegral_congr_ae
        filter_upwards [fusionPairMass_eq_rooted_ae true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y z]
          with ω hω
        simp [hω, fusionInsertion]
      simp only [he, fusionScaledFactor, ite_eq_left hyz, Complex.ofReal_mul]
      ring
    · have hyB : y * z ∉ B := by simpa [B, Metric.mem_ball, dist_zero_right] using hyz
      simp only [F, Set.indicator_of_notMem hyB, fusionScaledFactor, ite_eq_right hyz,
        Complex.ofReal_zero, mul_zero]
  have hscale := fusion_integral_mul_complex F z hz
  rw [funext hpoint, integral_const_mul] at hscale
  calc
    _ = ∫ x : ℂ, F x := (integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)).symm
    _ = _ := hscale
    _ = _ := by
      rw [← mul_assoc]
      rw [← mul_div_assoc, ← Complex.ofReal_mul]
      rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
      congr 1
      ring

/-! # Local spatial expectation power bounds -/

/-- The local `r₁` spatial expectation is bounded by its scaling power. -/
theorem fusion_localR1_expectation_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      ‖∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal *
        (∫ x in Metric.ball 0 (1 / 2),
          gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 ∂M ω) ∂P‖ ≤
        C * ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) := by
  have hk : 0 < γ ^ 2 / 2 := by positivity
  have hβ : γ ^ 2 / 2 < γ * α₁ := by nlinarith
  obtain ⟨C, hC, hb⟩ := fusionScaledIntegral_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃
    (-p - 1) (by linarith) _ (planar_wirtinger_integral _ _ hk hβ (by have h := (lt_div_iff₀ hγ).mp hα₁; nlinarith) 1 (by norm_num)).1
  refine ⟨C, hC, ?_⟩
  intro z hz hz4
  rw [fusion_localR1_rooting P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃
    _ (by linarith) z hz hz4,
    fusion_localR1_reference_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1) z hz]
  have hn := norm_pos_iff.mpr hz
  rw [norm_mul]
  conv_lhs => lhs; equals ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) =>
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_pow]
    conv_lhs => arg 1; arg 2; equals (γ ^ 2 / 2 - γ * α₁) + 2 => ring
    rw [Real.rpow_add hn, Real.rpow_two, mul_div_cancel_right₀ _ (pow_ne_zero 2 hn.ne')]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hb z (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)) ?_
  exact mul_comm _ _

/-- The local `r₂` spatial expectation is bounded by its scaling power. -/
theorem fusion_localR2_expectation_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      ‖∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in Metric.ball (0 : ℂ) (1 / 2),
          (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω) ∂P‖ ≤
        C * ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) := by
  have hk : 0 < γ ^ 2 / 2 := by positivity
  have hβ : γ ^ 2 / 2 < γ * α₁ := by nlinarith
  obtain ⟨C, hC, hb⟩ := fusionScaledIntegral_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃
    (-p - 1) (by linarith) _ (planar_mixed_integral _ _ hk hβ (by have h := (lt_div_iff₀ hγ).mp hα₁; nlinarith) 1 (by norm_num)).1.ofReal
  refine ⟨C, hC, ?_⟩
  intro z hz hz4
  rw [fusion_localR2_rooting P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃
      _ (by linarith) z hz hz4,
    fusion_localR2_reference_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1) z hz, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hb z (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)) ?_
  exact mul_comm _ _

/-! # Scaling the local pure derivative contribution through the time integral -/

def fusionLocalR2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *
    (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) *
      (∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in Metric.ball (0 : ℂ) (1 / 2),
          (gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) / (‖x - t * z‖ ^ 2 : ℝ) ∂M ω) ∂P))

/-- The mixed phase is the norm squared, leaving the same real time weight. -/
theorem fusion_mixed_time_scaling_factor (e : ℝ) (t : ℝ) (ht : 0 < t) (z : ℂ) (hz : z ≠ 0) :
    z * star z * (‖(t : ℂ) * z‖ ^ e : ℝ) =
      (‖z‖ ^ (e + 2) : ℝ) * (t ^ e : ℝ) := by
  have hzstar := Complex.mul_conj z
  simp only [starRingEnd_apply, Complex.normSq_eq_norm_sq] at hzstar
  rw [hzstar, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Real.mul_rpow ht.le (norm_nonneg _)]
  conv_rhs => lhs; rhs; equals ‖z‖ ^ 2 * ‖z‖ ^ e =>
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
    congr 1
    ring
  push_cast
  ring

/-- The exact local `r₂` contribution is the uniformly dominated scaled time integral. -/
theorem fusionLocalR2_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    fusionLocalR2 P M γ α₁ α₂ α₃ p z =
      ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
        (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ) *
        (∫ t in Icc (0 : ℝ) 1, ((1 - t) * t ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *
          (∫ y : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ) *
            (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ))) := by
  let κ := γ * (Q γ - α₁)
  have hpoint : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1),
      z * star z * ((1 - t : ℝ) *
        (∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
          (∫ x in Metric.ball (0 : ℂ) (1 / 2),
            (gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) / (‖x - t * z‖ ^ 2 : ℝ) ∂M ω) ∂P)) =
      (‖z‖ ^ κ : ℝ) * (((1 - t) * t ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *
        (∫ y : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ) *
          (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
    have htz := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz
    rw [fusion_localR2_rooting P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃
      (-p - 1) (by linarith) ((t : ℂ) * z) htz (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        refine le_trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) ?_
        simpa using hz4),
      fusion_localR2_reference_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1) ((t : ℂ) * z) htz]
    have hfac := fusion_mixed_time_scaling_factor (γ ^ 2 / 2 - γ * α₁) t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) z hz
    conv at hfac => rhs; lhs; rhs; rhs; equals κ => linarith only [(fusion_exponent_eq γ α₁ hγ.ne')]
    push_cast
    trans (z * star z * (‖(t : ℂ) * z‖ ^ (γ ^ 2 / 2 - γ * α₁) : ℝ)) *
      ((1 - (t : ℂ)) * (∫ y : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ) *
        (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ)))
    · ring
    rw [hfac]; ring
  unfold fusionLocalR2
  rw [mul_assoc (((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ)) z (star z), mul_assoc,
    ← integral_const_mul, integral_congr_ae hpoint, integral_const_mul, ← mul_assoc]

/-! # Scaling the local pure derivative contribution through the time integral -/

def fusionLocalR1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 *
    (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) *
      (∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in Metric.ball (0 : ℂ) (1 / 2),
          (gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) / (x - t * z) ^ 2 ∂M ω) ∂P))

/-- The exact local `r₁` contribution is the uniformly dominated scaled time integral. -/
theorem fusionLocalR1_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    fusionLocalR1 P M γ α₁ α₂ α₃ p z =
      ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
        (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ) *
        (∫ t in Icc (0 : ℝ) 1, ((1 - t) * t ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *
          (∫ y : ℂ, planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
            (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ))) := by
  let κ := γ * (Q γ - α₁)
  have hκ := fusion_exponent_eq γ α₁ hγ.ne'
  have hpoint : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1),
      z ^ 2 * ((1 - t : ℝ) *
        (∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
          (∫ x in Metric.ball (0 : ℂ) (1 / 2),
            (gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) / (x - t * z) ^ 2 ∂M ω) ∂P)) =
      (‖z‖ ^ κ : ℝ) * (((1 - t) * t ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *
        (∫ y : ℂ, planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
          (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
    have htz := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz
    rw [fusion_localR1_rooting P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃
      (-p - 1) (by linarith) ((t : ℂ) * z) htz (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        refine le_trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) ?_
        simpa using hz4),
      fusion_localR1_reference_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1) ((t : ℂ) * z) htz,
      ← hκ]
    /- Time scaling cancels the complex phase and leaves the real weight `t^(κ-2)`. -/
    have hfac :
        z ^ 2 * (‖t * z‖ ^ κ : ℝ) / (t * z) ^ 2 =
          (‖z‖ ^ κ : ℝ) * (t ^ (κ - 2) : ℝ) := by
      have ht : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
        Real.mul_rpow ht.le (norm_nonneg _), show t ^ κ = t ^ (κ - 2) * t ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht]
        congr 1
        ring]
      push_cast
      field_simp [hz, Complex.ofReal_ne_zero.mpr ht.ne']
    rw [show κ - 2 = γ ^ 2 / 2 - γ * α₁ by linarith only [hκ]] at hfac
    push_cast
    trans (z ^ 2 * (‖(t : ℂ) * z‖ ^ κ : ℝ) / ((t : ℂ) * z) ^ 2) *
      ((1 - (t : ℂ)) * (∫ y : ℂ, planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
        (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ)))
    · ring
    rw [hfac]; ring
  unfold fusionLocalR1
  rw [mul_assoc, ← integral_const_mul, integral_congr_ae hpoint, integral_const_mul, ← mul_assoc]

/-! # The normalized local pure derivative limit -/

/-- The planar constant is real in the Taylor-integrability window. -/
theorem fusion_planarGauss_real (k β : ℝ) (hk : 0 < k) (hβ : k < β)
    (hβ2 : β < 2) (hβlin : β < k + 1) :
    planarGaussConstant k β = (planarGaussConstant k β).re := by
  rw [← planarTaylor_constant_from_discrete_laplacian k β hk hβ hβ2 hβlin]
  rfl

/-- The normalized local `r₁` term tends to its scaled spatial-time integral coefficient. -/
theorem fusionLocalR1_normalized_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun z : ℂ => fusionLocalR1 P M γ α₁ α₂ α₃ p z /
      (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ)
      (nhds (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
        ((1 / ((γ ^ 2 / 2 - γ * α₁ + 1) * (γ ^ 2 / 2 - γ * α₁ + 2)) : ℝ) *
          ((∫ y : ℂ, planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y) *
            ((∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ (-p - 1) ∂P).toReal : ℂ))))) := by
  obtain ⟨hk, hβ, hβ2, hβlin, _, _⟩ := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
  have h := fusionScaledTimeIntegral_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo.le hα₁ hα₂ hα₃
    (-p - 1) (by linarith) _ ((Complex.measurable_ofReal.comp
        ((measurable_id.sub_const (1 : ℂ)).norm.pow_const _)).div
        (((measurable_const.sub measurable_id).pow_const 2).mul
          (Complex.measurable_ofReal.comp (measurable_id.norm.pow_const _)))) (planar_wirtinger_integral (γ ^ 2 / 2) (γ * α₁) hk hβ hβ2 1 (by norm_num)).1 (γ ^ 2 / 2 - γ * α₁) (by linarith)
  apply (((tendsto_const_nhds (x := ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ))).mul h).mono_left (show nhdsWithin (0 : ℂ) {0}ᶜ ≤ nhds 0 from nhdsWithin_le_nhds)).congr' 
  have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 := by
    have h : ∀ᶠ z : ℂ in nhds 0, ‖z‖ < 1 / 4 :=
      (continuous_norm.tendsto 0).eventually_lt_const (by simp)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
  have hz0 := hz
  rw [fusionLocalR1_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃ p hp z hz0 hz4]
  have hcancel (a b c : ℂ) (hb : b ≠ 0) : a * b * c / b = a * c := by
    grind
  exact (hcancel _ _ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _).ne')).symm

/-! # Exact normalization of the local pure derivative coefficient -/

/-- The exact Wirtinger integral and elementary time integral determine the pure coefficient. -/
theorem fusion_pure_coefficient (p e q E : ℝ) (he : -1 < e) (W A : ℂ)
    (hW : (q : ℂ) * (q - 1 : ℝ) * W = ((e + 2) / 2 : ℝ) * ((e + 2) / 2 - 1 : ℝ) * A) :
    ((-p * q * (q - 1) : ℝ) : ℂ) *
      ((1 / ((e + 1) * (e + 2)) : ℝ) * (W * (E : ℂ))) =
      ((-p / 4 * e / (e + 1) : ℝ) : ℂ) * (A * (E : ℂ)) := by
  have h1 : ((e + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h2 : ((e + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  push_cast at h1 h2
  trans (-p : ℂ) * ((1 / ((e + 1) * (e + 2)) : ℝ) : ℂ) *
    (((q : ℂ) * (q - 1 : ℝ) * W) * (E : ℂ))
  · push_cast; ring
  rw [hW]; push_cast; grind

/-- The limiting moving inverse expectation is exactly the moment in
`gammaHalfRootedCoefficient`. -/
theorem fusion_local_inverse_coefficient_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) :
    (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P) =
      ∫⁻ ω, gammaHalfRootedMass γ α₁ α₂ α₃ M ω ^ s ∂P := by
  apply lintegral_congr_ae
  filter_upwards [fusionPairMass_eq_rooted_ae true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ 1 0] with ω hω
  simpa only [mul_zero, fusionInsertion_zero, gammaHalfRootedMass] using congrArg (· ^ s) hω

/-! # The normalized local pure derivative limit -/

/-! # Exact normalization of the local mixed derivative coefficient -/

theorem fusion_mixed_coefficient (p e q E J : ℝ) (he : -1 < e) (A : ℂ)
    (hJ : (q ^ 2 * J : ℝ) = (((e + 2) / 2) ^ 2 : ℝ) * A) :
    ((-2 * p * q ^ 2 : ℝ) : ℂ) *
      ((1 / ((e + 1) * (e + 2)) : ℝ) * ((J : ℂ) * (E : ℂ))) =
      ((-p / 2 * (e + 2) / (e + 1) : ℝ) : ℂ) * (A * (E : ℂ)) := by
  have h1 : ((e + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h2 : ((e + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  push_cast at h1 h2
  trans (-2 * p : ℂ) * ((1 / ((e + 1) * (e + 2)) : ℝ) : ℂ) *
    (((q ^ 2 * J : ℝ) : ℂ) * (E : ℂ))
  · push_cast; ring
  rw [hJ]; push_cast; field_simp

/-- The mixed local coefficient is the complementary planar ratio in the Taylor sum. -/
theorem fusionLocalR2_coefficient_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun z : ℂ => fusionLocalR2 P M γ α₁ α₂ α₃ p z /
      (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ)
      (nhds (((-p / 2 * (γ ^ 2 / 2 - γ * α₁ + 2) / (γ ^ 2 / 2 - γ * α₁ + 1) *
        gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p : ℝ) : ℂ))) := by
  obtain ⟨hk, hβ, hβ2, hβlin, _, _⟩ := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
  /- The normalized local `r₂` term tends to its scaled spatial-time integral coefficient. -/
  have h :
      Tendsto (fun z : ℂ => fusionLocalR2 P M γ α₁ α₂ α₃ p z /
        (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ)
        (nhds (((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          ((1 / ((γ ^ 2 / 2 - γ * α₁ + 1) * (γ ^ 2 / 2 - γ * α₁ + 2)) : ℝ) *
            ((∫ y : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ)) *
              ((∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ (-p - 1) ∂P).toReal : ℂ))))) := by
    obtain ⟨hk, hβ, hβ2, hβlin, _, _⟩ := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
    have hK : Integrable (fun y : ℂ => (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℂ)) volume :=
      (planar_mixed_integral (γ ^ 2 / 2) (γ * α₁) hk hβ hβ2 1 (by norm_num)).1.ofReal
    have h := fusionScaledTimeIntegral_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo.le hα₁ hα₂ hα₃
      (-p - 1) (by linarith) _ (by
        exact Complex.measurable_ofReal.comp
          (((measurable_id.sub_const (1 : ℂ)).norm.pow_const _).div (measurable_id.norm.pow_const _))) hK (γ ^ 2 / 2 - γ * α₁) (by linarith)
    simp only [integral_complex_ofReal] at h
    apply (((tendsto_const_nhds).mul h).mono_left (show nhdsWithin (0 : ℂ) {0}ᶜ ≤ nhds 0 from nhdsWithin_le_nhds)).congr' 
    have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 := by
      have h : ∀ᶠ z : ℂ in nhds 0, ‖z‖ < 1 / 4 :=
        (continuous_norm.tendsto (0 : ℂ)).eventually_lt_const (by simp)
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
    filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
    have hz0 := hz
    rw [fusionLocalR2_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃ p hp z hz0 hz4]
    have hcancel (a b c : ℂ) (hb : b ≠ 0) : a * b * c / b = a * c := by
      grind
    exact (hcancel _ _ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _).ne')).symm
  have hJ := (planar_mixed_integral _ _ hk hβ hβ2 1 (by norm_num)).2
  simp only [norm_one, Real.one_rpow, mul_one] at hJ
  conv at hJ => lhs; rhs; lhs; lhs; equals γ ^ 2 / 4 => ring
  conv at hJ => rhs; lhs; rhs; lhs; lhs; equals γ ^ 2 / 2 - γ * α₁ + 2 => ring
  rw [fusion_mixed_coefficient p (γ ^ 2 / 2 - γ * α₁) _
    (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ (-p - 1) ∂P).toReal
    _ (by linarith) _ hJ, fusion_planarGauss_real _ _ hk hβ hβ2 hβlin,
    fusion_local_inverse_coefficient_eq P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1)] at h
  simpa [gammaHalfRootedCoefficient, ENNReal.rpow_eq_pow, Complex.ofReal_mul, mul_assoc] using h

end DOZZ.Proofs

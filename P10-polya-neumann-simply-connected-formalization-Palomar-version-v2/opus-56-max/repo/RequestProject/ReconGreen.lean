module

public import RequestProject.ReconBasic
public import RequestProject.JordanWinding
public import RequestProject.ExteriorConnected
public import RequestProject.BoundaryConnected
public import RequestProject.ReconCauchy

/-!
# Green's formula on a Lipschitz Jordan domain

For a bounded simply connected Lipschitz domain `Ω` with positively oriented boundary
parametrization `γ` and a Lipschitz compactly supported `F : ℂ → ℂ`,

  `∫₀^{2π} F(γ(θ)) γ'(θ) dθ = 2i ∫_Ω ∂̄F`  (`integral_boundary_eq_dbar`).
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

lemma norm_dbar_le {F : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F) (z : ℂ) :
    ‖dbar F z‖ ≤ K := by
  have hD := norm_fderiv_le_of_lipschitz ℝ hF (x₀ := z)
  have h1 : ‖fderiv ℝ F z 1‖ ≤ K :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_one, mul_one]; exact hD)
  have h2 : ‖fderiv ℝ F z Complex.I‖ ≤ K :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [Complex.norm_I, mul_one]; exact hD)
  unfold dbar
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  have := norm_add_le (fderiv ℝ F z 1) (Complex.I * fderiv ℝ F z Complex.I)
  rw [norm_mul, Complex.norm_I, one_mul] at this
  linarith

lemma measurable_dbar (F : ℂ → ℂ) : Measurable (dbar F) := by
  unfold dbar
  exact ((measurable_fderiv_apply_const ℝ F 1).add
    (measurable_const.mul (measurable_fderiv_apply_const ℝ F Complex.I))).div_const 2

lemma dbar_eq_zero_of_notMem {F : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport F) : dbar F z = 0 := by
  simp [dbar, fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]

/-- Green's formula through winding numbers:
`∫₀^{2π} F(γ) γ' = 2i ∫_ℂ wind(γ, z) ∂̄F(z) dz`. -/
theorem integral_comp_mul_deriv_eq_wind {γ : ℝ → ℂ} {Kγ : NNReal} (hγ : LipschitzWith Kγ γ)
    {F : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F) (hFc : HasCompactSupport F) :
    ∫ θ in (0 : ℝ)..(2 * π), F (γ θ) * deriv γ θ =
      2 * Complex.I * ∫ z, windingNumber γ z * dbar F z := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨R₀, hR₀⟩ := hFc.isCompact.isBounded.subset_ball (0 : ℂ)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π))
    hγ.continuous.continuousOn
  set R := max (max R₀ M) 1 with hR
  have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  have hγR : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ‖γ θ‖ ≤ R := fun θ hθ =>
    (hM θ hθ).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hout : ∀ z, z ∉ ball (0 : ℂ) R → dbar F z = 0 := fun z hz =>
    dbar_eq_zero_of_notMem fun hs => hz (ball_subset_ball
      ((le_max_left _ _).trans (le_max_left _ _)) (hR₀ hs))
  set H : ℂ → ℝ → ℂ := fun z θ => dbar F z * (deriv γ θ * (γ θ - z)⁻¹) with hH
  have hHm : Measurable (Function.uncurry H) :=
    ((measurable_dbar F).comp measurable_fst).mul (((measurable_deriv γ).comp measurable_snd).mul
      ((hγ.continuous.measurable.comp measurable_snd).sub measurable_fst).inv)
  have hHi : Integrable (Function.uncurry H)
      ((volume.restrict (ball (0 : ℂ) R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hHm.enorm.aemeasurable]
    have hbd : ∀ θ ∈ Ioc 0 (2 * π), ∫⁻ z in ball (0 : ℂ) R, ‖Function.uncurry H (z, θ)‖ₑ ≤
        (K : ENNReal) * ((Kγ : ENNReal) * ENNReal.ofReal (4 * π * R)) := by
      intro θ hθ
      calc ∫⁻ z in ball (0 : ℂ) R, ‖Function.uncurry H (z, θ)‖ₑ
          ≤ ∫⁻ z in ball (0 : ℂ) R, (K : ENNReal) * ((Kγ : ENNReal) * ‖γ θ - z‖ₑ⁻¹) := by
            refine lintegral_mono fun z => ?_
            simp only [Function.uncurry_apply_pair, hH, enorm_mul]
            gcongr
            · rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (norm_dbar_le hF z)
            · rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (norm_deriv_le_of_lipschitzWith hγ θ)
            · exact enorm_inv_le_inv_enorm _
        _ = (K : ENNReal) * ((Kγ : ENNReal) * ∫⁻ z in ball (0 : ℂ) R, ‖γ θ - z‖ₑ⁻¹) := by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
              lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        _ ≤ (K : ENNReal) * ((Kγ : ENNReal) * ENNReal.ofReal (4 * π * R)) := by
            gcongr
            exact lintegral_ball_inv_norm_sub_le hR0 (hγR θ ⟨hθ.1.le, hθ.2⟩)
    calc ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ z in ball (0 : ℂ) R, ‖Function.uncurry H (z, θ)‖ₑ
        ≤ ∫⁻ θ in Ioc 0 (2 * π), (K : ENNReal) * ((Kγ : ENNReal) * ENNReal.ofReal (4 * π * R)) :=
          setLIntegral_mono' measurableSet_Ioc hbd
      _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Cauchy–Pompeiu at the boundary points
  have hCP : ∀ θ ∈ Ioc 0 (2 * π), F (γ θ) * deriv γ θ =
      (π : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) R, H z θ := by
    intro θ hθ
    have h := integral_dbar_div_sub hF hFc (γ θ)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) R)
      (fun z hz => by rw [hout z hz, zero_div])] at h
    have e : ∫ z in ball (0 : ℂ) R, H z θ =
        -(∫ z in ball (0 : ℂ) R, dbar F z / (z - γ θ)) * deriv γ θ := by
      rw [neg_mul, ← integral_mul_const, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hH]
      rw [show γ θ - z = -(z - γ θ) by ring, inv_neg, div_eq_mul_inv]
      ring
    rw [e, h]
    field_simp
  rw [intervalIntegral.integral_of_le hpi, setIntegral_congr_fun measurableSet_Ioc hCP,
    integral_const_mul, ← integral_integral_swap hHi]
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hin : ∀ z, ∫ θ in Ioc 0 (2 * π), H z θ =
      (2 * π * Complex.I) * (windingNumber γ z * dbar F z) := by
    intro z
    simp only [hH]
    rw [integral_const_mul, windingNumber, intervalIntegral.integral_of_le hpi]
    simp only [div_eq_mul_inv]
    rw [← mul_assoc (2 * π * Complex.I : ℂ), ← mul_assoc (2 * π * Complex.I : ℂ),
      mul_inv_cancel₀ h2, one_mul]
    ring
  simp_rw [hin]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [hout z hz, mul_zero])]
  field_simp

/-- Complex Green formula `∮_{∂Ω} F dz = 2i ∫_Ω ∂̄F` for Lipschitz compactly supported `F`. -/
theorem integral_boundary_eq_dbar {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) {F : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F)
    (hFc : HasCompactSupport F) :
    ∫ θ in (0 : ℝ)..(2 * π), F (γ θ) * deriv γ θ = 2 * Complex.I * ∫ z in Ω, dbar F z := by
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  have hΩo : IsOpen Ω := hL.1.1
  have hext : IsConnected (closure Ω)ᶜ := by
    refine isConnected_compl_closure_of_frontier hb hL ?_
    rw [← hγ.image]
    exact isPreconnected_Icc.image γ hKγ.continuous.continuousOn
  obtain ⟨σ, hσ, hin, hout⟩ :=
    windingNumber_pm_one_of_jordan hb hL hKγ hγ.periodic hγ.injOn hγ.image hext
  have hσ1 : σ = 1 := by
    have h := integral_signedAreaDensity_of_winding hΩo hb hKγ hγ.image σ hin hout
    have harea := hγ.area
    have hV : 0 < (volume Ω).toReal :=
      ENNReal.toReal_pos (hΩo.measure_pos volume hL.1.2.nonempty).ne' hb.measure_lt_top.ne
    have e : ∫ θ in (0 : ℝ)..(2 * π), signedAreaDensity γ θ =
        ∫ θ in (0 : ℝ)..(2 * π), (conj (γ θ) * deriv γ θ).im := rfl
    rw [e, harea] at h
    rcases hσ with h1 | h1
    · exact h1
    · rw [h1] at h; nlinarith
  rw [integral_comp_mul_deriv_eq_wind hKγ hF hFc]
  congr 1
  rw [← integral_indicator hΩo.measurableSet]
  refine integral_congr_ae ?_
  have h0 : volume (frontier Ω) = 0 := by
    rw [← hγ.image]; exact volume_image_Icc_eq_zero hKγ 0 (2 * π)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with z hz
  by_cases hzΩ : z ∈ Ω
  · rw [indicator_of_mem hzΩ, hin z hzΩ, hσ1]; simp
  · rw [indicator_of_notMem hzΩ, hout z ?_, zero_mul]
    intro hc
    apply hz
    rw [frontier, hΩo.interior_eq]
    exact ⟨hc, hzΩ⟩

lemma intervalIntegrable_comp_mul_deriv {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    {G : ℂ → ℂ} (hG : Continuous G) :
    IntervalIntegrable (fun θ => G (γ θ) * deriv γ θ) volume 0 (2 * π) := by
  have hd : IntervalIntegrable (deriv γ) volume 0 (2 * π) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr ?_
    exact Measure.integrableOn_of_bounded (M := K) measure_Ioc_lt_top.ne
      (measurable_deriv γ).aestronglyMeasurable
      (Eventually.of_forall fun θ => norm_deriv_le_of_lipschitz hK)
  exact hd.continuousOn_mul (hG.comp hK.continuous).continuousOn

end PolyaNeumann

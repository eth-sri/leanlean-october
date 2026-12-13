module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import RequestProject.NeumannSobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import RequestProject.ExteriorConnected
public import RequestProject.BoundaryConnected
public import RequestProject.ReconCauchy

/-!
# Green's formula on a Lipschitz Jordan domain

For a bounded simply connected Lipschitz domain `Ω` with positively oriented boundary
parametrization `γ` and a smooth compactly supported `F : ℂ → ℂ`,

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

local notation "L" => (2 * π)
local notation "μ" => volume.restrict (Ioc (0:ℝ) L)

/-- Integrability across the singularity follows by a measure-preserving
change of variables and local integrability of `1/z`. -/
private lemma int_kernel {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ)
    {F : ℂ → ℂ} (hf : TestFunction univ F) :
    Integrable (fun p : ℝ × ℂ => dbar F p.2 * (deriv γ p.1 * (γ p.1 - p.2)⁻¹))
      ((μ).prod volume) := by
  obtain ⟨K,hK⟩ := hγ.lipschitz
  obtain ⟨R,hR⟩ := ((((isCompact_Icc (a := 0) (b := L)).image hK.continuous).prod hf.2.1.isCompact).image
    (continuous_fst.sub continuous_snd)).isBounded.subset_ball (0:ℂ)
  have hi : IntegrableOn Inv.inv (ball (0:ℂ) R) volume := by
    refine integrableOn_ball_of_norm_le_rpow (by norm_num [Complex.finrank_real_complex]) (C := 1) (α := 1) (by norm_num [Complex.finrank_real_complex])
      (Eventually.of_forall fun z => ?_) measurable_inv.aestronglyMeasurable
    simp [Real.rpow_neg_one]
  have hd := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    (int_deriv hK.lipschitzOnWith)
  have mp := (MeasurePreserving.id (μ)).skew_product (g := fun t z => γ t - z)
    (by unfold Function.uncurry; have := hK.continuous; fun_prop)
    (Eventually.of_forall fun t => (Measure.measurePreserving_sub_left volume (γ t)).map_eq)
  have hm : Continuous (dbar F) := by
    have := hf.1.continuous_fderiv (by simp); unfold dbar; fun_prop
  refine ((mp.integrable_comp_of_integrable (hd.mul_prod (hi.integrable_indicator measurableSet_ball))).bdd_mul
    (hm.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall fun p =>
      norm_dbar_le hf.lipschitz.choose_spec p.2)).congr (Eventually.of_forall fun ⟨t,z⟩ => ?_)
  by_cases hz : z ∈ tsupport F
  · have h : γ t - z ∈ ball (0:ℂ) R :=
      hR ⟨(γ t,z),⟨mem_image_Icc_of_periodic hγ.periodic t,hz⟩,rfl⟩
    simp [h]
  simp [dbar, fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]

/-- Complex Green formula for smooth compactly supported tests. -/
theorem integral_boundary_eq_dbar {Ω : Set ℂ} (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) {F : ℂ → ℂ} (hf : TestFunction univ F) :
    ∫ t in (0 : ℝ)..L, F (γ t) * deriv γ t = 2 * Complex.I * ∫ z in Ω, dbar F z := by
  let H t z := dbar F z * (deriv γ t * (γ t-z)⁻¹)
  have h t : π * (F (γ t) * deriv γ t) = ∫ z, H t z := by
    rw [← mul_assoc,← cauchy hf,← integral_mul_const]
    congr 1; funext z; unfold H; ring
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,← integral_const_mul]
  simp_rw [h]
  rw [integral_integral_swap (f := H) (int_kernel hγ hf),← integral_const_mul,← integral_const_mul,
    ← integral_indicator hL.1.1.measurableSet]
  have hz : volume (frontier Ω) = 0 := by
    rw [← hγ.image]; exact volume_image_Icc_eq_zero hγ.lipschitz.choose_spec _ _
  apply integral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with z hz
  have he : (∫ t in Ioc (0:ℝ) L, deriv γ t * (γ t - z)⁻¹) =
      2 * π * Complex.I * windingNumber γ z := by
    rw [windingNumber,intervalIntegral.integral_of_le Real.two_pi_pos.le,← mul_assoc,
      mul_inv_cancel₀ (by simp [Real.pi_ne_zero]),one_mul]
    simp only [div_eq_mul_inv]
  unfold H
  rw [integral_const_mul,he]
  by_cases hm : z ∈ Ω
  · rw [indicator_of_mem hm,hγ.inside _ hm]; ring
  · rw [indicator_of_notMem hm,hγ.outside _ (fun h => hz (by rw [hL.1.1.frontier_eq]; exact ⟨h,hm⟩)),
      mul_zero,mul_zero]

lemma intervalIntegrable_comp_mul_deriv {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    {G : ℂ → ℂ} (hG : Continuous G) :
    IntervalIntegrable (fun t => G (γ t) * deriv γ t) volume 0 L :=
  (int_deriv hK.lipschitzOnWith).continuousOn_mul (hG.comp hK.continuous).continuousOn

end PolyaNeumann

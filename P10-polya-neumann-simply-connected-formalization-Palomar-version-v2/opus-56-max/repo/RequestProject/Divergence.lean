module

public import RequestProject.HerglotzGreen

/-!
# The divergence theorem on a Lipschitz domain

`∫_Ω ∂ᵢF = ∮ F nᵢ` for bounded Lipschitz `F` (`integral_fderiv_coordDir`), and Green's identity
`∮ V ∂_ν φ = ∫_Ω (V Δφ + ∇V · ∇φ)` (`doubleLayer_eq_integral`).
-/

@[expose] public section
open MeasureTheory Set Filter Metric Topology
open scoped ComplexConjugate Real InnerProductSpace
noncomputable section
namespace PolyaNeumann
variable {Ω : Set ℂ} {γ : ℝ → ℂ}

/-- The components `Re (conj(vᵢ) (-iγ'))` of the outward conormal density. -/
def nrm (γ : ℝ → ℂ) (i : Fin 2) (θ : ℝ) : ℂ := ((conj (coordDir i) * -(Complex.I * deriv γ θ)).re : ℂ)

/-- The divergence theorem on a Lipschitz domain. -/
theorem integral_fderiv_coordDir (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) {F : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F) {C : ℝ}
    (hC : ∀ z, ‖F z‖ ≤ C) (i : Fin 2) :
    ∫ z in Ω, fderiv ℝ F z (coordDir i) = ∫ θ in (0 : ℝ)..(2 * π), F (γ θ) * nrm γ i θ := by
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  have hF' : LipschitzWith K fun z => conj (F z) :=
    (Complex.isometry_conj.lipschitzWith.comp hF).weaken (by simp)
  have h1 := integral_boundary_eq_dbar_of_bounded hb hL hγ hF hC
  have h2 := congrArg conj (integral_boundary_eq_dbar_of_bounded hb hL hγ hF'
    fun z => (Complex.norm_conj _).trans_le (hC z))
  have hi : ∀ v, IntegrableOn (fun z => fderiv ℝ F z v) Ω := fun v =>
    Measure.integrableOn_of_bounded hb.measure_lt_top.ne (measurable_fderiv_apply_const ℝ F
      v).aestronglyMeasurable (Eventually.of_forall fun z =>
        (fderiv ℝ F z).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hF) v)
  have hA := intervalIntegrable_comp_mul_deriv hKγ hF.continuous
  have hB : IntervalIntegrable (fun θ => F (γ θ) * conj (deriv γ θ)) volume 0 (2 * π) := by
    have := (intervalIntegrable_of_bounded (Complex.continuous_conj.measurable.comp
      (measurable_deriv γ)).aestronglyMeasurable (fun s => (Complex.norm_conj _).trans_le
        (norm_deriv_le_of_lipschitz hKγ)) 0 (2 * π))
    exact this.continuousOn_mul (hF.continuous.comp hKγ.continuous).continuousOn
  have e1 : ∫ z in Ω, dbar F z = ((∫ z in Ω, fderiv ℝ F z 1) +
      Complex.I * ∫ z in Ω, fderiv ℝ F z Complex.I) / 2 := by
    simp only [dbar]
    rw [integral_div, integral_add (hi _) ((hi _).const_mul _), integral_const_mul]
  have hd : ∀ᵐ z ∂(volume.restrict Ω), conj (dbar (fun z => conj (F z)) z) =
      (fderiv ℝ F z 1 - Complex.I * fderiv ℝ F z Complex.I) / 2 := by
    filter_upwards [ae_restrict_of_ae hF.ae_differentiableAt] with z hz
    have := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
    simp only [dbar]
    rw [show (fun z => conj (F z)) = Complex.conjCLE.toContinuousLinearMap ∘ F from rfl, this]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      map_div₀, map_add, map_mul, Complex.conj_conj, Complex.conj_I, map_ofNat]
    ring
  have e2 : conj (∫ z in Ω, dbar (fun z => conj (F z)) z) = ((∫ z in Ω, fderiv ℝ F z 1) -
      Complex.I * ∫ z in Ω, fderiv ℝ F z Complex.I) / 2 := by
    rw [← integral_conj, integral_congr_ae hd, integral_div, integral_sub (hi _)
      ((hi _).const_mul _), integral_const_mul]
  rw [e1] at h1
  rw [← intervalIntegral_conj, map_mul, e2] at h2
  simp only [map_mul, Complex.conj_conj, map_ofNat, Complex.conj_I] at h2
  have hn : ∀ θ, (deriv γ θ).im = (deriv γ θ - conj (deriv γ θ)) / (2 * Complex.I) ∧
      ((deriv γ θ).re : ℂ) = (deriv γ θ + conj (deriv γ θ)) / 2 := fun θ => by
    rw [Complex.sub_conj, Complex.add_conj]
    constructor <;> push_cast <;> field_simp
  fin_cases i
  · have e : ∀ θ, F (γ θ) * nrm γ 0 θ = 1 / (2 * Complex.I) * (F (γ θ) * deriv γ θ) -
        1 / (2 * Complex.I) * (F (γ θ) * conj (deriv γ θ)) := fun θ => by
      rw [show nrm γ 0 θ = (deriv γ θ).im by simp [nrm, coordDir], (hn θ).1]; ring
    simp only [Fin.zero_eta, e]
    rw [intervalIntegral.integral_sub (hA.const_mul _) (hB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2, show coordDir 0 = 1 from rfl]
    field_simp
    ring
  · have e : ∀ θ, F (γ θ) * nrm γ 1 θ = -(1 / 2) * (F (γ θ) * deriv γ θ) +
        -(1 / 2) * (F (γ θ) * conj (deriv γ θ)) := fun θ => by
      rw [show nrm γ 1 θ = -((deriv γ θ).re : ℂ) by simp [nrm, coordDir], (hn θ).2]; ring
    simp only [Fin.mk_one, e]
    rw [intervalIntegral.integral_add (hA.const_mul _) (hB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2, show coordDir 1 = Complex.I from rfl]
    linear_combination (∫ z in Ω, fderiv ℝ F z Complex.I) * Complex.I_sq

lemma sum_nrm_mul (L : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    L (-(Complex.I * deriv γ θ)) = ∑ i, nrm γ i θ * L (coordDir i) := by
  set w := -(Complex.I * deriv γ θ)
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp [Complex.re_add_im]
  rw [Fin.sum_univ_two, show nrm γ 0 θ = w.re by simp [nrm, coordDir, w],
    show nrm γ 1 θ = w.im by simp [nrm, coordDir, w], show coordDir 0 = 1 from rfl,
    show coordDir 1 = Complex.I from rfl]
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  simp

/-- Green's identity. -/
theorem doubleLayer_eq_integral (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) {V φ : ℂ → ℂ} {K : NNReal} {C : ℝ} (hV : LipschitzWith K V)
    (hC : ∀ z, ‖V z‖ ≤ C) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ' : ∀ v, ∃ (K' : NNReal) (C' : ℝ), LipschitzWith K' (dirD φ v) ∧ ∀ z, ‖dirD φ v z‖ ≤ C') :
    doubleLayer γ (fun θ => V (γ θ)) φ = (∫ z in Ω, V z * lap φ z) +
      ∑ i, ∫ z in Ω, fderiv ℝ V z (coordDir i) * dirD φ (coordDir i) z := by
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  have hdd : ∀ {f : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ v, ContDiff ℝ (⊤ : ℕ∞) (dirD f v) :=
    fun hf v => (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdc := hdd hφ
  choose K' C' hK' hC' using hφ'
  have hfin := hb.measure_lt_top (μ := volume)
  have hVm : AEStronglyMeasurable V volume := hV.continuous.aestronglyMeasurable
  have h1 : ∀ i, ∫ z in Ω, (V z * dirD (dirD φ (coordDir i)) (coordDir i) z +
      fderiv ℝ V z (coordDir i) * dirD φ (coordDir i) z) =
        ∫ θ in (0 : ℝ)..(2 * π), V (γ θ) * dirD φ (coordDir i) (γ θ) * nrm γ i θ := fun i => by
    obtain ⟨L, hL'⟩ := lipschitzWith_mul_of_bounded hV (hK' (coordDir i)) hC (hC' (coordDir i))
    rw [← integral_fderiv_coordDir hb hL hγ hL' (C := C * C' (coordDir i)) (fun z =>
      (norm_mul_le _ _).trans (mul_le_mul (hC z) (hC' _ z) (norm_nonneg _)
        ((norm_nonneg _).trans (hC z)))) i]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hV.ae_differentiableAt] with z hz
    rw [fderiv_fun_mul hz ((hdc _).differentiable (by simp) z)]
    simp only [add_apply, smul_apply, smul_eq_mul, dirD]
    ring
  have hi1 : ∀ i, IntegrableOn (fun z => V z * dirD (dirD φ (coordDir i)) (coordDir i) z) Ω :=
    fun i => Measure.integrableOn_of_bounded (M := C * (K' (coordDir i) * ‖coordDir i‖)) hfin.ne
      (hVm.mul (hdd (hdc _) _).continuous.aestronglyMeasurable) (Eventually.of_forall fun z => (norm_mul_le _ _).trans
          (mul_le_mul (hC z) ((fderiv ℝ _ z).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ (hK' _)) _)
            (norm_nonneg _) ((norm_nonneg _).trans (hC z))))
  have hi2 : ∀ i, IntegrableOn (fun z => fderiv ℝ V z (coordDir i) * dirD φ (coordDir i) z) Ω :=
    fun i => Measure.integrableOn_of_bounded (M := K * ‖coordDir i‖ * C' (coordDir i)) hfin.ne
      ((measurable_fderiv_apply_const ℝ V _).aestronglyMeasurable.mul
        (hdc _).continuous.aestronglyMeasurable) (Eventually.of_forall fun z => (norm_mul_le _ _).trans
          (mul_le_mul ((fderiv ℝ V z).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hV) _) (hC' _ z)
            (norm_nonneg _) (by positivity)))
  have hb1 : ∀ i, IntervalIntegrable (fun θ => V (γ θ) * dirD φ (coordDir i) (γ θ) * nrm γ i θ)
      volume 0 (2 * π) := fun i => by
    have hn : Measurable (nrm γ i) := Complex.measurable_ofReal.comp (Complex.measurable_re.comp
      ((((measurable_deriv γ).const_mul _).neg).const_mul _))
    exact (intervalIntegrable_of_bounded (B := ‖conj (coordDir i)‖ * Kγ) hn.aestronglyMeasurable (fun θ => by
      rw [nrm, Complex.norm_real]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hKγ) (norm_nonneg _)) _ _).continuousOn_mul
        (((hV.continuous.comp hKγ.continuous).mul ((hdc _).continuous.comp hKγ.continuous)).continuousOn)
  have e : doubleLayer γ (fun θ => V (γ θ)) φ = ∑ i, ∫ θ in (0 : ℝ)..(2 * π),
      V (γ θ) * dirD φ (coordDir i) (γ θ) * nrm γ i θ := by
    rw [doubleLayer, ← intervalIntegral.integral_finsetSum fun i _ => hb1 i]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [sum_nrm_mul, Finset.mul_sum, dirD]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∫ z in Ω, V z * lap φ z =
      ∑ i, ∫ z in Ω, V z * dirD (dirD φ (coordDir i)) (coordDir i) z := by
    rw [Fin.sum_univ_two, ← integral_add (hi1 0) (hi1 1)]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)
  rw [e, e2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← h1, integral_add (hi1 i) (hi2 i)]

end PolyaNeumann
end

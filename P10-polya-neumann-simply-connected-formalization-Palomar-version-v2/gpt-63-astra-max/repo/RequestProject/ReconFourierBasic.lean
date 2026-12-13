module

public import Mathlib.Analysis.Fourier.LpSpace
public import RequestProject.ReconBasic

/-! # Weak Fourier inversion and the symbols of directional derivatives -/

@[expose] public section

open MeasureTheory Set Filter FourierTransform
open scoped ComplexConjugate Real FourierTransform

noncomputable section
namespace PolyaNeumann

variable {G φ : ℂ → ℂ}

lemma integrable_of_memLp_two_hasCompactSupport (hG : MemLp G 2 volume)
    (hc : HasCompactSupport G) : Integrable G :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport G)).mp
    ((hG.locallyIntegrable (by norm_num)).integrableOn_isCompact hc)

/-- Use the tempered distribution associated to an `L²` function to
transfer the inverse Fourier transform onto the test function. -/
def TestFunction.schwartz (hφ : TestFunction univ φ) := hφ.2.1.toSchwartzMap hφ.1

lemma pair_inv (hG : MemLp G 2 volume) (hφ : TestFunction univ φ) :
    ∫ x, (𝓕⁻ (hG.toLp G) : Lp ℂ 2 (volume : Measure ℂ)) x * φ x = ∫ ξ, G ξ * 𝓕⁻ φ ξ := by
  have h := DFunLike.congr_fun (Lp.fourierInv_toTemperedDistribution_eq (hG.toLp G)) hφ.schwartz
  rw [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply,SchwartzMap.fourierInv_coe] at h
  simp only [smul_eq_mul,mul_comm (hφ.schwartz _),mul_comm (𝓕⁻ (⇑hφ.schwartz) _)] at h
  refine h.symm.trans (integral_congr_ae ?_)
  filter_upwards [hG.coeFn_toLp] with x hx; rw [hx]; rfl

lemma integral_fourier_mul {g : ℂ → ℂ} (hg : Integrable g) (hh : Integrable φ) :
    ∫ ξ, 𝓕 g ξ * φ ξ = ∫ x, g x * 𝓕 φ x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
    (L := innerₗ ℂ) Real.continuous_fourierChar continuous_inner hg hh

lemma integral_fourier_mul_fourierInv (hg : Integrable G) (hφ : TestFunction univ φ) :
    ∫ ξ, 𝓕 G ξ * 𝓕⁻ φ ξ = ∫ x, G x * φ x := by
  change (∫ ξ, 𝓕 G ξ * 𝓕⁻ (⇑hφ.schwartz) ξ) = _
  rw [← SchwartzMap.fourierInv_coe,integral_fourier_mul hg (𝓕⁻ hφ.schwartz).integrable,
    ← SchwartzMap.fourier_coe,fourier_fourierInv_eq]; rfl

lemma fourier_data (hG : MemLp G 2 volume) (hc : HasCompactSupport G) :
    Integrable G ∧ ContDiff ℝ 1 (𝓕 G) ∧ MemLp (𝓕 G) 2 volume := by
  have hi := integrable_of_memLp_two_hasCompactSupport hG hc
  have hd : ContDiff ℝ 1 (𝓕 G) := by
    apply Real.contDiff_fourier (N := 1)
    intro n _
    exact (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right _ _).trans (subset_tsupport _))).mp
      (IntegrableOn.continuousOn_mul (by fun_prop) hi.norm.integrableOn hc.norm)
  refine ⟨hi,hd,(Lp.memLp (𝓕 (hG.toLp G))).ae_eq ?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hd.continuous.locallyIntegrable
  intro g hg hg'
  let u : TestFunction univ (fun x => (g x : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp hg,hg'.comp_left Complex.ofReal_zero,subset_univ _⟩
  have h := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (hG.toLp G)) u.schwartz
  rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply,SchwartzMap.fourier_coe] at h
  simp_rw [Complex.real_smul, mul_comm (↑(g _) : ℂ)]
  erw [integral_fourier_mul hi u.schwartz.integrable]
  simp only [smul_eq_mul, mul_comm (u.schwartz _),mul_comm (𝓕 (⇑u.schwartz) _)] at h
  refine h.symm.trans (integral_congr_ae ?_)
  filter_upwards [hG.coeFn_toLp] with x hx; rw [hx]

lemma fourier_eq_ePlane (f : ℂ → ℂ) (ξ : ℂ) : 𝓕 f ξ = ∫ x, ePlane ξ x * f x := by
  rw [Real.fourier_eq']
  congr 1; funext x
  rw [smul_eq_mul,ePlane,Complex.inner,mul_comm ξ]
  congr 2; push_cast; ring

lemma contDiff_ePlane (ξ : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (ePlane ξ) := by
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.comp (Complex.conjCLE.contDiff.mul contDiff_const))))

def symbol (v ξ : ℂ) := -(2 * π * Complex.I) * (conj v * ξ).re

lemma dirD_ePlane (ξ v : ℂ) :
    dirD (ePlane ξ) v = fun z => symbol v ξ * ePlane ξ z := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (Complex.reCLM.comp
    ((((ContinuousLinearMap.mul ℂ ℂ).flip ξ).restrictScalars ℝ).comp
      Complex.conjCLE.toContinuousLinearMap))
  funext z
  have h := ((L.hasFDerivAt (x := z)).const_mul (-(2 * π * Complex.I))).cexp
  change fderiv ℝ (fun z => Complex.exp (-(2 * π * Complex.I) * L z)) z v = _
  rw [h.fderiv,smul_apply,smul_apply,smul_eq_mul,
    smul_eq_mul,mul_comm]; rfl

lemma symbol_sq (ξ : ℂ) :
    symbol 1 ξ ^ 2 + symbol Complex.I ξ ^ 2 = -((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [symbol,mul_pow,Complex.I_sq]; ring

lemma lap_ePlane (ξ z : ℂ) : lap (ePlane ξ) z = -(4 * π ^ 2 * ‖ξ‖ ^ 2) * ePlane ξ z := by
  have h (v) : dirD (dirD (ePlane ξ) v) v z = symbol v ξ ^ 2 * ePlane ξ z := by
    rw [dirD_ePlane]
    unfold dirD
    rw [fderiv_const_mul ((contDiff_ePlane ξ).differentiable (by simp) z),
      smul_apply,smul_eq_mul]
    change symbol v ξ * dirD (ePlane ξ) v z = _
    rw [dirD_ePlane, sq,mul_assoc]
  rw [lap,h,h,← add_mul,symbol_sq]; push_cast; rfl

lemma fourierInv_dirD (hφ : TestFunction univ φ) (v ξ : ℂ) :
    𝓕⁻ (dirD φ v) ξ = symbol v ξ * 𝓕⁻ φ ξ := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
    fourier_eq_ePlane,fourier_eq_ePlane,← integral_const_mul]
  refine (smooth_ibp (contDiff_ePlane (-ξ)) hφ v).trans ?_
  rw [← integral_neg]
  congr 1; funext x
  change -(dirD (ePlane (-ξ)) v x * _) = _
  rw [dirD_ePlane]; simp [symbol]; ring

lemma fourierInv_add {ψ} (hφ : TestFunction univ φ) (hψ : TestFunction univ ψ) (c ξ : ℂ) :
    𝓕⁻ (fun x => φ x + c * ψ x) ξ = 𝓕⁻ φ ξ + c * 𝓕⁻ ψ ξ := by
  change 𝓕⁻ (⇑(hφ.schwartz + c • hψ.schwartz)) ξ = _
  rw [← SchwartzMap.fourierInv_coe,FourierInvAdd.fourierInv_add,FourierInvSMul.fourierInv_smul]
  simp only [add_apply,smul_apply,SchwartzMap.fourierInv_coe]; rfl

lemma fourierInv_lap (hφ : TestFunction univ φ) (ξ : ℂ) :
    𝓕⁻ (lap φ) ξ = -((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕⁻ φ ξ := by
  have e := fourierInv_add ((hφ.dirD 1).dirD 1) ((hφ.dirD Complex.I).dirD Complex.I) 1 ξ
  simp only [one_mul,fourierInv_dirD (hφ.dirD _),fourierInv_dirD hφ] at e
  rw [← symbol_sq]; exact e.trans (by ring)

end PolyaNeumann

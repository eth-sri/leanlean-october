module

public import RequestProject.RiemannMappingSmoothBoundary
public import RequestProject.ReconBasic
public import RequestProject.ChainRule
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric Filter Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff

theorem lap_eq_euclidean_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    lap f z = Laplacian.laplacian f z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he (v : ℂ) : dirD (dirD f v) v z = fderiv ℝ (fderiv ℝ f) z v v := by
    change fderiv ℝ (fun w => fderiv ℝ f w v) z v = _
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [lap, he, he, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

def riemannMappingDirichletRemainder (F : ℂ → ℂ) (b : smoothTraceTests) (z : ℂ) : ℂ :=
  (riemannMappingGreenCorrection F z : ℂ) - b z

theorem lap_sub_of_contDiffAt {f g : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    lap (fun w => f w - g w) z = lap f z - lap g z := by
  have heq : (fun w => f w - g w) = f + (-1 : ℝ) • g := funext fun w => by simp [sub_eq_add_neg]
  have hadd : Laplacian.laplacian (f + (-1 : ℝ) • g) z = Laplacian.laplacian f z + Laplacian.laplacian ((-1 : ℝ) • g) z :=
    hf.laplacian_add (hg.const_smul (-1 : ℝ))
  rw [lap_eq_euclidean_laplacian (hf.sub hg), heq, hadd, laplacian_smul (-1 : ℝ) hg,
    ← lap_eq_euclidean_laplacian hf, ← lap_eq_euclidean_laplacian hg]
  simp [sub_eq_add_neg]

private def smoothTraceRealPart (b : smoothTraceTests) : smoothTraceTests := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  exact ⟨fun z => ((b z).re : ℂ), L.contDiff.comp b.property.1,
    b.property.2.1.comp_left (show L (0 : ℂ) = 0 by simp [L]), subset_univ _⟩

theorem exists_riemannMapping_zero_boundary_poisson_problem {Ω : Set ℂ}
    (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) (himage : F '' ball (0 : ℂ) 1 = Ω) :
    ∃ b : smoothTraceTests, ∃ u : NeumannH1 Ω,
      ContinuousOn (riemannMappingDirichletRemainder F b) (closure Ω) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (riemannMappingDirichletRemainder F b) Ω ∧
      (∀ z ∈ frontier Ω, riemannMappingDirichletRemainder F b z = 0) ∧
      (h1Value Ω u : ℂ → ℂ) =ᵐ[volume.restrict Ω] riemannMappingDirichletRemainder F b ∧
      (∀ i : Fin 2, (h1Gradient Ω i u : ℂ → ℂ) =ᵐ[volume.restrict Ω]
        dirD (riemannMappingDirichletRemainder F b) (coordDir i)) ∧
      (∀ z ∈ Ω, lap (riemannMappingDirichletRemainder F b) z = -lap (b : ℂ → ℂ) z) ∧
      ∀ φ : ℂ → ℂ, TestFunction Ω φ →
        (∫ z in Ω, ∑ i : Fin 2, dirD (riemannMappingDirichletRemainder F b) (coordDir i) z *
          dirD φ (coordDir i) z) = ∫ z in Ω, lap (b : ℂ → ℂ) z * φ z := by
  obtain ⟨b₀, hbdata⟩ := exists_riemannMappingGreenCorrection_smooth_boundary_data hb hS hsc F hF hinj himage
  let b := smoothTraceRealPart b₀
  obtain ⟨u₀, hu₀, hgu₀⟩ := exists_riemannMappingGreenCorrectionH1 hb hS hsc F hF hinj himage
  let h : ℂ → ℂ := fun z => (riemannMappingGreenCorrection F z : ℂ)
  have hharm : HarmonicOnNhd h Ω :=
    (riemannMappingGreenCorrection_harmonicOnNhd hb hS hsc F hF hinj himage).comp_CLM Complex.ofRealCLM
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) h Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (riemannMappingGreenCorrection_contDiffOn hb hS hsc F hF hinj himage)
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (riemannMappingDirichletRemainder F b) Ω := hs.sub b.property.1.contDiffOn
  have hΔ (z : ℂ) (hz : z ∈ Ω) : lap (riemannMappingDirichletRemainder F b) z = -lap (b : ℂ → ℂ) z := by
    have hh : ContDiffAt ℝ 2 h z := (hharm z hz).1
    exact (lap_sub_of_contDiffAt hh (b.property.1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).trans
      (by rw [lap_eq_euclidean_laplacian hh, (hharm z hz).2.self_of_nhds]; simp)
  refine ⟨b, u₀ - smoothTraceH1 Ω b,
    (Complex.ofRealCLM.continuous.comp_continuousOn (riemannMappingGreenCorrection_continuousOn hb hS hsc F hF hinj himage)).sub b.property.1.continuous.continuousOn,
    hv, fun z hz => by change (riemannMappingGreenCorrection F z : ℂ) - ((b₀ z).re : ℂ) = 0; rw [hbdata z hz, sub_self], ?_, ?_, hΔ, ?_⟩
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (h1Value Ω u₀) (h1Value Ω (smoothTraceH1 Ω b)), hu₀, (smoothTraceTests_memLp Ω b).coeFn_toLp] with z hz hu hbz
    rw [hz, Pi.sub_apply, hu, h1Value_smoothTraceH1, hbz]; rfl
  · intro i; rw [map_sub]
    filter_upwards [Lp.coeFn_sub (h1Gradient Ω i u₀) (h1Gradient Ω i (smoothTraceH1 Ω b)), hgu₀ i,
      (smoothTraceTests_memLp_deriv Ω b i).coeFn_toLp, ae_restrict_mem hS.1.1.measurableSet] with z hz hu hbz hzΩ
    have hd := ((riemannMappingGreenCorrection_contDiffOn hb hS hsc F hF hinj himage).differentiableOn (by simp)).differentiableAt (hS.1.1.mem_nhds hzΩ)
    have hh := (hs.differentiableOn (by simp)).differentiableAt (hS.1.1.mem_nhds hzΩ)
    rw [hz, Pi.sub_apply, hu, h1Gradient_smoothTraceH1, hbz]
    change _ = fderiv ℝ (h - (b : ℂ → ℂ)) z (coordDir i)
    rw [fderiv_sub hh ((b.property.1.differentiable (by simp)) z)]
    have hc : fderiv ℝ h z = Complex.ofRealCLM.comp (fderiv ℝ (riemannMappingGreenCorrection F) z) := by
      change fderiv ℝ (Complex.ofRealCLM ∘ riemannMappingGreenCorrection F) z = _
      rw [fderiv_comp z Complex.ofRealCLM.differentiableAt hd, ContinuousLinearMap.fderiv]
    simp [hc]
  · intro φ hφ
    obtain ⟨G, hG, hGv⟩ := exists_smooth_compact_extension hφ.2.1 hS.1.1 hφ.2.2 hv
    have hibp (i : Fin 2) : (∫ z in Ω, dirD G (coordDir i) z * dirD φ (coordDir i) z) =
        -(∫ z in Ω, dirD (dirD G (coordDir i)) (coordDir i) z * φ z) := by
      have hu := (hG.dirD (coordDir i)).memLp' 2 (μ := volume.restrict Ω)
      have hg (j : Fin 2) := ((hG.dirD (coordDir i)).dirD (coordDir j)).memLp' 2 (μ := volume.restrict Ω)
      have hw := isWeakGradient_of_smooth (hG.dirD (coordDir i)).1 hu hg φ hφ i
      have hl : (fun z => (hu.toLp _ : L2 Ω) z * dirD φ (coordDir i) z) =ᵐ[volume.restrict Ω]
          fun z => dirD G (coordDir i) z * dirD φ (coordDir i) z := by filter_upwards [hu.coeFn_toLp] with z hz; rw [hz]
      have hr : (fun z => ((hg i).toLp _ : L2 Ω) z * φ z) =ᵐ[volume.restrict Ω]
          fun z => dirD (dirD G (coordDir i)) (coordDir i) z * φ z := by filter_upwards [(hg i).coeFn_toLp] with z hz; rw [hz]
      change (∫ z in Ω, (hu.toLp _ : L2 Ω) z * dirD φ (coordDir i) z) = -(∫ z in Ω, ((hg i).toLp _ : L2 Ω) z * φ z) at hw
      rw [integral_congr_ae hl, integral_congr_ae hr] at hw; exact hw
    have hfirst (z : ℂ) (i : Fin 2) : dirD (riemannMappingDirichletRemainder F b) (coordDir i) z * dirD φ (coordDir i) z =
        dirD G (coordDir i) z * dirD φ (coordDir i) z := by
      by_cases hz : z ∈ tsupport φ
      · rw [show dirD G (coordDir i) z = dirD (riemannMappingDirichletRemainder F b) (coordDir i) z from
          congrArg (fun A : ℂ →L[ℝ] ℂ => A (coordDir i)) ((hGv z hz).fderiv_eq (𝕜 := ℝ))]
      · simp [dirD, fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
    have hsecond (z : ℂ) : lap G z * φ z = lap (riemannMappingDirichletRemainder F b) z * φ z := by
      by_cases hz : z ∈ tsupport φ
      · have hdd (v : ℂ) : dirD (dirD G v) v z = dirD (dirD (riemannMappingDirichletRemainder F b) v) v z :=
          congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (((hGv z hz).fderiv (𝕜 := ℝ)).fun_comp (fun A : ℂ →L[ℝ] ℂ => A v) |>.fderiv_eq (𝕜 := ℝ))
        rw [lap, lap, hdd 1, hdd Complex.I]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    calc (∫ z in Ω, ∑ i : Fin 2, dirD (riemannMappingDirichletRemainder F b) (coordDir i) z * dirD φ (coordDir i) z)
        = ∫ z in Ω, ∑ i : Fin 2, dirD G (coordDir i) z * dirD φ (coordDir i) z := by
          simp_rw [hfirst]
      _ = ∑ i : Fin 2, ∫ z in Ω, dirD G (coordDir i) z * dirD φ (coordDir i) z :=
          integral_finset_sum _ fun i _ => ((hG.dirD (coordDir i)).memLp' 2).integrable_mul ((hφ.dirD (coordDir i)).memLp' 2)
      _ = -(∫ z in Ω, lap G z * φ z) := by
          simp_rw [hibp, Fin.sum_univ_two, lap, add_mul]
          simp only [coordDir, Matrix.cons_val_zero, Matrix.cons_val_one]
          have h1 : IntegrableOn (fun z => dirD (dirD G 1) 1 z * φ z) Ω := (((hG.dirD 1).dirD 1).memLp' 2).integrable_mul (hφ.memLp' 2)
          have h2 : IntegrableOn (fun z => dirD (dirD G Complex.I) Complex.I z * φ z) Ω := (((hG.dirD Complex.I).dirD Complex.I).memLp' 2).integrable_mul (hφ.memLp' 2)
          rw [integral_add h1 h2]; ring
      _ = -(∫ z in Ω, lap (riemannMappingDirichletRemainder F b) z * φ z) := by simp_rw [hsecond]
      _ = ∫ z in Ω, lap (b : ℂ → ℂ) z * φ z := by
          rw [integral_congr_ae (by filter_upwards [ae_restrict_mem hS.1.1.measurableSet] with z hz; rw [hΔ z hz, neg_mul]),
            integral_neg, neg_neg]

def smoothDirichletGraphShear (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  z + (f z.re : ℂ) * Complex.I

@[simp] theorem smoothDirichletGraphShear_re (f : ℝ → ℝ) (z : ℂ) :
    (smoothDirichletGraphShear f z).re = z.re := by simp [smoothDirichletGraphShear]

@[simp] theorem smoothDirichletGraphShear_im (f : ℝ → ℝ) (z : ℂ) :
    (smoothDirichletGraphShear f z).im = z.im + f z.re := by simp [smoothDirichletGraphShear]

def smoothDirichletGraphChart (p c : ℂ) (hc : c ≠ 0) (f : ℝ → ℝ) (hf : Continuous f) : ℂ ≃ₜ ℂ :=
  ({ toFun := smoothDirichletGraphShear f
     invFun := fun z => z - (f z.re : ℂ) * Complex.I
     left_inv := fun z => by apply Complex.ext <;> simp [smoothDirichletGraphShear]
     right_inv := fun z => by apply Complex.ext <;> simp [smoothDirichletGraphShear]
     continuous_toFun := continuous_id.add ((Complex.ofRealCLM.continuous.comp (hf.comp Complex.continuous_re)).mul continuous_const)
     continuous_invFun := continuous_id.sub ((Complex.ofRealCLM.continuous.comp (hf.comp Complex.continuous_re)).mul continuous_const) } : ℂ ≃ₜ ℂ).trans
    ((Homeomorph.mulRight₀ c hc).symm.trans (Homeomorph.addLeft p))

@[simp] theorem smoothDirichletGraphChart_apply (p c : ℂ) (hc : c ≠ 0) (f : ℝ → ℝ) (hf : Continuous f) (z : ℂ) :
    smoothDirichletGraphChart p c hc f hf z = p + smoothDirichletGraphShear f z / c := by
  simp only [smoothDirichletGraphChart, Homeomorph.trans_apply, Homeomorph.mulRight₀_symm_apply,
    Homeomorph.coe_addLeft, div_eq_mul_inv]; rfl

private theorem graphShear_lipschitz {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    LipschitzWith (K + 1) (smoothDirichletGraphShear f) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one]
    have hre : ‖z.re - w.re‖ ≤ ‖z - w‖ := by simpa only [Real.norm_eq_abs, Complex.sub_re] using Complex.abs_re_le_norm (z - w)
    have hfw : ‖((f z.re - f w.re : ℝ) : ℂ) * Complex.I‖ ≤ (K : ℝ) * ‖z - w‖ := by
      simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one] using
        (hf.norm_sub_le z.re w.re).trans (mul_le_mul_of_nonneg_left hre K.coe_nonneg)
    have heq : smoothDirichletGraphShear f z - smoothDirichletGraphShear f w = (z - w) + ((f z.re - f w.re : ℝ) : ℂ) * Complex.I := by
      simp only [smoothDirichletGraphShear, Complex.ofReal_sub]; ring
    rw [heq]; linarith [norm_add_le (z - w) (((f z.re - f w.re : ℝ) : ℂ) * Complex.I)]

theorem smoothDirichletGraphChart_contDiff (p c : ℂ) (hc : c ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothDirichletGraphChart p c hc f hf.continuous) :=
  contDiff_const.add ((contDiff_id.add ((Complex.ofRealCLM.contDiff.comp (hf.comp Complex.reCLM.contDiff)).mul contDiff_const)).div_const c)

theorem exists_smoothDomain_flattening_rectangle {Ω : Set ℂ} (hS : IsSmoothDomain Ω) {p : ℂ} (hp : p ∈ frontier Ω) :
    ∃ (c : ℂ) (hc : c ≠ 0) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
      (K : NNReal) (a b : ℝ),
      ‖c‖ = 1 ∧ LipschitzWith K f ∧ f 0 = 0 ∧ 0 < a ∧ 0 < b ∧
      ∀ z : ℂ, |z.re| < a → |z.im| < b →
        (smoothDirichletGraphChart p c hc f hf.continuous z ∈ Ω ↔ 0 < z.im) := by
  obtain ⟨c, r, h, K, f, hc₁, hr, hh, hf, hLip, hf₀, _, hchart⟩ := hS.2 p hp
  have hc : c ≠ 0 := fun h0 => by simp [h0] at hc₁
  have hden : 0 < 4 * ((K : ℝ) + 1) := by positivity
  refine ⟨c, hc, f, hf, K, min r (h / (4 * ((K : ℝ) + 1))), h / 4, hc₁, hLip, hf₀, lt_min hr (div_pos hh hden), div_pos hh (by norm_num), ?_⟩
  intro z hzre hzim
  have hscale : 4 * ((K : ℝ) + 1) * |z.re| < h := by
    simpa only [mul_comm] using (lt_div_iff₀ hden).mp (hzre.trans_le (min_le_right _ _))
  have hfz : |f z.re| ≤ (K : ℝ) * |z.re| := by simpa only [hf₀, sub_zero, Real.norm_eq_abs] using hLip.norm_sub_le z.re 0
  have hy : |z.im + f z.re| < h := by linarith [abs_add_le z.im (f z.re), abs_nonneg z.re]
  have hrot : c * (smoothDirichletGraphChart p c hc f hf.continuous z - p) = smoothDirichletGraphShear f z := by
    rw [smoothDirichletGraphChart_apply]; field_simp [hc]; ring
  simpa only [hrot, smoothDirichletGraphShear_re, smoothDirichletGraphShear_im, lt_add_iff_pos_left] using
    hchart (smoothDirichletGraphChart p c hc f hf.continuous z)
      (by simpa only [hrot, smoothDirichletGraphShear_re] using hzre.trans_le (min_le_left _ _))
      (by simpa only [hrot, smoothDirichletGraphShear_im] using hy)

theorem smoothDirichletGraphChart_mem_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (p c : ℂ) (hc : c ≠ 0) (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hb : 0 < b)
    (hchart : ∀ z : ℂ, |z.re| < a → |z.im| < b → (smoothDirichletGraphChart p c hc f hf z ∈ Ω ↔ 0 < z.im))
    {x : ℝ} (hx : |x| < a) :
    smoothDirichletGraphChart p c hc f hf (x : ℂ) ∈ frontier Ω := by
  let Ψ := smoothDirichletGraphChart p c hc f hf
  have hcurve : Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    simpa using ((tendsto_const_nhds.add ((Complex.ofRealCLM.continuous.tendsto 0).mul_const Complex.I)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 ((x : ℂ) + (0 : ℂ) * Complex.I)))
  rw [hΩ.frontier_eq]
  refine ⟨mem_closure_of_tendsto ((Ψ.continuous.tendsto (x : ℂ)).comp hcurve) ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with t ht htb
    exact (hchart _ (by simpa using hx) (by simpa [abs_of_pos (show 0 < t from ht)] using htb)).mpr (by simpa using ht)
  · simpa using (hchart (x : ℂ) (by simpa using hx) (by simpa using hb)).not.mpr (by simp)

theorem smoothDirichletGraphChart_zero_boundary {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (p c : ℂ) (hc : c ≠ 0) (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hb : 0 < b)
    (hchart : ∀ z : ℂ, |z.re| < a → |z.im| < b → (smoothDirichletGraphChart p c hc f hf z ∈ Ω ↔ 0 < z.im))
    (v : ℂ → ℂ) (hv : ∀ z ∈ frontier Ω, v z = 0) {x : ℝ} (hx : |x| < a) :
    v (smoothDirichletGraphChart p c hc f hf (x : ℂ)) = 0 :=
  hv _ (smoothDirichletGraphChart_mem_frontier hΩ p c hc f hf hb hchart hx)

theorem smoothDirichletGraphChart_pullback_memLp {Ω U : Set ℂ}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (p c : ℂ) (hc : c ≠ 0) (hc₁ : ‖c‖ = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : NNReal} (hLip : LipschitzWith K f)
    (himage : smoothDirichletGraphChart p c hc f hf.continuous '' U ⊆ Ω)
    {v : ℂ → ℂ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v Ω)
    (hm : MemLp v 2 (volume.restrict Ω))
    (hg : ∀ i : Fin 2, MemLp (dirD v (coordDir i)) 2 (volume.restrict Ω)) :
    MemLp (fun z => v (smoothDirichletGraphChart p c hc f hf.continuous z)) 2 (volume.restrict U) ∧
    ∀ i : Fin 2, MemLp (dirD (fun z => v (smoothDirichletGraphChart p c hc f hf.continuous z)) (coordDir i)) 2 (volume.restrict U) := by
  let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
  have hK : 0 < K + 1 := by positivity
  have hΨ : LipschitzOnWith (K + 1) Ψ U := (LipschitzWith.of_dist_le_mul fun z w => by
    have heq : Ψ z - Ψ w = (smoothDirichletGraphShear f z - smoothDirichletGraphShear f w) / c := by
      simp only [Ψ, smoothDirichletGraphChart_apply]; ring
    simpa only [dist_eq_norm, heq, norm_div, hc₁, div_one] using (graphShear_lipschitz hLip).dist_le_mul z w).lipschitzOnWith
  have hΨinv : LipschitzOnWith (K + 1) Ψ.symm (Ψ '' U) := (LipschitzWith.of_dist_le_mul fun z w => by
    have hs := (graphShear_lipschitz hLip.neg).dist_le_mul ((-p + z) * c) ((-p + w) * c)
    have hsym (u : ℂ) : Ψ.symm u = smoothDirichletGraphShear (-f) ((-p + u) * c) := by
      change (-p + u) * c - (f ((-p + u) * c).re : ℂ) * Complex.I = _; simp [smoothDirichletGraphShear, sub_eq_add_neg]
    have heq : (-p + z) * c - (-p + w) * c = (z - w) * c := by ring
    simpa only [hsym, dist_eq_norm, heq, norm_mul, hc₁, mul_one] using hs).lipschitzOnWith
  have hm' := hm.mono_measure (Measure.restrict_mono_set volume himage)
  have hg' (i : Fin 2) := (hg i).mono_measure (Measure.restrict_mono_set volume himage)
  refine ⟨memLp_comp_bilip' hU hK hΨ hΨinv hm', fun i => ?_⟩
  let G : Fin 2 → L2 (Ψ '' U) := fun j => (hg' j).toLp _
  refine (memLp_chainGrad hU hK hΨ hΨinv G i).ae_eq ?_
  filter_upwards [ae_all_iff.mpr fun j => (quasiMeasurePreserving_restrict hΨinv).ae (hg' j).coeFn_toLp,
    ae_restrict_mem hU.measurableSet] with z hz hzU
  have hdv := (hv.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (himage (mem_image_of_mem Ψ hzU)))
  have hdΨ := ((smoothDirichletGraphChart_contDiff p c hc hf).differentiable (by simp)) z
  change chainGrad Ψ (fun j => (G j : ℂ → ℂ)) i z = fderiv ℝ (v ∘ Ψ) z (coordDir i)
  rw [fderiv_comp z hdv hdΨ, ContinuousLinearMap.comp_apply, clm_apply_eq_sum_coordRe]
  dsimp only [G]; simp only [chainGrad, smul_eq_mul, hz, dirD]

def smoothDirichletHalfBox (a b : ℝ) : Set ℂ := {z | |z.re| < a ∧ 0 < z.im ∧ z.im < b}
def smoothDirichletClosedHalfBox (a b : ℝ) : Set ℂ := {z | |z.re| ≤ a ∧ 0 ≤ z.im ∧ z.im ≤ b}

theorem isOpen_smoothDirichletHalfBox (a b : ℝ) : IsOpen (smoothDirichletHalfBox a b) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

def smoothDirichletGraphDifferential (d : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + (d • Complex.reCLM).smulRight Complex.I

@[simp] theorem smoothDirichletGraphDifferential_apply (d : ℝ) (w : ℂ) :
    smoothDirichletGraphDifferential d w = w + (d * w.re) • Complex.I := by
  simp [smoothDirichletGraphDifferential]

theorem smoothDirichletGraphChart_hasFDerivAt (p c : ℂ) (hc : c ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    HasFDerivAt (smoothDirichletGraphChart p c hc f hf.continuous)
      (c⁻¹ • smoothDirichletGraphDifferential (deriv f z.re)) z := by
  have hd : HasFDerivAt (smoothDirichletGraphShear f) (smoothDirichletGraphDifferential (deriv f z.re)) z := by
    have h := (hasFDerivAt_id z).add ((((hf.differentiable (by simp)) z.re).hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).smul_const Complex.I)
    simp only [smoothDirichletGraphDifferential, smoothDirichletGraphShear, Function.comp_apply, Complex.real_smul, Function.comp_def] at h ⊢
    exact h
  convert (hd.mul_const c⁻¹).const_add p using 1
  funext x; simp only [smoothDirichletGraphChart_apply, div_eq_mul_inv]

theorem smoothDirichletGraphChart_fderiv_apply (p c : ℂ) (hc : c ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z w : ℂ) :
    fderiv ℝ (smoothDirichletGraphChart p c hc f hf.continuous) z w =
      c⁻¹ * (w + (deriv f z.re * w.re) • Complex.I) := by
  rw [(smoothDirichletGraphChart_hasFDerivAt p c hc hf z).fderiv]; simp

theorem smoothDirichletGraphChart_pullback_gradient (p c : ℂ) (hc : c ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {v : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (smoothDirichletGraphChart p c hc f hf.continuous z)) :
    (let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
     let u := v ∘ Ψ
     dirD u 1 z - ((deriv f z.re : ℝ) : ℂ) * dirD u Complex.I z = fderiv ℝ v (Ψ z) (1 / c)) ∧
    dirD (v ∘ smoothDirichletGraphChart p c hc f hf.continuous) Complex.I z =
      fderiv ℝ v (smoothDirichletGraphChart p c hc f hf.continuous z) (Complex.I / c) := by
  let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
  let T := fderiv ℝ v (Ψ z); let d := deriv f z.re
  have hchain (w : ℂ) : dirD (v ∘ Ψ) w z = T (c⁻¹ * (w + (d * w.re) • Complex.I)) := by
    change fderiv ℝ (v ∘ Ψ) z w = _
    rw [fderiv_comp z hv (smoothDirichletGraphChart_hasFDerivAt p c hc hf z).differentiableAt,
      ContinuousLinearMap.comp_apply, smoothDirichletGraphChart_fderiv_apply p c hc hf z w]
  have hI : dirD (v ∘ Ψ) Complex.I z = T (Complex.I / c) := by
    rw [hchain]; simp [div_eq_mul_inv, mul_comm]
  have h1 : dirD (v ∘ Ψ) 1 z = T (1 / c) + d • T (Complex.I / c) := by
    rw [hchain, show c⁻¹ * ((1 : ℂ) + (d * (1 : ℂ).re) • Complex.I) = (1 / c : ℂ) + d • (Complex.I / c) by
      simp [Complex.real_smul, div_eq_mul_inv]; ring, map_add, map_smul]
  exact ⟨by change dirD (v ∘ Ψ) 1 z - (d : ℂ) * dirD (v ∘ Ψ) Complex.I z = T (1 / c); rw [h1, hI, Complex.real_smul, add_sub_cancel_right], hI⟩

theorem smoothDirichletGraph_complex_energy_bounds {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (t : ℝ) (x y : ℂ) :
    (‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * (1 + (K : ℝ) ^ 2)) ≤
      ‖x - ((deriv f t : ℝ) : ℂ) * y‖ ^ 2 + ‖y‖ ^ 2 ∧
    ‖x - ((deriv f t : ℝ) : ℂ) * y‖ ^ 2 + ‖y‖ ^ 2 ≤
      2 * (1 + (K : ℝ) ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let d := deriv f t
  have hd₂ : d ^ 2 ≤ (K : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) K.coe_nonneg).mpr
      (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hf (x₀ := t))
  have hreal (a b : ℝ) : a ^ 2 + b ^ 2 ≤ 2 * (1 + (K : ℝ) ^ 2) * ((a - d * b) ^ 2 + b ^ 2) ∧
      (a - d * b) ^ 2 + b ^ 2 ≤ 2 * (1 + (K : ℝ) ^ 2) * (a ^ 2 + b ^ 2) :=
    ⟨by nlinarith [sq_nonneg (a - 2 * d * b), sq_nonneg b, mul_nonneg (sq_nonneg d) (sq_nonneg (a - d * b)),
          mul_nonneg (sub_nonneg.mpr hd₂) (add_nonneg (sq_nonneg (a - d * b)) (sq_nonneg b))],
     by nlinarith [sq_nonneg (a + d * b), mul_nonneg (sq_nonneg d) (sq_nonneg a), sq_nonneg b,
          mul_nonneg (sub_nonneg.mpr hd₂) (add_nonneg (sq_nonneg a) (sq_nonneg b))]⟩
  have heq : ‖x - (d : ℂ) * y‖ ^ 2 + ‖y‖ ^ 2 = ((x.re - d * y.re) ^ 2 + y.re ^ 2) + ((x.im - d * y.im) ^ 2 + y.im ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = (x.re ^ 2 + y.re ^ 2) + (x.im ^ 2 + y.im ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨r1, r2⟩ := hreal x.re y.re; obtain ⟨i1, i2⟩ := hreal x.im y.im
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by rw [heq, hxy]; linarith), by rw [heq, hxy]; linarith⟩

theorem dirichlet_zero_endpoint_norm_sq_le {b : ℝ}
    {v dv : ℝ → ℂ} (hv : ContinuousOn v (Icc 0 b)) (hv₀ : v 0 = 0)
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt v (dv t) t)
    (hm : MemLp dv 2 (volume.restrict (Ioc 0 b))) {t : ℝ} (ht : t ∈ Ioc 0 b) :
    ‖v t‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖dv s‖ ^ 2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  have hm' : MemLp dv 2 μ := hm.mono_measure (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl ht.2))
  have hvc := hv.mono (Icc_subset_Icc le_rfl ht.2)
  have hprim : v t = ∫ s in (0 : ℝ)..t, dv s := by
    have hl := hvc 0 ⟨le_rfl, ht.1.le⟩; rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE ht.1] at hl
    have hr := hvc t ⟨ht.1.le, le_rfl⟩; rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE ht.1] at hr
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.1
      (fun s hs => hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr (hm'.integrable (by norm_num)))
      (hl.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)) (hr.mono_left (nhdsWithin_mono t Iio_subset_Iic_self))
    rw [hv₀, sub_zero] at h; exact h.symm
  have h1 : MemLp (fun _ : ℝ => (1 : ℂ)) 2 μ := memLp_const 1
  have hi : (∫ s in (0 : ℝ)..t, dv s) = inner ℂ (h1.toLp _) (hm'.toLp _) := by
    rw [intervalIntegral.integral_of_le ht.1.le, L2.inner_def]
    exact integral_congr_ae (by filter_upwards [h1.coeFn_toLp, hm'.coeFn_toLp] with s h₁ h₂; simp only [h₁, h₂, RCLike.inner_apply, map_one, mul_one])
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (hi ▸ norm_inner_le_norm (h1.toLp _) (hm'.toLp _))
  rw [mul_pow, norm_sq_toLp_eq_integral, norm_sq_toLp_eq_integral] at hsq
  simpa [hprim, μ, Measure.real, ht.1.le, intervalIntegral.integral_of_le ht.1.le] using hsq

theorem dirichlet_halfBox_vertical_hasDerivAt {a b : ℝ} {v : ℂ → ℂ}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) v (smoothDirichletHalfBox a b))
    {x y : ℝ} (hx : |x| < a) (hy : y ∈ Ioo 0 b) :
    HasDerivAt (fun s : ℝ => v ((x : ℂ) + (s : ℂ) * Complex.I))
      (dirD v Complex.I ((x : ℂ) + (y : ℂ) * Complex.I)) y :=
  ((hs.differentiableOn (by simp)).differentiableAt ((isOpen_smoothDirichletHalfBox a b).mem_nhds
    (by simpa [smoothDirichletHalfBox] using (⟨hx, hy.1, hy.2⟩ : |x| < a ∧ 0 < y ∧ y < b)))).hasFDerivAt.comp_hasDerivAt y
    (by simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x : ℂ))

private theorem halfBox_real_prod_aux (a b : ℝ) :
    (∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∧
    Complex.measurableEquivRealProd.symm ⁻¹' smoothDirichletHalfBox a b = Ioo (-a) a ×ˢ Ioo (0 : ℝ) b :=
  ⟨fun p => by apply Complex.ext <;> simp, by ext ⟨x, y⟩; simp [smoothDirichletHalfBox, abs_lt, and_assoc]⟩

theorem dirichlet_halfBox_sq_integrable_real_prod {a b : ℝ} {g : ℂ → ℂ}
    (hg : MemLp g 2 (volume.restrict (smoothDirichletHalfBox a b))) :
    Integrable (fun p : ℝ × ℝ => ‖g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ 2)
      ((volume.restrict (Ioo (-a) a)).prod (volume.restrict (Ioo (0 : ℝ) b))) := by
  obtain ⟨he, hpre⟩ := halfBox_real_prod_aux a b
  have hprod := ((Complex.volume_preserving_equiv_real_prod.symm _).integrableOn_comp_preimage
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr (hg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  rw [hpre, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
  simpa only [Function.comp_def, he] using hprod

theorem dirichlet_halfBox_sq_integral_eq_real_prod {a b : ℝ} (hb : 0 < b)
    {g : ℂ → ℂ} (hg : MemLp g 2 (volume.restrict (smoothDirichletHalfBox a b))) :
    (∫ z in smoothDirichletHalfBox a b, ‖g z‖ ^ 2) =
      ∫ x in Ioo (-a) a, ∫ t in (0 : ℝ)..b, ‖g ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  let e := Complex.measurableEquivRealProd.symm
  obtain ⟨he, hpre⟩ := halfBox_real_prod_aux a b
  have hmeas := (isOpen_smoothDirichletHalfBox a b).measurableSet
  have hi := (Complex.volume_preserving_equiv_real_prod.symm _).integral_comp e.measurableEmbedding
    ((smoothDirichletHalfBox a b).indicator (fun z => ‖g z‖ ^ 2))
  rw [show (fun p => (smoothDirichletHalfBox a b).indicator (fun z => ‖g z‖ ^ 2) (e p)) =
      (e ⁻¹' smoothDirichletHalfBox a b).indicator (fun p => ‖g (e p)‖ ^ 2) from
      funext fun p => by by_cases hz : e p ∈ smoothDirichletHalfBox a b <;> simp [hz],
    integral_indicator (hmeas.preimage e.measurable), integral_indicator hmeas, hpre,
    Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [← hi]
  simpa only [e, he, intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    using integral_prod (fun p : ℝ × ℝ => ‖g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ 2) (dirichlet_halfBox_sq_integrable_real_prod hg)

def dirichletNormalCutoff (ε : ℝ) (z : ℂ) : ℂ :=
  (Real.smoothTransition (z.im / ε - 1) : ℂ)

private theorem cutoff_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (dirichletNormalCutoff ε) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp ((Complex.imCLM.contDiff.div_const ε).sub contDiff_const))

private theorem cutoff_norm_le (ε : ℝ) (z : ℂ) : ‖dirichletNormalCutoff ε z‖ ≤ 1 := by
  rw [dirichletNormalCutoff, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem cutoff_eq_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z.im ≤ ε) : dirichletNormalCutoff ε z = 0 := by
  have ht : z.im / ε - 1 ≤ 0 := by linarith [(div_le_one hε).mpr hz]
  simp [dirichletNormalCutoff, Real.smoothTransition.zero_of_nonpos ht]

private theorem cutoff_eq_one {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 2 * ε ≤ z.im) : dirichletNormalCutoff ε z = 1 := by
  have ht : 1 ≤ z.im / ε - 1 := by linarith [(le_div_iff₀ hε).mpr hz]
  simp [dirichletNormalCutoff, Real.smoothTransition.one_of_one_le ht]

private theorem smoothTransition_deriv_zero {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : deriv Real.smoothTransition t = 0 :=
  ht.elim
    (fun h => (show IsLocalMin Real.smoothTransition t from by
      change ∀ᶠ s in 𝓝 t, Real.smoothTransition t ≤ Real.smoothTransition s
      rw [Real.smoothTransition.zero_of_nonpos h]; exact Eventually.of_forall Real.smoothTransition.nonneg).deriv_eq_zero)
    (fun h => (show IsLocalMax Real.smoothTransition t from by
      change ∀ᶠ s in 𝓝 t, Real.smoothTransition s ≤ Real.smoothTransition t
      rw [Real.smoothTransition.one_of_one_le h]; exact Eventually.of_forall Real.smoothTransition.le_one).deriv_eq_zero)

private theorem cutoff_fderiv (ε : ℝ) (z w : ℂ) :
    fderiv ℝ (dirichletNormalCutoff ε) z w = ((deriv Real.smoothTransition (z.im / ε - 1) / ε * w.im : ℝ) : ℂ) := by
  have hi : HasFDerivAt (fun u : ℂ => u.im / ε - 1) (ε⁻¹ • Complex.imCLM) z := by
    have h := ((Complex.imCLM.hasFDerivAt (x := z)).mul_const ε⁻¹).sub_const 1
    simp only [div_eq_mul_inv] at h ⊢; exact h
  have ht := ((show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by norm_num)) (z.im / ε - 1)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z (ht.hasDerivAt.comp_hasFDerivAt z hi)
  have hd' : HasFDerivAt (dirichletNormalCutoff ε)
      (Complex.ofRealCLM.comp (deriv Real.smoothTransition (z.im / ε - 1) • (ε⁻¹ • Complex.imCLM))) z := hd
  rw [hd'.fderiv]; simp [div_eq_mul_inv, mul_assoc]

@[simp] theorem dirD_dirichletNormalCutoff_one (ε : ℝ) (z : ℂ) :
    dirD (dirichletNormalCutoff ε) 1 z = 0 := by simp [dirD, cutoff_fderiv]

private theorem cutoff_product_dirD {a b : ℝ} (ε : ℝ) {v : ℂ → ℂ}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) v (smoothDirichletHalfBox a b)) {z : ℂ} (hz : z ∈ smoothDirichletHalfBox a b) (w : ℂ) :
    dirD (fun u => dirichletNormalCutoff ε u * v u) w z =
      dirichletNormalCutoff ε z * dirD v w z + dirD (dirichletNormalCutoff ε) w z * v z := by
  have hc := (cutoff_contDiff ε).differentiable (by simp) z
  have hv := (hs.differentiableOn (by simp)).differentiableAt ((isOpen_smoothDirichletHalfBox a b).mem_nhds hz)
  change (fderiv ℝ (dirichletNormalCutoff ε * v) z) w = _
  rw [fderiv_mul hc hv]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dirD]; ring

theorem dirichletNormalCutoff_weight_error_energy_tendsto_zero {a b : ℝ} {g : ℂ → ℂ}
    (hg : MemLp g 2 (volume.restrict (smoothDirichletHalfBox a b))) :
    Tendsto (fun ε : ℝ => ∫ z in smoothDirichletHalfBox a b, ‖(dirichletNormalCutoff ε z - 1) * g z‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := volume.restrict (smoothDirichletHalfBox a b)
  simpa only [integral_zero] using MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun ε z => ‖(dirichletNormalCutoff ε z - 1) * g z‖ ^ 2) (f := fun _ : ℂ => (0 : ℝ)) (fun z => 4 * ‖g z‖ ^ 2)
    (Eventually.of_forall fun ε => ((((cutoff_contDiff ε).continuous.sub continuous_const).aestronglyMeasurable.mul hg.aestronglyMeasurable).norm).pow 2)
    (Eventually.of_forall fun ε => Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hn : ‖dirichletNormalCutoff ε z - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [cutoff_norm_le ε z])
      nlinarith [sq_nonneg ‖g z‖, (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr hn])
    ((hg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul 4)
    (by
      filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox a b).measurableSet] with z hz
      have h1 : Tendsto (fun ε : ℝ => dirichletNormalCutoff ε z) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (half_pos hz.2.1)).filter_mono nhdsWithin_le_nhds] with ε hε hεz; exact (cutoff_eq_one hε (by linarith)).symm)
      simpa using (((h1.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul (tendsto_const_nhds (x := g z))).norm.pow 2))

theorem dirichletNormalCutoff_testFunction {a b ε : ℝ} (hε : 0 < ε)
    (η : smoothTraceTests) (hη : tsupport (η : ℂ → ℂ) ⊆ {z : ℂ | |z.re| < a ∧ z.im < b})
    {v : ℂ → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) v (smoothDirichletHalfBox a b)) :
    TestFunction (smoothDirichletHalfBox a b) (fun z => η z * dirichletNormalCutoff ε z * v z) := by
  let w : ℂ → ℂ := fun z => η z * dirichletNormalCutoff ε z * v z
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, η.property.2.1.mul_right.mul_right, fun z hz => ?_⟩
  · by_cases hz : z ∈ smoothDirichletHalfBox a b
    · exact (η.property.1.contDiffAt.mul (cutoff_contDiff ε).contDiffAt).mul (hs.contDiffAt ((isOpen_smoothDirichletHalfBox a b).mem_nhds hz))
    · refine (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℂ => (0 : ℂ))).contDiffAt.congr_of_eventuallyEq ?_
      by_cases hzε : z.im < ε
      · filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hzε] with u hu
        simp [w, cutoff_eq_zero hε hu.le]
      · have hzη : z ∉ tsupport (η : ℂ → ℂ) := fun h => hz ⟨(hη h).1, hε.trans_le (le_of_not_gt hzε), (hη h).2⟩
        filter_upwards [(isClosed_tsupport (η : ℂ → ℂ)).isOpen_compl.mem_nhds hzη] with u hu
        simp [w, image_eq_zero_of_notMem_tsupport hu]
  · have hheight : tsupport w ⊆ {z : ℂ | ε ≤ z.im} := closure_minimal
      (fun u hu => by by_contra h; exact hu (by simp [w, cutoff_eq_zero hε (le_of_not_ge h)])) (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨hx, hy⟩ := hη ((tsupport_mul_subset_left.trans tsupport_mul_subset_left) hz)
    exact ⟨hx, hε.trans_le (hheight hz), hy⟩

theorem dirichletNormalCutoff_normal_gradient_error_energy_tendsto_zero {a b : ℝ}
    (hb : 0 < b) {v : ℂ → ℂ}
    (hv : ContinuousOn v (smoothDirichletClosedHalfBox a b))
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) v (smoothDirichletHalfBox a b))
    (hz : ∀ x : ℝ, |x| < a → v (x : ℂ) = 0)
    (hm : MemLp v 2 (volume.restrict (smoothDirichletHalfBox a b)))
    (hg : MemLp (dirD v Complex.I) 2 (volume.restrict (smoothDirichletHalfBox a b))) :
    Tendsto (fun ε : ℝ => ∫ z in smoothDirichletHalfBox a b,
      ‖dirD (fun u => dirichletNormalCutoff ε u * v u) Complex.I z - dirD v Complex.I z‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := volume.restrict (smoothDirichletHalfBox a b)
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    ((show ContDiff ℝ 2 Real.smoothTransition from Real.smoothTransition.contDiff).continuous_deriv (by norm_num)).continuousOn
  let C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC (t : ℝ) : ‖deriv Real.smoothTransition t‖ ≤ C := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hC₀ t ht).trans (le_max_left _ _)
    · rw [smoothTransition_deriv_zero (by simp only [mem_Icc, not_and_or, not_le] at ht; exact ht.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)), norm_zero]; exact hC0
  have hCdI {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖dirD (dirichletNormalCutoff ε) Complex.I z‖ ≤ C / ε := by
    rw [dirD, cutoff_fderiv, Complex.I_im, mul_one, Complex.norm_real, norm_div, Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right (hC _) hε.le
  have hBmem {ε : ℝ} (hε : 0 < ε) : MemLp (fun z => dirD (dirichletNormalCutoff ε) Complex.I z * v z) 2 μ :=
    hm.of_le_mul (c := C / ε) ((((cutoff_contDiff ε).fderiv_right (m := (⊤ : ℕ∞)) le_rfl).continuous.clm_apply continuous_const).aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCdI hε z) (norm_nonneg _))
  have hslice_dv : ∀ᵐ (x : ℝ) ∂volume.restrict (Ioo (-a) a), MemLp (fun y : ℝ => dirD v Complex.I ((x : ℂ) + (y : ℂ) * Complex.I)) 2 (volume.restrict (Ioc 0 b)) := by
    filter_upwards [(dirichlet_halfBox_sq_integrable_real_prod hg).prod_right_ae] with x hx
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (memLp_two_iff_integrable_sq_norm (((measurable_fderiv_apply_const ℝ v Complex.I).comp
      (continuous_const.add (Complex.ofRealCLM.continuous.mul continuous_const)).measurable).aestronglyMeasurable)).mpr hx
  have hB : Tendsto (fun ε : ℝ => ∫ z in smoothDirichletHalfBox a b, ‖dirD (dirichletNormalCutoff ε) Complex.I z * v z‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let maj : ℝ → ℝ := fun x => 4 * C ^ 2 * ∫ t in (0 : ℝ)..b, ‖dirD v Complex.I ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
    have hmaj : Integrable maj (volume.restrict (Ioo (-a) a)) := by
      have hi : Integrable (fun x : ℝ => ∫ t in (0 : ℝ)..b, ‖dirD v Complex.I ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) (volume.restrict (Ioo (-a) a)) := by
        simpa only [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo] using
          (dirichlet_halfBox_sq_integrable_real_prod hg).integral_prod_left
      exact hi.const_mul (4 * C ^ 2)
    have hslice_le {x : ℝ} (hx : |x| < a) (hmL : MemLp (fun y : ℝ => dirD v Complex.I ((x : ℂ) + (y : ℂ) * Complex.I)) 2 (volume.restrict (Ioc 0 b)))
        {ε : ℝ} (hε0 : 0 < ε) (h2εb : 2 * ε ≤ b) :
        (∫ t in (0 : ℝ)..b, ‖dirD (dirichletNormalCutoff ε) Complex.I ((x : ℂ) + (t : ℂ) * Complex.I) * v ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          4 * C ^ 2 * ∫ t in (0 : ℝ)..(2 * ε), ‖dirD v Complex.I ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      let L : ℝ → ℂ := fun t => (x : ℂ) + (t : ℂ) * Complex.I
      have hLc : Continuous L := continuous_const.add (Complex.ofRealCLM.continuous.mul continuous_const)
      have hvL := hv.comp hLc.continuousOn (show MapsTo L (Icc 0 b) (smoothDirichletClosedHalfBox a b) from
        fun t ht => by simpa [L, smoothDirichletClosedHalfBox] using (⟨hx.le, ht.1, ht.2⟩ : |x| ≤ a ∧ 0 ≤ t ∧ t ≤ b))
      have hstrip : (∫ t in (0 : ℝ)..b, ‖dirD (dirichletNormalCutoff ε) Complex.I (L t) * v (L t)‖ ^ 2) =
          ∫ t in (0 : ℝ)..(2 * ε), ‖dirD (dirichletNormalCutoff ε) Complex.I (L t) * v (L t)‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * ε)]
        refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc le_rfl h2εb) fun t ht => ?_
        have ht' : 2 * ε ≤ t := le_of_not_ge fun h => ht.2 ⟨ht.1.1, h⟩
        have h1 : 1 ≤ (L t).im / ε - 1 := by simp only [L, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]; linarith [(le_div_iff₀ hε0).mpr ht']
        simp [dirD, cutoff_fderiv, smoothTransition_deriv_zero (Or.inr h1)]
      have hI : IntervalIntegrable (fun t => ‖dirD v Complex.I (L t)‖ ^ 2) volume 0 (2 * ε) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
          (IntegrableOn.mono_set (hmL.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) (Ioc_subset_Ioc le_rfl h2εb))
      have hdL : Continuous (fun t => dirD (dirichletNormalCutoff ε) Complex.I (L t)) :=
        (((cutoff_contDiff ε).fderiv_right (m := (⊤ : ℕ∞)) le_rfl).continuous.clm_apply continuous_const).comp hLc
      have hEL : IntervalIntegrable (fun t => ‖dirD (dirichletNormalCutoff ε) Complex.I (L t) * v (L t)‖ ^ 2) volume 0 (2 * ε) :=
        (((hdL.continuousOn.mul (hvL.mono (Icc_subset_Icc le_rfl h2εb))).norm).pow 2).intervalIntegrable_of_Icc (by positivity)
      have hle : ∀ t ∈ Ioo 0 (2 * ε), ‖dirD (dirichletNormalCutoff ε) Complex.I (L t) * v (L t)‖ ^ 2 ≤
          (2 * C ^ 2 / ε) * ∫ s in (0 : ℝ)..(2 * ε), ‖dirD v Complex.I (L s)‖ ^ 2 := fun t ht => by
        rw [norm_mul, mul_pow]
        have h1 : ‖dirD (dirichletNormalCutoff ε) Complex.I (L t)‖ ^ 2 ≤ C ^ 2 / ε ^ 2 := by
          simpa only [div_pow] using (sq_le_sq₀ (norm_nonneg _) (div_nonneg hC0 hε0.le)).mpr (hCdI hε0 (L t))
        have h2 := dirichlet_zero_endpoint_norm_sq_le hvL (by simpa [L] using hz x hx)
          (fun s hs' => dirichlet_halfBox_vertical_hasDerivAt hs hx hs') hmL (show t ∈ Ioc 0 b from ⟨ht.1, ht.2.le.trans h2εb⟩)
        have h3 : (∫ s in (0 : ℝ)..t, ‖dirD v Complex.I (L s)‖ ^ 2) ≤ ∫ s in (0 : ℝ)..(2 * ε), ‖dirD v Complex.I (L s)‖ ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2.le (Eventually.of_forall fun _ => sq_nonneg _) hI
        have hE : 0 ≤ ∫ s in (0 : ℝ)..(2 * ε), ‖dirD v Complex.I (L s)‖ ^ 2 := intervalIntegral.integral_nonneg_of_forall (by positivity) fun _ => sq_nonneg _
        have h4 : ‖v (L t)‖ ^ 2 ≤ (2 * ε) * ∫ s in (0 : ℝ)..(2 * ε), ‖dirD v Complex.I (L s)‖ ^ 2 :=
          h2.trans ((mul_le_mul_of_nonneg_left h3 ht.1.le).trans (mul_le_mul_of_nonneg_right ht.2.le hE))
        have h5 := mul_le_mul h1 h4 (sq_nonneg _) (by positivity)
        have hfac : C ^ 2 / ε ^ 2 * (2 * ε) = 2 * C ^ 2 / ε := by field_simp [hε0.ne']
        simpa only [← mul_assoc, hfac] using h5
      rw [hstrip]
      have hbound := intervalIntegral.integral_mono_on_of_le_Ioo (by positivity : 0 ≤ 2 * ε) hEL intervalIntegrable_const hle
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, show 2 * ε * (2 * C ^ 2 / ε) = 4 * C ^ 2 by field_simp [hε0.ne']; ring] at hbound
      exact hbound
    have hdct : Tendsto (fun ε : ℝ => ∫ x in Ioo (-a) a, ∫ t in (0 : ℝ)..b,
        ‖dirD (dirichletNormalCutoff ε) Complex.I ((x : ℂ) + (t : ℂ) * Complex.I) * v ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [integral_zero] using MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (F := fun (ε : ℝ) (x : ℝ) => ∫ t in (0 : ℝ)..b, ‖dirD (dirichletNormalCutoff ε) Complex.I ((x : ℂ) + (t : ℂ) * Complex.I) * v ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
        (f := fun _ : ℝ => (0 : ℝ)) maj
        (by filter_upwards [self_mem_nhdsWithin] with ε hε
            have hi : Integrable (fun x : ℝ => ∫ t in (0 : ℝ)..b, ‖dirD (dirichletNormalCutoff ε) Complex.I ((x : ℂ) + (t : ℂ) * Complex.I) * v ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) (volume.restrict (Ioo (-a) a)) := by
              simpa only [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo] using
                (dirichlet_halfBox_sq_integrable_real_prod (hBmem hε)).integral_prod_left
            exact hi.aestronglyMeasurable)
        (by filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (half_pos hb)).filter_mono nhdsWithin_le_nhds] with ε hε hεb
            filter_upwards [hslice_dv, ae_restrict_mem measurableSet_Ioo] with x hmL hxI
            have hI : IntervalIntegrable (fun t => ‖dirD v Complex.I ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) volume 0 b :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr (hmL.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
            rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg_of_forall hb.le fun _ => sq_nonneg _)]
            exact (hslice_le (abs_lt.mpr hxI) hmL hε (by linarith)).trans
              (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl (by linarith [show 0 < ε from hε]) (by linarith) (Eventually.of_forall fun _ => sq_nonneg _) hI) (by positivity)))
        hmaj
        (by filter_upwards [hslice_dv, ae_restrict_mem measurableSet_Ioo] with x hmL hxI
            have hI : IntervalIntegrable (fun t => ‖dirD v Complex.I ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) volume 0 b :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr (hmL.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
            have hc := (intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc) 0 left_mem_uIcc
            rw [ContinuousWithinAt, uIcc_of_le hb.le, nhdsWithin_Icc_eq_nhdsGE hb] at hc
            have h0 : Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, ‖dirD v Complex.I ((x : ℂ) + (s : ℂ) * Complex.I)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [intervalIntegral.integral_same] using hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
            have hsc : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
              tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) : Tendsto (fun ε : ℝ => 2 * ε) _ (𝓝 (2 * 0))),
                by filter_upwards [self_mem_nhdsWithin] with ε hε; show 0 < 2 * ε; linarith [show 0 < ε from hε]⟩
            have hup : Tendsto (fun ε : ℝ => 4 * C ^ 2 * ∫ s in (0 : ℝ)..(2 * ε), ‖dirD v Complex.I ((x : ℂ) + (s : ℂ) * Complex.I)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul (h0.comp hsc)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
              (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg_of_forall hb.le fun _ => sq_nonneg _) ?_
            filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (half_pos hb)).filter_mono nhdsWithin_le_nhds] with ε hε hεb
            exact hslice_le (abs_lt.mpr hxI) hmL hε (by linarith))
    exact hdct.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (dirichlet_halfBox_sq_integral_eq_real_prod hb (hBmem hε)).symm)
  have hup : Tendsto (fun ε : ℝ => 2 * (∫ z in smoothDirichletHalfBox a b, ‖(dirichletNormalCutoff ε z - 1) * dirD v Complex.I z‖ ^ 2) +
      2 * (∫ z in smoothDirichletHalfBox a b, ‖dirD (dirichletNormalCutoff ε) Complex.I z * v z‖ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul (dirichletNormalCutoff_weight_error_energy_tendsto_zero hg)).add (tendsto_const_nhds.mul hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hAm : MemLp (fun z => (dirichletNormalCutoff ε z - 1) * dirD v Complex.I z) 2 μ :=
    hg.of_le_mul (c := 2) ((((cutoff_contDiff ε).continuous.sub continuous_const).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by rw [norm_one]; linarith [cutoff_norm_le ε z])) (norm_nonneg _))
  have hBm := hBmem hε
  have hsum : (fun z => (dirichletNormalCutoff ε z - 1) * dirD v Complex.I z + dirD (dirichletNormalCutoff ε) Complex.I z * v z) =ᵐ[μ]
      (fun z => dirD (fun u => dirichletNormalCutoff ε u * v u) Complex.I z - dirD v Complex.I z) := by
    filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox a b).measurableSet] with z hzV
    rw [cutoff_product_dirD ε hs hzV]; ring
  have hAi := hAm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hBi := hBm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  simpa only [Pi.add_apply, integral_add (hAi.const_mul 2) (hBi.const_mul 2), integral_const_mul] using
    integral_mono_ae (((hAm.add hBm).ae_eq hsum).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) ((hAi.const_mul 2).add (hBi.const_mul 2)) (by
      filter_upwards [hsum] with z hzsum
      rw [← hzsum]; simp only [Pi.add_apply]
      have hn := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (norm_add_le ((dirichletNormalCutoff ε z - 1) * dirD v Complex.I z) (dirD (dirichletNormalCutoff ε) Complex.I z * v z))
      nlinarith [sq_nonneg (‖(dirichletNormalCutoff ε z - 1) * dirD v Complex.I z‖ - ‖dirD (dirichletNormalCutoff ε) Complex.I z * v z‖)])

theorem dirichletNormalCutoff_tangential_gradient_error_energy_tendsto_zero {a b : ℝ}
    {v : ℂ → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) v (smoothDirichletHalfBox a b))
    (hg : MemLp (dirD v 1) 2 (volume.restrict (smoothDirichletHalfBox a b))) :
    Tendsto (fun ε : ℝ => ∫ z in smoothDirichletHalfBox a b,
      ‖dirD (fun u => dirichletNormalCutoff ε u * v u) 1 z - dirD v 1 z‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (dirichletNormalCutoff_weight_error_energy_tendsto_zero hg).congr' (Eventually.of_forall fun ε =>
    integral_congr_ae (by
      filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox a b).measurableSet] with z hz
      rw [cutoff_product_dirD ε hs hz, dirD_dirichletNormalCutoff_one]; congr 2; ring))

end PolyaNeumann

end

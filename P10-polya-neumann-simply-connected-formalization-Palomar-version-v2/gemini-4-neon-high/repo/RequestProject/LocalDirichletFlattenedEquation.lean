module

public import RequestProject.LocalDirichletBoundaryRegularity
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric Filter Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff ComplexConjugate

local notation "HB" => smoothDirichletHalfBox
local notation "CHB" => smoothDirichletClosedHalfBox

def dirichletGraphSlope (f : ℝ → ℝ) (z : ℂ) : ℂ := ((deriv f z.re : ℝ) : ℂ)

theorem dirichletGraphSlope_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (dirichletGraphSlope f) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_infty_iff_deriv.mp hf).2.comp Complex.reCLM.contDiff)

@[simp] theorem dirD_dirichletGraphSlope_I {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    dirD (dirichletGraphSlope f) Complex.I z = 0 := by
  have hs := Complex.ofRealCLM.hasFDerivAt.comp z
    ((((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)) z.re).hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
  change fderiv ℝ (Complex.ofRealCLM ∘ (deriv f ∘ Complex.re)) z Complex.I = 0
  rw [hs.fderiv]; simp

def dirichletFlattenedFlux (f : ℝ → ℝ) (u : ℂ → ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  ![dirD u 1 z - dirichletGraphSlope f z * dirD u Complex.I z,
    -dirichletGraphSlope f z * dirD u 1 z + (1 + dirichletGraphSlope f z ^ 2) * dirD u Complex.I z] i

def dirichletFlattenedDivergence (f : ℝ → ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  dirD (dirichletFlattenedFlux f u 0) 1 z + dirD (dirichletFlattenedFlux f u 1) Complex.I z

theorem dirichletFlattenedDivergence_pullback {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (p c : ℂ) (hc : c ≠ 0) (hc₁ : ‖c‖ = 1) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {v : ℂ → ℂ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v Ω) {z : ℂ}
    (hz : smoothDirichletGraphChart p c hc f hf.continuous z ∈ Ω) :
    dirichletFlattenedDivergence f (v ∘ smoothDirichletGraphChart p c hc f hf.continuous) z =
      lap v (smoothDirichletGraphChart p c hc f hf.continuous z) := by
  let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
  let u := v ∘ Ψ; let g₀ := dirD v (1 / c); let g₁ := dirD v (Complex.I / c)
  have hvc := hv.contDiffAt (hΩ.mem_nhds hz)
  have hdg (w : ℂ) : DifferentiableAt ℝ (dirD v w) (Ψ z) :=
    ((hvc.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hdΨ := (smoothDirichletGraphChart_hasFDerivAt p c hc hf z).differentiableAt
  have hn : ∀ᶠ w in 𝓝 z, Ψ w ∈ Ω := Ψ.continuous.continuousAt.eventually (hΩ.mem_nhds hz)
  have hfl (w : ℂ) (hw : Ψ w ∈ Ω) : dirichletFlattenedFlux f u 0 w = g₀ (Ψ w) ∧
      dirichletFlattenedFlux f u 1 w = g₁ (Ψ w) - dirichletGraphSlope f w * g₀ (Ψ w) := by
    have h := smoothDirichletGraphChart_pullback_gradient p c hc hf ((hv.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hw))
    refine ⟨by simpa only [dirichletFlattenedFlux, Matrix.cons_val_zero, dirichletGraphSlope, g₀, dirD] using h.1, ?_⟩
    change -dirichletGraphSlope f w * dirD u 1 w + (1 + dirichletGraphSlope f w ^ 2) * dirD u Complex.I w = _
    have h1 : dirD u 1 w - dirichletGraphSlope f w * dirD u Complex.I w = g₀ (Ψ w) := h.1
    have h2 : dirD u Complex.I w = g₁ (Ψ w) := h.2
    linear_combination h2 - dirichletGraphSlope f w * h1
  have h₀ : dirichletFlattenedFlux f u 0 =ᶠ[𝓝 z] g₀ ∘ Ψ := hn.mono fun w hw => (hfl w hw).1
  have h₁ : dirichletFlattenedFlux f u 1 =ᶠ[𝓝 z] fun w => g₁ (Ψ w) - dirichletGraphSlope f w * g₀ (Ψ w) :=
    hn.mono fun w hw => (hfl w hw).2
  have hcompI (g : ℂ → ℂ) (hg : DifferentiableAt ℝ g (Ψ z)) : dirD (g ∘ Ψ) Complex.I z = dirD g (Complex.I / c) (Ψ z) :=
    (smoothDirichletGraphChart_pullback_gradient p c hc hf hg).2
  have hD₀ : dirD (dirichletFlattenedFlux f u 0) 1 z =
      dirD g₀ (1 / c) (Ψ z) + dirichletGraphSlope f z * dirD g₀ (Complex.I / c) (Ψ z) := by
    change fderiv ℝ (dirichletFlattenedFlux f u 0) z 1 = _; rw [h₀.fderiv_eq (𝕜 := ℝ)]
    have h := sub_eq_iff_eq_add.mp (smoothDirichletGraphChart_pullback_gradient p c hc hf (hdg (1 / c))).1
    rwa [hcompI g₀ (hdg _)] at h
  have hD₁ : dirD (dirichletFlattenedFlux f u 1) Complex.I z =
      dirD g₁ (Complex.I / c) (Ψ z) - dirichletGraphSlope f z * dirD g₀ (Complex.I / c) (Ψ z) := by
    have hgs := (dirichletGraphSlope_contDiff hf).differentiable (by simp) z
    have hd₀ := (hdg (1 / c)).comp z hdΨ; have hd₁ := (hdg (Complex.I / c)).comp z hdΨ
    change fderiv ℝ (dirichletFlattenedFlux f u 1) z Complex.I = _; rw [h₁.fderiv_eq (𝕜 := ℝ)]
    change fderiv ℝ ((g₁ ∘ Ψ) - (dirichletGraphSlope f * (g₀ ∘ Ψ))) z Complex.I = _
    rw [fderiv_sub hd₁ (hgs.mul hd₀), fderiv_mul hgs hd₀]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change dirD (g₁ ∘ Ψ) Complex.I z - (dirichletGraphSlope f z * dirD (g₀ ∘ Ψ) Complex.I z + g₀ (Ψ z) * dirD (dirichletGraphSlope f) Complex.I z) = _
    rw [hcompI g₁ (hdg _), hcompI g₀ (hdg _), dirD_dirichletGraphSlope_I hf]; ring
  rw [dirichletFlattenedDivergence, hD₀, hD₁]
  have hv₂ : ContDiffAt ℝ 2 v (Ψ z) := hvc.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) (Ψ z) := (hv₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDD (w : ℂ) : dirD (dirD v w) w (Ψ z) = fderiv ℝ (fderiv ℝ v) (Ψ z) w w := by
    change fderiv ℝ (fun y => fderiv ℝ v y w) (Ψ z) w = _
    rw [fderiv_clm_apply hfd (differentiableAt_const w)]; simp
  have hrot : dirD g₀ (1 / c) (Ψ z) + dirD g₁ (Complex.I / c) (Ψ z) = lap v (Ψ z) := by
    let e := c⁻¹; let a := e.re; let b := e.im; let T := fderiv ℝ (fderiv ℝ v) (Ψ z)
    have h1 : 1 / c = e := one_div c; have hI : Complex.I / c = Complex.I * e := div_eq_mul_inv _ _
    dsimp only [g₀, g₁]; rw [h1, hI, hDD, hDD, lap, hDD, hDD]
    have hE : e = a • (1 : ℂ) + b • Complex.I := by apply Complex.ext <;> simp [a, b]
    have hIE : Complex.I * e = (-b) • (1 : ℂ) + a • Complex.I := by apply Complex.ext <;> simp [a, b, Complex.mul_re, Complex.mul_im]
    have hs : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by
      exact_mod_cast (show a ^ 2 + b ^ 2 = 1 by
        have h : ‖e‖ ^ 2 = 1 := by simp only [e, norm_inv, hc₁, inv_one, one_pow]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h; simpa [a, b, pow_two] using h)
    have hT1 : T e e = T (a • (1 : ℂ) + b • Complex.I) (a • (1 : ℂ) + b • Complex.I) := congrArg (fun w => T w w) hE
    have hT2 : T (Complex.I * e) (Complex.I * e) = T ((-b) • (1 : ℂ) + a • Complex.I) ((-b) • (1 : ℂ) + a • Complex.I) := congrArg (fun w => T w w) hIE
    change T e e + T (Complex.I * e) (Complex.I * e) = T 1 1 + T Complex.I Complex.I
    rw [hT1, hT2]
    simp only [map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    simp only [Complex.real_smul, Complex.ofReal_neg]
    linear_combination (T 1 1 + T Complex.I Complex.I) * hs
  linear_combination hrot

theorem dirichlet_contDiffOn_dirD {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (w : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dirD g w) U := fun _ hz =>
  (((hg.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiffAt_const).contDiffWithinAt

theorem dirichlet_local_smooth_mul_test_integrable {U : Set ℂ} (hU : IsOpen U)
    {g φ : ℂ → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hφ : TestFunction U φ) :
    IntegrableOn (fun z => g z * φ z) U := by
  obtain ⟨G, hG, hGg⟩ := exists_smooth_compact_extension hφ.2.1 hU hφ.2.2 hg
  rw [show (fun z => g z * φ z) = fun z => G z * φ z from funext fun z => by
    by_cases hz : z ∈ tsupport φ
    · rw [(hGg z hz).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hz]]
  exact (hG.memLp' 2).integrable_mul (hφ.memLp' 2)

theorem dirichlet_local_smooth_field_test_eq_neg_dirD {U : Set ℂ} (hU : IsOpen U)
    {g φ : ℂ → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hφ : TestFunction U φ) (i : Fin 2) :
    (∫ z in U, g z * dirD φ (coordDir i) z) = -(∫ z in U, dirD g (coordDir i) z * φ z) := by
  obtain ⟨G, hG, hGg⟩ := exists_smooth_compact_extension hφ.2.1 hU hφ.2.2 hg
  have hu := hG.memLp' 2 (μ := volume.restrict U)
  have hgrad (j : Fin 2) := (hG.dirD (coordDir j)).memLp' 2 (μ := volume.restrict U)
  have hw := isWeakGradient_of_smooth hG.1 hu hgrad φ hφ i
  have hl : (fun z => (hu.toLp G : L2 U) z * dirD φ (coordDir i) z) =ᵐ[volume.restrict U] fun z => g z * dirD φ (coordDir i) z := by
    filter_upwards [hu.coeFn_toLp] with z hzG; rw [hzG]
    by_cases hz : z ∈ tsupport φ
    · rw [(hGg z hz).self_of_nhds]
    · simp [dirD, fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
  have hr : (fun z => ((hgrad i).toLp _ : L2 U) z * φ z) =ᵐ[volume.restrict U] fun z => dirD g (coordDir i) z * φ z := by
    filter_upwards [(hgrad i).coeFn_toLp] with z hzG; rw [hzG]
    by_cases hz : z ∈ tsupport φ
    · rw [show dirD G (coordDir i) z = dirD g (coordDir i) z from congrArg (fun A : ℂ →L[ℝ] ℂ => A (coordDir i)) ((hGg z hz).fderiv_eq (𝕜 := ℝ))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  change (∫ z in U, (hu.toLp G : L2 U) z * dirD φ (coordDir i) z) = -(∫ z in U, ((hgrad i).toLp _ : L2 U) z * φ z) at hw
  rw [integral_congr_ae hl, integral_congr_ae hr] at hw; exact hw

theorem dirichletFlattenedFlux_contDiffOn {U : Set ℂ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (i : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dirichletFlattenedFlux f u i) U := by
  have hx := dirichlet_contDiffOn_dirD hU hu 1; have hy := dirichlet_contDiffOn_dirD hU hu Complex.I
  have hd := (dirichletGraphSlope_contDiff hf).contDiffOn (s := U)
  fin_cases i
  · exact hx.sub (hd.mul hy)
  · exact (hd.neg.mul hx).add ((contDiffOn_const.add (hd.pow 2)).mul hy)

theorem riemannMappingDirichletRemainder_contDiffOn {Ω : Set ℂ}
    (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hinj : InjOn F (ball (0 : ℂ) 1))
    (himage : F '' ball (0 : ℂ) 1 = Ω) (d : smoothTraceTests) :
    ContDiffOn ℝ (⊤ : ℕ∞) (riemannMappingDirichletRemainder F d) Ω :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (riemannMappingGreenCorrection_contDiffOn hb hS hsc F hF hinj himage)).sub d.property.1.contDiffOn

theorem riemannMappingDirichletRemainder_lap {Ω : Set ℂ}
    (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hinj : InjOn F (ball (0 : ℂ) 1))
    (himage : F '' ball (0 : ℂ) 1 = Ω) (d : smoothTraceTests) {z : ℂ} (hz : z ∈ Ω) :
    lap (riemannMappingDirichletRemainder F d) z = -lap (d : ℂ → ℂ) z := by
  have hharm := (riemannMappingGreenCorrection_harmonicOnNhd hb hS hsc F hF hinj himage).comp_CLM Complex.ofRealCLM
  exact (lap_sub_of_contDiffAt (hharm z hz).1 (d.property.1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).trans
    (by rw [lap_eq_euclidean_laplacian (hharm z hz).1, (hharm z hz).2.self_of_nhds, Pi.zero_apply, zero_sub])

private theorem bounded_mul_memLp {μ : Measure ℂ} {a g : ℂ → ℂ} {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hbound : ∀ z, ‖a z‖ ≤ C) (hg : MemLp g 2 μ) : MemLp (fun z => a z * g z) 2 μ :=
  hg.of_le_mul (c := C) (ha.mul hg.aestronglyMeasurable) (Eventually.of_forall fun z => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _))

theorem dirichlet_localized_memLp {μ : Measure ℂ} (η : smoothTraceTests) {g : ℂ → ℂ} (hg : MemLp g 2 μ) :
    MemLp (fun z => η z * g z) 2 μ := by
  obtain ⟨C, hC⟩ := η.property.2.1.exists_bound_of_continuous η.property.1.continuous
  exact bounded_mul_memLp η.property.1.continuous.aestronglyMeasurable hC hg

private theorem localized_gradient_memLp {U : Set ℂ} (hU : IsOpen U) (η : smoothTraceTests) {g : ℂ → ℂ}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hm : MemLp g 2 (volume.restrict U)) {i : Fin 2}
    (hg : MemLp (dirD g (coordDir i)) 2 (volume.restrict U)) :
    MemLp (dirD (fun z => η z * g z) (coordDir i)) 2 (volume.restrict U) :=
  ((dirichlet_localized_memLp η hg).add (dirichlet_localized_memLp ⟨dirD (η : ℂ → ℂ) (coordDir i), η.property.dirD (coordDir i)⟩ hm)).ae_eq (by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    have hd := fderiv_mul (η.property.1.differentiable (by simp) z) ((hs.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))
    change _ = (fderiv ℝ ((η : ℂ → ℂ) * g) z) (coordDir i)
    rw [hd]; simp only [Pi.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dirD]; ring)

theorem dirichlet_eLpNorm_toReal_eq_sqrt_energy {μ : Measure ℂ} {g : ℂ → ℂ} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ z, ‖g z‖ ^ 2 ∂μ) := by
  rw [← Lp.norm_toLp g hg, ← norm_sq_toLp_eq_integral hg, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private theorem pairing_tendsto_of_energy {μ : Measure ℂ} {g k : ℂ → ℂ} (hg : MemLp g 2 μ) (hk : MemLp k 2 μ)
    {kε : ℝ → ℂ → ℂ} (hmem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), MemLp (kε ε) 2 μ)
    (hE : Tendsto (fun ε : ℝ => ∫ z, ‖kε ε z - k z‖ ^ 2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ z, g z * kε ε z ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, g z * k z ∂μ)) := by
  have hup : Tendsto (fun ε : ℝ => (eLpNorm g 2 μ).toReal * Real.sqrt (∫ z, ‖kε ε z - k z‖ ^ 2 ∂μ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_apply] using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hE)
  have h0 : Tendsto (fun ε : ℝ => ∫ z, g z * (kε ε z - k z) ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ => norm_nonneg _)
      (hmem.mono fun ε hε => by
        have hd : MemLp (fun z => kε ε z - k z) 2 μ := hε.sub hk
        simpa only [dirichlet_eLpNorm_toReal_eq_sqrt_energy hd] using norm_integral_mul_le_eLpNorm hg hd))
  refine (show Tendsto (fun ε : ℝ => (∫ z, g z * (kε ε z - k z) ∂μ) + ∫ z, g z * k z ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, g z * k z ∂μ)) by
    simpa only [zero_add] using h0.add tendsto_const_nhds).congr' ?_
  filter_upwards [hmem] with ε hε
  have hi1 : Integrable (fun z => g z * kε ε z) μ := hg.integrable_mul hε
  have hi2 : Integrable (fun z => g z * k z) μ := hg.integrable_mul hk
  simp_rw [mul_sub]; rw [integral_sub hi1 hi2]; ring

theorem dirichlet_halfBox_isBounded {a b : ℝ} : Bornology.IsBounded (HB a b) :=
  (isBounded_closedBall (x := (0 : ℂ)) (r := a + b)).subset fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1.le (by rw [abs_of_pos hz.2.1]; exact hz.2.2.le))

def dirichletTangentialDifference (h : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  (u (z + (h : ℂ)) - u z) / (h : ℂ)

theorem dirichletTangentialDifference_memLp {A a b h : ℝ} (hmargin : a + |h| ≤ A) {u : ℂ → ℂ}
    (hm : MemLp u 2 (volume.restrict (HB A b))) :
    MemLp (dirichletTangentialDifference h u) 2 (volume.restrict (HB a b)) := by
  let T : ℂ ≃ₜ ℂ := Homeomorph.addRight (h : ℂ)
  have hT : Isometry T := Isometry.of_dist_eq fun z w => by change dist (z + ↑h) (w + ↑h) = dist z w; simp [dist_eq_norm]
  have hTi : Isometry T.symm := Isometry.of_dist_eq fun z w => by change dist (z + -↑h) (w + -↑h) = dist z w; simp [dist_eq_norm]
  have hsubT : T '' HB a b ⊆ HB A b := by
    rintro _ ⟨z, hz, rfl⟩
    have hx : |z.re + h| < A := (abs_add_le z.re h).trans_lt ((add_lt_add_of_lt_of_le hz.1 le_rfl).trans_le hmargin)
    simpa [T, smoothDirichletHalfBox] using (⟨hx, hz.2⟩ : |z.re + h| < A ∧ 0 < z.im ∧ z.im < b)
  have hsub : HB a b ⊆ HB A b := fun _ hz => ⟨hz.1.trans_le (le_trans (le_add_of_nonneg_right (abs_nonneg h)) hmargin), hz.2⟩
  have hq := ((memLp_comp_bilip' (f := T) (K := 1) (isOpen_smoothDirichletHalfBox a b) (by norm_num)
    hT.lipschitz.lipschitzOnWith hTi.lipschitz.lipschitzOnWith (hm.mono_measure (Measure.restrict_mono_set volume hsubT))).sub
    (hm.mono_measure (Measure.restrict_mono_set volume hsub))).const_smul ((h : ℂ)⁻¹)
  exact hq.ae_eq (Eventually.of_forall fun z => by
    change (h : ℂ)⁻¹ * (u (z + (h : ℂ)) - u z) = _; simp only [dirichletTangentialDifference, div_eq_mul_inv]; ring)

theorem dirichlet_halfBox_tangential_difference_energy_le {A a b h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hmargin : a + h < A)
    {u : ℂ → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b))
    (hm : MemLp u 2 (volume.restrict (HB A b)))
    (hDx : MemLp (dirD u 1) 2 (volume.restrict (HB A b))) :
    (∫ z in HB a b, ‖dirichletTangentialDifference h u z‖ ^ 2) ≤ ∫ z in HB A b, ‖dirD u 1 z‖ ^ 2 := by
  have hA : 0 < A := by linarith
  have hq := dirichletTangentialDifference_memLp (show a + |h| ≤ A by rw [abs_of_pos hh]; exact hmargin.le) hm
  have hhoriz {c : ℝ} (hc : 0 < c) {g : ℂ → ℂ} (hg : MemLp g 2 (volume.restrict (HB c b))) :
      (∫ z in HB c b, ‖g z‖ ^ 2) = ∫ y in Ioo (0 : ℝ) b, ∫ x in (-c)..c, ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
    rw [dirichlet_halfBox_sq_integral_eq_real_prod hb hg]
    simp_rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    rw [integral_integral_swap (dirichlet_halfBox_sq_integrable_real_prod hg)]
    simp_rw [intervalIntegral.integral_of_le (show -c ≤ c by linarith), integral_Ioc_eq_integral_Ioo]
  have hprodQ := dirichlet_halfBox_sq_integrable_real_prod hq
  have hprodD := dirichlet_halfBox_sq_integrable_real_prod hDx
  have hqi : Integrable (fun y : ℝ => ∫ x in (-a)..a, ‖dirichletTangentialDifference h u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) (volume.restrict (Ioo 0 b)) := by
    simpa only [intervalIntegral.integral_of_le (show -a ≤ a by linarith), integral_Ioc_eq_integral_Ioo] using hprodQ.integral_prod_right
  have hdi : Integrable (fun y : ℝ => ∫ x in (-A)..A, ‖dirD u 1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) (volume.restrict (Ioo 0 b)) := by
    simpa only [intervalIntegral.integral_of_le (show -A ≤ A by linarith), integral_Ioc_eq_integral_Ioo] using hprodD.integral_prod_right
  have hdxs := dirichlet_contDiffOn_dirD (isOpen_smoothDirichletHalfBox A b) hs 1
  rw [hhoriz ha hq, hhoriz hA hDx]
  refine integral_mono_ae hqi hdi ?_
  filter_upwards [hprodD.prod_left_ae, ae_restrict_mem measurableSet_Ioo] with y hdy hy
  let L : ℝ → ℂ := fun x => (x : ℂ) + (y : ℂ) * Complex.I
  have hLc : Continuous L := Complex.ofRealCLM.continuous.add continuous_const
  have hmap : MapsTo L (Icc (-a) (a + h)) (HB A b) := fun x hx => by
    simpa [L, smoothDirichletHalfBox] using (⟨abs_lt.mpr ⟨by linarith [hx.1], hx.2.trans_lt hmargin⟩, hy⟩ : |x| < A ∧ 0 < y ∧ y < b)
  let v := u ∘ L; let dv := dirD u 1 ∘ L
  have hv : ContinuousOn v (Icc (-a) (a + h)) := hs.continuousOn.comp hLc.continuousOn hmap
  have hdv : ContinuousOn dv (Icc (-a) (a + h)) := hdxs.continuousOn.comp hLc.continuousOn hmap
  have hd (x : ℝ) (hx : x ∈ Icc (-a) (a + h)) : HasDerivAt v (dv x) x :=
    ((hs.contDiffAt ((isOpen_smoothDirichletHalfBox A b).mem_nhds (hmap hx))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      (((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * Complex.I))
  have haa : -a ≤ a := by linarith
  have hmapx (x : ℝ) (hx : x ∈ Icc (-a) a) : MapsTo (fun s : ℝ => x + s) (Icc 0 h) (Icc (-a) (a + h)) :=
    fun s hs' => ⟨by linarith [hx.1, hs'.1], by linarith [hx.2, hs'.2]⟩
  have hpoint (x : ℝ) (hx : x ∈ Icc (-a) a) : ‖(v (x + h) - v x) / (h : ℂ)‖ ^ 2 ≤ h⁻¹ * ∫ s in (0 : ℝ)..h, ‖dv (x + s)‖ ^ 2 := by
    have hdvs : ContinuousOn (fun s : ℝ => dv (x + s)) (Icc 0 h) := hdv.comp (continuous_const.add continuous_id).continuousOn (hmapx x hx)
    have hmem : MemLp (fun s : ℝ => dv (x + s)) 2 (volume.restrict (Ioc 0 h)) :=
      (memLp_two_iff_integrable_sq_norm ((hdvs.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
        ((hdvs.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hds (s : ℝ) (hs' : s ∈ Ioo 0 h) : HasDerivAt (fun t : ℝ => v (x + t) - v x) (dv (x + s)) s := by
      simpa only [one_smul, Function.comp_apply] using
        ((hd (x + s) (hmapx x hx (Ioo_subset_Icc_self hs'))).scomp s ((hasDerivAt_id s).const_add x)).sub_const (v x)
    have hp := dirichlet_zero_endpoint_norm_sq_le ((hv.comp (continuous_const.add continuous_id).continuousOn (hmapx x hx)).sub continuousOn_const)
      (by simp [v]) hds hmem ⟨hh, le_rfl⟩
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, div_pow] at hp ⊢
    exact (div_le_iff₀ (sq_pos_of_pos hh)).mpr (hp.trans_eq (by field_simp [hh.ne']))
  let E : ℝ × ℝ → ℝ := fun p => ‖dv (p.1 + p.2)‖ ^ 2
  have hiE : Integrable E ((volume.restrict (Ioc (-a) a)).prod (volume.restrict (Ioc (0 : ℝ) h))) := by
    rw [Measure.prod_restrict]
    exact (((hdv.norm.pow 2).comp (continuous_fst.add continuous_snd).continuousOn fun p hp => hmapx p.1 hp.1 hp.2).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hqC : ContinuousOn (fun x : ℝ => ‖(v (x + h) - v x) / (h : ℂ)‖ ^ 2) (Icc (-a) a) :=
    (((hv.comp (continuous_id.add continuous_const).continuousOn
      (show MapsTo (fun x : ℝ => x + h) (Icc (-a) a) (Icc (-a) (a + h)) from fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).sub
      (hv.mono (Icc_subset_Icc le_rfl (by linarith)))).div_const (h : ℂ)).norm.pow 2
  have hfirst : (∫ x in (-a)..a, ‖(v (x + h) - v x) / (h : ℂ)‖ ^ 2) ≤ h⁻¹ * ∫ x in (-a)..a, ∫ s in (0 : ℝ)..h, E (x, s) := by
    rw [intervalIntegral.integral_of_le haa, intervalIntegral.integral_of_le haa, ← integral_const_mul]
    exact integral_mono_ae (hqC.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((by simpa only [intervalIntegral.integral_of_le hh.le] using hiE.integral_prod_left : Integrable _ _).const_mul h⁻¹)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hpoint x (Ioc_subset_Icc_self hx))
  have hswap : (∫ x in (-a)..a, ∫ s in (0 : ℝ)..h, E (x, s)) = ∫ s in (0 : ℝ)..h, ∫ x in (-a)..a, E (x, s) := by
    simp only [intervalIntegral.integral_of_le haa, intervalIntegral.integral_of_le hh.le]; exact integral_integral_swap hiE
  have hwide : IntervalIntegrable (fun x : ℝ => ‖dv x‖ ^ 2) volume (-a) (a + h) := (hdv.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
  have hlast : (∫ s in (0 : ℝ)..h, ∫ x in (-a)..a, E (x, s)) ≤ h * ∫ x in (-a)..(a + h), ‖dv x‖ ^ 2 := by
    have hi : IntervalIntegrable (fun s : ℝ => ∫ x in (-a)..a, E (x, s)) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr (by simpa only [IntegrableOn, intervalIntegral.integral_of_le haa] using hiE.integral_prod_right)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on_of_le_Ioo hh.le hi intervalIntegrable_const fun s hs' => by
        change (∫ x in (-a)..a, ‖dv (x + s)‖ ^ 2) ≤ _
        rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => ‖dv x‖ ^ 2) s]
        exact intervalIntegral.integral_mono_interval (by linarith [hs'.1]) (by linarith) (by linarith [hs'.2]) (Eventually.of_forall fun _ => sq_nonneg _) hwide
  have hintv : (∫ x in (-a)..a, ‖dirichletTangentialDifference h u (L x)‖ ^ 2) ≤ ∫ x in (-a)..(a + h), ‖dirD u 1 (L x)‖ ^ 2 := by
    have hi1 : (∫ x in (-a)..a, ‖(v (x + h) - v x) / (h : ℂ)‖ ^ 2) ≤ ∫ x in (-a)..(a + h), ‖dv x‖ ^ 2 :=
      hfirst.trans ((by rw [hswap] : _ = h⁻¹ * _).trans_le ((mul_le_mul_of_nonneg_left hlast (inv_nonneg.mpr hh.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul])))
    simpa only [v, dv, Function.comp_apply, dirichletTangentialDifference, L, Complex.ofReal_add, add_right_comm] using hi1
  exact hintv.trans (intervalIntegral.integral_mono_interval (by linarith) (by linarith) hmargin.le (Eventually.of_forall fun _ => sq_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show -A ≤ A by linarith)).mpr (by simpa only [IntegrableOn, L, restrict_Ioo_eq_restrict_Ioc] using hdy)))

theorem dirichletTangentialDifference_dirD {h : ℝ} {u : ℂ → ℂ} {z : ℂ}
    (hz : DifferentiableAt ℝ u z) (hzh : DifferentiableAt ℝ u (z + (h : ℂ))) (w : ℂ) :
    dirD (dirichletTangentialDifference h u) w z = dirichletTangentialDifference h (dirD u w) z := by
  have hq : HasFDerivAt (dirichletTangentialDifference h u) ((h : ℂ)⁻¹ • (fderiv ℝ u (z + (h : ℂ)) - fderiv ℝ u z)) z := by
    rw [show dirichletTangentialDifference h u = fun y => ((u ∘ fun z => z + (h : ℂ)) - u) y * (h : ℂ)⁻¹ from
      funext fun y => by simp [dirichletTangentialDifference, div_eq_mul_inv]]
    have hT : HasFDerivAt (fun z : ℂ => z + (h : ℂ)) (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const (h : ℂ)
    simpa only [ContinuousLinearMap.comp_id] using ((hzh.hasFDerivAt.comp z hT).sub hz.hasFDerivAt).mul_const ((h : ℂ)⁻¹)
  change fderiv ℝ (dirichletTangentialDifference h u) z w = _
  rw [hq.fderiv]; simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, dirichletTangentialDifference, dirD, div_eq_mul_inv]; ring

theorem dirichletTangentialDifference_continuousOn {A a b h : ℝ} (hmargin : a + |h| ≤ A) {u : ℂ → ℂ}
    (hc : ContinuousOn u (CHB A b)) : ContinuousOn (dirichletTangentialDifference h u) (CHB a b) :=
  ((hc.comp (continuous_id.add continuous_const).continuousOn fun z hz => by
    simpa [smoothDirichletClosedHalfBox] using (⟨(abs_add_le z.re h).trans ((add_le_add hz.1 le_rfl).trans hmargin), hz.2⟩ : |z.re + h| ≤ A ∧ 0 ≤ z.im ∧ z.im ≤ b)).sub
    (hc.mono fun _ hz => ⟨hz.1.trans (le_trans (le_add_of_nonneg_right (abs_nonneg h)) hmargin), hz.2⟩)).div_const (h : ℂ)

theorem dirichletTangentialDifference_contDiffOn {A a b h : ℝ} (hmargin : a + |h| ≤ A) {u : ℂ → ℂ}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b)) : ContDiffOn ℝ (⊤ : ℕ∞) (dirichletTangentialDifference h u) (HB a b) :=
  ((hs.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => by
    simpa [smoothDirichletHalfBox] using (⟨(abs_add_le z.re h).trans_lt ((add_lt_add_of_lt_of_le hz.1 le_rfl).trans_le hmargin), hz.2⟩ : |z.re + h| < A ∧ 0 < z.im ∧ z.im < b)).sub
    (hs.mono fun _ hz => ⟨hz.1.trans_le (le_trans (le_add_of_nonneg_right (abs_nonneg h)) hmargin), hz.2⟩)).div_const (h : ℂ)

theorem dirichletTangentialDifference_zero_bottom {A a h : ℝ} (hmargin : a + |h| ≤ A) {u : ℂ → ℂ}
    (hz : ∀ x : ℝ, |x| < A → u (x : ℂ) = 0) {x : ℝ} (hx : |x| < a) :
    dirichletTangentialDifference h u (x : ℂ) = 0 := by
  have hxA : |x| < A := hx.trans_le (le_trans (le_add_of_nonneg_right (abs_nonneg h)) hmargin)
  have hxh : |x + h| < A := (abs_add_le x h).trans_lt ((add_lt_add_of_lt_of_le hx le_rfl).trans_le hmargin)
  simp only [dirichletTangentialDifference, ← Complex.ofReal_add, hz x hxA, hz (x + h) hxh, sub_self, zero_div]

def dirichletShiftedFlux (f : ℝ → ℝ) (h : ℝ) (v : ℂ → ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  ![dirD v 1 z - dirichletGraphSlope f (z + (h : ℂ)) * dirD v Complex.I z,
    -dirichletGraphSlope f (z + (h : ℂ)) * dirD v 1 z + (1 + dirichletGraphSlope f (z + (h : ℂ)) ^ 2) * dirD v Complex.I z] i

private theorem absorption_pointwise {M B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (η α β v x y F₀ F₁ C₀ C₁ G : ℂ) (hη : ‖η‖ ≤ 1) (hα : ‖α‖ ≤ B) (hβ : ‖β‖ ≤ B)
    (hcoer : (‖x‖ ^ 2 + ‖y‖ ^ 2) / M ≤ (F₀ * conj x + F₁ * conj y).re)
    (hF : ‖F₀‖ + ‖F₁‖ ≤ 2 * M * (‖x‖ + ‖y‖)) :
    let ρ := η * conj η; let b₀ := α * conj η + η * conj α; let b₁ := β * conj η + η * conj β
    let L := (F₀ + C₀) * (ρ * conj x + b₀ * conj v) + (F₁ + C₁) * (ρ * conj y + b₁ * conj v)
    ‖η‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * M) ≤
      (L - G * ρ * conj v).re + ‖G‖ ^ 2 + (4 * M + 2 * B ^ 2) * (‖C₀‖ ^ 2 + ‖C₁‖ ^ 2) + (32 * B ^ 2 * M ^ 3 + 2) * ‖v‖ ^ 2 := by
  let ρ := η * conj η; let b₀ := α * conj η + η * conj α; let b₁ := β * conj η + η * conj β
  let L := (F₀ + C₀) * (ρ * conj x + b₀ * conj v) + (F₁ + C₁) * (ρ * conj y + b₁ * conj v)
  let X := ‖x‖ + ‖y‖; let c := ‖C₀‖ + ‖C₁‖; let Y := ‖η‖ * X; let T := ‖η‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2); let S := c + 4 * B * M * ‖v‖
  let main := ρ * (F₀ * conj x + F₁ * conj y)
  let err := (F₀ * b₀ + F₁ * b₁) * conj v + ρ * (C₀ * conj x + C₁ * conj y) + (C₀ * b₀ + C₁ * b₁) * conj v - G * ρ * conj v
  have hρn : ‖ρ‖ = ‖η‖ ^ 2 := by simp [ρ, pow_two]
  have hηsq : ‖η‖ ^ 2 ≤ ‖η‖ := by nlinarith only [hη, norm_nonneg η]
  have hb₀ : ‖b₀‖ ≤ 2 * B * ‖η‖ := (norm_add_le _ _).trans (by simp only [norm_mul, norm_conj]; nlinarith [norm_nonneg η])
  have hb₁ : ‖b₁‖ ≤ 2 * B * ‖η‖ := (norm_add_le _ _).trans (by simp only [norm_mul, norm_conj]; nlinarith [norm_nonneg η])
  have hAerr : ‖(F₀ * b₀ + F₁ * b₁) * conj v‖ ≤ 4 * B * M * Y * ‖v‖ := by
    rw [norm_mul, norm_conj]
    calc _ ≤ (‖F₀ * b₀‖ + ‖F₁ * b₁‖) * ‖v‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖F₀‖ * (2 * B * ‖η‖) + ‖F₁‖ * (2 * B * ‖η‖)) * ‖v‖ := by simp only [norm_mul]; gcongr
      _ = 2 * B * ‖η‖ * (‖F₀‖ + ‖F₁‖) * ‖v‖ := by ring
      _ ≤ 2 * B * ‖η‖ * (2 * M * X) * ‖v‖ := by gcongr
      _ = _ := by dsimp [Y]; ring
  have hCmain : ‖ρ * (C₀ * conj x + C₁ * conj y)‖ ≤ c * Y := by
    rw [norm_mul, hρn]
    have hCdot : ‖C₀ * conj x + C₁ * conj y‖ ≤ c * X := (norm_add_le _ _).trans (by
      simp only [norm_mul, norm_conj, c, X]; nlinarith [mul_nonneg (norm_nonneg C₀) (norm_nonneg y), mul_nonneg (norm_nonneg C₁) (norm_nonneg x)])
    have h1 := (mul_le_mul_of_nonneg_left hCdot (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hηsq (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    linarith [show ‖η‖ * (c * X) = c * Y by dsimp [Y]; ring]
  have hCerr : ‖(C₀ * b₀ + C₁ * b₁) * conj v‖ ≤ 2 * B * c * ‖v‖ := by
    rw [norm_mul, norm_conj]
    calc _ ≤ (‖C₀ * b₀‖ + ‖C₁ * b₁‖) * ‖v‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖C₀‖ * (2 * B * ‖η‖) + ‖C₁‖ * (2 * B * ‖η‖)) * ‖v‖ := by simp only [norm_mul]; gcongr
      _ = 2 * B * c * ‖η‖ * ‖v‖ := by dsimp [c]; ring
      _ ≤ 2 * B * c * 1 * ‖v‖ := by gcongr
      _ = _ := by ring
  have hGerr : ‖G * ρ * conj v‖ ≤ ‖G‖ * ‖v‖ := by
    rw [norm_mul, norm_mul, hρn, norm_conj]; nlinarith [hηsq.trans hη, mul_nonneg (norm_nonneg G) (norm_nonneg v)]
  have herr : ‖err‖ ≤ Y * S + 2 * B * c * ‖v‖ + ‖G‖ * ‖v‖ := by
    have h1 := (norm_sub_le ((F₀ * b₀ + F₁ * b₁) * conj v + ρ * (C₀ * conj x + C₁ * conj y) + (C₀ * b₀ + C₁ * b₁) * conj v) (G * ρ * conj v)).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    dsimp [err, S] at h1 ⊢; linarith only [h1, hAerr, hCmain, hCerr, hGerr]
  have hYsq : Y ^ 2 ≤ 2 * T := by dsimp [Y, X, T]; nlinarith only [sq_nonneg (‖η‖ * (‖x‖ - ‖y‖))]
  have hSsq : S ^ 2 ≤ 2 * c ^ 2 + 32 * B ^ 2 * M ^ 2 * ‖v‖ ^ 2 := by dsimp [S]; nlinarith only [sq_nonneg (c - 4 * B * M * ‖v‖)]
  have hYoung : Y * S ≤ T / (2 * M) + 2 * M * c ^ 2 + 32 * B ^ 2 * M ^ 3 * ‖v‖ ^ 2 := by
    have h1 : Y * S ≤ Y ^ 2 / (4 * M) + M * S ^ 2 := by
      rw [← mul_le_mul_iff_right₀ (show 0 < 4 * M by positivity)]; field_simp [hM.ne']; nlinarith only [sq_nonneg (Y - 2 * M * S)]
    have h2 := add_le_add (div_le_div_of_nonneg_right hYsq (show 0 ≤ 4 * M by positivity)) (mul_le_mul_of_nonneg_left hSsq hM.le)
    exact (h1.trans h2).trans_eq (by field_simp [hM.ne']; ring)
  have hcsq : c ^ 2 ≤ 2 * (‖C₀‖ ^ 2 + ‖C₁‖ ^ 2) := by dsimp [c]; nlinarith only [sq_nonneg (‖C₀‖ - ‖C₁‖)]
  have hmain : T / M ≤ main.re := by
    have hρ : ρ = ((‖η‖ ^ 2 : ℝ) : ℂ) := by simpa only [← Complex.ofReal_pow] using Complex.mul_conj' η
    rw [show main = ((‖η‖ ^ 2 : ℝ) : ℂ) * (F₀ * conj x + F₁ * conj y) by rw [← hρ]]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact (show T / M = ‖η‖ ^ 2 * ((‖x‖ ^ 2 + ‖y‖ ^ 2) / M) by dsimp [T]; ring).trans_le (mul_le_mul_of_nonneg_left hcoer (sq_nonneg _))
  have hmb : main.re ≤ (L - G * ρ * conj v).re + ‖err‖ := by
    rw [show L - G * ρ * conj v = main + err by dsimp [L, main, err]; ring, Complex.add_re]
    linarith only [show -err.re ≤ ‖err‖ by simpa using Complex.re_le_norm (-err)]
  have hTsplit : T / M = T / (2 * M) + T / (2 * M) := by field_simp [hM.ne']; ring
  have hBc : 2 * B * c * ‖v‖ ≤ B ^ 2 * c ^ 2 + ‖v‖ ^ 2 := by nlinarith only [sq_nonneg (B * c - ‖v‖)]
  have hGv : ‖G‖ * ‖v‖ ≤ ‖G‖ ^ 2 + ‖v‖ ^ 2 := by nlinarith only [sq_nonneg (‖G‖ - ‖v‖), sq_nonneg ‖G‖, sq_nonneg ‖v‖]
  have hcB := mul_le_mul_of_nonneg_left hcsq (show 0 ≤ 2 * M + B ^ 2 by positivity)
  change T / (2 * M) ≤ _
  linarith only [hmain, hmb, herr, hYoung, hBc, hGv, hcB, hTsplit]

theorem dirichlet_localized_boundary_energy_bound {a b M B : ℝ}
    (hb : 0 < b) (hM : 0 < M) (hB : 0 ≤ B) (η : smoothTraceTests)
    (hηsupp : tsupport (η : ℂ → ℂ) ⊆ {z : ℂ | |z.re| < a ∧ z.im < b})
    (hη : ∀ z : ℂ, ‖η z‖ ≤ 1) (hηgrad : ∀ z : ℂ, ∀ i : Fin 2, ‖dirD (η : ℂ → ℂ) (coordDir i) z‖ ≤ B)
    {v : ℂ → ℂ} (hc : ContinuousOn v (CHB a b)) (hs : ContDiffOn ℝ (⊤ : ℕ∞) v (HB a b))
    (hz : ∀ x : ℝ, |x| < a → v (x : ℂ) = 0)
    (hm : MemLp v 2 (volume.restrict (HB a b))) (hg : ∀ i : Fin 2, MemLp (dirD v (coordDir i)) 2 (volume.restrict (HB a b)))
    {F C : Fin 2 → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : ∀ i : Fin 2, MemLp (F i) 2 (volume.restrict (HB a b))) (hC : ∀ i : Fin 2, MemLp (C i) 2 (volume.restrict (HB a b)))
    (hG : MemLp G 2 (volume.restrict (HB a b)))
    (hcoer : ∀ z ∈ HB a b, (‖dirD v 1 z‖ ^ 2 + ‖dirD v Complex.I z‖ ^ 2) / M ≤ (F 0 z * conj (dirD v 1 z) + F 1 z * conj (dirD v Complex.I z)).re)
    (hFbound : ∀ z ∈ HB a b, ‖F 0 z‖ + ‖F 1 z‖ ≤ 2 * M * (‖dirD v 1 z‖ + ‖dirD v Complex.I z‖))
    (hweak : ∀ φ : ℂ → ℂ, TestFunction (HB a b) φ →
      (∫ z in HB a b, ∑ i : Fin 2, (F i z + C i z) * dirD φ (coordDir i) z) = ∫ z in HB a b, G z * φ z) :
    (∫ z in HB a b, ‖η z‖ ^ 2 * (‖dirD v 1 z‖ ^ 2 + ‖dirD v Complex.I z‖ ^ 2)) / (2 * M) ≤
      (∫ z in HB a b, ‖G z‖ ^ 2) + (4 * M + 2 * B ^ 2) * (∫ z in HB a b, ‖C 0 z‖ ^ 2 + ‖C 1 z‖ ^ 2) +
        (32 * B ^ 2 * M ^ 3 + 2) * (∫ z in HB a b, ‖v z‖ ^ 2) := by
  let U := HB a b; let μ := volume.restrict U
  let w : smoothTraceTests := ⟨fun z => η z * conj (η z), η.property.1.mul (Complex.conjCLE.contDiff.comp η.property.1),
    η.property.2.1.mul_right, subset_univ _⟩
  let φ : ℂ → ℂ := fun z => w z * conj (v z)
  let J : ℂ → ℝ := fun z => ‖η z‖ ^ 2 * (‖dirD v 1 z‖ ^ 2 + ‖dirD v Complex.I z‖ ^ 2)
  let R : ℂ → ℂ := fun z => (∑ i : Fin 2, (F i z + C i z) * dirD φ (coordDir i) z) - G z * φ z
  have hU := isOpen_smoothDirichletHalfBox a b
  have hvc : ContinuousOn (fun z => conj (v z)) (CHB a b) := Complex.conjCLE.continuous.comp_continuousOn hc
  have hvs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => conj (v z)) U := Complex.conjCLE.contDiff.comp_contDiffOn hs
  have hvz : ∀ x : ℝ, |x| < a → conj (v (x : ℂ)) = 0 := fun x hx => by simp [hz x hx]
  have hvg (i : Fin 2) : MemLp (dirD (fun z => conj (v z)) (coordDir i)) 2 μ :=
    (hg i).star.ae_eq (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hzU
      have hd := (Complex.conjCLE.hasFDerivAt.comp z ((hs.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt).fderiv
      change conj (dirD v (coordDir i) z) = fderiv ℝ (Complex.conjCLE ∘ v) z (coordDir i); rw [hd]; rfl)
  have hφ := dirichlet_localized_memLp w hm.star
  have hφg (i : Fin 2) := localized_gradient_memLp hU w hvs hm.star (hvg i)
  have heq : (∫ z, ∑ i : Fin 2, (F i z + C i z) * dirD φ (coordDir i) z ∂μ) = ∫ z, G z * φ z ∂μ := by
    let φε : ℝ → ℂ → ℂ := fun ε z => dirichletNormalCutoff ε z * φ z
    have htest (ε : ℝ) (hε : 0 < ε) : TestFunction U (φε ε) := by
      rw [show φε ε = fun z => w z * dirichletNormalCutoff ε z * conj (v z) from funext fun z => by dsimp [φε, φ]; ring]
      exact dirichletNormalCutoff_testFunction hε w (tsupport_mul_subset_left.trans hηsupp) hvs
    have hval : Tendsto (fun ε : ℝ => ∫ z in U, ‖φε ε z - φ z‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (dirichletNormalCutoff_weight_error_energy_tendsto_zero hφ).congr' (Eventually.of_forall fun ε =>
        integral_congr_ae (Eventually.of_forall fun z => by congr 2; dsimp [φε]; ring))
    have hgrad (i : Fin 2) : Tendsto (fun ε : ℝ => ∫ z in U, ‖dirD (φε ε) (coordDir i) z - dirD φ (coordDir i) z‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      fin_cases i
      · exact dirichletNormalCutoff_tangential_gradient_error_energy_tendsto_zero (w.property.1.contDiffOn.mul hvs) (by simpa [coordDir] using hφg 0)
      · exact dirichletNormalCutoff_normal_gradient_error_energy_tendsto_zero hb (w.property.1.continuous.continuousOn.mul hvc)
          (w.property.1.contDiffOn.mul hvs) (fun x hx => by simp [φ, hvz x hx]) hφ (by simpa [coordDir] using hφg 1)
    have hleft (i : Fin 2) := pairing_tendsto_of_energy ((hF i).add (hC i)) (hφg i)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact ((htest ε hε).dirD (coordDir i)).memLp' 2) (hgrad i)
    have hright := pairing_tendsto_of_energy hG hφ
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (htest ε hε).memLp' 2) hval
    have heq' : (fun ε : ℝ => ∑ i : Fin 2, ∫ z, (F i z + C i z) * dirD (φε ε) (coordDir i) z ∂μ) =ᶠ[𝓝[>] (0 : ℝ)] fun ε : ℝ => ∫ z, G z * φε ε z ∂μ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hisum : (∫ z, ∑ i : Fin 2, (F i z + C i z) * dirD (φε ε) (coordDir i) z ∂μ) =
          ∑ i : Fin 2, ∫ z, (F i z + C i z) * dirD (φε ε) (coordDir i) z ∂μ :=
        integral_finset_sum _ fun i _ => ((hF i).add (hC i)).integrable_mul (((htest ε hε).dirD (coordDir i)).memLp' 2)
      rw [← hisum]; exact hweak _ (htest ε hε)
    have hisum : (∫ z, ∑ i : Fin 2, (F i z + C i z) * dirD φ (coordDir i) z ∂μ) =
        ∑ i : Fin 2, ∫ z, (F i z + C i z) * dirD φ (coordDir i) z ∂μ :=
      integral_finset_sum _ fun i _ => ((hF i).add (hC i)).integrable_mul (hφg i)
    rw [hisum]
    exact tendsto_nhds_unique (tendsto_finset_sum Finset.univ fun i _ => hleft i) (hright.congr' heq'.symm)
  have hFluxInt : Integrable (fun z => ∑ i : Fin 2, (F i z + C i z) * dirD φ (coordDir i) z) μ :=
    integrable_finset_sum _ fun i _ => ((hF i).add (hC i)).integrable_mul (hφg i)
  have hLoadInt : Integrable (fun z => G z * φ z) μ := hG.integrable_mul hφ
  have hRi : Integrable R μ := hFluxInt.sub hLoadInt
  have hRzero : (∫ z, (R z).re ∂μ) = 0 := by
    change (∫ z, RCLike.re (R z) ∂μ) = 0; rw [integral_re hRi, show (∫ z, R z ∂μ) = 0 by dsimp only [R]; rw [integral_sub hFluxInt hLoadInt, heq, sub_self]]; simp
  have hJ : Integrable J μ :=
    (((dirichlet_localized_memLp η (by simpa [coordDir] using hg 0)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).add
      ((dirichlet_localized_memLp η (by simpa [coordDir] using hg 1)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))).congr
      (Eventually.of_forall fun z => by change ‖η z * dirD v 1 z‖ ^ 2 + ‖η z * dirD v Complex.I z‖ ^ 2 = _; simp only [J, norm_mul, mul_pow]; ring)
  have hGsq := hG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hCsq : Integrable (fun z => ‖C 0 z‖ ^ 2 + ‖C 1 z‖ ^ 2) μ :=
    ((hC 0).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).add ((hC 1).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  have hvsq := hm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hRre : Integrable (fun z => (R z).re) μ := hRi.re
  have hRG : Integrable (fun z => (R z).re + ‖G z‖ ^ 2) μ := hRre.add hGsq
  have hRGC : Integrable (fun z => (R z).re + ‖G z‖ ^ 2 + (4 * M + 2 * B ^ 2) * (‖C 0 z‖ ^ 2 + ‖C 1 z‖ ^ 2)) μ := hRG.add (hCsq.const_mul _)
  have hright : Integrable (fun z => (R z).re + ‖G z‖ ^ 2 + (4 * M + 2 * B ^ 2) * (‖C 0 z‖ ^ 2 + ‖C 1 z‖ ^ 2) + (32 * B ^ 2 * M ^ 3 + 2) * ‖v z‖ ^ 2) μ :=
    hRGC.add (hvsq.const_mul _)
  have hmono := integral_mono_ae (hJ.div_const (2 * M)) hright (by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hzU
    have hdv := (hs.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    have hφd (d : ℂ) : dirD φ d z = w z * conj (dirD v d z) + (dirD (η : ℂ → ℂ) d z * conj (η z) + η z * conj (dirD (η : ℂ → ℂ) d z)) * conj (v z) := by
      have hηd := ((η.property.1.differentiable (by simp)) z).hasFDerivAt
      have hwd : dirD (w : ℂ → ℂ) d z = dirD (η : ℂ → ℂ) d z * conj (η z) + η z * conj (dirD (η : ℂ → ℂ) d z) := by
        change fderiv ℝ ((η : ℂ → ℂ) * (Complex.conjCLE ∘ (η : ℂ → ℂ))) z d = _
        rw [(hηd.mul (Complex.conjCLE.hasFDerivAt.comp z hηd)).fderiv]; simp [dirD]; ring
      change fderiv ℝ ((w : ℂ → ℂ) * (Complex.conjCLE ∘ v)) z d = _
      rw [(((w.property.1.differentiable (by simp)) z).hasFDerivAt.mul (Complex.conjCLE.hasFDerivAt.comp z hdv.hasFDerivAt)).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply, Complex.conjCLE_apply, smul_eq_mul]
      change w z * conj (dirD v d z) + conj (v z) * dirD (w : ℂ → ℂ) d z = _; rw [hwd]; ring
    have hRpoint : R z = (F 0 z + C 0 z) * (w z * conj (dirD v 1 z) + (dirD (η : ℂ → ℂ) 1 z * conj (η z) + η z * conj (dirD (η : ℂ → ℂ) 1 z)) * conj (v z)) +
        (F 1 z + C 1 z) * (w z * conj (dirD v Complex.I z) + (dirD (η : ℂ → ℂ) Complex.I z * conj (η z) + η z * conj (dirD (η : ℂ → ℂ) Complex.I z)) * conj (v z)) -
        G z * w z * conj (v z) := by
      dsimp only [R]; rw [Fin.sum_univ_two]; simp only [coordDir, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hφd 1, hφd Complex.I]; dsimp only [φ]; ring
    change J z / (2 * M) ≤ (R z).re + ‖G z‖ ^ 2 + (4 * M + 2 * B ^ 2) * (‖C 0 z‖ ^ 2 + ‖C 1 z‖ ^ 2) + (32 * B ^ 2 * M ^ 3 + 2) * ‖v z‖ ^ 2
    rw [hRpoint]
    exact absorption_pointwise hM hB (η z) (dirD (η : ℂ → ℂ) 1 z) (dirD (η : ℂ → ℂ) Complex.I z) (v z) (dirD v 1 z) (dirD v Complex.I z)
      (F 0 z) (F 1 z) (C 0 z) (C 1 z) (G z) (hη z) (by simpa [coordDir] using hηgrad z 0) (by simpa [coordDir] using hηgrad z 1) (hcoer z hzU) (hFbound z hzU))
  rw [integral_add hRGC (hvsq.const_mul _), integral_add hRG (hCsq.const_mul _), integral_add hRre hGsq,
    hRzero, zero_add, integral_const_mul, integral_const_mul] at hmono
  simpa only [J, div_eq_mul_inv, integral_mul_const] using hmono

theorem dirichletShiftedFlux_coercive {f : ℝ → ℝ} {K : NNReal} (hLip : LipschitzWith K f) (h : ℝ) (v : ℂ → ℂ) (z : ℂ) :
    (‖dirD v 1 z‖ ^ 2 + ‖dirD v Complex.I z‖ ^ 2) / (2 * (1 + (K : ℝ) ^ 2)) ≤
      (dirichletShiftedFlux f h v 0 z * conj (dirD v 1 z) + dirichletShiftedFlux f h v 1 z * conj (dirD v Complex.I z)).re := by
  let d := deriv f (z + (h : ℂ)).re; let x := dirD v 1 z; let y := dirD v Complex.I z
  have heq : ((x - (d : ℂ) * y) * conj x + (-(d : ℂ) * x + (1 + (d : ℂ) ^ 2) * y) * conj y).re = ‖x - (d : ℂ) * y‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]; ring
  change (‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * (1 + (K : ℝ) ^ 2)) ≤ ((x - (d : ℂ) * y) * conj x + (-(d : ℂ) * x + (1 + (d : ℂ) ^ 2) * y) * conj y).re
  rw [heq]; exact (smoothDirichletGraph_complex_energy_bounds hLip (z + (h : ℂ)).re x y).1

theorem dirichletShiftedFlux_norm_sum_bound {f : ℝ → ℝ} {K : NNReal} (hLip : LipschitzWith K f) (h : ℝ) (v : ℂ → ℂ) (z : ℂ) :
    ‖dirichletShiftedFlux f h v 0 z‖ + ‖dirichletShiftedFlux f h v 1 z‖ ≤
      2 * (2 * (1 + (K : ℝ) ^ 2)) * (‖dirD v 1 z‖ + ‖dirD v Complex.I z‖) := by
  let M := 2 * (1 + (K : ℝ) ^ 2); let d := dirichletGraphSlope f (z + (h : ℂ)); let x := dirD v 1 z; let y := dirD v Complex.I z
  have hd : ‖d‖ ≤ (K : ℝ) := by simpa only [d, dirichletGraphSlope, Complex.norm_real] using norm_deriv_le_of_lipschitz hLip (x₀ := (z + (h : ℂ)).re)
  have ha : ‖(1 : ℂ) + d ^ 2‖ ≤ 1 + (K : ℝ) ^ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one, norm_pow]; exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hd 2))
  have h1 : ‖x - d * y‖ ≤ ‖x‖ + ‖d‖ * ‖y‖ := (norm_sub_le _ _).trans (by rw [norm_mul])
  have h2 : ‖-d * x + (1 + d ^ 2) * y‖ ≤ ‖d‖ * ‖x‖ + ‖(1 : ℂ) + d ^ 2‖ * ‖y‖ :=
    (norm_add_le _ _).trans (by simp only [norm_mul, norm_neg]; rfl)
  change ‖x - d * y‖ + ‖-d * x + (1 + d ^ 2) * y‖ ≤ 2 * M * (‖x‖ + ‖y‖)
  nlinarith [sq_nonneg ((K : ℝ) - 1), sq_nonneg (K : ℝ), norm_nonneg x, norm_nonneg y, norm_nonneg d]

theorem dirichletShiftedFlux_memLp {U : Set ℂ} {f : ℝ → ℝ} {K : NNReal} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hLip : LipschitzWith K f) (h : ℝ) {v : ℂ → ℂ} (hg : ∀ i : Fin 2, MemLp (dirD v (coordDir i)) 2 (volume.restrict U)) (i : Fin 2) :
    MemLp (dirichletShiftedFlux f h v i) 2 (volume.restrict U) := by
  let d : ℂ → ℂ := fun z => dirichletGraphSlope f (z + (h : ℂ))
  have hd : Continuous d := (dirichletGraphSlope_contDiff hf).continuous.comp (continuous_id.add continuous_const)
  have hdb (z : ℂ) : ‖d z‖ ≤ (K : ℝ) := by simpa only [d, dirichletGraphSlope, Complex.norm_real] using norm_deriv_le_of_lipschitz hLip (x₀ := (z + (h : ℂ)).re)
  have hdx : MemLp (dirD v 1) 2 (volume.restrict U) := by simpa [coordDir] using hg 0
  have hdy : MemLp (dirD v Complex.I) 2 (volume.restrict U) := by simpa [coordDir] using hg 1
  fin_cases i
  · exact hdx.sub (bounded_mul_memLp hd.aestronglyMeasurable hdb hdy)
  · exact (bounded_mul_memLp (C := (K : ℝ)) hd.neg.aestronglyMeasurable (fun z => by rw [Pi.neg_apply, norm_neg]; exact hdb z) hdx).add
      (bounded_mul_memLp (C := 1 + (K : ℝ) ^ 2) (continuous_const.add (hd.pow 2)).aestronglyMeasurable
        (fun z => (norm_add_le _ _).trans (by rw [norm_one, norm_pow]; exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hdb z) 2))) hdy)

theorem exists_dirichlet_boundary_energy_cutoff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ r < b ∧ ∃ (η : smoothTraceTests) (B : ℝ),
      0 ≤ B ∧ tsupport (η : ℂ → ℂ) ⊆ {z : ℂ | |z.re| < a ∧ z.im < b} ∧ (∀ z : ℂ, ‖η z‖ ≤ 1) ∧
      (∀ z : ℂ, ∀ i : Fin 2, ‖dirD (η : ℂ → ℂ) (coordDir i) z‖ ≤ B) ∧ ∀ z ∈ HB (r / 2) (r / 2), η z = 1 := by
  let r := min a b / 8
  have hr : 0 < r := div_pos (lt_min ha hb) (by norm_num)
  have h2a : 2 * r < a := by dsimp [r]; linarith [min_le_left a b, lt_min ha hb]
  have h2b : 2 * r < b := by dsimp [r]; linarith [min_le_right a b, lt_min ha hb]
  let κ : ContDiffBump (0 : ℂ) := ⟨r, 2 * r, hr, by linarith⟩
  let η : smoothTraceTests := ⟨fun z => (κ z : ℂ), Complex.ofRealCLM.contDiff.comp κ.contDiff,
    κ.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero, subset_univ _⟩
  obtain ⟨B₀, hB₀⟩ := (η.property.dirD 1).2.1.exists_bound_of_continuous (η.property.dirD 1).1.continuous
  obtain ⟨B₁, hB₁⟩ := (η.property.dirD Complex.I).2.1.exists_bound_of_continuous (η.property.dirD Complex.I).1.continuous
  refine ⟨r, hr, by linarith, by linarith, η, max 0 (max B₀ B₁), le_max_left _ _, fun z hz => ?_, fun z => ?_, fun z i => ?_, fun z hz => ?_⟩
  · have hzκ : z ∈ closedBall (0 : ℂ) (2 * r) := by
      change z ∈ closedBall (0 : ℂ) κ.rOut; rw [← κ.tsupport_eq]
      exact tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (κ : ℂ → ℝ) hz
    have hzn : ‖z‖ ≤ 2 * r := by simpa [mem_closedBall, dist_zero_right] using hzκ
    exact ⟨((Complex.abs_re_le_norm z).trans hzn).trans_lt h2a, ((le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hzn)).trans_lt h2b⟩
  · change ‖(κ z : ℂ)‖ ≤ 1; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (κ.nonneg' z)]; exact κ.le_one
  · fin_cases i
    · exact (hB₀ z).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB₁ z).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hzn : ‖z‖ ≤ r := (Complex.norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_pos hz.2.1]; linarith [hz.1, hz.2.2])
    change (κ z : ℂ) = 1; rw [κ.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hzn), Complex.ofReal_one]

theorem dirichlet_dirD_comm {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    {z : ℂ} (hz : z ∈ U) (v w : ℂ) : dirD (dirD u v) w z = dirD (dirD u w) v z := by
  have hu := hs.contDiffAt (hU.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).differentiableAt (by simp)
  have hD (v w : ℂ) : dirD (dirD u v) w z = fderiv ℝ (fderiv ℝ u) z w v := by
    change fderiv ℝ (fun x => fderiv ℝ u x v) z w = _; rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
  rw [hD, hD]
  exact (hu.isSymmSndFDerivAt (by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (show (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top))).eq w v

end PolyaNeumann

end

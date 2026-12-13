module

public import RequestProject.RiemannMappingBoundaryDerivative
public import RequestProject.LocalDirichletGenuineChart
public import RequestProject.PhysicalHardySupport
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric Filter Complex
open scoped Topology

theorem riemannMapping_circleTrace_contDiff {Ω : Set ℂ}
    (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) (himage : F '' ball (0 : ℂ) 1 = Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalCircleTrace (riemannMappingClosedExtension F)) ∧
      ∀ θ : ℝ, deriv (physicalCircleTrace (riemannMappingClosedExtension F)) θ ≠ 0 := by
  have hall (θ : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (physicalCircleTrace (riemannMappingClosedExtension F)) θ ∧
      deriv (physicalCircleTrace (riemannMappingClosedExtension F)) θ ≠ 0 := by
    let p := riemannMappingClosedExtension F (circleMap 0 1 θ)
    have hp : p ∈ frontier Ω := riemannMappingClosedExtension_mem_frontier hb hS.isLipschitzDomain hsc F hF hinj himage
      (by simp only [norm_circleMap_zero, abs_one])
    obtain ⟨d, c, hc, f, hf, K, A, b, ρ, X, Y, _, _, hf₀, _, _, hρ, hρA, hρb, hchart, hclosed, hmap,
      huc, hus, _, hXc, hYc, hXu, hYu, hXsmooth, hYsmooth⟩ :=
      exists_riemannMapping_genuine_gradient_smooth_boundary_fields hb hS hsc F hF hinj himage hp
    let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
    let u := riemannMappingDirichletRemainder F d ∘ Ψ
    let L := riemannMappingGreenLogDatum F d Ψ
    let G := riemannMappingFlattenedGreen F Ψ
    have hΨ : ContDiff ℝ (⊤ : ℕ∞) (Ψ : ℂ → ℂ) := smoothDirichletGraphChart_contDiff p c hc hf
    have hΨ₀ : Ψ 0 = p := by simp [Ψ, smoothDirichletGraphShear, hf₀]
    have hpne : p ≠ F 0 := fun he => (hS.1.1.frontier_eq ▸ he ▸ hp).2 (riemannMapping_pole_mem F himage)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Ψ.continuous.continuousAt.eventually (eventually_ne_nhds (by rwa [hΨ₀])))
    let r := min ρ (ε / 4)
    have hr : 0 < r := lt_min hρ (by positivity)
    have hrρ : r ≤ ρ := min_le_left _ _
    have hrA : r < A := hrρ.trans_lt (hρA.trans (by linarith))
    have hrb : r < b := hrρ.trans_lt hρb
    let U := smoothDirichletHalfBox r r; let V := smoothDirichletClosedHalfBox r r
    have hne : ∀ z ∈ V, Ψ z ≠ F 0 := fun z hz => hball (mem_ball_zero_iff.mpr
      ((Complex.norm_le_abs_re_add_abs_im z).trans_lt (by rw [abs_of_nonneg hz.2.1]; linarith [hz.1, hz.2.2, min_le_right ρ (ε / 4)])))
    have hUρ : U ⊆ smoothDirichletHalfBox ρ ρ := fun _ hz => ⟨hz.1.trans_le hrρ, hz.2.1, hz.2.2.trans_le hrρ⟩
    have hVρ : V ⊆ smoothDirichletClosedHalfBox ρ ρ := fun _ hz => ⟨hz.1.trans hrρ, hz.2.1, hz.2.2.trans hrρ⟩
    have hUA : U ⊆ smoothDirichletHalfBox A b := fun _ hz => ⟨hz.1.trans hrA, hz.2.1, hz.2.2.trans hrb⟩
    have hVA : V ⊆ smoothDirichletClosedHalfBox A b := fun _ hz => ⟨hz.1.trans hrA.le, hz.2.1, hz.2.2.trans hrb.le⟩
    have hUV : U ⊆ V := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
    have hchart' (z : ℂ) (hzre : |z.re| < r) (hzim : |z.im| < r) : Ψ z ∈ Ω ↔ 0 < z.im := hchart z (hzre.trans hrA) (hzim.trans hrb)
    have hLs (z : ℂ) (hz : z ∈ V) : ContDiffAt ℝ (⊤ : ℕ∞) L z := riemannMappingGreenLogDatum_contDiffAt F d hΨ.contDiffAt (hne z hz)
    have hDs (w z : ℂ) (hz : z ∈ V) : ContDiffAt ℝ (⊤ : ℕ∞) (dirD L w) z := contDiffAt_infty_dirD (hLs z hz) w
    have hV₀ : (0 : ℂ) ∈ V := by simp [V, smoothDirichletClosedHalfBox, hr.le]
    have hLsmooth (w : ℂ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => dirD L w (x : ℂ)) 0 :=
      (hDs w 0 hV₀).comp (f := fun x : ℝ => (x : ℂ)) (g := dirD L w) 0 Complex.ofRealCLM.contDiff.contDiffAt
    let P : ℂ → ℂ := fun z => X z + dirD L 1 z; let Q : ℂ → ℂ := fun z => Y z + dirD L I z
    have hsum : EqOn G (fun z => u z + L z) V := fun z hz =>
      riemannMappingFlattenedGreen_eq_remainder_add_datum hb hS hsc F hF hinj himage d Ψ (hclosed (hVA hz)) (hne z hz)
    have hU : IsOpen U := isOpen_smoothDirichletHalfBox r r
    have hd (w : ℂ) : EqOn (dirD G w) (fun z => dirD u w z + dirD L w z) U := fun z hz => by
      rw [dirichlet_bootstrap_dirD_eqOn hU (hsum.mono hUV) w hz]
      exact dirichlet_normal_dirD_add (((hus.mono hUA).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
        ((hLs z (hUV hz)).differentiableAt (by simp)) w
    have hJ : ContinuousOn (riemannMappingClosedInverse F ∘ Ψ) V :=
      (riemannMappingClosedInverse_continuousOn hb hS hsc F hF hinj himage).comp Ψ.continuous.continuousOn fun _ hz => hclosed (hVA hz)
    have hPc : ContinuousOn P V := (hXc.mono hVρ).add fun z hz => (hDs 1 z hz).continuousAt.continuousWithinAt
    have hQc : ContinuousOn Q V := (hYc.mono hVρ).add fun z hz => (hDs I z hz).continuousAt.continuousWithinAt
    have hP : EqOn P (dirD G 1) U := fun z hz => by rw [hd 1 hz]; change X z + dirD L 1 z = _; rw [hXu (hUρ hz)]
    have hQ : EqOn Q (dirD G I) U := fun z hz => by rw [hd I hz]; change Y z + dirD L I z = _; rw [hYu (hUρ hz)]
    let β : ℝ → ℂ := fun x => Ψ (x : ℂ)
    let α : ℝ → ℂ := fun x => riemannMappingClosedInverse F (β x)
    have hα : ContDiffAt ℝ (⊤ : ℕ∞) α 0 := riemannMappingBoundaryTrace_contDiffAt_of_green_fields hb hS hsc F hF hinj himage
      p c hc hf hr hr (fun _ hz => hmap (hUA hz)) (fun z hz => hne z (hUV hz)) hJ hPc hQc hP hQ
      (hXsmooth.add (hLsmooth 1)) (hYsmooth.add (hLsmooth I))
    have hdα : deriv α 0 ≠ 0 := riemannMappingBoundaryTrace_deriv_ne_zero_of_green_fields hb hS hsc F hF hinj himage
      p c hc hf hf₀ hp hr hr hchart' (fun _ hz => hmap (hUA hz)) (fun z hz => hne z (hUV hz)) hJ
      (((huc.mono hVA).add fun z hz => (hLs z hz).continuousAt.continuousWithinAt).congr hsum)
      (((hus.mono hUA).add fun z hz => (hLs z (hUV hz)).contDiffWithinAt).congr (hsum.mono hUV)) hPc hQc hP hQ
    -- Invert `α` via its local real phase `φ`
    have hfront : ∀ᶠ x : ℝ in 𝓝 0, β x ∈ frontier Ω := Filter.Eventually.mono (Ioo_mem_nhds (by linarith : -r < 0) hr) fun x hx =>
      smoothDirichletGraphChart_mem_frontier hS.1.1 p c hc f hf.continuous hr hchart' (abs_lt.mpr hx)
    have hcircle : ∀ᶠ x in 𝓝 (0 : ℝ), ‖α x‖ = 1 :=
      hfront.mono fun _ hx => riemannMappingClosedInverse_norm_frontier hb hS hsc F hF hinj himage hx
    have hcenter : α 0 = circleMap 0 1 θ := by
      simpa only [α, β, Complex.ofReal_zero, hΨ₀] using
        riemannMappingClosedInverse_left hb hS hsc F hF hinj himage (circleMap_mem_closedBall 0 zero_le_one θ)
    have hforward : ∀ᶠ x in 𝓝 (0 : ℝ), riemannMappingClosedExtension F (α x) = β x :=
      hfront.mono fun _ hx => (riemannMappingClosedInverse_mem_right hb hS hsc F hF hinj himage (frontier_subset_closure hx)).2
    have hn₀ : α 0 ≠ 0 := fun h => by simpa [h] using hcircle.self_of_nhds
    let φ : ℝ → ℝ := fun x => (Complex.log (α x / α 0)).im
    have hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ 0 := Complex.imCLM.contDiff.contDiffAt.comp 0
      (((Complex.contDiffAt_log (by simp [hn₀] : α 0 / α 0 ∈ Complex.slitPlane)).restrict_scalars ℝ).comp
        (f := fun x : ℝ => α x / α 0) (g := Complex.log) 0 (hα.div_const _))
    have hφ₀ : φ 0 = 0 := by simp [φ, hn₀]
    have hrec : ∀ᶠ x in 𝓝 (0 : ℝ), α x = α 0 * circleMap 0 1 (φ x) := hcircle.mono fun x hx => by
      have hrat : ‖α x / α 0‖ = 1 := by rw [norm_div, hx, hcircle.self_of_nhds, div_one]
      have hne' : α x / α 0 ≠ 0 := fun h => by simp [h] at hrat
      have hlog : Complex.log (α x / α 0) = (φ x : ℂ) * I := by
        simpa only [φ, Complex.log_re, hrat, Real.log_one, Complex.ofReal_zero, zero_add] using (Complex.re_add_im (Complex.log (α x / α 0))).symm
      have hexp : circleMap 0 1 (φ x) = α x / α 0 := by
        simp only [circleMap_zero, Complex.ofReal_one, one_mul, ← hlog]; exact Complex.exp_log hne'
      rw [hexp]; field_simp [hn₀]
    have hdφ : HasDerivAt φ (deriv φ 0) 0 := (hφ.differentiableAt (by simp)).hasDerivAt
    have hcφ : deriv φ 0 ≠ 0 := fun hz => hdα (by
      have ha : HasDerivAt α (α 0 * (deriv φ 0 • (circleMap 0 1 (φ 0) * I))) 0 :=
        (((hasDerivAt_circleMap 0 1 _).scomp 0 hdφ).const_mul (α 0)).congr_of_eventuallyEq hrec
      rw [ha.deriv, hz, zero_smul, mul_zero])
    have hfd := hdφ.hasFDerivAt_equiv hcφ
    let e := hφ.toOpenPartialHomeomorph φ hfd (by simp)
    have he : (e : ℝ → ℝ) = φ := rfl
    have hs : (0 : ℝ) ∈ e.source := hφ.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have ht : (0 : ℝ) ∈ e.target := by simpa only [hφ₀] using hφ.image_mem_toOpenPartialHomeomorph_target hfd (by simp)
    have he₀ : e.symm 0 = 0 := by simpa only [he, hφ₀] using e.left_inv hs
    have hid : HasDerivAt (e : ℝ → ℝ) (deriv φ 0) (e.symm 0) := by simpa only [he₀, he] using hdφ
    have hi : ContDiffAt ℝ (⊤ : ℕ∞) (e.symm : ℝ → ℝ) 0 := e.contDiffAt_symm_deriv hcφ ht hid (by simpa only [he₀, he] using hφ)
    let g : ℝ → ℝ := fun t => e.symm (t - θ)
    have hg₀ : g θ = 0 := by simp only [g, sub_self, he₀]
    have hgs : ContDiffAt ℝ (⊤ : ℕ∞) g θ := (by simpa only [sub_self] using hi : ContDiffAt ℝ (⊤ : ℕ∞) (e.symm : ℝ → ℝ) (θ - θ)).comp
      (f := fun t : ℝ => t - θ) (g := (e.symm : ℝ → ℝ)) θ (contDiffAt_id.sub contDiffAt_const)
    have hgd : HasDerivAt g (deriv φ 0)⁻¹ θ := by
      simpa only [g, one_mul, mul_one, Function.comp_def, id] using (e.hasDerivAt_symm ht hcφ hid).comp_of_eq θ ((hasDerivAt_id θ).sub_const θ) (by simp)
    have hgt : Tendsto g (𝓝 θ) (𝓝 0) := by simpa only [hg₀] using hgs.continuousAt.tendsto
    have hcircleG : ∀ᶠ t in 𝓝 θ, α (g t) = circleMap 0 1 t := by
      have hshift : Tendsto (fun t : ℝ => t - θ) (𝓝 θ) (𝓝 0) := by
        simpa only [Pi.sub_def, id, sub_self] using (continuousAt_id.sub continuousAt_const : ContinuousAt (fun t : ℝ => t - θ) θ).tendsto
      filter_upwards [hshift.eventually (e.eventually_right_inverse ht), hgt.eventually hrec] with t ht' hrec'
      change φ (g t) = t - θ at ht'
      rw [hrec', hcenter, ht', circleMap_zero_mul, one_mul]; congr 1; ring
    have heq : physicalCircleTrace (riemannMappingClosedExtension F) =ᶠ[𝓝 θ] β ∘ g := by
      filter_upwards [hcircleG, hgt.eventually hforward] with t hct hft
      simpa only [physicalCircleTrace, Function.comp_apply, hct] using hft
    have hβ : ContDiffAt ℝ (⊤ : ℕ∞) β 0 := (hΨ.comp Complex.ofRealCLM.contDiff).contDiffAt
    have hdβ : deriv β 0 ≠ 0 := by
      have h := (smoothDirichletGraphChart_hasFDerivAt p c hc hf ((0 : ℝ) : ℂ)).comp_hasDerivAt 0 (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
      have h' : HasDerivAt β (c⁻¹ * (1 + ((deriv f 0 : ℝ) : ℂ) * I)) 0 := by
        simpa only [β, Ψ, Function.comp_def, Complex.ofRealCLM_apply, smul_apply, smoothDirichletGraphDifferential_apply,
          Complex.ofReal_re, Complex.ofReal_one, Complex.one_re, mul_one, Complex.real_smul, smul_eq_mul] using h
      rw [h'.deriv]; exact mul_ne_zero (inv_ne_zero hc) fun hz => by have hr := congrArg Complex.re hz; norm_num [Complex.mul_re] at hr
    refine ⟨((hg₀.symm ▸ hβ : ContDiffAt ℝ (⊤ : ℕ∞) β (g θ)).comp θ hgs).congr_of_eventuallyEq heq, ?_⟩
    rw [((((hβ.differentiableAt (by simp)).hasDerivAt.scomp_of_eq θ hgd hg₀.symm).congr_of_eventuallyEq heq).deriv)]
    exact smul_ne_zero (inv_ne_zero hcφ) hdβ
  exact ⟨contDiff_iff_contDiffAt.mpr fun θ => (hall θ).1, fun θ => (hall θ).2⟩

end PolyaNeumann

end

module

public import RequestProject.LocalDirichletBoundaryJets
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric Filter Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff ComplexConjugate InnerProductSpace

def riemannMappingFlattenedGreen (F : ℂ → ℂ) (Ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (riemannMappingGreen F (Ψ z) : ℂ)

def riemannMappingGreenLogDatum (F : ℂ → ℂ) (d : smoothTraceTests) (Ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  d (Ψ z) - (((1 / 2 : ℝ) * Real.log (‖Ψ z - F 0‖ ^ 2) : ℝ) : ℂ)

theorem riemannMappingGreenLogDatum_contDiffAt (F : ℂ → ℂ) (d : smoothTraceTests) {Ψ : ℂ → ℂ} {z : ℂ}
    (hΨ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ z) (hne : Ψ z ≠ F 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (riemannMappingGreenLogDatum F d Ψ) z :=
  (d.property.1.contDiffAt.comp z hΨ).sub (Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (contDiffAt_const.mul (((hΨ.sub contDiffAt_const).norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))))))

theorem contDiffAt_infty_dirD {φ : ℂ → ℂ} {z : ℂ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ z) (v : ℂ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (dirD φ v) z :=
  (hφ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiffAt_const

theorem riemannMappingFlattenedGreen_eq_remainder_add_datum {Ω : Set ℂ}
    (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) (himage : F '' ball (0 : ℂ) 1 = Ω)
    (d : smoothTraceTests) (Ψ : ℂ → ℂ) {z : ℂ} (hz : Ψ z ∈ closure Ω) (hne : Ψ z ≠ F 0) :
    riemannMappingFlattenedGreen F Ψ z =
      riemannMappingDirichletRemainder F d (Ψ z) + riemannMappingGreenLogDatum F d Ψ z := by
  rw [riemannMappingFlattenedGreen, riemannMappingDirichletRemainder, riemannMappingGreenLogDatum,
    riemannMappingGreenCorrection_eq hb hS hsc F hF hinj himage hz hne, Real.log_pow]
  push_cast; ring

private def greenBdryCoef (f : ℝ → ℝ) (P Q : ℂ → ℂ) (z : ℂ) : ℂ :=
  (-(P z - ((deriv f z.re : ℝ) : ℂ) * Q z) + Complex.I * Q z) * (1 + Complex.I * ((deriv f z.re : ℝ) : ℂ))

private theorem complex_eq_mul_log_grad (j D : ℂ) (hj : j ≠ 0) :
    D = j * (-((-⟪j, D⟫_ℝ / ‖j‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((-⟪j, D * Complex.I⟫_ℝ / ‖j‖ ^ 2 : ℝ) : ℂ)) := by
  have hn : j.re * j.re + j.im * j.im ≠ 0 := by
    simpa only [← Complex.normSq_apply, Complex.normSq_eq_norm_sq] using pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
  have hn₂ : j.re ^ 2 + j.im ^ 2 ≠ 0 := by simpa only [pow_two] using hn
  apply Complex.ext <;>
    simp only [Complex.inner, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, one_mul,
      add_zero, zero_add, sub_zero] <;> field_simp [hn, hn₂] <;> ring

section BoundaryTransfer

variable {Ω : Set ℂ} (hbΩ : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω)
    (hsc : SimplyConnectedSpace Ω) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) (himage : F '' ball (0 : ℂ) 1 = Ω)
    (p c : ℂ) (hc : c ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b : ℝ}

include hbΩ hS hsc hF hinj himage

local notation "HB" => smoothDirichletHalfBox
local notation "CHB" => smoothDirichletClosedHalfBox

private theorem trace_hasDerivAt (ha : 0 < a) (hb : 0 < b)
    (hmap : MapsTo (smoothDirichletGraphChart p c hc f hf.continuous) (HB a b) Ω)
    (hpole : ∀ z ∈ HB a b, smoothDirichletGraphChart p c hc f hf.continuous z ≠ F 0)
    (hJ : ContinuousOn (riemannMappingClosedInverse F ∘ smoothDirichletGraphChart p c hc f hf.continuous) (CHB a b))
    {P Q : ℂ → ℂ} (hPc : ContinuousOn P (CHB a b)) (hQc : ContinuousOn Q (CHB a b))
    (hP : EqOn P (dirD (riemannMappingFlattenedGreen F (smoothDirichletGraphChart p c hc f hf.continuous)) 1) (HB a b))
    (hQ : EqOn Q (dirD (riemannMappingFlattenedGreen F (smoothDirichletGraphChart p c hc f hf.continuous)) Complex.I) (HB a b))
    {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (fun s : ℝ => riemannMappingClosedInverse F (smoothDirichletGraphChart p c hc f hf.continuous (s : ℂ)))
      (riemannMappingClosedInverse F (smoothDirichletGraphChart p c hc f hf.continuous (x : ℂ)) * greenBdryCoef f P Q (x : ℂ)) x := by
  let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
  let J := riemannMappingClosedInverse F
  let G := riemannMappingFlattenedGreen F Ψ
  have hd_cont : Continuous (fun z : ℂ => ((deriv f z.re : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((contDiff_infty_iff_deriv.mp hf).2.continuous.comp Complex.continuous_re)
  have hBc : ContinuousOn (greenBdryCoef f P Q) (CHB a b) :=
    ((hPc.sub (hd_cont.continuousOn.mul hQc)).neg.add (continuousOn_const.mul hQc)).mul
      (continuousOn_const.add (continuousOn_const.mul hd_cont.continuousOn))
  refine dirichlet_boundary_horizontal_hasDerivAt ha hb hJ (hJ.mul hBc) (fun s hs y hy => ?_) hx
  let z := rectangularComplexCoord (s, y)
  have hz : z ∈ HB a b := rectangularComplexCoord_mem_halfBox ⟨hs, hy⟩
  have hΩz := hmap hz; have hnez := hpole z hz
  have hdJ : DifferentiableAt ℂ J (Ψ z) :=
    (riemannMappingClosedInverse_differentiableOn hbΩ hS hsc F hF hinj himage).differentiableAt (hS.1.1.mem_nhds hΩz)
  have hdG : DifferentiableAt ℝ (fun w : ℂ => (riemannMappingGreen F w : ℂ)) (Ψ z) :=
    Complex.ofRealCLM.differentiableAt.comp _ ((riemannMappingGreen_harmonicOnNhd hbΩ hS hsc F hF hinj himage (Ψ z) ⟨hΩz, hnez⟩).1.differentiableAt (by norm_num))
  have hGfderiv (v : ℂ) : fderiv ℝ (fun w : ℂ => (riemannMappingGreen F w : ℂ)) (Ψ z) v =
      ((-⟪J (Ψ z), deriv J (Ψ z) * v⟫_ℝ / ‖J (Ψ z)‖ ^ 2 : ℝ) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ riemannMappingGreen F) (Ψ z) v = _
    rw [fderiv_comp (Ψ z) Complex.ofRealCLM.differentiableAt
      ((riemannMappingGreen_harmonicOnNhd hbΩ hS hsc F hF hinj himage (Ψ z) ⟨hΩz, hnez⟩).1.differentiableAt (by norm_num)),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      riemannMappingGreen_fderiv hbΩ hS hsc F hF hinj himage hΩz hnez]
  obtain ⟨hX, hY⟩ := smoothDirichletGraphChart_pullback_gradient p c hc hf hdG
  change dirD G 1 z - ((deriv f z.re : ℝ) : ℂ) * dirD G Complex.I z = _ at hX
  change dirD G Complex.I z = _ at hY
  rw [hGfderiv, show deriv J (Ψ z) * (1 / c) = deriv J (Ψ z) / c by ring] at hX
  rw [hGfderiv, show deriv J (Ψ z) * (Complex.I / c) = (deriv J (Ψ z) / c) * Complex.I by ring] at hY
  have hDJ : deriv J (Ψ z) / c = J (Ψ z) * (-(P z - ((deriv f z.re : ℝ) : ℂ) * Q z) + Complex.I * Q z) := by
    rw [hP hz, hQ hz, hX, hY]
    exact complex_eq_mul_log_grad (J (Ψ z)) (deriv J (Ψ z) / c)
      (riemannMappingClosedInverse_nonzero hbΩ hS hsc F hF hinj himage (subset_closure hΩz) hnez)
  have hrow := ((hdJ.restrictScalars ℝ).comp z (smoothDirichletGraphChart_hasFDerivAt p c hc hf z).differentiableAt).hasFDerivAt.comp_hasDerivAt
    s ((Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((y : ℂ) * Complex.I))
  change HasDerivAt (fun t : ℝ => J (Ψ (rectangularComplexCoord (t, y)))) (dirD (J ∘ Ψ) 1 z) s at hrow
  have hdir : dirD (J ∘ Ψ) 1 z = J (Ψ z) * greenBdryCoef f P Q z := by
    change fderiv ℝ (J ∘ Ψ) z 1 = _
    rw [fderiv_comp z (hdJ.restrictScalars ℝ) (smoothDirichletGraphChart_hasFDerivAt p c hc hf z).differentiableAt,
      ContinuousLinearMap.comp_apply, hdJ.fderiv_restrictScalars ℝ]
    change fderiv ℂ J (Ψ z) (fderiv ℝ Ψ z 1) = _
    rw [fderiv_eq_deriv_mul, smoothDirichletGraphChart_fderiv_apply p c hc hf z 1]
    simp only [Complex.one_re, mul_one, Complex.real_smul, div_eq_mul_inv]
    rw [show deriv J (Ψ z) * (c⁻¹ * (1 + ((deriv f z.re : ℝ) : ℂ) * Complex.I)) = (deriv J (Ψ z) / c) * (1 + Complex.I * ((deriv f z.re : ℝ) : ℂ)) by ring, hDJ, greenBdryCoef]
    ring
  rwa [hdir] at hrow

theorem riemannMappingBoundaryTrace_contDiffAt_of_green_fields
    (ha : 0 < a) (hb : 0 < b)
    (hmap : MapsTo (smoothDirichletGraphChart p c hc f hf.continuous) (HB a b) Ω)
    (hpole : ∀ z ∈ HB a b, smoothDirichletGraphChart p c hc f hf.continuous z ≠ F 0)
    (hJ : ContinuousOn (riemannMappingClosedInverse F ∘ smoothDirichletGraphChart p c hc f hf.continuous) (CHB a b))
    {P Q : ℂ → ℂ} (hPc : ContinuousOn P (CHB a b)) (hQc : ContinuousOn Q (CHB a b))
    (hP : EqOn P (dirD (riemannMappingFlattenedGreen F (smoothDirichletGraphChart p c hc f hf.continuous)) 1) (HB a b))
    (hQ : EqOn Q (dirD (riemannMappingFlattenedGreen F (smoothDirichletGraphChart p c hc f hf.continuous)) Complex.I) (HB a b))
    (hPs : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => P (x : ℂ)) 0)
    (hQs : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => Q (x : ℂ)) 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => riemannMappingClosedInverse F (smoothDirichletGraphChart p c hc f hf.continuous (x : ℂ))) 0 := by
  let α : ℝ → ℂ := fun x => riemannMappingClosedInverse F (smoothDirichletGraphChart p c hc f hf.continuous (x : ℂ))
  let B : ℝ → ℂ := fun x => greenBdryCoef f P Q (x : ℂ)
  have hB : ContDiffAt ℝ (⊤ : ℕ∞) B 0 := by
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ((deriv f x : ℝ) : ℂ)) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (contDiff_infty_iff_deriv.mp hf).2.contDiffAt
    simpa only [B, greenBdryCoef, Complex.ofReal_re] using
      ((hPs.sub (hd.mul hQs)).neg.add (contDiffAt_const.mul hQs)).mul (contDiffAt_const.add (contDiffAt_const.mul hd))
  have hd : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt α (α x * B x) x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, ha⟩) fun x hx =>
      trace_hasDerivAt hbΩ hS hsc F hF hinj himage p c hc hf ha hb hmap hpole hJ hPc hQc hP hQ hx
  refine contDiffAt_infty.mpr fun n => ?_
  induction n with
  | zero => exact contDiffAt_zero.mpr ⟨_, hd, fun _ hx => hx.continuousAt.continuousWithinAt⟩
  | succ n ih =>
      exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun x => ContinuousLinearMap.toSpanSingleton ℝ (α x * B x),
        ⟨_, hd, fun _ hx => hx.hasFDerivAt⟩,
        (ContinuousLinearMap.toSpanSingletonCLE : ℂ ≃L[ℝ] (ℝ →L[ℝ] ℂ)).contDiff.contDiffAt.comp 0
          (ih.mul (hB.of_le (WithTop.coe_le_coe.mpr le_top)))⟩

theorem riemannMappingBoundaryTrace_deriv_ne_zero_of_green_fields
    (hf₀ : f 0 = 0) (hp : p ∈ frontier Ω) (ha : 0 < a) (hb : 0 < b)
    (hchart : ∀ z : ℂ, |z.re| < a → |z.im| < b → (smoothDirichletGraphChart p c hc f hf.continuous z ∈ Ω ↔ 0 < z.im))
    (hmap : MapsTo (smoothDirichletGraphChart p c hc f hf.continuous) (HB a b) Ω)
    (hpole : ∀ z ∈ HB a b, smoothDirichletGraphChart p c hc f hf.continuous z ≠ F 0)
    (hJ : ContinuousOn (riemannMappingClosedInverse F ∘ smoothDirichletGraphChart p c hc f hf.continuous) (CHB a b))
    (hGc : ContinuousOn (riemannMappingFlattenedGreen F (smoothDirichletGraphChart p c hc f hf.continuous)) (CHB a b))
    (hGs : ContDiffOn ℝ (⊤ : ℕ∞) (riemannMappingFlattenedGreen F (smoothDirichletGraphChart p c hc f hf.continuous)) (HB a b))
    {P Q : ℂ → ℂ} (hPc : ContinuousOn P (CHB a b)) (hQc : ContinuousOn Q (CHB a b))
    (hP : EqOn P (dirD (riemannMappingFlattenedGreen F (smoothDirichletGraphChart p c hc f hf.continuous)) 1) (HB a b))
    (hQ : EqOn Q (dirD (riemannMappingFlattenedGreen F (smoothDirichletGraphChart p c hc f hf.continuous)) Complex.I) (HB a b)) :
    deriv (fun x : ℝ => riemannMappingClosedInverse F (smoothDirichletGraphChart p c hc f hf.continuous (x : ℂ))) 0 ≠ 0 := by
  let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
  have hz : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  have hΨ₀ : Ψ 0 = p := by simp [Ψ, smoothDirichletGraphShear, hf₀]
  have hP₀ : P 0 = 0 := by
    simpa only [Complex.ofReal_zero] using dirichlet_zero_boundary_horizontal_extension ha hb hGs hGc
      (fun x hx => by
        simp only [riemannMappingFlattenedGreen, riemannMappingGreen_frontier hbΩ hS hsc F hF hinj himage
          (smoothDirichletGraphChart_mem_frontier hS.1.1 p c hc f hf.continuous hb hchart (abs_lt.mpr hx)), Complex.ofReal_zero]) hPc hP hz
  have hQ₀ : Q 0 ≠ 0 := fun hQ₀ => by
    have hpne : p ≠ F 0 := fun he => (hS.1.1.frontier_eq ▸ he ▸ hp).2 (riemannMapping_pole_mem F himage)
    obtain ⟨v, δ, A, _, hδ, hA, hray⟩ := exists_riemannMappingGreen_inward_ray_lower hbΩ hS hsc F hF hinj himage hp
    let w : ℝ → ℂ := fun t => p + (t : ℂ) * v; let ζ : ℝ → ℂ := fun t => Ψ.symm (w t); let R : ℝ → ℂ := fun t => (riemannMappingGreen F (w t) : ℂ)
    have hw : Continuous w := by fun_prop
    have hw₀ : w 0 = p := by simp [w]
    have hζ₀ : ζ 0 = 0 := by change Ψ.symm (w 0) = 0; rw [hw₀, ← hΨ₀, Ψ.symm_apply_apply]
    have hζlim : Tendsto ζ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := hζ₀ ▸ (Ψ.symm.continuous.comp hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrelim : Tendsto (fun t : ℝ => |(ζ t).re|) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [Complex.zero_re, abs_zero, Function.comp_def] using continuous_abs.continuousAt.tendsto.comp (Complex.continuous_re.continuousAt.tendsto.comp hζlim)
    have himlim : Tendsto (fun t : ℝ => |(ζ t).im|) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [Complex.zero_im, abs_zero, Function.comp_def] using continuous_abs.continuousAt.tendsto.comp (Complex.continuous_im.continuousAt.tendsto.comp hζlim)
    have hζbox : ∀ᶠ t in 𝓝[>] (0 : ℝ), ζ t ∈ HB a b := by
      filter_upwards [self_mem_nhdsWithin, hrelim.eventually_lt_const ha, himlim.eventually_lt_const hb,
        (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht htr hti htδ
      exact ⟨htr, (hchart (ζ t) htr hti).mp (by change Ψ (ζ t) ∈ Ω; rw [Ψ.apply_symm_apply]; exact (hray t ht htδ).1),
        (le_abs_self _).trans_lt hti⟩
    have hζcl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ζ t ∈ CHB a b := hζbox.mono fun _ ht => ⟨ht.1.le, ht.2.1.le, ht.2.2.le⟩
    have hζwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ζ hζlim hζcl
    have hz₀ : (0 : ℂ) ∈ CHB a b := ⟨by simpa using ha.le, by simp, by simpa using hb.le⟩
    have hder : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt R
        (((c * v).re : ℂ) * P (ζ t) + (((c * v).im - deriv f (ζ t).re * (c * v).re : ℝ) : ℂ) * Q (ζ t)) t := by
      filter_upwards [hζbox, self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t hzt ht htδ
      obtain ⟨hwt, hwne, _⟩ := hray t ht htδ
      have hdG : DifferentiableAt ℝ (fun z : ℂ => (riemannMappingGreen F z : ℂ)) (w t) :=
        Complex.ofRealCLM.differentiableAt.comp _ ((riemannMappingGreen_harmonicOnNhd hbΩ hS hsc F hF hinj himage (w t) ⟨hwt, hwne⟩).1.differentiableAt (by norm_num))
      have hdR := hdG.hasFDerivAt.comp_hasDerivAt t (by simpa only [id, Complex.ofReal_one, one_mul] using (((hasDerivAt_id t).ofReal_comp).mul_const v).const_add p : HasDerivAt w v t)
      have he : Ψ (ζ t) = w t := Ψ.apply_symm_apply (w t)
      obtain ⟨hX, hY⟩ := smoothDirichletGraphChart_pullback_gradient p c hc hf (by rwa [he] : DifferentiableAt ℝ (fun z => (riemannMappingGreen F z : ℂ)) (Ψ (ζ t)))
      have hv_dec : v = (c * v).re • (1 / c : ℂ) + (c * v).im • (Complex.I / c) := by
        calc v = (c * v) / c := (mul_div_cancel_left₀ v hc).symm
          _ = (((c * v).re : ℂ) + ((c * v).im : ℂ) * Complex.I) / c := by rw [Complex.re_add_im]
          _ = _ := by simp only [Complex.real_smul, div_eq_mul_inv]; ring
      have hfd : fderiv ℝ (fun z : ℂ => (riemannMappingGreen F z : ℂ)) (w t) v =
          ((c * v).re : ℂ) * P (ζ t) + (((c * v).im - deriv f (ζ t).re * (c * v).re : ℝ) : ℂ) * Q (ζ t) := by
        rw [← he, hP hzt, hQ hzt]
        change fderiv ℝ (fun z : ℂ => (riemannMappingGreen F z : ℂ)) (Ψ (ζ t)) v = _
        calc fderiv ℝ (fun z : ℂ => (riemannMappingGreen F z : ℂ)) (Ψ (ζ t)) v
            = fderiv ℝ (fun z : ℂ => (riemannMappingGreen F z : ℂ)) (Ψ (ζ t)) ((c * v).re • (1 / c : ℂ) + (c * v).im • (Complex.I / c)) := congrArg _ hv_dec
          _ = ((c * v).re : ℂ) * (dirD (riemannMappingFlattenedGreen F Ψ) 1 (ζ t) - ((deriv f (ζ t).re : ℝ) : ℂ) * dirD (riemannMappingFlattenedGreen F Ψ) Complex.I (ζ t)) +
              ((c * v).im : ℂ) * dirD (riemannMappingFlattenedGreen F Ψ) Complex.I (ζ t) := by
            rw [map_add, map_smul, map_smul, ← hX, ← hY, Complex.real_smul, Complex.real_smul]; rfl
          _ = _ := by push_cast; ring
      rwa [hfd] at hdR
    obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hder
    have hRlim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) := by
      have hwlim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 p) := by simpa only [hw₀] using (hw.tendsto 0).mono_left nhdsWithin_le_nhds
      have hh := ((Complex.continuous_ofReal.comp_continuousOn (riemannMappingGreen_continuousOn hbΩ hS hsc F hF hinj himage)) p ⟨frontier_subset_closure hp, hpne⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hwlim
          (by filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht htδ
              exact ⟨subset_closure (hray t ht htδ).1, (hray t ht htδ).2.1⟩))
      simpa only [R, hw₀, Function.comp_def] using hh
    have hDlim : Tendsto (fun t : ℝ => deriv R t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have hcoef : Continuous (fun z : ℂ => (((c * v).im - deriv f z.re * (c * v).re : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub (((contDiff_infty_iff_deriv.mp hf).2.continuous.comp Complex.continuous_re).mul continuous_const))
      have hh := (tendsto_const_nhds (x := ((c * v).re : ℂ)).mul ((hPc 0 hz₀).tendsto.comp hζwithin)).add
        ((hcoef.continuousAt.tendsto.comp hζlim).mul ((hQc 0 hz₀).tendsto.comp hζwithin))
      rw [hP₀, hQ₀, mul_zero, mul_zero, add_zero] at hh
      exact hh.congr' (hder.mono fun _ ht => ht.deriv.symm)
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi (0 : ℝ) by simp)).mp
      ((hasDerivWithinAt_Ici_of_tendsto_deriv (fun _ ht => (hsub ht).differentiableAt.differentiableWithinAt)
        (hRlim.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)) (Ioo_mem_nhdsGT hε) hDlim).mono Ioi_subset_Ici_self)
    have hR₀ : R 0 = 0 := by simp [R, hw₀, riemannMappingGreen_frontier hbΩ hS hsc F hF hinj himage hp]
    have hbad : A ≤ (0 : ℂ).re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsl) (by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht htδ
      change A ≤ (slope R 0 t).re
      simp only [slope_def_module, hR₀, sub_zero, Complex.smul_re, smul_eq_mul, R, Complex.ofReal_re]
      simpa only [w, div_eq_mul_inv, mul_comm] using (le_div_iff₀ ht).mpr (hray t ht htδ).2.2)
    exact (not_le_of_gt hA) hbad
  have hd := trace_hasDerivAt hbΩ hS hsc F hF hinj himage p c hc hf ha hb hmap hpole hJ hPc hQc hP hQ hz
  have hj : riemannMappingClosedInverse F (Ψ 0) ≠ 0 := by
    rw [hΨ₀]; exact norm_ne_zero_iff.mp (by rw [riemannMappingClosedInverse_norm_frontier hbΩ hS hsc F hF hinj himage hp]; exact one_ne_zero)
  have hleft : ((deriv f 0 : ℝ) : ℂ) + Complex.I ≠ 0 := fun he => by have := congrArg Complex.im he; simp at this
  have hright : 1 + Complex.I * ((deriv f 0 : ℝ) : ℂ) ≠ 0 := fun he => by have := congrArg Complex.re he; simp at this
  rw [hd.deriv, Complex.ofReal_zero, show greenBdryCoef f P Q 0 = Q 0 * (((deriv f 0 : ℝ) : ℂ) + Complex.I) * (1 + Complex.I * ((deriv f 0 : ℝ) : ℂ)) by
    simp only [greenBdryCoef, Complex.zero_re, hP₀]; ring]
  exact mul_ne_zero hj (mul_ne_zero (mul_ne_zero hQ₀ hleft) hright)

end BoundaryTransfer

end PolyaNeumann

end

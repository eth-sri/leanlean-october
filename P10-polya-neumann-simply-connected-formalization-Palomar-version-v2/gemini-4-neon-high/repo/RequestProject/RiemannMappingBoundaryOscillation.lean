module

public import RequestProject.RiemannMappingEnergy
public import RequestProject.GreenWinding
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal Real

def riemannInteriorDerivative (F : ℂ → ℂ) (z : ℂ) : ℂ := (ball (0 : ℂ) 1).indicator (deriv F) z

def riemannCapDerivative (F : ℂ → ℂ) (c : ℂ) (r θ : ℝ) : ℂ :=
  riemannInteriorDerivative F (circleMap c r θ) * (circleMap 0 r θ * Complex.I)

private theorem riemannCapDerivative_measurable (F : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    Measurable (riemannCapDerivative F c r) :=
  (((measurable_deriv F).indicator measurableSet_ball).comp (continuous_circleMap c r).measurable).mul
    ((continuous_circleMap 0 r).measurable.mul_const Complex.I)

theorem norm_riemannCapDerivative (F : ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖riemannCapDerivative F c r θ‖ = r * ‖riemannInteriorDerivative F (circleMap c r θ)‖ := by
  simp only [riemannCapDerivative, norm_mul, norm_circleMap_zero, abs_of_nonneg hr, Complex.norm_I, mul_one, mul_comm]

theorem riemannCapDerivative_hasDerivAt (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (c : ℂ) (r θ : ℝ) (hθ : circleMap c r θ ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun t => F (circleMap c r t)) (riemannCapDerivative F c r θ) θ := by
  simpa only [riemannCapDerivative, riemannInteriorDerivative, indicator_of_mem hθ, Function.comp_def] using
    ((hF.differentiableAt (isOpen_ball.mem_nhds hθ)).hasDerivAt).comp θ (hasDerivAt_circleMap c r θ)

theorem riemannMapping_exists_small_cap_length (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hinj : InjOn F (ball (0 : ℂ) 1))
    (hb : Bornology.IsBounded (F '' ball (0 : ℂ) 1))
    (c : ℂ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) δ,
      IntegrableOn (riemannCapDerivative F c r) (Ioo (-π) π) ∧
      (∫ θ in Ioo (-π) π, ‖riemannCapDerivative F c r θ‖) < ε := by
  let g : ℂ → ℝ := fun z => ‖riemannInteriorDerivative F z‖ ^ 2
  have hgm : Measurable g := (((measurable_deriv F).indicator measurableSet_ball).norm).pow_const 2
  have hgi : Integrable g := ((interiorConformal_deriv_sq_integrable F hF hinj hb).integrable_indicator measurableSet_ball).congr
    (Eventually.of_forall fun z => by by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [g, riemannInteriorDerivative, hz])
  have hgp : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (circleMap c p.1 p.2)) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    have heq : ∀ p : ℝ × ℝ, c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := fun p => by
      rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp_rw [← heq]
    refine ⟨(measurable_fst.mul (hgm.comp (measurable_const.add measurable_complexPolarCoord_symm))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hli : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ‖p.1 * g (c + Complex.polarCoord.symm p)‖ₑ) = ∫⁻ z : ℂ, ‖g (c + z)‖ₑ := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
      change ‖p.1 * g (c + Complex.polarCoord.symm p)‖ₑ = ENNReal.ofReal p.1 • ‖g (c + Complex.polarCoord.symm p)‖ₑ
      rw [enorm_mul, Real.enorm_eq_ofReal hp.1.le]; rfl
    exact hli ▸ (hgi.comp_add_left c).hasFiniteIntegral
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hgp
  let R : ℝ → ℝ := fun r => ∫ θ in Ioo (-π) π, r * g (circleMap c r θ)
  have hR : IntegrableOn R (Ioi (0 : ℝ)) := hgp.integral_prod_left
  have hslice : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), IntegrableOn (fun θ => g (circleMap c r θ)) (Ioo (-π) π) := by
    filter_upwards [hgp.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with r hr (hr0 : 0 < r)
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul] using hr.const_mul r⁻¹
  let a : ℝ := ε / (4 * π)
  have ha : 0 < a := div_pos hε (by positivity)
  let η : ℝ := 2 * a * ε
  have hη : 0 < η := by positivity
  obtain ⟨r, hr, hs, hsmall⟩ : ∃ r ∈ Ioo (0 : ℝ) δ, IntegrableOn (fun θ => g (circleMap c r θ)) (Ioo (-π) π) ∧ r * R r < η := by
    by_contra hn
    have hge : ∀ r ∈ Ioo (0 : ℝ) δ, IntegrableOn (fun θ => g (circleMap c r θ)) (Ioo (-π) π) → η ≤ r * R r :=
      fun r hr hp => le_of_not_gt fun hh => hn ⟨r, hr, hp, hh⟩
    have hi : IntegrableOn (fun r : ℝ => η * r⁻¹) (Ioo 0 δ) := (hR.mono_set Ioo_subset_Ioi_self).mono'
      (measurable_const.mul measurable_inv).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hslice] with r hr hp
        rw [Real.norm_of_nonneg (mul_nonneg hη.le (inv_nonneg.mpr hr.1.le))]
        simpa only [div_eq_mul_inv] using (div_le_iff₀ hr.1).2 (by simpa only [mul_comm] using hge r hr hp))
    have hinv : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioo 0 δ) := by
      simpa only [IntegrableOn, Real.rpow_neg_one, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] using hi.const_mul η⁻¹
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hδ).1 hinv]
  have hsq : IntegrableOn (fun θ => ‖riemannCapDerivative F c r θ‖ ^ 2) (Ioo (-π) π) := by
    simpa only [IntegrableOn, norm_riemannCapDerivative F c hr.1.le, mul_pow, g] using hs.const_mul (r ^ 2)
  have hconst (t : ℝ) : IntegrableOn (fun _ : ℝ => t) (Ioo (-π) π) := integrableOn_const (by simp [Real.volume_Ioo])
  have hi : IntegrableOn (riemannCapDerivative F c r) (Ioo (-π) π) :=
    ((hconst 1).add hsq).mono' (riemannCapDerivative_measurable F c r).aestronglyMeasurable
      (Eventually.of_forall fun θ => by dsimp; nlinarith [sq_nonneg (‖riemannCapDerivative F c r θ‖ - 1)])
  have hsqsmall : (∫ θ in Ioo (-π) π, ‖riemannCapDerivative F c r θ‖ ^ 2) < η := by
    simpa only [R, norm_riemannCapDerivative F c hr.1.le, mul_pow, integral_const_mul, ← mul_assoc, ← pow_two, g] using hsmall
  have hle := integral_mono hi.norm ((hconst a).add (hsq.div_const (4 * a))) fun θ => by
    dsimp only [Pi.add_apply]
    have h : (‖riemannCapDerivative F c r θ‖ - a) * (4 * a) ≤ ‖riemannCapDerivative F c r θ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖riemannCapDerivative F c r θ‖ - 2 * a)]
    linarith [(le_div_iff₀ (show 0 < 4 * a by positivity)).2 h]
  have hmeas : (∫ _ in Ioo (-π) π, a) = 2 * π * a := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]; ring
  simp only [Pi.add_apply] at hle
  rw [integral_add (hconst a) (hsq.div_const (4 * a)), hmeas, integral_div] at hle
  have hdiv : (∫ θ in Ioo (-π) π, ‖riemannCapDerivative F c r θ‖ ^ 2) / (4 * a) < ε / 2 :=
    (div_lt_iff₀ (show 0 < 4 * a by positivity)).2 (by nlinarith [hsqsmall])
  have hhalf : 2 * π * a = ε / 2 := by dsimp [a]; field_simp [Real.pi_pos.ne']; ring
  exact ⟨r, hr, hi, hle.trans_lt (by linarith)⟩

theorem riemannCapDerivative_periodic (F : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    Function.Periodic (riemannCapDerivative F c r) (2 * π) := fun θ => by
  simp only [riemannCapDerivative, periodic_circleMap c r θ, periodic_circleMap 0 r θ]

theorem riemannCapDerivative_intervalIntegrable (F : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (hi : IntegrableOn (riemannCapDerivative F c r) (Ioo (-π) π)) (a b : ℝ) :
    IntervalIntegrable (riemannCapDerivative F c r) volume a b :=
  (riemannCapDerivative_periodic F c r).intervalIntegrable Real.two_pi_pos.ne'
    (by rwa [show -π + 2 * π = π by ring, intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]) a b

theorem riemannMapping_cap_continuous_extension (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (c : ℂ) (r : ℝ)
    (hi : IntegrableOn (riemannCapDerivative F c r) (Ioo (-π) π))
    {a b : ℝ} (hab : a < b) (harc : MapsTo (circleMap c r) (Ioo a b) (ball (0 : ℂ) 1)) :
    ∃ G : ℝ → ℂ, Continuous G ∧
      EqOn G (fun θ => F (circleMap c r θ)) (Ioo a b) ∧
      Tendsto (fun θ => F (circleMap c r θ)) (𝓝[Ioo a b] a) (𝓝 (G a)) ∧
      Tendsto (fun θ => F (circleMap c r θ)) (𝓝[Ioo a b] b) (𝓝 (G b)) := by
  let t : ℝ := (a + b) / 2
  have ht : t ∈ Ioo a b := by dsimp [t]; constructor <;> linarith
  let V := riemannCapDerivative F c r
  have hVi := riemannCapDerivative_intervalIntegrable F c r hi
  let G : ℝ → ℂ := fun θ => F (circleMap c r t) + ∫ s in t..θ, V s
  have hGc : Continuous G := continuous_const.add (intervalIntegral.continuous_primitive hVi t)
  have hVc (θ : ℝ) (hθ : circleMap c r θ ∈ ball (0 : ℂ) 1) : ContinuousAt V θ :=
    ((((hF.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hθ)).comp (continuous_circleMap c r).continuousAt).mul
      ((continuous_circleMap 0 r).continuousAt.mul_const Complex.I)).congr
      (Filter.Eventually.mono ((continuous_circleMap c r).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hθ)) fun u hu => by
        simp only [V, riemannCapDerivative, riemannInteriorDerivative, indicator_of_mem hu, Pi.mul_apply, Function.comp_apply])
  have hGd (θ : ℝ) (hθ : θ ∈ Ioo a b) : HasDerivAt G (V θ) θ := by
    simpa only [G, zero_add] using (intervalIntegral.integral_hasDerivAt_right (hVi t θ)
      (riemannCapDerivative_measurable F c r).aestronglyMeasurable.stronglyMeasurableAtFilter (hVc θ (harc hθ))).const_add _
  have hfd (θ : ℝ) (hθ : θ ∈ Ioo a b) := riemannCapDerivative_hasDerivAt F hF c r θ (harc hθ)
  have heq : EqOn G (fun θ => F (circleMap c r θ)) (Ioo a b) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun θ hθ => (hGd θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ => (hfd θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ => by rw [(hGd θ hθ).deriv, (hfd θ hθ).deriv]) ht (by simp [G])
  exact ⟨G, hGc, heq,
    ((hGc.tendsto a).mono_left nhdsWithin_le_nhds).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ h => heq h),
    ((hGc.tendsto b).mono_left nhdsWithin_le_nhds).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ h => heq h)⟩

theorem riemannMapping_cap_extension_subarc_displacement (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (c : ℂ) (r : ℝ)
    (hi : IntegrableOn (riemannCapDerivative F c r) (Ioo (-π) π))
    {a b : ℝ} (harc : MapsTo (circleMap c r) (Ioo a b) (ball (0 : ℂ) 1))
    {G : ℝ → ℂ} (hGc : Continuous G) (hGeq : EqOn G (fun θ => F (circleMap c r θ)) (Ioo a b))
    {θ τ : ℝ} (hθ : θ ∈ Icc a b) (hτ : τ ∈ Icc a b) (hθτ : θ ≤ τ) :
    ‖G τ - G θ‖ ≤ ∫ s in θ..τ, ‖riemannCapDerivative F c r s‖ := by
  have hsub : Ioo θ τ ⊆ Ioo a b := fun _ hs => ⟨hθ.1.trans_lt hs.1, hs.2.trans_le hτ.2⟩
  have hGd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt G (riemannCapDerivative F c r s) s :=
    (riemannCapDerivative_hasDerivAt F hF c r s (harc hs)).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun _ hu => hGeq hu)
  exact norm_sub_le_integral_of_norm_deriv_le_of_le hθτ hGc.continuousOn
    (fun s hs => (hGd s (hsub hs)).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall fun s hs => by rw [(hGd s (hsub hs)).deriv])
    (riemannCapDerivative_intervalIntegrable F c r hi θ τ).norm

theorem riemannMapping_limit_mem_frontier {A : Type*} {l : Filter A} [NeBot l]
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hinj : InjOn F (ball (0 : ℂ) 1))
    {z : A → ℂ} {ζ w : ℂ} (hζ : ‖ζ‖ = 1) (hzin : ∀ᶠ x in l, z x ∈ ball (0 : ℂ) 1)
    (hz : Tendsto z l (𝓝 ζ)) (hw : Tendsto (fun x => F (z x)) l (𝓝 w)) :
    w ∈ frontier (F '' ball (0 : ℂ) 1) := by
  have hopen := RiemannInterior.isOpen_image_of_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF hinj subset_rfl isOpen_ball
  rw [hopen.frontier_eq]
  refine ⟨mem_closure_of_tendsto hw (hzin.mono fun _ hx => mem_image_of_mem F hx), fun hwin => ?_⟩
  obtain ⟨J, hJ, hJmap, hJF, _⟩ := RiemannInterior.exists_holomorphic_inverse isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF hinj
  have hJz : Tendsto z l (𝓝 (J w)) :=
    ((hJ.continuousOn w hwin).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hw, hzin.mono fun _ hx => mem_image_of_mem F hx⟩)).congr'
      (hzin.mono fun _ hx => hJF _ hx)
  have hmem := hJmap hwin
  rw [mem_ball_zero_iff, ← tendsto_nhds_unique hz hJz, hζ] at hmem; linarith

def riemannCapCenterAngle (ζ : ℂ) : ℝ := Complex.arg (-ζ)
def riemannCapHalfAngle (r : ℝ) : ℝ := Real.arccos (r / 2)

theorem riemannCap_geometry {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    let a := riemannCapCenterAngle ζ - riemannCapHalfAngle r
    let b := riemannCapCenterAngle ζ + riemannCapHalfAngle r
    a < b ∧ b ≤ a + 2 * π ∧ MapsTo (circleMap ζ r) (Ioo a b) (ball (0 : ℂ) 1) ∧
      ‖circleMap ζ r a‖ = 1 ∧ ‖circleMap ζ r b‖ = 1 := by
  let α := riemannCapHalfAngle r
  have hα : 0 < α := Real.arccos_pos.2 (by linarith)
  have hαπ : α ≤ π := Real.arccos_le_pi _
  have hc : Real.cos α = r / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hnsq (θ : ℝ) : ‖circleMap ζ r (riemannCapCenterAngle ζ + θ)‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos θ := by
    have he : Complex.exp ((riemannCapCenterAngle ζ : ℂ) * Complex.I) = -ζ := by
      simpa only [riemannCapCenterAngle, norm_neg, hζ, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (-ζ)
    have hce : circleMap ζ r (riemannCapCenterAngle ζ + θ) = ζ * (1 - circleMap 0 r θ) := by
      simp only [circleMap, zero_add, Complex.ofReal_add, add_mul, Complex.exp_add, he]; ring
    rw [hce, norm_mul, hζ, one_mul, ← Complex.normSq_eq_norm_sq]
    have h1 : Complex.normSq (1 - circleMap 0 r θ) = (1 - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
      simp [circleMap, Complex.normSq_apply, pow_two]
    rw [h1]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  dsimp
  refine ⟨by dsimp [α] at hα; linarith, by dsimp [α] at hαπ; linarith, fun θ hθ => ?_, ?_, ?_⟩
  · let u := θ - riemannCapCenterAngle ζ
    have hcos : r / 2 < Real.cos u := by
      rw [← hc, ← Real.cos_abs u]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hαπ (abs_lt.2 ⟨by dsimp [u, α]; linarith [hθ.1], by dsimp [u, α]; linarith [hθ.2]⟩)
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), show θ = riemannCapCenterAngle ζ + u by dsimp [u]; ring, hnsq]; nlinarith
  · have hsq : ‖circleMap ζ r (riemannCapCenterAngle ζ - α)‖ ^ 2 = 1 := by
      rw [show riemannCapCenterAngle ζ - α = riemannCapCenterAngle ζ + (-α) by ring, hnsq, Real.cos_neg, hc]; ring
    nlinarith [norm_nonneg (circleMap ζ r (riemannCapCenterAngle ζ - α))]
  · have hsq : ‖circleMap ζ r (riemannCapCenterAngle ζ + α)‖ ^ 2 = 1 := by rw [hnsq, hc]; ring
    nlinarith [norm_nonneg (circleMap ζ r (riemannCapCenterAngle ζ + α))]

end PolyaNeumann

end

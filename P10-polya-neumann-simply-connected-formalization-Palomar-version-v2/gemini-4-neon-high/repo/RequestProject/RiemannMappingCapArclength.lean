module

public import RequestProject.RiemannMappingBoundaryCrosscut
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology Real

def riemannCapArcLength (F : ℂ → ℂ) (c : ℂ) (r a θ : ℝ) : ℝ := ∫ s in a..θ, ‖riemannCapDerivative F c r s‖

theorem riemannCapDerivative_continuousAt_interior (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (c : ℂ) (r θ : ℝ)
    (hθ : circleMap c r θ ∈ ball (0 : ℂ) 1) : ContinuousAt (riemannCapDerivative F c r) θ :=
  ((((hF.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hθ)).comp (continuous_circleMap c r).continuousAt).mul
    ((continuous_circleMap 0 r).continuousAt.mul_const Complex.I)).congr
    (Filter.Eventually.mono ((continuous_circleMap c r).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hθ)) fun _ ht => by
      simp only [riemannCapDerivative, riemannInteriorDerivative, indicator_of_mem ht, Pi.mul_apply, Function.comp_apply])

theorem riemannCapDerivative_ne_zero_interior (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hinj : InjOn F (ball (0 : ℂ) 1))
    (c : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) (hθ : circleMap c r θ ∈ ball (0 : ℂ) 1) :
    riemannCapDerivative F c r θ ≠ 0 := norm_pos_iff.mp (by
  rw [norm_riemannCapDerivative F c hr.le θ]
  simp only [riemannInteriorDerivative, indicator_of_mem hθ]
  exact mul_pos hr (norm_pos_iff.mpr (RiemannInterior.deriv_ne_zero_of_injOn isOpen_ball hF hinj hθ)))

theorem riemannMapping_exists_small_lipschitz_cap (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hinj : InjOn F (ball (0 : ℂ) 1))
    (hb : Bornology.IsBounded (F '' ball (0 : ℂ) 1)) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (r : ℝ) (G : ℝ → ℂ) (τ : ℝ → ℝ) (H : ℝ → ℂ),
      0 < r ∧ r < δ ∧ r < 1 ∧ Continuous G ∧ Continuous τ ∧ LipschitzWith 1 H ∧
      let a := riemannCapCenterAngle ζ - riemannCapHalfAngle r
      let b := riemannCapCenterAngle ζ + riemannCapHalfAngle r
      let ℓ := riemannCapArcLength F ζ r a
      IntegrableOn (riemannCapDerivative F ζ r) (Ioo (-π) π) ∧
      0 < ℓ b ∧ ℓ b < ε ∧ EqOn G (fun θ => F (circleMap ζ r θ)) (Ioo a b) ∧
      G a ∈ frontier (F '' ball (0 : ℂ) 1) ∧ G b ∈ frontier (F '' ball (0 : ℂ) 1) ∧
      (∀ u, τ u ∈ Icc a b) ∧ (∀ u ∈ Icc 0 (ℓ b), ℓ (τ u) = u) ∧
      (∀ θ ∈ Icc a b, τ (ℓ θ) = θ ∧ H (ℓ θ) = G θ) ∧
      (∀ u, H u = G (τ u)) ∧ H 0 = G a ∧ H (ℓ b) = G b ∧
      H '' Icc 0 (ℓ b) = G '' Icc a b ∧ InjOn H (Ico 0 (ℓ b)) := by
  obtain ⟨r, hr, hi, hlength⟩ := riemannMapping_exists_small_cap_length F hF hinj hb ζ (lt_min hδ zero_lt_one) hε
  have hrδ := hr.2.trans_le (min_le_left δ 1)
  have hr1 := hr.2.trans_le (min_le_right δ 1)
  let a := riemannCapCenterAngle ζ - riemannCapHalfAngle r
  let b := riemannCapCenterAngle ζ + riemannCapHalfAngle r
  let ℓ := riemannCapArcLength F ζ r a
  obtain ⟨hab, hwidth, harc, hza, hzb⟩ := riemannCap_geometry hζ hr.1 hr1
  have hwidth' : b - a ≤ 2 * π := by linarith
  obtain ⟨G, hGc, hGeq, hGaLim, hGbLim⟩ := riemannMapping_cap_continuous_extension F hF ζ r hi hab harc
  have hGa : G a ∈ frontier (F '' ball (0 : ℂ) 1) := by
    have : NeBot (𝓝[Ioo a b] a) := left_nhdsWithin_Ioo_neBot hab
    exact riemannMapping_limit_mem_frontier F hF hinj hza (by filter_upwards [self_mem_nhdsWithin] with _ h; exact harc h)
      (((continuous_circleMap ζ r).tendsto a).mono_left nhdsWithin_le_nhds) hGaLim
  have hGb : G b ∈ frontier (F '' ball (0 : ℂ) 1) := by
    have : NeBot (𝓝[Ioo a b] b) := right_nhdsWithin_Ioo_neBot hab
    exact riemannMapping_limit_mem_frontier F hF hinj hzb (by filter_upwards [self_mem_nhdsWithin] with _ h; exact harc h)
      (((continuous_circleMap ζ r).tendsto b).mono_left nhdsWithin_le_nhds) hGbLim
  have hℓc : Continuous ℓ := intervalIntegral.continuous_primitive (fun s t => (riemannCapDerivative_intervalIntegrable F ζ r hi s t).norm) a
  have hℓsub (θ ψ : ℝ) : ℓ ψ - ℓ θ = ∫ s in θ..ψ, ‖riemannCapDerivative F ζ r s‖ :=
    intervalIntegral.integral_interval_sub_left (riemannCapDerivative_intervalIntegrable F ζ r hi a ψ).norm
      (riemannCapDerivative_intervalIntegrable F ζ r hi a θ).norm
  have hℓm : Monotone ℓ := fun θ ψ hθψ => sub_nonneg.mp (by rw [hℓsub]; exact intervalIntegral.integral_nonneg_of_forall hθψ fun _ => norm_nonneg _)
  have hdom (θ : ℝ) (hθ : θ ∈ Icc a b) (ψ : ℝ) (hψ : ψ ∈ Icc a b) (hθψ : θ ≤ ψ) : ‖G ψ - G θ‖ ≤ ℓ ψ - ℓ θ := by
    rw [hℓsub]; exact riemannMapping_cap_extension_subarc_displacement F hF ζ r hi harc hGc hGeq hθ hψ hθψ
  have hℓs : StrictMonoOn ℓ (Icc a b) := fun θ hθ ψ hψ hθψ => by
    by_contra h
    have he : ℓ θ = ℓ ψ := le_antisymm (hℓm hθψ.le) (le_of_not_gt h)
    let v := (2 * θ + ψ) / 3; let w := (θ + 2 * ψ) / 3
    have hvθ : θ < v := by dsimp [v]; linarith
    have hvw : v < w := by dsimp [v, w]; linarith
    have hwψ : w < ψ := by dsimp [w]; linarith
    have hv : v ∈ Ioo a b := ⟨hθ.1.trans_lt hvθ, (hvw.trans hwψ).trans_le hψ.2⟩
    have hw : w ∈ Ioo a b := ⟨hθ.1.trans_lt (hvθ.trans hvw), hwψ.trans_le hψ.2⟩
    have hzero : ‖G w - G v‖ ≤ 0 := by linarith [hdom v (Ioo_subset_Icc_self hv) w (Ioo_subset_Icc_self hw) hvw.le, hℓm hvθ.le, hℓm hwψ.le]
    have hGwv := sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
    exact hvw.ne (injOn_circleMap_of_abs_sub_le' hr.1.ne' hwidth' (Ioo_subset_Ico_self hw) (Ioo_subset_Ico_self hv)
      (hinj (harc hw) (harc hv) ((hGeq hw).symm.trans (hGwv.trans (hGeq hv))))).symm
  have hℓa : ℓ a = 0 := intervalIntegral.integral_same
  have hL : 0 < ℓ b := hℓa ▸ hℓs ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hLε : ℓ b < ε := (calc
    ℓ b ≤ ∫ s in a..a + 2 * π, ‖riemannCapDerivative F ζ r s‖ :=
      intervalIntegral.integral_mono_interval le_rfl hab.le hwidth (Eventually.of_forall fun _ => norm_nonneg _)
        (riemannCapDerivative_intervalIntegrable F ζ r hi a _).norm
    _ = ∫ s in (-π)..π, ‖riemannCapDerivative F ζ r s‖ := by
      simpa only [Function.comp_apply, show -π + 2 * π = π by ring] using ((riemannCapDerivative_periodic F ζ r).comp norm).intervalIntegral_add_eq a (-π)
    _ = ∫ s in Ioo (-π) π, ‖riemannCapDerivative F ζ r s‖ := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]).trans_lt hlength
  -- Construct inverse arclength parameter `τ` and 1-Lipschitz curve `H`
  let f : Icc a b → Icc 0 (ℓ b) := fun θ =>
    ⟨ℓ θ, ⟨hℓa ▸ hℓs.monotoneOn ⟨le_rfl, hab.le⟩ θ.2 θ.2.1, hℓs.monotoneOn θ.2 ⟨hab.le, le_rfl⟩ θ.2.2⟩⟩
  let e : Icc a b ≃o Icc 0 (ℓ b) := StrictMono.orderIsoOfSurjective f (fun x y h => hℓs x.2 y.2 h) fun u =>
    let ⟨θ, hθ, he⟩ := intermediate_value_Icc hab.le hℓc.continuousOn (show (u : ℝ) ∈ Icc (ℓ a) (ℓ b) by simpa only [hℓa] using u.2)
    ⟨⟨θ, hθ⟩, Subtype.ext he⟩
  let τ : ℝ → ℝ := fun u => (e.symm (projIcc 0 (ℓ b) hL.le u) : ℝ)
  let H : ℝ → ℂ := fun u => G (τ u)
  have hτc : Continuous τ := continuous_subtype_val.comp (e.symm.continuous.comp (LipschitzWith.projIcc hL.le).continuous)
  have hτm (u : ℝ) : τ u ∈ Icc a b := (e.symm _).2
  have hτℓ (u : ℝ) : ℓ (τ u) = (projIcc 0 (ℓ b) hL.le u : ℝ) := congrArg Subtype.val (e.apply_symm_apply _)
  have hτr (u : ℝ) (hu : u ∈ Icc 0 (ℓ b)) : ℓ (τ u) = u := by rw [hτℓ, projIcc_of_mem _ hu]
  have hτl (θ : ℝ) (hθ : θ ∈ Icc a b) : τ (ℓ θ) = θ := by
    have hp : projIcc 0 (ℓ b) hL.le (ℓ θ) = e ⟨θ, hθ⟩ := by rw [projIcc_of_mem _ (f ⟨θ, hθ⟩).2]; rfl
    change (e.symm (projIcc 0 (ℓ b) hL.le (ℓ θ)) : ℝ) = θ; rw [hp, e.symm_apply_apply]
  have hHlip : LipschitzWith 1 H := LipschitzWith.of_dist_le_mul fun u v => by
    have habs (θ : ℝ) (hθ : θ ∈ Icc a b) (ψ : ℝ) (hψ : ψ ∈ Icc a b) : ‖G θ - G ψ‖ ≤ |ℓ θ - ℓ ψ| := by
      rcases le_total θ ψ with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (hℓm h)), norm_sub_rev]; linarith [hdom θ hθ ψ hψ h]
      · rw [abs_of_nonneg (sub_nonneg.mpr (hℓm h))]; exact hdom ψ hψ θ hθ h
    have h := habs (τ u) (hτm u) (τ v) (hτm v); rw [hτℓ, hτℓ] at h
    have hc := (LipschitzWith.projIcc hL.le).dist_le_mul u v
    rw [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hc
    simpa only [H, dist_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq] using h.trans hc
  have hGi := riemannMapping_cap_injOn_Ico F hF hinj hr.1.ne' hwidth' harc hGeq hGa
  have hHi : InjOn H (Ico 0 (ℓ b)) := fun u hu v hv heq => by
    have hτi (s : ℝ) (hs : s ∈ Ico 0 (ℓ b)) : τ s ∈ Ico a b :=
      ⟨(hτm s).1, lt_of_le_of_ne (hτm s).2 fun hsb => by have := hτr s (Ico_subset_Icc_self hs); rw [hsb] at this; linarith [hs.2]⟩
    have hτuv := hGi (hτi u hu) (hτi v hv) heq
    have hru := hτr u (Ico_subset_Icc_self hu); rw [hτuv] at hru; exact hru.symm.trans (hτr v (Ico_subset_Icc_self hv))
  refine ⟨r, G, τ, H, hr.1, hrδ, hr1, hGc, hτc, hHlip, hi, hL, hLε, hGeq, hGa, hGb, hτm, hτr,
    fun θ hθ => ⟨hτl θ hθ, congrArg G (hτl θ hθ)⟩, fun _ => rfl,
    congrArg G (by simpa only [hℓa] using hτl a ⟨le_rfl, hab.le⟩), congrArg G (hτl b ⟨hab.le, le_rfl⟩), ?_, hHi⟩
  ext z; exact ⟨fun ⟨u, _, hz⟩ => ⟨τ u, hτm u, hz⟩, fun ⟨θ, hθ, hz⟩ => ⟨ℓ θ, (f ⟨θ, hθ⟩).2, by simp only [H, hτl θ hθ, hz]⟩⟩

end PolyaNeumann

end

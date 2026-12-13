module

public import RequestProject.LocalConformalFourierTaylor
public import RequestProject.LocalConformalArcFactorization
public import RequestProject.RiemannMappingInterior
public import RequestProject.RiemannMappingBoundaryParamRegularity

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolyaNeumann

open Set Metric Filter Complex MeasureTheory
open scoped Topology ContDiff

theorem exists_smoothConformal_coordinates (Ω : Set ℂ)
    (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω) :
    ∃ (R C K : ℝ) (F : ℂ → ℂ) (e : OpenPartialHomeomorph ℂ ℂ),
      1 < R ∧ 0 < C ∧ 0 < K ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R) ∧
      DifferentiableOn ℂ F (ball (0 : ℂ) 1) ∧
      InjOn F (closedBall (0 : ℂ) 1) ∧ F '' ball (0 : ℂ) 1 = Ω ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ F z 1 ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 1 ≤ C * ‖deriv F z‖ ^ 2) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ F z 1‖ ≤ K) ∧
      (e : ℂ → ℂ) = F ∧ closedBall (0 : ℂ) 1 ⊆ e.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
      F '' closedBall (0 : ℂ) 1 = closure Ω ∧ F '' sphere (0 : ℂ) 1 = frontier Ω := by
  obtain ⟨F₀, hF₀, hF₀inj, hF₀im⟩ := exists_interior_conformal_map Ω hS.1.1 hb hsc
  let H := riemannMappingClosedExtension F₀
  have hHF := riemannMappingClosedExtension_eqOn F₀ hF₀
  have hHs : DiffContOnCl ℂ H (ball (0 : ℂ) 1) :=
    DiffContOnCl.mk_ball (hF₀.congr fun _ hz => hHF hz)
      (riemannMappingClosedExtension_continuousOn hb hS.isLipschitzDomain hsc F₀ hF₀ hF₀inj hF₀im)
  have hHinj := riemannMappingClosedExtension_injOn hb hS.isLipschitzDomain hsc F₀ hF₀ hF₀inj hF₀im
  obtain ⟨hΓ, hΓnz⟩ := riemannMapping_circleTrace_contDiff hb hS hsc F₀ hF₀ hF₀inj hF₀im
  obtain ⟨G, hGs, hGH, hhol⟩ := exists_smooth_holomorphic_fourier_collar_of_circleTrace H hHs hΓ
  have hGinj : InjOn G (closedBall (0 : ℂ) 1) := fun _ hz _ hw he => hHinj hz hw ((hGH hz).symm.trans (he.trans (hGH hw)))
  have hR : (1 : ℝ) < 2 := by norm_num
  have hG₂ : ContDiffOn ℝ (⊤ : ℕ∞) G (ball (0 : ℂ) 2) := hGs.contDiffOn
  have hfd_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : fderiv ℝ G z 1 = deriv G z := by
    rw [(hhol.differentiableAt (isOpen_ball.mem_nhds hz)).fderiv_restrictScalars ℝ]
    change fderiv ℂ G z 1 = _; rw [fderiv_eq_deriv_mul, mul_one]
  have hnz : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ G z 1 ≠ 0 := fun z hz => by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · rw [hfd_eq (mem_ball_zero_iff.mpr hlt)]
      exact RiemannInterior.deriv_ne_zero_of_injOn isOpen_ball hhol (hGinj.mono ball_subset_closedBall) (mem_ball_zero_iff.mpr hlt)
    · have hθ : circleMap 0 1 z.arg = z := by simpa only [circleMap_zero, heq, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
      have htr : physicalCircleTrace G = physicalCircleTrace H := funext fun θ => hGH (circleMap_mem_closedBall 0 (by norm_num) θ)
      have hd : deriv (physicalCircleTrace H) z.arg = fderiv ℝ G z 1 * (z * Complex.I) := by
        simpa only [htr, hθ] using localConformal_circleTrace_deriv hR G hG₂ hhol z.arg
      exact fun hn => hΓnz z.arg (by rw [hd, hn, zero_mul])
  have hcont : ContinuousOn (fun z : ℂ => ‖fderiv ℝ G z 1‖) (closedBall (0 : ℂ) 1) :=
    ((hGs.continuous_fderiv (by simp)).clm_apply continuous_const).norm.continuousOn
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn ⟨0, by simp⟩ hcont
  have hp : 0 < ‖fderiv ℝ G z₀ 1‖ := norm_pos_iff.mpr (hnz z₀ hz₀)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  obtain ⟨e, he, hsrc, _, hes⟩ := exists_localConformalInverse hR G hG₂ hhol hGinj hnz
  refine ⟨2, (‖fderiv ℝ G z₀ 1‖ ^ 2)⁻¹, max B 1, G, e, hR, by positivity, lt_of_lt_of_le one_pos (le_max_right _ _),
    hG₂, hhol, hGinj, (hGH.mono ball_subset_closedBall).image_eq.trans (hHF.image_eq.trans hF₀im), hnz,
    fun z hz => by
      rw [← hfd_eq hz]
      exact (inv_mul_cancel₀ (by positivity)).symm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmin (ball_subset_closedBall hz)) 2) (by positivity)),
    fun z hz => (show ‖fderiv ℝ G z 1‖ ≤ B by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB z (ball_subset_closedBall hz)).trans (le_max_left _ _),
    he, hsrc, hes, hGH.image_eq.trans (riemannMappingClosedExtension_closed_image hb hS.isLipschitzDomain hsc F₀ hF₀ hF₀inj hF₀im),
    (hGH.mono sphere_subset_closedBall).image_eq.trans (riemannMappingClosedExtension_sphere_image hb hS.isLipschitzDomain hsc F₀ hF₀ hF₀inj hF₀im)⟩

end PolyaNeumann
end

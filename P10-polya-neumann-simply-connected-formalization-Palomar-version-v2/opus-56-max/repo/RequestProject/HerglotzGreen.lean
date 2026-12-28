module

public import RequestProject.Herglotz
public import RequestProject.ReconGreen
public import RequestProject.ReconTrace

/-!
# Green's identity for Herglotz waves

For a bounded Lipschitz domain `Ω` with positively oriented boundary parametrization `γ`, the
complex Green formula `∮ F dz = 2i ∫_Ω ∂̄F` extends from compactly supported to bounded
Lipschitz functions (`integral_boundary_eq_dbar_of_bounded`). Applied to products of the
Herglotz coefficients `F_m` (with `∂F_m = -(ik/2) F_{m+1}`, `∂̄F_m = -(ik/2) F_{m-1}`) it gives
the energy identity for Herglotz waves

  `∫₀^{2π} conj(g_a) h_a dθ = (k²/2) ∫_Ω (|F₁|² + |F₋₁|² − 2|F₀|²)
                            = ∫_Ω (|∇u_a|² − k² |u_a|²)`

(`integral_conj_herglotzConormal_mul_wave`), where `h_a = u_a ∘ γ` and `g_a` is the conormal
trace.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

/-- A smooth real cutoff equal to `1` on a ball. -/
lemma exists_cutoff_one_on_ball (R : ℝ) (hR : 0 < R) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ ∀ z ∈ closedBall (0 : ℂ) R, χ z = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, by linarith⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun z hz => b.one_of_mem_closedBall hz⟩

/-- `∂̄F = β` when `DF(z) w = α w + β conj(w)`. -/
lemma dbar_eq_of_hasFDerivAt {F : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z α β : ℂ} (hF : HasFDerivAt F L z)
    (hL : ∀ w, L w = α * w + β * conj w) : dbar F z = β := by
  unfold dbar
  rw [hF.fderiv, hL, hL]
  simp only [map_one, mul_one, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Green's formula `∮ F dz = 2i ∫_Ω ∂̄F` for bounded Lipschitz `F`. -/
theorem integral_boundary_eq_dbar_of_bounded {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) {F : ℂ → ℂ}
    {K : NNReal} (hF : LipschitzWith K F) {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) :
    ∫ θ in (0 : ℝ)..(2 * π), F (γ θ) * deriv γ θ = 2 * Complex.I * ∫ z in Ω, dbar F z := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ closure Ω ⊆ ball (0 : ℂ) R := by
    obtain ⟨R, hR⟩ := hb.closure.subset_ball (0 : ℂ)
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨χ, hχs, hχc, hχ1⟩ := exists_cutoff_one_on_ball R hR0
  set χc : ℂ → ℂ := fun z => (χ z : ℂ) with hχc_def
  have hχcs : ContDiff ℝ (⊤ : ℕ∞) χc := Complex.ofRealCLM.contDiff.comp hχs
  have hχcc : HasCompactSupport χc := hχc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  obtain ⟨Kχ, hKχ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχcc hχcs (by simp)
  obtain ⟨Cχ, hCχ⟩ := hχcc.exists_bound_of_continuous hχcs.continuous
  obtain ⟨KG, hKG⟩ := lipschitzWith_mul_of_bounded hKχ hF hCχ hC
  set G : ℂ → ℂ := fun z => χc z * F z with hG
  have hGc : HasCompactSupport G := hχcc.mul_right
  have hgreen := integral_boundary_eq_dbar hb hL hγ hKG hGc
  have hone : ∀ z ∈ ball (0 : ℂ) R, G z = F z := fun z hz => by
    simp [hG, hχc_def, hχ1 z (ball_subset_closedBall hz)]
  have hbdry : ∀ θ ∈ Icc (0 : ℝ) (2 * π), G (γ θ) = F (γ θ) := fun θ hθ => by
    refine hone _ (hR ?_)
    have : γ θ ∈ frontier Ω := hγ.image ▸ mem_image_of_mem γ hθ
    exact frontier_subset_closure this
  have hint : ∀ z ∈ Ω, dbar G z = dbar F z := fun z hz => by
    have hev : G =ᶠ[𝓝 z] F :=
      eventually_of_mem (isOpen_ball.mem_nhds (hR (subset_closure hz))) hone
    simp only [dbar, hev.fderiv_eq]
  rw [← setIntegral_congr_fun hL.1.1.measurableSet hint, ← hgreen]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le (by positivity)] at hθ
  simp only [hbdry θ hθ]

/-- The derivative of a Herglotz coefficient in Wirtinger form. -/
lemma herglotzCoeff_hasFDerivAt' {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (m : ℤ) (z : ℂ) :
    HasFDerivAt (herglotzCoeff k a m) (fderiv ℝ (herglotzCoeff k a m) z) z ∧
      ∀ w, fderiv ℝ (herglotzCoeff k a m) z w =
        (-(Complex.I * k / 2) * herglotzCoeff k a (m + 1) z) * w +
          (-(Complex.I * k / 2) * herglotzCoeff k a (m - 1) z) * conj w := by
  refine ⟨(differentiable_herglotzCoeff ha k m z).hasFDerivAt, fun w => ?_⟩
  rw [fderiv_herglotzCoeff_apply ha]
  ring

/-- `∂̄` of `conj(F) G` for functions with Wirtinger derivatives. -/
lemma dbar_conj_mul {F G : ℂ → ℂ} {LF LG : ℂ →L[ℝ] ℂ} {z αF βF αG βG : ℂ}
    (hF : HasFDerivAt F LF z) (hFL : ∀ w, LF w = αF * w + βF * conj w)
    (hG : HasFDerivAt G LG z) (hGL : ∀ w, LG w = αG * w + βG * conj w) :
    dbar (fun x => conj (F x) * G x) z = conj (F z) * βG + G z * conj αF := by
  have hcF : HasFDerivAt (fun x => conj (F x))
      (Complex.conjCLE.toContinuousLinearMap.comp LF) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hF
  have hP := hcF.mul hG
  refine dbar_eq_of_hasFDerivAt (α := conj (F z) * αG + G z * conj βF) hP fun w => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, hFL, hGL, smul_eq_mul]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_add, map_mul,
    Complex.conj_conj]
  ring

/-- `∂̄` of `F conj(G)`. -/
lemma dbar_mul_conj {F G : ℂ → ℂ} {LF LG : ℂ →L[ℝ] ℂ} {z αF βF αG βG : ℂ}
    (hF : HasFDerivAt F LF z) (hFL : ∀ w, LF w = αF * w + βF * conj w)
    (hG : HasFDerivAt G LG z) (hGL : ∀ w, LG w = αG * w + βG * conj w) :
    dbar (fun x => F x * conj (G x)) z = F z * conj αG + conj (G z) * βF := by
  have h := dbar_conj_mul hG hGL hF hFL
  have e : (fun x => F x * conj (G x)) = fun x => conj (G x) * F x := by
    funext x; ring
  rw [e, h]; ring

end PolyaNeumann

end

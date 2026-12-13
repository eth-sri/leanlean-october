module

public import RequestProject.ReconModes

/-!
# Unique continuation for the Helmholtz equation on discs

Fourier uniqueness on circles (`eq_zero_of_angModes`) and unique continuation for smooth
solutions of `(Δ + E) v = 0` from a small concentric disc (`eq_zero_on_ball_of_helmholtz`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace PolyaNeumann

/-- A continuous `2π`-periodic function all of whose Fourier coefficients vanish is zero. -/
theorem eq_zero_of_angModes {f : ℝ → ℂ} (hf : Continuous f) (hper : Function.Periodic f (2 * π))
    (h : ∀ n : ℤ, ∫ θ in (0 : ℝ)..2 * π, angChar n θ * f θ = 0) (θ : ℝ) : f θ = 0 := by
  haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
  let F : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, by
    refine continuous_quot_lift _ hf⟩
  have hF : ∀ x : ℝ, F (x : AddCircle (2 * π)) = f x := fun x => rfl
  have hc : ∀ n : ℤ, fourierCoeff F n = 0 := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
    have : ∫ x in (0 : ℝ)..2 * π, (fourier (-n)) (x : AddCircle (2 * π)) • F x =
        ∫ θ in (0 : ℝ)..2 * π, angChar n θ * f θ := by
      congr 1; funext x
      rw [hF, fourier_coe_apply, smul_eq_mul, angChar]
      congr 2
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      push_cast; ring
    rw [this, h n, smul_zero]
  have hs := has_pointwise_sum_fourier_series_of_summable (f := F)
    (by rw [show fourierCoeff (⇑F) = 0 from funext hc]; exact summable_zero) (θ : AddCircle (2 * π))
  simp only [hc, zero_smul] at hs
  rw [← hF]
  exact (hasSum_zero.unique hs).symm

lemma norm_eI (θ : ℝ) : ‖eI θ‖ = 1 := by
  simp [eI, Complex.norm_exp]

lemma dist_circPt (x₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : dist (circPt x₀ r θ) x₀ = r := by
  simp [circPt, dist_eq_norm, norm_eI, abs_of_nonneg hr]

lemma eI_periodic : Function.Periodic eI (2 * π) := by
  intro θ
  simp only [eI]
  push_cast
  rw [add_mul, Complex.exp_add]
  simp

lemma zero_of_modes {v : ℂ → ℂ} (hv : Continuous v) (y z : ℂ)
    (h : ∀ n, angMode v y n ‖z-y‖ = 0) : v z = 0 := by
  let r := ‖z-y‖
  have hf : Continuous fun θ => v (circPt y r θ) :=
    hv.comp ((continuous_circPt y).comp (Continuous.prodMk_right r))
  have hper : Function.Periodic (fun θ => v (circPt y r θ)) (2 * π) := by
    intro θ; simp only [circPt, eI_periodic θ]
  have := eq_zero_of_angModes hf hper h (Complex.arg (z - y))
  have hz' : circPt y r (Complex.arg (z - y)) = z := by
    simp only [circPt, eI, r]
    rw [Complex.norm_mul_exp_arg_mul_I]; ring
  rwa [hz'] at this

/-- Unique continuation for `C²` solutions of `(Δ + E) v = 0` on a disc, from a smaller
concentric disc. -/
theorem eq_zero_on_ball_of_helmholtz {v : ℂ → ℂ} (hv : ContDiff ℝ 2 v) {E : ℝ} {y : ℂ}
    {ρ δ : ℝ} (hδ : 0 < δ) (hhelm : ∀ z ∈ ball y ρ, lap v z + E * v z = 0)
    (h0 : ∀ z ∈ ball y δ, v z = 0) : ∀ z ∈ ball y ρ, v z = 0 := by
  intro z hz
  by_cases hzδ : z ∈ ball y δ
  · exact h0 z hzδ
  have hδρ : δ < ρ := lt_of_le_of_lt (not_lt.mp hzδ) (mem_ball.mp hz)
  set a := δ / 4
  have ha : 0 < a := by positivity
  -- vanishing of the modes on `(a, ρ)`
  have hmode : ∀ n : ℤ, ∀ r ∈ Ioo a ρ, angMode v y n r = 0 := by
    intro n
    have hloc : ∀ r ∈ Ioo a δ, angMode v y n r = 0 := by
      intro r hr
      simp only [angMode]
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun θ _ => ?_)
      rw [h0, mul_zero]
      rw [mem_ball, dist_circPt y (by linarith [hr.1]) θ]; exact hr.2
    have hr₀ : δ / 2 ∈ Ioo a ρ := ⟨by simp only [a]; linarith, by linarith⟩
    refine bessel_unique (m' := angMode1 v y n) (E := E) (c := (n:ℝ)^2) ha
      (fun r hr => angMode_bessel hv y n (ha.trans hr.1).ne' fun θ => hhelm _ (by
        rw [mem_ball,dist_circPt y (ha.trans hr.1).le]; exact hr.2)) hr₀
      (hloc _ ⟨hr₀.1, by linarith⟩) ?_
    have hev : angMode v y n =ᶠ[𝓝 (δ / 2)] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds (show a < δ / 2 by simp only [a]; linarith)
          (show δ / 2 < δ by linarith)] with r hr using hloc r hr
    exact (hasDerivAt_angMode hv y n (δ / 2)).unique
        ((hasDerivAt_const (δ / 2) (0 : ℂ)).congr_of_eventuallyEq hev)
  apply zero_of_modes hv.continuous y
  intro n
  apply hmode n
  rw [← dist_eq_norm]
  exact ⟨by unfold a; linarith [show δ ≤ dist z y from not_lt.mp hzδ], hz⟩

end PolyaNeumann

module

public import RequestProject.ReconUC

/-!
# Vanishing of `L²` Helmholtz solutions outside a disc

A `C²` function in `L²(ℝ²)` solving `(Δ + E) v = 0` (`E > 0`) outside a disc vanishes there
(`eq_zero_outside_of_helmholtz`): each angular mode solves Bessel's equation and is square
integrable against `r dr` by polar coordinates, hence vanishes by `bessel_rellich`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal

noncomputable section

namespace PolyaNeumann

lemma norm_angChar (n : ℤ) (θ : ℝ) : ‖angChar n θ‖ = 1 := by
  rw [angChar, Complex.norm_exp]
  simp

/-- `|m_n(r)|² ≤ 2π ∫₀^{2π} |v(x₀ + r e^{iθ})|² dθ`. -/
lemma norm_angMode_sq_le {v : ℂ → ℂ} (hv : Continuous v) (x₀ : ℂ) (n : ℤ) (r : ℝ) :
    ‖angMode v x₀ n r‖ ^ 2 ≤ 2 * π * ∫ θ in (0 : ℝ)..2 * π, ‖v (circPt x₀ r θ)‖ ^ 2 := by
  have hf := (continuous_angChar n).mul
    (hv.comp ((continuous_circPt x₀).comp (Continuous.prodMk_right r)))
  have h := norm_integral_sq_le ((memLp_continuousOn_compact
    (μ := volume) (isCompact_Icc (a := 0) (b := 2*π)) hf).mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  rw [angMode, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simpa [Function.comp_def, Function.uncurry, norm_mul, norm_angChar,
    Measure.real, ENNReal.toReal_ofReal Real.pi_pos.le] using h

lemma polarCoord_symm_eq_circPt (p : ℝ × ℝ) : Complex.polarCoord.symm p = circPt 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circPt, eI, Complex.exp_mul_I]
  push_cast
  ring

/-- The circle masses `r ∫₀^{2π} |v(r e^{iθ})|² dθ` of an `L²` function are integrable. -/
lemma integrableOn_circleMass {v : ℂ → ℂ} (hv : Continuous v) (hL2 : MemLp v 2 volume) :
    IntegrableOn (fun r => r * ∫ θ in (0 : ℝ)..2 * π, ‖v (circPt 0 r θ)‖ ^ 2) (Ioi 0) := by
  by_cases h : ∀ x, v x = 0
  · simp [h]
  push Not at h
  obtain ⟨z,hz⟩ := h
  have hp := integral_pos_of_integrable_nonneg_nonzero (hv.norm.pow 2)
    (hL2.integrable_norm_pow two_ne_zero) (fun _ => sq_nonneg _) (x := z) (by simp [hz])
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hp
  simp only [polarCoord_symm_eq_circPt, smul_eq_mul] at hp
  refine (Integrable.of_integral_ne_zero hp.ne').integral_prod_left.congr
    (Eventually.of_forall fun r => ?_)
  have per : Function.Periodic (fun θ => ‖v (circPt 0 r θ)‖ ^ 2) (2 * π) := by
    intro θ; simp only [circPt, eI_periodic θ]
  have h := per.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add, intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at h
  simp only [Pi.pow_apply]
  rw [integral_const_mul, h]

/-- An `L²` solution of `(Δ + E) v = 0` outside a disc vanishes there. -/
theorem eq_zero_outside_of_helmholtz {v : ℂ → ℂ} (hv : ContDiff ℝ 2 v) (hL2 : MemLp v 2 volume)
    {E : ℝ} (hE : 0 < E) {R : ℝ} (hR : 0 < R)
    (hhelm : ∀ z : ℂ, R < ‖z‖ → lap v z + E * v z = 0) : ∀ z : ℂ, R < ‖z‖ → v z = 0 := by
  have hmode : ∀ n : ℤ, ∀ r ∈ Ioi R, angMode v 0 n r = 0 := by
    intro n
    have hmc : Continuous (angMode v 0 n) :=
      continuous_iff_continuousAt.2 fun r => (hasDerivAt_angMode hv 0 n r).continuousAt
    refine bessel_rellich (m' := angMode1 v 0 n) hE (sq_nonneg (n:ℝ)) hR (fun r hr =>
      angMode_bessel hv 0 n (hR.trans hr).ne' fun θ => hhelm _ (by
        rw [← dist_zero_right, dist_circPt 0 (hR.trans hr).le θ]; exact hr)) ?_
    · refine Integrable.mono' (((integrableOn_circleMass hv.continuous hL2).mono_set
        (Ioi_subset_Ioi hR.le)).const_mul (2 * π)) ?_ ?_
      · exact (continuous_id.mul (hmc.norm.pow 2)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
        have hr0 : 0 ≤ r := (hR.trans hr).le
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have := norm_angMode_sq_le hv.continuous 0 n r
        nlinarith
  intro z hz
  exact zero_of_modes hv.continuous 0 z (by rw [sub_zero]; exact fun n => hmode n _ hz)

end PolyaNeumann

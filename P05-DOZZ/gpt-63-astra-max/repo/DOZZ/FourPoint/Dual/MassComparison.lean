/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardPsiKernel
public import DOZZ.FourPoint.Fusion.RootedKernelBound
public import DOZZ.FourPoint.Reflected.GlobalCompactMass
public import DOZZ.FourPoint.TwoRootedExponents
public import DOZZ.Hypergeom.ODE.ConnectionEulerPlusCoefficient
public import DOZZ.ShiftEquations.Rbar.Representation

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! # The actual dual fusion kernel

The deterministic weight Kᵈ of the dual fusion. Deterministic half-charge kernel estimates can be
reused at parameter 2 after scaling the charges; this identity makes no claim that the supplied
chaos has parameter 2.
-/

/-- The source dual kernel, including its prescribed totalized root values. -/
def dualFusionKernel (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) : ℝ :=
  ‖x - z‖ ^ (2 : ℝ) * normPlus x ^ (γ * (α₁ + α₂ + α₃ - 2 / γ)) /
    (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂))

/-- Scaling the charges identifies the dual kernel with the deterministic parameter-2 kernel. -/
theorem dual_kernel_eq_scaled_half (γ α₁ α₂ α₃ : ℝ) (hγ : γ ≠ 0) (z x : ℂ) :
    dualFusionKernel γ α₁ α₂ α₃ z x =
      gammaHalfKernel 2 (γ * α₁ / 2) (γ * α₂ / 2) (γ * α₃ / 2) z x := by
  unfold dualFusionKernel gammaHalfKernel
  field_simp

/-- The dual kernel is the literal unsoftened BPZ density including its prescribed root values. -/
theorem dual_kernel_eq_bpzWeight (γ α₁ α₂ α₃ : ℝ) (hγ : γ ≠ 0) (z x : ℂ) :
    dualFusionKernel γ α₁ α₂ α₃ z x = bpzSoftWeight γ (2 / γ) α₁ α₂ α₃ 0 z x := by
  have he : γ * (2 / γ) / 2 = 1 := by field_simp
  unfold dualFusionKernel bpzSoftWeight bpzBaseWeight
  simp only [he, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.rpow_one, Real.rpow_two,
    Real.rpow_neg (norm_nonneg x), Real.rpow_neg (norm_nonneg (x - 1)),
    Complex.normSq_eq_norm_sq]
  ring

/-- The actual dual kernel mass is the supplied Coulomb mass, with root values removed by atomlessness. -/
theorem dual_kernel_integral_eq_coulombMass (γ α₁ α₂ α₃ : ℝ) (hγ : γ ≠ 0)
    (z : ℂ) (μ : Measure ℂ) (hz : μ {z} = 0) (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ) =
      coulombMass γ μ ![-2 / γ, α₁, α₂] ![z, 0, 1] α₃ := by
  simp only [dual_kernel_eq_bpzWeight γ α₁ α₂ α₃ hγ]
  simpa only [neg_div] using (coulombMass_eq_lintegral_bpzSoftWeight
    μ z hz h0 h1).symm

/-- The zero density has the exact shifted first charge. -/
theorem dual_zero_kernel_weight (γ α₁ α₂ α₃ : ℝ) (hγ : γ ≠ 0) (x : ℂ)
    (hx : x ≠ 0) (hx1 : x ≠ 1) :
    dualFusionKernel γ α₁ α₂ α₃ 0 x =
      normPlus x ^ (γ * ((α₁ - 2 / γ) + α₂ + α₃)) /
        (‖x‖ ^ (γ * (α₁ - 2 / γ)) * ‖x - 1‖ ^ (γ * α₂)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx1pos := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hprod := Real.rpow_add hxpos 2 (γ * (α₁ - 2 / γ))
  conv at hprod => lhs; rhs; equals γ * α₁ => field_simp; ring
  unfold dualFusionKernel
  rw [sub_zero, hprod,
    show α₁ + α₂ + α₃ - 2 / γ = (α₁ - 2 / γ) + α₂ + α₃ by ring]
  field_simp

/-- Measurability of the literal dual density, including its root values. -/
theorem dual_kernel_measurable (γ α₁ α₂ α₃ : ℝ) (z : ℂ) :
    Measurable (dualFusionKernel γ α₁ α₂ α₃ z) := by
  unfold dualFusionKernel normPlus
  fun_prop

/-! # The deterministic deleted-disk estimate for the dual outer correction -/

/-- The zero dual kernel near its first root is bounded by the integrable local radial power. -/
theorem dual_zero_kernel_local_bound (γ α₁ α₂ α₃ : ℝ) (x : ℂ) (hx : ‖x‖ < 1 / 2) :
    dualFusionKernel γ α₁ α₂ α₃ 0 x ≤ (2 : ℝ) ^ |γ * α₂| * ‖x‖ ^ (2 - γ * α₁) := by
  by_cases hx0 : x = 0
  · subst x
    simp [dualFusionKernel]
    positivity
  have hp := norm_pos_iff.mpr hx0
  have hdlo : (1 / 2) ≤ ‖x - 1‖ := by
    have h := norm_sub_norm_le 1 x
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hdhi : ‖x - 1‖ ≤ 2 := by
    have h := norm_sub_le x (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hu := coulombWeight_rpow_le (by norm_num)
    (by linarith) hdhi (-(γ * α₂))
  simp only [abs_neg] at hu
  have he : dualFusionKernel γ α₁ α₂ α₃ 0 x =
      ‖x‖ ^ (2 - γ * α₁) * ‖x - 1‖ ^ (-(γ * α₂)) := by
    unfold dualFusionKernel normPlus
    rw [sub_zero, max_eq_left (by linarith), Real.one_rpow, mul_one,
      Real.rpow_sub hp, Real.rpow_two, Real.rpow_neg (norm_nonneg (x - 1))]
    ring
  exact he ▸ (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hp.le _)).trans_eq (mul_comm _ _)

/-- Deleting a small disk has order r^(4−γα₁), with no missing logarithmic endpoint. -/
theorem dual_deleted_disk_spatial_bound (γ α₁ α₂ α₃ : ℝ) (hβ : γ * α₁ < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      (∫⁻ x in Metric.ball 0 r,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂gmcReferenceMeasure) ≤
          ENNReal.ofReal (C * r ^ (4 - γ * α₁)) := by
  obtain ⟨C₀, hC₀, hb⟩ := planar_radial_ball_bound (2 - γ * α₁)
    (by linarith)
  refine ⟨2 ^ |γ * α₂| * C₀, mul_pos (by positivity) hC₀, ?_⟩
  intro r hr hr₁
  have hd : Measurable (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))) := by
    unfold normPlus
    fun_prop
  have hk : Measurable (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)) :=
    ENNReal.measurable_ofReal.comp (dual_kernel_measurable γ α₁ α₂ α₃ 0)
  rw [gmcReferenceMeasure, restrict_withDensity measurableSet_ball,
    lintegral_withDensity_eq_lintegral_mul _ hd hk]
  trans ∫⁻ x in Metric.ball (0 : ℂ) r,
    ENNReal.ofReal (2 ^ |γ * α₂|) * ENNReal.ofReal (‖x‖ ^ (2 - γ * α₁))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hn := (by simpa using hx : ‖x‖ < r).trans_le hr₁
    have hplus : normPlus x = 1 := max_eq_left (by linarith)
    simp only [Pi.mul_apply, hplus, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (dual_zero_kernel_local_bound γ α₁ α₂ α₃ x hn)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq (mul_le_mul' le_rfl (by simpa using hb 0 r hr)) ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  ring

/-! # Uniform radial squeeze for the dual inner kernel

The deterministic k=2 squeeze used in the dual inner-limit comparison.
-/

/-- The actual dual density is squeezed by its two radial Williams weights. -/
theorem dual_inner_kernel_squeeze (γ α₁ α₂ α₃ R η : ℝ) (hγ : γ ≠ 0) (z x : ℂ)
    (hR : 0 ≤ R) (hR₁ : R < 1) (hη : 0 ≤ η) (hη₁ : η < 1)
    (hz : 0 < ‖z‖) (hx : 0 < ‖x‖)
    (hsep : ‖x‖ ≤ R * ‖z‖) (hsmall : ‖x‖ ≤ η) :
    ((1 - R) ^ (2 : ℝ) * (1 - η)⁻¹ ^ (-|γ * α₂|)) *
        (‖z‖ ^ (2 : ℝ) * ‖x‖ ^ (-(γ * α₁))) ≤
      dualFusionKernel γ α₁ α₂ α₃ z x ∧
    dualFusionKernel γ α₁ α₂ α₃ z x ≤
      ((1 + R) ^ (2 : ℝ) * (1 - η)⁻¹ ^ |γ * α₂|) *
        (‖z‖ ^ (2 : ℝ) * ‖x‖ ^ (-(γ * α₁))) := by
  rw [dual_kernel_eq_scaled_half γ α₁ α₂ α₃ hγ z x]
  have hh := reflected_inner_kernel_squeeze 2 (γ * α₁ / 2) (γ * α₂ / 2)
    (γ * α₃ / 2) R η z x hR hR₁ hη hη₁ hz hx hsep hsmall
  rw [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num,
    show 2 * (γ * α₁ / 2) = γ * α₁ by ring,
    show 2 * (γ * α₂ / 2) = γ * α₂ by ring] at hh
  exact hh

/-! # Gauss endpoint estimates for dual coefficient identification

The regular basis has squared norm 1+O(|z|). Since κ<1 on the dual
window, that error vanishes after division by |z|^κ.
-/

/-- A differentiable normalized complex function has negligible squared-norm error at any scale below one. -/
theorem dual_normalized_norm_sq_littleO (F : ℂ → ℂ)
    (hF : DifferentiableAt ℂ F 0) (hzero : F 0 = 1) (κ : ℝ) (hκ : κ < 1) :
    Tendsto (fun z : ℂ => (‖F z‖ ^ 2 - 1) / ‖z‖ ^ κ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
  obtain ⟨C, hC⟩ := ((hF.restrictScalars ℝ).norm_sq ℂ).isBigO_sub.bound
  exact (isComplexLittleOAtZero_ofReal_iff κ (fun z => ‖F z‖ ^ 2 - 1)).mp
    (isComplexLittleOAtZero_of_norm_le_power hκ (by
      simpa only [hzero, norm_one, one_pow, sub_zero, Complex.norm_real,
        Real.norm_eq_abs, Real.rpow_one] using hC.filter_mono (nhdsWithin_le_nhds (s := {z : ℂ | z ≠ 0}))))

/-- The actual first Gauss basis has its required sublinear squared-norm remainder. -/
theorem dual_gauss_norm_sq_littleO {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b c : ℂ)
    (hc : ∀ n : ℕ, c ≠ -n) (κ : ℝ) (hκ : κ < 1) :
    Tendsto (fun z => (‖gaussFMinus H a b c z‖ ^ 2 - 1) / ‖z‖ ^ κ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
  /- The characterized principal Gauss continuation is differentiable and normalized at zero. -/
  have dual_gauss_regular_origin : DifferentiableAt ℂ (H a b c) 0 ∧ H a b c 0 = 1 := by
    have hchar := hH a b c hc
    have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    refine ⟨hchar.1.differentiableAt (by
      apply mem_of_superset (hopen.mem_nhds (by simp))
      intro z hz
      exact Or.inr hz), ?_⟩
    simpa using hchar.2 0 (by norm_num)
  obtain ⟨hd, hz⟩ := dual_gauss_regular_origin
  exact dual_normalized_norm_sq_littleO _ hd hz κ hκ

/-- The second Gauss basis has normalized squared norm tending to one on the positive ray. -/
theorem dual_gauss_plus_norm_sq_ratio {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b : ℂ) (c : ℝ)
    (hc : ∀ n : ℕ, (2 - (c : ℂ)) ≠ -n) :
    Tendsto (fun t : ℝ => ‖gaussFPlus H a b c (t : ℂ)‖ ^ 2 /
      t ^ (2 * (1 - c))) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hseed := (gaussFamily_tendsto_one_at_zero hH (a - c + 1) (b - c + 1)
    _ hc).comp hcast
  have hnorm := hseed.norm.pow 2
  have ht : Tendsto (fun t : ℝ => ‖H (a - c + 1) (b - c + 1) (2 - c) t‖ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa using hnorm
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  unfold gaussFPlus
  rw [norm_mul, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  conv_rhs => lhs; lhs; equals t ^ (2 * (1 - c)) =>
    rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  have hp : t ^ (2 * (1 - c)) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  field_simp

/-! # Strict dual charge domains

The open simplex of dual seed charges and the explicit near-Q window. These are consequences of
the literal premises.
-/

/-- Each charge lies strictly above the dual degenerate charge. -/
theorem dual_seed_charge_lower (γ α ε α' : ℝ)
    (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + ε + α') :
    2 / γ < α ∧ 2 / γ < ε ∧ 2 / γ < α' := by
  grind

/-! # Nonresonant parameters for the full dual seed domain

The second multiplier uses C₁ at ε. The interval bounds below establish the nonresonance and
`K₂ ≠ 0` conditions (erratum K27, see docs/ERRATA-AND-DEVIATIONS.md) on the entire source domain,
using the physical Gauss parameter theorem `gauss_physical_parameter_range`.
-/

/-- The second-channel parameter satisfies C₁ = 1 − (C₀ − A − B). -/
theorem dual_seed_channel_parameter (γ α ε α' : ℝ) (hγ : γ ≠ 0) :
    gaussParameterC γ (2 / γ) ε =
      1 - (gaussParameterC γ (2 / γ) α -
        gaussParameterA γ (2 / γ) α ε α' - gaussParameterB γ (2 / γ) α ε α') := by
  unfold gaussParameterC gaussParameterA gaussParameterB Q
  field_simp
  ring

/-- The first Gauss parameter is one half minus the total deficit divided by γ. -/
theorem dual_seed_parameterA_deficits (γ α ε α' : ℝ) (hγ : γ ≠ 0) :
    gaussParameterA γ (2 / γ) α ε α' =
      1 / 2 - ((Q γ - α) + (Q γ - ε) + (Q γ - α')) / γ := by
  unfold gaussParameterA Q
  field_simp
  ring

/-! # The corrected dual fusion window

The annular power may lie on either side of the logarithmic threshold 3.
-/

/-- The near-Q premises supply every scalar margin used in dual fusion. -/
theorem dual_window_margins (γ α η ξ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hη : 0 < η) (hη₂ : η < γ / 2)
    (hξ₂ : ξ < 1) (hαlo : Q γ - η < α) (hαhi : α < Q γ)
    (hslack₁ : (4 / γ) * (Q γ - α) < ξ)
    (hslack₂ : (4 / γ) * (Q γ - α) <
      (1 - ξ) * (4 - γ * α - 2 * γ * η)) :
    0 < Q γ - α ∧ Q γ - α < γ / 2 ∧
      0 < (4 / γ) * (Q γ - α) ∧ (4 / γ) * (Q γ - α) < 1 ∧
      (4 / γ) * (Q γ - α) < (1 - ξ) * (4 - γ * α) ∧
      2 < γ * α ∧ γ * α < 2 + γ ^ 2 / 2 ∧
      0 < 4 - γ * α ∧ γ * (Q γ - α) < 2 ∧
      (4 / γ) * (Q γ - α) < 2 - γ ^ 2 / 2 + γ * (Q γ - α) := by
  have hν := sub_pos.mpr hαhi
  have hνη : Q γ - α < η := by linarith
  have hνb := hνη.trans hη₂
  have hQ : γ * Q γ = 2 + γ ^ 2 / 2 := by
    unfold Q
    field_simp
  have hγsq : γ ^ 2 < 4 := by nlinarith only [hγ, hγ₂]
  have hνmul : γ * (Q γ - α) < γ ^ 2 / 2 := by
    have hm := mul_lt_mul_of_pos_left hνb hγ
    nlinarith only [hm]
  have hαmul : 2 < γ * α := by
    linarith
  have hαmul₂ : γ * α < 2 + γ ^ 2 / 2 := by
    have hm := mul_pos hγ hν
    nlinarith only [hQ, hm]
  refine ⟨hν, hνb, mul_pos (div_pos (by norm_num) hγ) hν, hslack₁.trans hξ₂, (by
    have hbuffer : 0 < (1 - ξ) * (2 * γ * η) :=
      mul_pos (sub_pos.mpr hξ₂) (mul_pos (mul_pos (by norm_num) hγ) hη)
    nlinarith only [hslack₂, hbuffer]), hαmul, hαmul₂,
    by linarith, by linarith, ?_⟩
  by_contra hn
  have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hγ.le
  rw [mul_right_comm, div_mul_cancel₀ 4 hγ.ne'] at hm
  nlinarith only [(mul_pos (sub_pos.mpr hγsq) (sub_pos.mpr hνb)), hm]

/-- The dual reflected triple is ordinary Seiberg on the explicit near-Q window. -/
theorem dual_window_reflected_triple (γ α₁ α₂ α₃ η : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hη₂ : η < γ / 2)
    (hαlo : Q γ - η < α₁) (hαhi : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃) :
    2 * Q γ - α₁ - 2 / γ < Q γ ∧
      α₂ < Q γ ∧ α₃ < Q γ ∧
      2 * Q γ < (2 * Q γ - α₁ - 2 / γ) + α₂ + α₃ := by
  have hd : γ / 2 < 2 / γ := by
    apply (lt_div_iff₀ hγ).2
    nlinarith only [hγ, hγ₂]
  refine ⟨?_, hα₂, hα₃, ?_⟩
  · linarith
  · linarith

/-- The dual reflection exponent is twice the maximum-tail exponent. -/
theorem dual_window_zero_mode_order (γ α₁ α₂ α₃ : ℝ) :
    ((2 * Q γ - α₁ - 2 / γ) + α₂ + α₃ - 2 * Q γ) / γ =
      (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ +
        2 * (Q γ - α₁) / γ := by
  ring

/-! # The inverse-power difference in the dual outer correction

A common positive lower mass controls the derivative of both inverse powers.
-/

/-- The inverse power is Lipschitz above any strictly positive lower mass. -/
theorem dual_negative_power_lipschitz (p l a b : ℝ) (hp : 0 < p) (hl : 0 < l)
    (ha : l ≤ a) (hb : l ≤ b) :
    |a ^ (-p) - b ^ (-p)| ≤ p * l ^ (-p - 1) * |a - b| := by
  have hd : ∀ x ∈ Ici l,
      HasDerivAt (· ^ (-p)) ((-p) * x ^ (-p - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (hl.trans_le hx).ne')
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) (by
      intro x hx
      rw [(hd x hx).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp,
        abs_of_nonneg (Real.rpow_nonneg (hl.trans_le hx).le _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hl hx (by linarith)) hp.le) (convex_Ici l)
    (show b ∈ Ici l from hb) (show a ∈ Ici l from ha)
  assumption

/-! The literal inner-kernel factors converge in the prescribed spatial/buffer order. -/

/-- At fixed radial buffer, the origin-distance factor tends to one. -/
theorem dual_inner_kernel_factor_spatial_tendsto (R a h : ℝ) :
    Tendsto (fun z : ℂ => (1+R)^(2 : ℝ)*
      (1-Real.exp (-h)*‖z‖)⁻¹^a) (𝓝[≠] (0 : ℂ)) (𝓝 ((1+R)^(2 : ℝ))) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hbase := (tendsto_const_nhds.sub (hn.const_mul (Real.exp (-h)))).inv₀
    (by norm_num : (1 : ℝ)-Real.exp (-h)*0 ≠ 0)
  simpa using ((Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp (by simpa using hbase)).const_mul ((1+R)^2)

/-- After the spatial limit, both relative kernel factors approach one as the buffer grows. -/
theorem dual_inner_kernel_factor_buffer_tendsto (s : ℝ) :
    Tendsto (fun h : ℝ => (1+s*Real.exp (-h))^(2 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
  simpa [Real.one_rpow, Function.comp_def] using (Real.continuousAt_rpow_const 1 2 (Or.inl one_ne_zero)).tendsto.comp (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul s))

/-- The integrated relative-error constant has its literal fixed-buffer spatial limit. -/
theorem dual_inner_kernel_relative_error_spatial_tendsto (γ α h : ℝ) :
    Tendsto (fun z : ℂ => max
      |(1-Real.exp (-h))^(2 : ℝ)*(1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α|)-1|
      |(1+Real.exp (-h))^(2 : ℝ)*(1-Real.exp (-h)*‖z‖)⁻¹^|γ*α|-1|)
      (𝓝[≠] (0 : ℂ)) (𝓝 (max |(1-Real.exp (-h))^(2 : ℝ)-1|
        |(1+Real.exp (-h))^(2 : ℝ)-1|)) := by
  simpa only [sub_eq_add_neg] using
    (((dual_inner_kernel_factor_spatial_tendsto _ _ h).sub (tendsto_const_nhds)).abs).max ((dual_inner_kernel_factor_spatial_tendsto _ _ h).sub (tendsto_const_nhds)).abs

/-- The fixed-buffer relative error tends to zero after the spatial limit. -/
theorem dual_inner_kernel_relative_error_buffer_tendsto :
    Tendsto (fun h : ℝ => max |(1-Real.exp (-h))^(2 : ℝ)-1|
      |(1+Real.exp (-h))^(2 : ℝ)-1|) atTop (𝓝 0) := by
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, sub_self, add_neg_cancel, abs_zero, max_self] using
    (((dual_inner_kernel_factor_buffer_tendsto (-1)).sub (tendsto_const_nhds (x := 1))).abs).max ((dual_inner_kernel_factor_buffer_tendsto 1).sub (tendsto_const_nhds (x := 1))).abs

/-! # The two separate dual crossing coefficient extractions

A real connection matrix has entries u,v,w,x.
The diagonal zero-channel form has coefficients d₀,d₁; cancellation of its
one-channel mixed term is d₀uv+d₁wx=0. These are ordinary finite matrix identities.
-/

/-- The second one-channel diagonal coefficient gives the first crossing seed. -/
theorem dual_connection_diagonal_second_from_first (d₀ d₁ u v w x : ℝ)
    (hcross : d₀ * u * v + d₁ * w * x = 0) (hw : w ≠ 0) :
    d₀ * v ^ 2 + d₁ * x ^ 2 = -d₀ * v * (u * x - v * w) / w := by
  apply (eq_div_iff hw).2
  linear_combination x * hcross

/-- The same diagonal coefficient gives the distinct second crossing seed. -/
theorem dual_connection_diagonal_second_from_second (d₀ d₁ u v w x : ℝ)
    (hcross : d₀ * u * v + d₁ * w * x = 0) (hu : u ≠ 0) :
    d₀ * v ^ 2 + d₁ * x ^ 2 = d₁ * x * (u * x - v * w) / u := by
  apply (eq_div_iff hu).2
  linear_combination v * hcross

/-- The first coefficient extraction can be inverted once the connection entry and determinant are nonzero. -/
theorem dual_connection_first_seed_scalar (d₀ d₁ u v w x : ℝ)
    (hcross : d₀ * u * v + d₁ * w * x = 0)
    (hw : w ≠ 0) (hv : v ≠ 0) (hdet : u * x - v * w ≠ 0) :
    d₀ = (-w / (v * (u * x - v * w))) * (d₀ * v ^ 2 + d₁ * x ^ 2) := by
  grind

/-! Two-stage signed squeezing for the Williams last-cut limit. -/

/-- First take the spatial limit at each fixed cut, then send the cut level to infinity.
The proof retains the one-sided signed bounds rather than taking absolute values early. -/
theorem dual_cut_squeeze_tendsto {A : Type*} (l : Filter A)
    (f lower : A → ℝ) (upper error : ℝ → A → ℝ) (C : ℝ → ℝ) (L : ℝ)
    (hLower : Tendsto lower l (𝓝 L))
    (hUpper : ∀ c, Tendsto (fun x => upper c x + error c x) l (𝓝 (C c)))
    (hC : Tendsto C atTop (𝓝 L))
    (hBound : ∀ c, ∀ᶠ x in l, lower x ≤ f x ∧ f x ≤ upper c x + error c x) :
    Tendsto f l (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hLower.eventually (lt_mem_nhds ha), hBound 0] with x hx hb
    exact hx.trans_le hb.1
  · intro b hb
    obtain ⟨c, hc⟩ := (hC.eventually (gt_mem_nhds hb)).exists
    filter_upwards [(hUpper c).eventually (gt_mem_nhds hc), hBound c] with x hx hb
    bound

/-! Remove the radial buffer after taking each fixed-buffer spatial limit. -/

/-- Fixed-buffer polar limits, vanishing copied-model errors and the literal relative
kernel errors imply the original fusion limit in the spatial-then-buffer order. -/
theorem dual_buffer_relative_squeeze_tendsto {A : Type*} (l : Filter A)
    (f : A → ℝ) (g d e : ℝ → A → ℝ) (C : ℝ → ℝ) (L : ℝ)
    (hg : ∀ h, 0 < h → Tendsto (g h) l (𝓝 L))
    (hd : ∀ h, 0 < h → Tendsto (d h) l (𝓝 0))
    (he : ∀ h, 0 < h → Tendsto (e h) l (𝓝 (C h)))
    (hC : Tendsto C atTop (𝓝 0))
    (hb : ∀ h, 0 < h → ∀ᶠ x in l, |f x-g h x| ≤ d h x+e h x*(-g h x)) :
    Tendsto f l (𝓝 L) := by
  have hLower : Tendsto (fun h => L-(0+C h*(-L))) atTop (𝓝 L) := by
    simpa only [zero_mul, add_zero, sub_zero] using
      (tendsto_const_nhds).sub ((tendsto_const_nhds (x := 0)).add
        (hC.mul (tendsto_const_nhds)))
  have hUpper : Tendsto (fun h => L+(0+C h*(-L))) atTop (𝓝 L) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds).add ((tendsto_const_nhds (x := 0)).add
        (hC.mul (tendsto_const_nhds)))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨h, hh, hc⟩ := ((eventually_gt_atTop 0).and
      (hLower.eventually (lt_mem_nhds ha))).exists
    filter_upwards [((hg h hh).sub ((hd h hh).add ((he h hh).mul (hg h hh).neg))).eventually (lt_mem_nhds hc), hb h hh] with x hx hbound
    grind
  · intro b hb'
    obtain ⟨h, hh, hc⟩ := ((eventually_gt_atTop 0).and
      (hUpper.eventually (gt_mem_nhds hb'))).exists
    filter_upwards [((hg h hh).add ((hd h hh).add ((he h hh).mul (hg h hh).neg))).eventually (gt_mem_nhds hc), hb h hh] with x hx hbound
    grind

/-! # Exact dual fusion normalizations

The literal ENNReal moment and totalized Gamma definitions are retained.
-/

/-- The four-point zero-mode order for the negative dual degenerate charge. -/
theorem fourPointSExp_dual (γ α₁ α₂ α₃ : ℝ) :
    fourPointSExp γ (-2 / γ) α₁ α₂ α₃ =
      (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ := by
  unfold fourPointSExp
  congr 1
  ring

/-! # Gamma recurrence in the first dual coefficient extraction

The first ratio is simplified independently of the second. All divisions are justified on the
strict parameter intervals.
-/

/-- The first connection ratio is precisely the literal l-function multiplier. -/
theorem dual_connection_first_multiplier (A B c δ : ℝ)
    (hc : 0 < c) (hc₁ : c < 1) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    (-δ / (c - 1)) * (Real.Gamma (2 - c) / Real.Gamma c) *
      (Real.Gamma δ / Real.Gamma (-δ)) * lR A * lR B =
        lR A * lR B / (lR c * lR (-δ)) := by
  have hGc := (Real.Gamma_pos_of_pos hc).ne'
  have hG1c := (Real.Gamma_pos_of_pos (sub_pos.mpr hc₁)).ne'
  have hGδ := (Real.Gamma_pos_of_pos hδ).ne'
  have hGnegδ : Real.Gamma (-δ) ≠ 0 := Real.Gamma_ne_zero
    (real_ne_neg_nat_of_frac (k := -1) (by push_cast; linarith)
      (by push_cast; linarith))
  have hrecC := Real.Gamma_add_one (sub_pos.mpr hc₁).ne'
  conv at hrecC => lhs; rhs; equals 2 - c =>
    symm
    ring
  have hrecδ := Real.Gamma_add_one hδ.ne'
  rw [← show 1 - -δ = δ + 1 by ring] at hrecδ
  have hcne : c - 1 ≠ 0 := by linarith
  unfold lR
  grind

/-- Reciprocal l-ratios agree even with the totalized convention. -/
theorem dual_lR_one_sub_eq_inv (t : ℝ) : lR (1 - t) = (lR t)⁻¹ := by
  unfold lR
  simp

/-- The second multiplier uses C₁=1−δ, giving its two denominator arguments. -/
theorem dual_connection_second_multiplier (A B c δ : ℝ)
    (hc : 0 < c) (hc₁ : c < 1) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ((c - 1) / δ) * (Real.Gamma (2 - c) / Real.Gamma c) *
      (Real.Gamma (-δ) / Real.Gamma δ) * lR (c - A) * lR (c - B) =
        lR (-δ) * lR (2 - c) / (lR (1 - c + B) * lR (1 - c + A)) := by
  /- The second connection ratio has its own Gamma recurrence simplification. -/
  conv_lhs => lhs; lhs; equals lR (-δ) * lR (2 - c) =>
    have hGc := (Real.Gamma_pos_of_pos hc).ne'
    have hGδ := (Real.Gamma_pos_of_pos hδ).ne'
    have hrecC : Real.Gamma c = (c - 1) * Real.Gamma (c - 1) := by
      simpa only [sub_add_cancel] using Real.Gamma_add_one (by linarith : c - 1 ≠ 0)
    have hrecδ := Real.Gamma_add_one hδ.ne'
    rw [← show 1 - -δ = δ + 1 by ring] at hrecδ
    have hGnegδ : Real.Gamma (-δ) ≠ 0 := Real.Gamma_ne_zero
      (real_ne_neg_nat_of_frac (k := -1) (by push_cast; linarith)
        (by push_cast; linarith))
    unfold lR
    grind
  rw [show 1 - c + B = 1 - (c - B) by ring, show 1 - c + A = 1 - (c - A) by ring,
    dual_lR_one_sub_eq_inv, dual_lR_one_sub_eq_inv]
  grind

/-! # Coefficient extraction from a diagonal Gauss conclusion

This module does not import the physical classification. It extracts
its second coefficient from the positive-ray fusion limit.
-/

/-- The normalized diagonal Gauss expression has positive-ray coefficient C*d. -/
theorem dual_diagonal_ray_limit {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b : ℂ) (c C d : ℝ)
    (_hc : 0 < c) (hc₁ : c < 1) (hκ : 2 * (1 - c) < 1) :
    Tendsto (fun t : ℝ =>
      (C * (‖gaussFMinus H a b c (t : ℂ)‖ ^ 2 +
        d * ‖gaussFPlus H a b c (t : ℂ)‖ ^ 2) - C) /
        t ^ (2 * (1 - c))) (nhdsWithin 0 (Ioi 0)) (nhds (C * d)) := by
  have hn : ∀ n : ℕ, (c : ℂ) ≠ -n := by
    intro n h
    have he := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at he
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [_hc, he, this]
  have hcast : Tendsto (fun t : ℝ => (t : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {z : ℂ | z ≠ 0}) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Complex.ofReal_ne_zero] using ne_of_gt ht
  have hsum := (((dual_gauss_norm_sq_littleO hH a b c hn _ hκ).comp hcast).const_mul C).add ((dual_gauss_plus_norm_sq_ratio hH a b c (by
    intro n h
    have he := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re,
      Complex.natCast_re] at he
    norm_num at he
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)).const_mul (C * d))
  simp only [mul_zero, mul_one, zero_add] at hsum
  have ht : Tendsto (fun t : ℝ =>
      C * ((‖gaussFMinus H a b c (t : ℂ)‖ ^ 2 - 1) / t ^ (2 * (1 - c))) +
      (C * d) * (‖gaussFPlus H a b c (t : ℂ)‖ ^ 2 / t ^ (2 * (1 - c))))
      (nhdsWithin 0 (Ioi 0)) (nhds (C * d)) := by
    apply hsum.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  apply ht.congr'
  filter_upwards [] with t
  ring

/-- Any fusion coefficient of the same diagonal observable equals its Gauss coefficient. -/
theorem dual_diagonal_coefficient_identification {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b : ℂ) (c C d D : ℝ)
    (hc : 0 < c) (hc₁ : c < 1) (hκ : 2 * (1 - c) < 1)
    (T : ℂ → ℝ)
    (hdiag : ∀ z ∈ gaussCutPlane, T z =
      C * (‖gaussFMinus H a b c z‖ ^ 2 + d * ‖gaussFPlus H a b c z‖ ^ 2))
    (hfusion : Tendsto (fun t : ℝ => (T t - C) / t ^ (2 * (1 - c)))
      (nhdsWithin 0 (Ioi 0)) (nhds D)) : D = C * d := by
  have he : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), (t : ℂ) ∈ gaussCutPlane := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht₁
    exact Or.inr ⟨ht, ht₁⟩
  exact tendsto_nhds_unique hfusion (by
    apply (dual_diagonal_ray_limit hH a b c C d hc hc₁ hκ).congr'
    filter_upwards [he] with t ht
    rw [hdiag (t : ℂ) ht])

/-- With the literal classification conclusion as a hypothesis, a dual fusion
limit identifies the reflected coefficient throughout the cut plane. The stochastic
fusion limit is a separate input to this coefficient comparison. -/
theorem dual_physical_classification_reduction {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (P : MeasureTheory.Measure Ω) (M : Ω → MeasureTheory.Measure ℂ)
    (γ μ α₁ α₂ α₃ D : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (hκ : (4 / γ) * (Q γ - α₁) < 1)
    (hclassification :
      let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
      let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
      let c := gaussParameterC γ (2 / γ) α₁
      ∀ z ∈ gaussCutPlane,
        fourPointT P M γ μ (-(2 / γ)) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
            (‖gaussFMinus H a b c z‖ ^ 2 +
              gaussCoefficientRatio a b c * ‖gaussFPlus H a b c z‖ ^ 2))
    (hfusion : Tendsto (fun t : ℝ =>
      (fourPointT P M γ μ (-(2 / γ)) α₁ α₂ α₃ (t : ℂ) -
        structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃) /
          t ^ ((4 / γ) * (Q γ - α₁))) (nhdsWithin 0 (Ioi 0)) (nhds D)) :
    let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
    let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
    let c := gaussParameterC γ (2 / γ) α₁
    D = structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ * gaussCoefficientRatio a b c ∧
    ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(2 / γ)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ * ‖gaussFMinus H a b c z‖ ^ 2 +
        D * ‖gaussFPlus H a b c z‖ ^ 2 := by
  dsimp only at hclassification ⊢
  obtain ⟨hA, hAB, hBC, hC, _, _, _, _⟩ :=
    DOZZ.gauss_physical_parameter_range γ _ α₁ α₂ α₃
      hγ hγ₂ (Or.inr rfl) hs hα₁ hα₂ hα₃
  have he : 2 * (1 - gaussParameterC γ (2 / γ) α₁) =
      (4 / γ) * (Q γ - α₁) := by unfold gaussParameterC; ring
  have hid := dual_diagonal_coefficient_identification hH
    _
    _
    _
    _
    _ D
    (hA.trans (hAB.trans hBC)) hC (he ▸ hκ) _
    hclassification (by simpa [he] using hfusion)
  refine ⟨hid, ?_⟩
  intro z hz
  grind

/-! # The literal dual four-point observable

The source zero-mode normalization is attached to the actual dual density,
with atomlessness supplied by the GMC rather than assumed at the roots.
-/

/-- The reduced dual four-point correlation is the actual kernel inverse moment times its prefactor. -/
theorem fourPointT_eq_dualKernelMoment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (μ α₁ α₂ α₃ : ℝ) (z : ℂ) :
    fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
      (2 * μ ^ (-((α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ)) / γ *
        Real.Gamma ((α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ)) *
      (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω) ^
        (-((α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ)) ∂P).toReal := by
  have ht := fourPointT_eq_bpzMass (χ := 2 / γ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    P X hX hγ hγ₂ M hM μ z
  have hs := fourPointSExp_dual γ α₁ α₂ α₃
  rw [neg_div] at hs
  rw [hs] at ht
  simpa only [neg_div, bpzMass, ENNReal.rpow_eq_pow,
    dual_kernel_eq_bpzWeight γ α₁ α₂ α₃ hγ.ne'] using ht

/-! # Convergence of the literal dual retained mass

The source exterior mass converges to rho with first charge α₁−2/γ.
Root atomlessness and subcritical moment finiteness refer to the supplied GMC.
-/

/-- The actual dual Coulomb mass restricted outside the moving fusion disk. -/
def dualOuterMass (γ α₁ α₂ α₃ : ℝ) (μ : Measure ℂ) (z : ℂ) (ξ : ℝ) : ℝ≥0∞ :=
  coulombMass γ (μ.restrict {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖})
    ![-2 / γ, α₁, α₂] ![z, 0, 1] α₃

/-- The zero-kernel integral is the literal rho with effective charge `α₁-γ/2`. -/
theorem dual_zero_kernel_integral_eq_rho (γ α₁ α₂ α₃ : ℝ) (hγ : γ ≠ 0) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ) =
      rho γ μ (α₁ - 2 / γ) α₂ α₃ := by
  have ha0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using h0
  have ha1 : ∀ᵐ x ∂μ, x ≠ 1 := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using h1
  apply lintegral_congr_ae
  filter_upwards [ha0, ha1] with x hx0 hx1
  exact congrArg ENNReal.ofReal (dual_zero_kernel_weight γ α₁ α₂ α₃ hγ x hx0 hx1)

/-- The moving root is absent from the retained region, so no atom assumption at `z` is needed. -/
theorem dual_outerMass_eq_kernel_integral (γ α₁ α₂ α₃ ξ : ℝ) (hγ : γ ≠ 0) (z : ℂ)
    (μ : Measure ℂ) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hz : ‖z‖ < ‖z‖ ^ (1 - ξ)) :
    dualOuterMass γ α₁ α₂ α₃ μ z ξ =
      ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hzD : z ∉ D := not_le.mpr hz
  have hzr : (μ.restrict D) {z} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton z),
      singleton_inter_of_notMem hzD, measure_empty]
  unfold dualOuterMass
  exact (dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ z _ hzr (by
    apply le_zero_iff.mp
    simpa using (measure_mono inter_subset_left).trans_eq h0) (by
    apply le_zero_iff.mp
    simpa using (measure_mono inter_subset_left).trans_eq h1)).symm

/-- The literal retained mass tends to its rho, including when the first bare charge is above Q. -/
theorem dual_outerMass_tendsto (γ α₁ α₂ α₃ ξ : ℝ) (hγ : γ ≠ 0) (μ : Measure ℂ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hfin : rho γ μ (α₁ - 2 / γ) α₂ α₃ ≠ ⊤) :
    Tendsto (dualOuterMass γ α₁ α₂ α₃ μ · ξ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0})
      (nhds (rho γ μ (α₁ - 2 / γ) α₂ α₃)) := by
  have heq := dual_zero_kernel_integral_eq_rho γ α₁ α₂ α₃ hγ μ h0 h1
  /- Dominated removal of the retained cutoff for the actual dual kernel. -/
  have ht :
      Tendsto (fun z => ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ)
        (nhdsWithin 0 {z : ℂ | z ≠ 0})
        (nhds (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ)) := by
    have hfin : (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ) ≠ ⊤ := by exact heq ▸ hfin
    simp only [dual_kernel_eq_scaled_half γ α₁ α₂ α₃ hγ] at hfin ⊢
    exact reflected_outer_kernel_integral_tendsto 2 _ _
      _ ξ μ hξ hξ₁ h0 hfin
  rw [heq] at ht
  have hn : Tendsto (‖·‖)
      (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
  exact (dual_outerMass_eq_kernel_integral γ α₁ α₂ α₃ ξ hγ z μ h0 h1 (by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.mpr hz0) hz
      (by linarith : 1 - ξ < 1))).symm

/-! # A fixed disk retained by the dual outer mass -/

/-- The same positive disk weight works for every moving root and every retained radius at most one. -/
theorem dual_outerMass_fixed_disk_lower (γ α₁ α₂ α₃ ξ : ℝ) (μ : Measure ℂ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (hr : ‖z‖ ^ (1 - ξ) ≤ 1) :
    ENNReal.ofReal (2 ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
      4 ^ (-|γ * α₃|)) * μ (Metric.ball (3 : ℂ) (1 / 8)) ≤
        dualOuterMass γ α₁ α₂ α₃ μ z ξ := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hy : ∀ i : Fin 3, ‖(![z, 0, 1] : Fin 3 → ℂ) i‖ ≤ 1 := by
    intro i
    fin_cases i
    · exact hz
    · simp
    · simp
  have h := coulombMass_fixed_disk_lower γ (μ.restrict D)
    (![-2 / γ, α₁, α₂] : Fin 3 → ℝ) _ α₃ hy
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (by
    intro x hx
    have hdist : ‖x - 3‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hh := norm_sub_norm_le 3 x
    conv at hh => lhs; lhs; norm_num
    rw [norm_sub_rev] at hh
    exact le_trans hr (by linarith))] at h
  exact h

/-- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
theorem dual_outerMass_inverse_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ : ℝ), ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 →
      (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P) ≤
        ENNReal.ofReal C := by
  let w := (2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  have hw : 0 < w := by positivity
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  let C := w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ * (-q) - γ ^ 2 * (-q) ^ 2 / 2))
  refine ⟨C, (by positivity), ?_⟩
  intro z ξ hz hr
  have hb (ω : Ω) : dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball 3 (1 / 8)) ^ (-q) := by
    have hanti : dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (dual_outerMass_fixed_disk_lower γ α₁ α₂ α₃ ξ _ z hz hr) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      let _ := hM.1 ω
      exact measure_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos hw] at hanti
  refine le_trans (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
  exact mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2

/-! # Dominated convergence of the actual dual outer inverse moments -/

/-- Every inverse order converges, with a fixed exterior disk providing an integrable majorant. -/
theorem dual_outerMass_inverse_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ ξ q : ℝ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hq : 0 ≤ q)
    (hα₁ : α₁ - 2 / γ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    Tendsto (fun z => ∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P)
      (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0})
      (nhds (∫⁻ ω, rho γ (M ω) (α₁ - 2 / γ) α₂ α₃ ^ (-q) ∂P)) := by
  let l := nhdsWithin 0 {z : ℂ | z ≠ 0}
  let w := (2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  let G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (w ^ (-q)) *
    M ω (Metric.ball 3 (1 / 8)) ^ (-q)
  have hn : Tendsto (‖·‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hgeom : ∀ᶠ z in l, ‖z‖ ≤ 1 ∧ ‖z‖ ^ (1 - ξ) ≤ 1 ∧ ‖z‖ < ‖z‖ ^ (1 - ξ) := by
    filter_upwards [(hn.eventually (gt_mem_nhds zero_lt_one)), self_mem_nhdsWithin] with z hz hz0
    have hs := Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.mpr hz0) hz
      (by linarith : 1 - ξ < 1)
    exact ⟨hz.le, by simpa using Real.rpow_le_rpow (norm_nonneg z) hz.le (sub_nonneg.mpr hξ₁.le),
      by simpa using hs⟩
  have hfinite : (∫⁻ ω, G ω ∂P) ≠ ⊤ := by
    obtain ⟨C, _, hb⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
      (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2)
  have hmeas : ∀ᶠ z in l, AEMeasurable
      (fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q)) P := by
    obtain ⟨M', hM', _, heq⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ₂ M hM
    filter_upwards [hgeom] with z hz
    let f := {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}.indicator
      (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x))
    apply (((Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
      (dual_kernel_measurable γ α₁ α₂ α₃ z)).indicator
      (isClosed_le continuous_const continuous_norm).measurableSet)).comp hM').pow_const (-q)).aemeasurable.congr
    filter_upwards [heq,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω he h0 h1
    simp [Function.comp_def, ← he,
      dual_outerMass_eq_kernel_integral γ α₁ α₂ α₃ ξ hγ.ne' z (M ω) h0 h1 hz.2.2]
    rw [lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]
  refine tendsto_lintegral_filter_of_dominated_convergence' G hmeas ?_ hfinite (by
    /- Almost-sure convergence of the actual retained GMC mass in the reflected chart. -/
    have dual_outerMass_ae_tendsto :
        ∀ᵐ ω ∂P, Tendsto (dualOuterMass γ α₁ α₂ α₃ (M ω) · ξ)
          (nhdsWithin 0 {z : ℂ | z ≠ 0})
          (nhds (rho γ (M ω) (α₁ - 2 / γ) α₂ α₃)) := by
      filter_upwards [gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1,
        reflected_rho_ae_finite P X hX γ hγ hγ₂ M hM (α₁ - 2 / γ) α₂ α₃
          hα₁ hα₂ hα₃] with ω h0 h1 hf
      exact dual_outerMass_tendsto γ α₁ α₂ α₃ ξ hγ.ne' _ hξ hξ₁ h0 h1 hf.ne
    filter_upwards [dual_outerMass_ae_tendsto] with ω ht
    exact ENNReal.continuous_rpow_const.tendsto _ |>.comp ht)
  filter_upwards [hgeom] with z hz
  apply Eventually.of_forall
  intro ω
  have hh : dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ≤
      (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (dual_outerMass_fixed_disk_lower γ α₁ α₂ α₃ ξ _ z hz.1 hz.2.1) hq)
  have hf : M ω (Metric.ball 3 (1 / 8)) ≠ ⊤ := by
    let _ := hM.1 ω
    exact measure_ne_top _ _
  rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hf,
    ENNReal.ofReal_rpow_of_pos (by positivity)] at hh

/-! # The actual retained dual mass and its zero-mass comparison -/

/-- The dual density is nonnegative, including its prescribed root values. -/
theorem dual_kernel_nonneg (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) :
    0 ≤ dualFusionKernel γ α₁ α₂ α₃ z x := by
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by unfold normPlus; positivity) _))
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))

/-! # Uniform rooted lower bounds for the actual dual retained mass

The source's rooted inverse moment is bounded using a fixed retained disk.
The rooting point can be anywhere; no subcritical charge condition at it is used.
-/

/-- One fixed disk controls every rooted dual retained mass simultaneously. -/
theorem dual_rooted_outerMass_fixed_disk_lower (γ α₁ α₂ α₃ ξ : ℝ) (μ : Measure ℂ)
    (z u : ℂ) (hz : ‖z‖ ≤ 1) (hr : ‖z‖ ^ (1 - ξ) ≤ 1) :
    ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2) *
      (2 ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
        4 ^ (-|γ * α₃|))) * μ (Metric.ball 3 (1 / 8)) ≤
      dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u μ) z ξ := by
  /- The covariance lower bound survives the actual moving spatial restriction. -/
  have dual_rooted_outerMass_lower :
      ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
          dualOuterMass γ α₁ α₂ α₃ μ z ξ ≤
        dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u μ) z ξ := by
    let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
    have he : (gmcRootedMeasure γ u μ).restrict D = gmcRootedMeasure γ u (μ.restrict D) := restrict_withDensity (isClosed_le continuous_const continuous_norm).measurableSet _
    unfold dualOuterMass
    exact he ▸ fusion_rootedCoulombMass_lower γ u _ _ _ α₃
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  exact (mul_le_mul' le_rfl (dual_outerMass_fixed_disk_lower γ α₁ α₂ α₃ ξ μ z hz hr)).trans (dual_rooted_outerMass_lower)

/-! # Uniform inverse moments of the rooted dual exterior mass

A fixed insertion-free disk controls the source's rooted inverse moment for
all rooting points, including exterior points and the totalized diagonal.
-/

/-- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
theorem dual_rooted_outerMass_inverse_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z u : ℂ) (ξ : ℝ), ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 →
      (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u (M ω)) z ξ ^ (-q) ∂P) ≤
        ENNReal.ofReal C := by
  let w := Real.exp (-γ ^ 2 * Real.log 2) * (2 ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
    4 ^ (-|γ * α₃|))
  have hw : 0 < w := by positivity
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  let C := w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ * (-q) - γ ^ 2 * (-q) ^ 2 / 2))
  refine ⟨C, (by positivity), ?_⟩
  intro z u ξ hz hr
  have hb (ω : Ω) : dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u (M ω)) z ξ ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball 3 (1 / 8)) ^ (-q) := by
    have hanti : dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u (M ω)) z ξ ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (dual_rooted_outerMass_fixed_disk_lower γ α₁ α₂ α₃ ξ _ z u hz hr) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      let _ := hM.1 ω
      exact measure_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos hw] at hanti
  refine le_trans (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
  exact mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2

end DOZZ.Proofs

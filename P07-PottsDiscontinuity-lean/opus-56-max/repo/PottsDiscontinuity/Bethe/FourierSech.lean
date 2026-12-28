module

public import Mathlib

/-!
# The hyperbolic secant: Fourier transform and Poisson summation

Source: arXiv:1611.09877v2, §4 (Fourier computations), the identity
`1 / cosh(λ m) = (1 / (2 λ)) ∫_ℝ e^{-i m α} / cosh(π α / (2 λ)) dα` and the periodisation
`R(α) = (π / (2 λ)) ∑_{j ∈ ℤ} 1 / cosh(π (2 π j + α) / (2 λ))` of `\hat R(m) = 1 / (2 cosh(λ m))`.

The paper obtains the sech transform from the residue theorem.  Here it is obtained from the Beta
integral: for `s = (1 - i ω) / 2`, `B(s, 1 - s) = Γ(s) Γ(1 - s) = π / sin (π s) = π / cosh (π ω / 2)`
(Mathlib: `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Complex.Gamma_mul_Gamma_one_sub`), and the
substitution `x = 1 / (1 + e^{-2 t})` turns the Beta integral into `∫_ℝ e^{-i ω t} / cosh t dt`.

* `integral_cexp_div_cosh`, `integral_cos_div_cosh`: `∫_ℝ cos(ω t) / cosh t dt = π / cosh(π ω / 2)`;
* `summable_sech_periodic`;
* `periodic_sech_eq_cos_series`: Poisson summation (Mathlib's
  `Real.tsum_eq_tsum_fourier_of_rpow_decay`) gives
  `(π / (2 λ)) ∑_{j ∈ ℤ} 1 / cosh (π (2 π j + α) / (2 λ)) = 1 / 2 + ∑_{n ≥ 1} cos (n α) / cosh (λ n)`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set

namespace PottsDiscontinuity.Bethe

theorem cosh_ge_quarter (t : ℝ) : (1 + t ^ 2) / 4 ≤ t.cosh := by
  have h1 : t.cosh = Real.cosh |t| := by simp
  grind [Real.quadratic_le_exp_of_nonneg, Real.exp_pos, Real.cosh_eq, sq_abs]

theorem one_div_cosh_le (t : ℝ) : 1 / t.cosh ≤ 4 * (1 + t ^ 2)⁻¹ := by
  calc 1 / t.cosh ≤ 1 / ((1 + t ^ 2) / 4) := one_div_le_one_div_of_le (by positivity) (cosh_ge_quarter t)
    _ = 4 * (1 + t ^ 2)⁻¹ := by field_simp

/-- The logistic map `σ(t) = 1 / (1 + e^{-2t})`, a smooth increasing bijection `ℝ → (0,1)`. -/
noncomputable def logistic2 (t : ℝ) : ℝ := (1 + Real.exp (-2 * t))⁻¹

theorem logistic2_pos (t : ℝ) : 0 < logistic2 t := by
  unfold logistic2; positivity

theorem logistic2_lt_one (t : ℝ) : logistic2 t < 1 := by
  grind [logistic2, Real.exp_pos, inv_lt_one₀]

theorem hasDerivAt_logistic2 (t : ℝ) :
    HasDerivAt logistic2 (2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun t  => -2 * t) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2)
  have h2 : HasDerivAt (fun t  => 1 + Real.exp (-2 * t)) (Real.exp (-2 * t) * (-2)) t := by
    simpa using h1.exp.const_add 1
  have h3 := h2.inv (by positivity)
  have e : logistic2 = (fun t  => 1 + Real.exp (-2 * t))⁻¹ := by rfl
  grind

theorem strictMono_logistic2 : StrictMono logistic2 := by
  refine strictMono_of_hasDerivAt_pos hasDerivAt_logistic2 fun t => ?_
  positivity

theorem image_logistic2 : logistic2 '' univ = Ioo 0 1 := by
  ext x
  constructor
  · grind [logistic2_pos, logistic2_lt_one]
  rintro ⟨h0, h1⟩
  refine ⟨Real.log ((1 - x) / x) / (-2), mem_univ _, ?_⟩
  grind [logistic2, Real.log, Real.exp_log]

theorem cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (y : ℂ) :
    x ^ y = Complex.exp (x.log * y) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

theorem logistic2_integrand (ω t : ℝ) :
    (2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2 : ℝ) *
      ((logistic2 t) ^ ((1 - Complex.I * ω) / 2 - 1) *
        (1 - (logistic2 t)) ^ ((1 - (1 - Complex.I * ω) / 2) - 1)) =
      Complex.exp (-(Complex.I * ω * t)) / t.cosh := by
  set s : ℂ := (1 - Complex.I * ω) / 2 with hs
  set a : ℝ := 1 + Real.exp _ with ha
  have ha0 : 0 < a := by positivity
  have hea : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hσ : logistic2 t = a⁻¹ := rfl
  have h1σ : 1 - logistic2 t = Real.exp (-2 * t) * a⁻¹ := by
    grind
  have e1 : (1 - (logistic2 t)) = ((1 - logistic2 t : ℝ) : ℂ) := by simp
  rw [e1, cpow_ofReal_pos (logistic2_pos t), cpow_ofReal_pos (by simp_all), ← Complex.exp_add]
  have hl1 : Real.log (logistic2 t) = -a.log := by simp_all
  have hl2 : Real.log (1 - logistic2 t) = -2 * t - a.log := by
    grind [Real.log_mul, Real.log_exp]
  have hexp : Complex.exp ((-a.log : ℝ) * (s - 1) + (-2 * t - a.log : ℝ) *
      (1 - s - 1)) = a * Complex.exp (2 * t * s) := by
    have : (-a.log : ℝ) * (s - 1) + (-2 * t - a.log : ℝ) * (1 - s - 1) =
        (Real.log a : ℂ) + 2 * t * s := by push_cast
                                           ring
    grind [Complex.exp_add, Complex.ofReal_exp, Real.exp_log]
  have hX  := Complex.exp_ne_zero t
  have hY : Complex.exp (-(Complex.I * ω * t)) ≠ 0 := Complex.exp_ne_zero _
  have e2' : Complex.exp (-2 * t) = (Complex.exp t)⁻¹ ^ 2 := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    simp
  have e3 : Complex.exp (2 * t * s) = Complex.exp t * Complex.exp (-(Complex.I * ω * t)) := by
    rw [← Complex.exp_add]; grind
  have e4 : t.cosh = (Complex.exp t + (Complex.exp t)⁻¹) / 2 := by
    simp_all [Complex.cosh, Complex.exp_neg]
  have e5 : a = 1 + (Complex.exp t)⁻¹ ^ 2 := by simp_all
  have e6 : (2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2 : ℝ) =
      2 * (Complex.exp t)⁻¹ ^ 2 / (1 + (Complex.exp t)⁻¹ ^ 2) ^ 2 := by
    simp_all
  grind

theorem betaIntegral_eq_integral_cexp_div_cosh (ω : ℝ) :
    Complex.betaIntegral ((1 - Complex.I * ω) / 2) (1 - (1 - Complex.I * ω) / 2) =
      ∫ t : ℝ, Complex.exp (-(Complex.I * ω * t)) / t.cosh := by
  set s : ℂ := (1 - Complex.I * ω) / 2 with hs
  set g : ℝ → ℂ := fun x => x ^ (s - 1) * (1 - x) ^ ((1 - s) - 1) with hg
  have h1 : ∫ x in 0..1, g x = ∫ x in Ioo 0 1, g x := by
    grind [intervalIntegral.integral_of_le, integral_Ioc_eq_integral_Ioo]
  have h2  :=
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ => (hasDerivAt_logistic2 t).hasDerivWithinAt)
      strictMono_logistic2.injective.injOn g
  rw [image_logistic2] at h2
  have h3 : ∀ t : ℝ, |2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2| • g (logistic2 t) =
      Complex.exp (-(Complex.I * ω * t)) / t.cosh := by
    intro t
    rw [abs_of_pos (by positivity), Complex.real_smul]
    exact logistic2_integrand ω t
  simp_all [Complex.betaIntegral]

theorem integral_cexp_div_cosh (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-(Complex.I * ω * t)) / t.cosh =
      (π / Real.cosh (π * ω / 2) : ℝ) := by
  set s : ℂ := (1 - Complex.I * ω) / 2 with hs
  have hsre : 0 < s.re := by simp_all
  have hs1re : 0 < (1 - s).re := by simp [hs]; norm_num
  rw [← betaIntegral_eq_integral_cexp_div_cosh]
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hsre hs1re
  rw [show s + (1 - s) = 1 by ring, Complex.Gamma_one, one_mul,
    Complex.Gamma_mul_Gamma_one_sub] at h
  have hsin : Complex.sin (π * s) = (Real.cosh (π * ω / 2)) := by
    have : (π) * s = (π) / 2 - (π * ω / 2) * Complex.I := by
      push_cast
      ring
    simp_all [Complex.sin_pi_div_two_sub, Complex.cos_mul_I]
  simp_all

/-! ### Fourier transform of a rescaled secant -/

open scoped FourierTransform

/-- The (unitary, `e^{-2πi x ξ}`) Fourier transform of `y ↦ c / cosh (b y)` is
`ξ ↦ (c / b) · π / cosh (π² ξ / b)`. -/
theorem fourier_sech (b : ℝ) (hb : 0 < b) (c ξ : ℝ) :
    𝓕 (fun y  => ((c / Real.cosh (b * y) : ℝ) : ℂ)) ξ =
      ((c / b) * (π / Real.cosh (π ^ 2 * ξ / b)) : ℝ) := by
  rw [fourier_real_eq_integral_exp_smul]
  set ω : ℝ := 2 * π * ξ / b with hω
  have h1 : ∀ v : ℝ, Complex.exp ((-2 * π * v * ξ : ℝ) * Complex.I) •
      (c / Real.cosh (b * v) : ℝ) =
      c * (fun t : ℝ => Complex.exp (-(Complex.I * ω * t)) / t.cosh) (b * v) := by
    intro v
    have : ((-2 * π * v * ξ : ℝ) * Complex.I) = -(Complex.I * ω * (b * v)) := by
      have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      rw [hω]; push_cast; field_simp
    rw [this]; push_cast; ring
  simp_rw [h1]
  have key := Measure.integral_comp_mul_left
    (fun t  => Complex.exp (-(Complex.I * ω * t)) / t.cosh) b
  beta_reduce at key
  rw [integral_const_mul, key, integral_cexp_div_cosh ω]
  have hπ : π * ω / 2 = π ^ 2 * ξ / b := by ring
  rw [hπ, abs_of_pos (inv_pos.mpr hb), Complex.real_smul] 
  push_cast
  ring

/-! ### Decay -/

theorem isBigO_cocompact_sech {k : ℝ} (hk : 0 < k) (C : ℝ) :
    (fun y  => ((C / Real.cosh (k * y) : ℝ) : ℂ)) =O[cocompact ℝ]
      (fun y  => |y| ^ (-(2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (4 * |C| / k ^ 2) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with y hy
  have hy0 : 0 < |y| := by assumption
  have hyne  := abs_pos.mp hy0
  have hy2 : 0 < y ^ 2 := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg hy0.le, Real.rpow_two, sq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy2), abs_div,
    abs_of_pos (Real.cosh_pos _)]
  have h1 := one_div_cosh_le (k * y)
  have h2 : (1 + (k * y) ^ 2)⁻¹ ≤ (k ^ 2 * y ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    linarith
  calc |C| / Real.cosh _ = |C| * (1 / Real.cosh _) := by ring
    _ ≤ |C| * (4 * (k ^ 2 * y ^ 2)⁻¹) := by
        gcongr
        linarith
    _ = 4 * |C| / k ^ 2 * (y ^ 2)⁻¹ := by field_simp

theorem isBigO_cocompact_sech_real {k : ℝ} (hk : 0 < k) (C : ℝ) :
    (fun y  => C / Real.cosh (k * y)) =O[cocompact ℝ] (fun y  => |y| ^ (-(2 : ℝ))) := Complex.isBigO_ofReal_left.mp (isBigO_cocompact_sech hk C)

/-- The terms `1 / cosh (π (2 π j + α) / (2 λ))` are summable over `j ∈ ℤ`. -/
theorem summable_sech_periodic {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Summable fun j : ℤ => 1 / Real.cosh (π * (2 * π * j + α) / (2 * lam)) := by
  have hk : 0 < π ^ 2 / lam := by positivity
  set a : ℝ := α / (2 * π) with ha
  have hpi := Real.pi_pos
  have hT : Tendsto (fun n : ℤ => a + n) cofinite _ :=
    (Homeomorph.addLeft a).isClosedEmbedding.tendsto_cocompact.comp Int.tendsto_coe_cofinite
  have hg : Summable fun n : ℤ => |a + n| ^ (-(2 : ℝ)) := by
    have := (a.summable_one_div_int_add_rpow 2).2 one_lt_two
    grind [Real.rpow_neg]
  refine summable_of_isBigO hg ?_
  have := (isBigO_cocompact_sech_real hk 1).comp_tendsto hT
  refine this.congr_left fun n => ?_
  grind

/-! ### Poisson summation -/

theorem summable_inv_cosh_int {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    Summable fun n : ℤ => C / Real.cosh (lam * n) := summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((isBigO_cocompact_sech_real hlam C).comp_tendsto Int.tendsto_coe_cofinite)

theorem fourier_sech_periodic_aux {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) :
    𝓕 (fun y  => ((π / (2 * lam) / Real.cosh (π ^ 2 / lam * y) : ℝ) : ℂ)) ξ =
      ((1 / 2) / Real.cosh (lam * ξ) : ℝ) := by
  rw [fourier_sech _ (by positivity)]
  field_simp

/-- Poisson summation for the hyperbolic secant:
`(π / (2 λ)) ∑_{j ∈ ℤ} 1 / cosh (π (2 π j + α) / (2 λ)) = 1 / 2 + ∑_{n ≥ 1} cos (n α) / cosh (λ n)`. -/
theorem periodic_sech_eq_cos_series {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    HasSum (fun n  => Real.cos ((n + 1 : ℕ) * α) / Real.cosh (lam * (n + 1 : ℕ)))
      ((π / (2 * lam)) * (∑' j : ℤ, 1 / Real.cosh (π * (2 * π * j + α) / (2 * lam))) - 1 / 2) := by
  have hpi := Real.pi_pos
  have hb : 0 < π ^ 2 / lam := by positivity
  set b : ℝ := π ^ 2 / lam with hbdef
  set c : ℝ := π / (2 * lam) with hcdef
  set f : ℝ → ℂ := fun y => (c / Real.cosh (b * y) : ℝ) with hfdef
  have hc : Continuous f := by
    refine Complex.continuous_ofReal.comp ?_
    exact continuous_const.div (by fun_prop)
      fun y => (Real.cosh_pos _).ne'
  have hf  := isBigO_cocompact_sech hb c
  have hF : 𝓕 f = fun ξ => (((1 / 2) / Real.cosh (lam * ξ) : ℝ) : ℂ) := by
    grind [fourier_sech_periodic_aux]
  have hFf : 𝓕 f =O[cocompact ℝ] (fun y  => |y| ^ (-(2 : ℝ))) := by
    rw [hF]; exact isBigO_cocompact_sech hlam _
  set x : ℝ := α / (2 * π) with hx
  have hL : ∑' n : ℤ, f (x + n) =
      (c * ∑' j : ℤ, 1 / Real.cosh (π * (2 * π * j + α) / (2 * lam)) : ℝ) := by
    rw [← tsum_mul_left, Complex.ofReal_tsum]
    grind
  -- right side: real parts
  have hterm : ∀ n : ℤ, (𝓕 f n * fourier n (x : UnitAddCircle)).re =
      (1 / 2) / Real.cosh (lam * n) * Real.cos (n * α) := by
    intro n
    have : fourier n (x : UnitAddCircle) = Complex.exp ((n * α : ℝ) * Complex.I) := by
      rw [fourier_coe_apply]
      rw [hx]; push_cast
      field_simp
    grind [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  set F : ℤ → ℝ := fun n => (1 / 2) / Real.cosh _ * Real.cos _ with hFdef
  have hsumF : Summable F := by
    refine Summable.of_norm_bounded (summable_inv_cosh_int hlam (1 / 2)) fun n => ?_
    rw [hFdef]
    simp only [norm_mul, Real.norm_eq_abs]
    have h1 : |(1 / 2) / Real.cosh (lam * n)| = (1 / 2) / Real.cosh (lam * n) :=
      by grind [Real.cosh_pos]
    rw [h1]
    calc (1 / 2) / Real.cosh _ * |Real.cos _|
        ≤ (1 / 2) / Real.cosh _ * 1 := by
          gcongr; exact Real.abs_cos_le_one _
      _ = _ := mul_one _
  have hRe := congrArg Complex.re (Real.tsum_eq_tsum_fourier_of_rpow_decay hc one_lt_two hf hFf x)
  rw [hL, Complex.ofReal_re, Complex.re_tsum (by
      refine Summable.of_norm_bounded (summable_inv_cosh_int hlam (1 / 2)) fun n => ?_
      grind [norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply, Circle.norm_coe, abs_of_pos, Real.cosh_pos])] at hRe
  simp_rw [hterm] at hRe
  have hHas : HasSum F (c * ∑' j : ℤ, 1 / Real.cosh (π * (2 * π * j + α) / (2 * lam))) := by
    rw [hRe]; exact hsumF.hasSum
  have h1 := hHas.nat_add_neg
  convert ((hasSum_nat_add_iff' 1).mpr h1) using 1
  · funext n
    simp only [hFdef]
    push_cast
    rw [mul_neg, Real.cosh_neg, neg_mul, Real.cos_neg]
    ring
  simp_all

end PottsDiscontinuity.Bethe

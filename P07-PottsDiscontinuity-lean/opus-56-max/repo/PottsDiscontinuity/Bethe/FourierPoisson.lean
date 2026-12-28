module

public import Mathlib
public import PottsDiscontinuity.Bethe.KMap

/-!
# Fourier analysis of the Poisson kernel `Ξ_μ` on `[-π, π]`

Source: arXiv:1611.09877v2, §2.1 (proof of Proposition 2.1) and §4 (Fourier computations).
This file replaces the residue computation `Ξ̂_μ(m) = e^{-μ|m|}` of §4 by the elementary geometric
series for the Poisson kernel

  `Ξ_μ(α) = sinh μ / (cosh μ - cos α) = 1 + 2 ∑_{m ≥ 1} e^{-μ m} cos (m α)`   (`hasSum_Xi_cos`),

which is absolutely and uniformly convergent for `μ > 0`.  Everything is phrased with real cosine
and sine coefficients.  The main results are:

* `hasSum_xiConv`: for `g` integrable on `[-π, π]`, the convolution operator
  `xiConv μ g α = (1/2π) ∫_{-π}^{π} Ξ_μ(α - β) g(β) dβ` has the absolutely convergent expansion
  `(1/2π) ∫ g + (1/π) ∑_{m≥1} e^{-μ m} (cos(mα) ∫ g cos(m·) + sin(mα) ∫ g sin(m·))`
  (this is the Fourier-coefficient statement `\widehat{Ξ_μ * g}(m) = e^{-μ|m|} ĝ(m)`);
* `integral_mul_xiConv_nonneg`: `∫_{-π}^{π} g · (Ξ_μ * g) ≥ 0` (positive definiteness of `Ξ_μ`);
* `eq_zero_of_eq_neg_xiConv`: an integrable `D` with `D = -(Ξ_μ * D)` on `[-π, π]` vanishes a.e.
  (this is the uniqueness half of Proposition 2.1: `(1 + e^{-μ|m|}) D̂(m) = 0` for all `m`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set intervalIntegral

namespace PottsDiscontinuity.Bethe

/-! ### The Poisson kernel series -/

theorem Xi_sub_one_eq {μ : ℝ} (hμ : 0 < μ) (α : ℝ) :
    Xi μ α - 1 = 2 * (Real.exp (-μ) * α.cos - Real.exp (-μ) ^ 2) /
      (1 - 2 * Real.exp (-μ) * α.cos + Real.exp (-μ) ^ 2) := by
  have hr : 0 < Real.exp (-μ) := Real.exp_pos _
  have hr1 : Real.exp (-μ) < 1 := by simp_all
  have hc := α.cos_le_one
  set r := Real.exp _ with hrdef
  have hden : 0 < 1 - 2 * r * α.cos + r ^ 2 := by nlinarith
  grind [Real.sinh_eq, Real.exp_neg, Real.cosh_eq, Xi]

theorem re_geom_Xi (r α : ℝ) (hr : 0 < r) (hr1 : r < 1) (z : ℂ)
    (hz : z = r * Complex.exp (α * Complex.I)) :
    (z * (1 - z)⁻¹).re = (r * α.cos - r ^ 2) / (1 - 2 * r * α.cos + r ^ 2) := by
  have hzre : z.re = r * α.cos := by
    simp_all
  have hzim : z.im = r * α.sin := by
    simp_all
  have hs := α.sin_sq_add_cos_sq
  grind [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.one_re, Complex.one_im]

/-- Poisson kernel series: `Ξ_μ(α) = 1 + 2 ∑_{m ≥ 1} e^{-μ m} cos(m α)` for `μ > 0`. -/
theorem hasSum_Xi_cos {μ : ℝ} (hμ : 0 < μ) (α : ℝ) :
    HasSum (fun n  => 2 * Real.exp (-μ) ^ (n + 1) * Real.cos ((n + 1 : ℕ) * α))
      (Xi μ α - 1) := by
  have hr : 0 < Real.exp (-μ) := Real.exp_pos _
  have hr1 : Real.exp (-μ) < 1 := by simp_all
  set r := Real.exp _ with hrdef
  set z : ℂ := r * Complex.exp (α * Complex.I) with hz
  have hznorm : ‖z‖ = r := by
    grind [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs]
  have hre := ((Complex.hasSum_iff _ _).1 ((hasSum_geometric_of_norm_lt_one (by linarith)).mul_left z)).1
  have hterm : ∀ n : ℕ, (z * z ^ n).re = r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * α) := by
    intro n
    rw [← pow_succ', mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul, show (n + 1 : ℕ) * (α * Complex.I) = ((n + 1 : ℕ) * α : ℝ) * Complex.I by
      push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] 
  simp only [hterm] at hre
  rw [re_geom_Xi r α hr hr1 z hz] at hre
  have := hre.mul_left 2
  grind [Xi_sub_one_eq]

theorem continuous_Xi {μ : ℝ} (hμ : 0 < μ) : Continuous (Xi μ) := by
  refine continuous_const.div (continuous_const.sub Real.continuous_cos) fun α => ?_
  have h2  := Real.one_lt_cosh.mpr hμ.ne'
  grind [Real.cos_le_one]

/-! ### Orthogonality on `[-π, π]` -/

theorem integral_cos_int_mul {k : ℤ} (hk : k ≠ 0) : ∫ x in (-π)..π, Real.cos (k * x) = 0 := by
  simp_all

theorem integral_sin_int_mul (k : ℤ) : ∫ x in (-π)..π, Real.sin (k * x) = 0 := by
  by_cases hk : k = 0
  all_goals simp_all

theorem cos_mul_cos_nat (m n : ℕ) (x : ℝ) : Real.cos (m * x) * Real.cos (n * x) =
      (Real.cos ((m - n : ℤ) * x) + Real.cos ((m + n : ℤ) * x)) / 2 := by
  push_cast
  have := two_mul_cos_mul_cos (m * x) (n * x)
  grind

theorem sin_mul_sin_nat (m n : ℕ) (x : ℝ) : Real.sin (m * x) * Real.sin (n * x) =
      (Real.cos ((m - n : ℤ) * x) - Real.cos ((m + n : ℤ) * x)) / 2 := by
  push_cast
  rw [show (m - n) * x = m * x - n * x by ring, show (m + n) * x = m * x + n * x by ring,
    Real.cos_sub, Real.cos_add]
  ring

theorem sin_mul_cos_nat (m n : ℕ) (x : ℝ) : Real.sin (m * x) * Real.cos (n * x) =
      (Real.sin ((m + n : ℤ) * x) + Real.sin ((m - n : ℤ) * x)) / 2 := by
  push_cast
  rw [show (m - n) * x = m * x - n * x by ring, show (m + n) * x = m * x + n * x by ring,
    Real.sin_sub, Real.sin_add]
  ring

theorem intervalIntegrable_cos_mul (k : ℝ) :
    IntervalIntegrable (fun x  => Real.cos (k * x)) volume (-π) π :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

theorem intervalIntegrable_sin_mul (k : ℝ) :
    IntervalIntegrable (fun x  => Real.sin (k * x)) volume (-π) π :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- Orthogonality: `∫_{-π}^{π} cos(m x) cos(n x) dx = π δ_{mn}` for `m, n ≥ 1`. -/
theorem integral_cos_mul_cos_pos {m n : ℕ} (_hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ x in (-π)..π, Real.cos (m * x) * Real.cos (n * x) = if m = n then π else 0 := by
  simp_rw [cos_mul_cos_nat]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by simpa using intervalIntegrable_cos_mul _)
    (by simpa using intervalIntegrable_cos_mul _)]
  have h2 : ∫ x in (-π)..π, Real.cos ((m + n : ℤ) * x) = 0 :=
    integral_cos_int_mul (by omega)
  by_cases h : m = n
  · simp_all
  have h1 : ∫ x in (-π)..π, Real.cos ((m - n : ℤ) * x) = 0 :=
    integral_cos_int_mul (by omega)
  grind

theorem integral_sin_mul_sin_pos {m n : ℕ} (_hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ x in (-π)..π, Real.sin (m * x) * Real.sin (n * x) = if m = n then π else 0 := by
  simp_rw [sin_mul_sin_nat]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by simpa using intervalIntegrable_cos_mul _)
    (by simpa using intervalIntegrable_cos_mul _)]
  have h2 : ∫ x in (-π)..π, Real.cos ((m + n : ℤ) * x) = 0 :=
    integral_cos_int_mul (by omega)
  by_cases h : m = n
  · simp_all
  have h1 : ∫ x in (-π)..π, Real.cos ((m - n : ℤ) * x) = 0 :=
    integral_cos_int_mul (by omega)
  grind

theorem integral_sin_mul_cos_nat (m n : ℕ) :
    ∫ x in (-π)..π, Real.sin (m * x) * Real.cos (n * x) = 0 := by
  simp_rw [sin_mul_cos_nat]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by simpa using intervalIntegrable_sin_mul _)
    (by simpa using intervalIntegrable_sin_mul _),
    integral_sin_int_mul, integral_sin_int_mul]
  simp

theorem integral_cos_nat_mul {m : ℕ} (hm : m ≠ 0) : ∫ x in (-π)..π, Real.cos (m * x) = 0 := by
  simp_all

theorem integral_sin_nat_mul (m : ℕ) : ∫ x in (-π)..π, Real.sin (m * x) = 0 := by
  simpa using integral_sin_int_mul m

/-! ### The convolution operator `g ↦ Ξ_μ * g / 2π` and its coefficient expansion -/

/-- `xiConv μ g α = (1/2π) ∫_{-π}^{π} Ξ_μ(α - β) g(β) dβ`. -/
noncomputable def xiConv (μ : ℝ) (g : ℝ → ℝ) (α : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ β in (-π)..π, Xi μ (α - β) * g β

/-- Cosine coefficient `∫_{-π}^{π} g(β) cos(m β) dβ` (unnormalised). -/
noncomputable def cosCoeff (g : ℝ → ℝ) (m : ℕ) : ℝ := ∫ β in (-π)..π, g β * Real.cos (m * β)

/-- Sine coefficient `∫_{-π}^{π} g(β) sin(m β) dβ` (unnormalised). -/
noncomputable def sinCoeff (g : ℝ → ℝ) (m : ℕ) : ℝ := ∫ β in (-π)..π, g β * Real.sin (m * β)

theorem hasSum_xiConv {μ : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-π) π) (α : ℝ) :
    HasSum (fun n  => π⁻¹ * Real.exp (-μ) ^ (n + 1) *
        (Real.cos ((n + 1 : ℕ) * α) * cosCoeff g (n + 1) +
          Real.sin ((n + 1 : ℕ) * α) * sinCoeff g (n + 1)))
      (xiConv μ g α - (2 * π)⁻¹ * cosCoeff g 0) := by
  have hpi := Real.pi_pos
  have hr : 0 < Real.exp (-μ) := Real.exp_pos _
  set r := Real.exp _ with hrdef
  -- termwise functions
  let F : ℕ → ℝ → ℝ := fun n β => 2 * r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * (α - β)) * g β
  have hgi : IntegrableOn g (Ioc (-π) π) volume :=
    by grind [intervalIntegrable_iff_integrableOn_Ioc_of_le]
  have hgeo : Summable fun n  => 2 * r ^ (n + 1) := by
    have := (summable_geometric_of_lt_one hr.le (by grind [Real.exp_lt_one_iff])).mul_left (2 * r)
    grind
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
     (a := -π) (b := π) (F := F) (f := fun β => (Xi μ (α - β) - 1) * g β)
    (fun n β => 2 * r ^ (n + 1) * ‖g β‖) (by
      intro n
      have hc : Continuous fun β  => 2 * r ^ (n + 1) *
          Real.cos ((n + 1 : ℕ) * (α - β)) := by fun_prop
      rw [uIoc_of_le (by linarith)]
      exact hc.aestronglyMeasurable.mul hgi.aestronglyMeasurable) ?_ ?_ ?_ ?_
  · -- identify the integrals
    have hI : ∀ n : ℕ, ∫ β in (-π)..π, F n β =
        2 * r ^ (n + 1) * (Real.cos ((n + 1 : ℕ) * α) * cosCoeff g (n + 1) +
          Real.sin ((n + 1 : ℕ) * α) * sinCoeff g (n + 1)) := by
      intro n
      have h1 : ∀ β : ℝ, F n β = 2 * r ^ (n + 1) *
          (Real.cos ((n + 1 : ℕ) * α) * (g β * Real.cos ((n + 1 : ℕ) * β)) +
            Real.sin ((n + 1 : ℕ) * α) * (g β * Real.sin ((n + 1 : ℕ) * β))) := by
        grind [mul_sub, Real.cos_sub]
      simp_rw [h1]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hg.mul_continuousOn (by fun_prop)).const_mul _)
        ((hg.mul_continuousOn (by fun_prop)).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
    simp_rw [hI] at hsum
    have hsplit : ∫ β in (-π)..π, (Xi μ (α - β) - 1) * g β =
        (∫ β in (-π)..π, Xi μ (α - β) * g β) - cosCoeff g 0 := by
      have : (fun β => (Xi μ (α - β) - 1) * g β) =
          fun β => Xi μ (α - β) * g β - g β * Real.cos ((0 : ℕ) * β) := by
        funext β; simp; ring
      rw [this, intervalIntegral.integral_sub (by
          exact hg.continuousOn_mul ((continuous_Xi hμ).comp (by fun_prop)).continuousOn) (by simp_all)]
      rfl
    rw [hsplit] at hsum
    convert (hsum.mul_left (2 * π)⁻¹) using 1
    · grind
    unfold xiConv
    ring
  · intro n
    refine Filter.Eventually.of_forall fun β _ => ?_
    have hF : F n β = (2 * r ^ (n + 1)) * (Real.cos ((n + 1 : ℕ) * (α - β)) * g β) := by
      linarith
    rw [hF, norm_mul _ _, norm_mul (Real.cos _) _, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs _]
    have h3 : |Real.cos ((n + 1 : ℕ) * (α - β))| ≤ 1 := Real.abs_cos_le_one _
    calc 2 * r ^ (n + 1) * (|Real.cos _| * ‖g β‖)
        ≤ 2 * r ^ (n + 1) * (1 * ‖g β‖) := by gcongr
      _ = 2 * r ^ (n + 1) * ‖g β‖ := by simp
  · refine Filter.Eventually.of_forall fun β _ => ?_
    exact hgeo.mul_right _
  · have : (fun β  => ∑' n : ℕ, 2 * r ^ (n + 1) * ‖g β‖) =
        fun β => (∑' n : ℕ, 2 * r ^ (n + 1)) * ‖g β‖ := by
      grind [tsum_mul_right]
    rw [this]
    exact hg.norm.const_mul _
  refine Filter.Eventually.of_forall fun β _ => ?_
  exact (hasSum_Xi_cos hμ _).mul_right _


theorem abs_cosCoeff_le {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-π) π) (m : ℕ) :
    |cosCoeff g m| ≤ ∫ β in (-π)..π, |g β| := by
  have hpi := Real.pi_pos
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs 
         (by linarith)) ?_
  refine intervalIntegral.integral_mono_on (by linarith) ?_ hg.abs ?_
  · exact (hg.mul_continuousOn  (by fun_prop)).abs
  intro β _
  rw [abs_mul]
  calc |g β| * |Real.cos _| ≤ |g β| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = |g β| := mul_one _

theorem abs_sinCoeff_le {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-π) π) (m : ℕ) :
    |sinCoeff g m| ≤ ∫ β in (-π)..π, |g β| := by
  have hpi := Real.pi_pos
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs 
         (by linarith)) ?_
  refine intervalIntegral.integral_mono_on (by linarith) ?_ hg.abs ?_
  · exact (hg.mul_continuousOn  (by fun_prop)).abs
  intro β _
  rw [abs_mul]
  calc |g β| * |Real.sin _| ≤ |g β| * 1 := by
        gcongr; exact Real.abs_sin_le_one _
    _ = |g β| := mul_one _

/-- the `n`-th term of the expansion of `xiConv`. -/
noncomputable def xiConvTerm (μ : ℝ) (g : ℝ → ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  π⁻¹ * Real.exp (-μ) ^ (n + 1) *
    (Real.cos ((n + 1 : ℕ) * α) * cosCoeff g (n + 1) +
      Real.sin ((n + 1 : ℕ) * α) * sinCoeff g (n + 1))

theorem abs_xiConvTerm_le {μ : ℝ} {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-π) π)
    (n : ℕ) (α : ℝ) :
    |xiConvTerm μ g n α| ≤ π⁻¹ * Real.exp (-μ) ^ (n + 1) * (2 * ∫ β in (-π)..π, |g β|) := by
  unfold xiConvTerm
  set L := ∫ β in (-π)..π, |g β|
  have h1 := abs_cosCoeff_le hg (n + 1)
  have h2 := abs_sinCoeff_le hg (n + 1)
  have hc := Real.abs_cos_le_one ((n + 1 : ℕ) * α)
  have hs := Real.abs_sin_le_one ((n + 1 : ℕ) * α)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  calc |Real.cos _ * cosCoeff g _ +
        Real.sin _ * sinCoeff g _|
      ≤ |Real.cos _ * cosCoeff g _| +
        |Real.sin _ * sinCoeff g _| := abs_add_le _ _
    _ ≤ L + L := by
        rw [abs_mul, abs_mul]
        have := abs_nonneg (cosCoeff g (n + 1))
        have := abs_nonneg (sinCoeff g (n + 1))
        nlinarith
    _ = 2 * L := by ring

theorem continuous_xiConvTerm (μ : ℝ) (g : ℝ → ℝ) (n : ℕ) : Continuous (xiConvTerm μ g n) := by
  unfold xiConvTerm; fun_prop

theorem xiConv_eq_const_add_tsum {μ : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-π) π) (α : ℝ) :
    xiConv μ g α = (2 * π)⁻¹ * cosCoeff g 0 + ∑' n : ℕ, xiConvTerm μ g n α := by
  have := (hasSum_xiConv hμ hg α).tsum_eq
  unfold xiConvTerm
  linarith

theorem summable_xiConvTerm_bound {μ : ℝ} (hμ : 0 < μ) (C : ℝ) :
    Summable fun n  => π⁻¹ * Real.exp (-μ) ^ (n + 1) * C := by
  have hr : 0 < Real.exp (-μ) := Real.exp_pos _
  have := (summable_geometric_of_lt_one hr.le (by grind [Real.exp_lt_one_iff])).mul_left (π⁻¹ * Real.exp (-μ) * C)
  grind

theorem continuous_xiConv {μ : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-π) π) : Continuous (xiConv μ g) := by
  have hc  :=
    continuous_tsum (continuous_xiConvTerm μ g)
      (by simp_all [summable_xiConvTerm_bound])
      fun n α => abs_xiConvTerm_le hg n α
  have : xiConv μ g = fun α => (2 * π)⁻¹ * cosCoeff g 0 + ∑' n : ℕ, xiConvTerm μ g n α :=
    by grind [xiConv_eq_const_add_tsum]
  rw [this]
  fun_prop


theorem cosCoeff_zero (g : ℝ → ℝ) : cosCoeff g 0 = ∫ β in (-π)..π, g β := by
  simp [cosCoeff]

/-- Positive definiteness of the Poisson kernel: `∫ g · (Ξ_μ * g) ≥ 0`. -/
theorem integral_mul_xiConv_nonneg {μ : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-π) π) :
    0 ≤ ∫ α in (-π)..π, g α * xiConv μ g α := by
  have hpi := Real.pi_pos
  set L := ∫ β in (-π)..π, |g β| with hL
  set A := (2 * π)⁻¹ * cosCoeff g 0 with hA
  have hgi : IntegrableOn g (Ioc (-π) π) volume :=
    by grind [intervalIntegrable_iff_integrableOn_Ioc_of_le]
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := -π) (b := π) (F := fun n α => g α * xiConvTerm μ g n α)
    (f := fun α => g α * (xiConv μ g α - A))
    (fun n α => |g α| * (π⁻¹ * Real.exp (-μ) ^ (n + 1) * (2 * L))) ?_ ?_ ?_ ?_ ?_
  · -- each term is nonnegative
    have hterm : ∀ n : ℕ, ∫ α in (-π)..π, g α * xiConvTerm μ g n α =
        π⁻¹ * Real.exp (-μ) ^ (n + 1) *
          (cosCoeff g (n + 1) ^ 2 + sinCoeff g (n + 1) ^ 2) := by
      intro n
      have h1 : ∀ α : ℝ, g α * xiConvTerm μ g n α = π⁻¹ * Real.exp (-μ) ^ (n + 1) *
          (cosCoeff g (n + 1) * (g α * Real.cos ((n + 1) * α)) +
            sinCoeff g (n + 1) * (g α * Real.sin ((n + 1) * α))) := by
        grind [xiConvTerm]
      simp_rw [h1]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hg.mul_continuousOn (by fun_prop)).const_mul _)
        ((hg.mul_continuousOn (by fun_prop)).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      grind [cosCoeff, sinCoeff]
    simp_rw [hterm] at hsum
    have hnn  :=
      hsum.nonneg fun n => by positivity
    have hgx : IntervalIntegrable (fun α => g α * (xiConv μ g α - A)) volume _ π :=
      hg.mul_continuousOn ((continuous_xiConv hμ hg).sub continuous_const).continuousOn
    have hsplit : ∫ α in (-π)..π, g α * xiConv μ g α =
        (∫ α in (-π)..π, g α * A) + ∫ α in (-π)..π, g α * (xiConv μ g α - A) := by
      rw [← intervalIntegral.integral_add (hg.mul_const _) hgx]
      ring
    have : 0 ≤ ∫ α in (-π)..π, g α * A := by
      rw [intervalIntegral.integral_mul_const, ← cosCoeff_zero g]
      have : 0 ≤ (2 * π)⁻¹ * (cosCoeff g 0 * cosCoeff g 0) := by
        simp_all [mul_self_nonneg]
      linarith
    linarith
  · -- measurability
    intro n
    rw [uIoc_of_le (by linarith)]
    exact hgi.aestronglyMeasurable.mul (continuous_xiConvTerm μ g n).aestronglyMeasurable
  · -- bound
    grind [Filter.Eventually.of_forall, Real.norm_eq_abs, mul_comm, mul_le_mul_of_nonneg_right, abs_xiConvTerm_le]
  · refine Filter.Eventually.of_forall fun α _ => ?_
    exact (summable_xiConvTerm_bound hμ _).mul_left _
  · have : (fun α  => ∑' n : ℕ, |g α| * (π⁻¹ * Real.exp (-μ) ^ (n + 1) * (2 * L))) =
        fun α => |g α| * ∑' n : ℕ, (π⁻¹ * Real.exp (-μ) ^ (n + 1) * (2 * L)) := by
      grind [tsum_mul_left]
    rw [this]
    exact hg.abs.mul_const _
  refine Filter.Eventually.of_forall fun α _ => ?_
  have := (hasSum_xiConv hμ hg α).mul_left (g α)
  assumption


/-- Uniqueness mechanism (almost-everywhere form): if `D` is integrable and
`D = -(Ξ_μ * D)` almost everywhere on `(-π, π]`, then `D = 0` almost everywhere on `(-π, π]`. -/
theorem eq_zero_of_ae_eq_neg_xiConv {μ : ℝ} (hμ : 0 < μ) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume (-π) π)
    (h : ∀ᵐ α ∂(volume.restrict (Ioc (-π) π)), D α = -xiConv μ D α) :
    D =ᵐ[volume.restrict (Ioc (-π) π)] 0 := by
  have hpi := Real.pi_pos
  have hE  :=
    hD.mul_continuousOn (continuous_xiConv hμ hD).continuousOn
  have hEi : IntegrableOn (fun α => D α * xiConv μ D α) (Ioc (-π) π) volume :=
    by grind [intervalIntegrable_iff_integrableOn_Ioc_of_le]
  have hsq : ∀ᵐ α ∂(volume.restrict (Ioc (-π) π)),
      D α ^ 2 = -(D α * xiConv μ D α) := by
    filter_upwards [h] with α hα
    grind
  have hsqi  :=
    Integrable.congr hEi.neg (by filter_upwards [hsq] with α hα; exact hα.symm)
  have hint : ∫ α in Ioc (-π) π, D α ^ 2 = -∫ α in Ioc (-π) π, D α * xiConv μ D α := by
    rw [← MeasureTheory.integral_neg]
    exact integral_congr_ae hsq
  have hnn := integral_mul_xiConv_nonneg hμ hD
  rw [intervalIntegral.integral_of_le (by linarith)] at hnn
  filter_upwards [((integral_eq_zero_iff_of_nonneg 
      (fun α => by positivity) hsqi).1 (by
      have : 0 ≤ ∫ α in Ioc (-π) π, D α ^ 2 := by positivity
      linarith))] with α hα
  simp_all

/-- Uniqueness mechanism: if `D` is integrable and `D = -(Ξ_μ * D)` on `(-π, π]`, then `D = 0`
almost everywhere on `(-π, π]`. -/
theorem eq_zero_of_eq_neg_xiConv {μ : ℝ} (hμ : 0 < μ) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume (-π) π)
    (h : ∀ α ∈ Ioc (-π) π, D α = -xiConv μ D α) :
    D =ᵐ[volume.restrict (Ioc (-π) π)] 0 :=
  by grind [eq_zero_of_ae_eq_neg_xiConv, ae_restrict_iff', measurableSet_Ioc, Filter.Eventually.of_forall]

end PottsDiscontinuity.Bethe

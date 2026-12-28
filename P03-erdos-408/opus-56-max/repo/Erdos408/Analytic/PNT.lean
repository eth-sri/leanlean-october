module

public import Erdos408.Analytic.IntegerKernel
public import Erdos408.Analytic.PrimeTwist
public import Erdos408.Analytic.Core
public import Erdos408.Hypotheses
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PrimeNumberTheoremAnd.PerronFormula

/-!
# The prime number theorem in progressions with a power saving

AC0 of `blueprint/rectangle_input.md` §3:
`ψ(y, χ) = [χ = 1] y + O(k^C y^{1-c})` for every Dirichlet character `χ` of
modulus `k`, from a smoothed Perron formula shifted into the zero-free
half-plane `re s > 7/8`.

* The smoothed sum `∑_{m ≤ x} Λ(m) χ(m) (1 - m / x)` is the vertical integral on
  `re s = 2` of `-(L'/L)(s, χ) x^s / (s (s + 1))`; truncating at height `x²`
  costs `O(1)`. The Perron part is adapted from `Erdos770.Analytic.Perron`.
* Shift to `re s = 15/16` across the rectangle `[15/16, 2] × [-x², x²]`. No zero
  lies inside, so only the pole of the principal character at `s = 1`
  contributes, with residue `x / 2`.
* On the left edge, `L'/L ≪ log (k (|t| + 3))` away from `s = 1`, by
  `Erdos408.Analytic.Core`. Near `s = 1`, Borel–Carathéodory on discs centred at
  `2 + it` bounds `L'/L` for `χ ≠ 1`, and `L'/L + 1/(s - 1)` for the principal
  character through the entire function `(s - 1) L(s, χ₀)`, by `O(k)`.
* So the smoothed sum is `[χ = 1] x / 2 + O(k x^{15/16})`. Differencing the
  weighted sums `∑_{n ≤ z} Λ(n) χ(n) (z - n)` at `z = ⌊y⌋ + 1/2` and `z + h`,
  with `h ≈ y^{31/32}`, gives the theorem with `c = 1/64` and `C = O(1)`.
-/

@[expose] public section

namespace Erdos408

open Filter Classical

namespace PNT

section

open Complex ArithmeticFunction DirichletCharacter

/-! ### The smoothed Perron formula -/

/-- The integrand `-(L'/L)(s, χ) x^s / (s (s + 1))` of the smoothed explicit
formula. -/
noncomputable def perronIntegrand {N } [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ)
    (s)  :=
  -(deriv (LFunction χ) s / LFunction χ s) * (x ^ s / (s * (s + 1)))

open MeasureTheory Set LSeries

open scoped LSeries.notation

section
variable {N : ℕ}

/-- On `re s > 1`, `-(L'/L)(s, χ)` is the L-series of `χ Λ`. -/
theorem neg_logDeriv_LFunction_eq [NeZero N] (χ : DirichletCharacter ℂ N) {s }
    (hs : 1 < s.re) :
    -(deriv (LFunction χ) s / LFunction χ s) = LSeries (↗χ * ↗Λ) s := by
  rw [deriv_LFunction_eq_deriv_LSeries χ hs, LFunction_eq_LSeries χ hs,
    LSeries_twist_vonMangoldt_eq χ hs, neg_div]

/-- On `re s = 2`, the terms of the L-series of `χ Λ` are dominated by those of `Λ`
at `2`. -/
theorem norm_term_twist_vonMangoldt_le (χ : DirichletCharacter ℂ N) {s }
    (hs : s.re = 2) (n) : ‖term (↗χ * ↗Λ) s n‖ ≤ ‖term ↗Λ 2 n‖ := by
  rw [norm_term_eq, norm_term_eq, hs, show (2 : ℂ).re = 2 by simp]
  split_ifs
  · rfl
  gcongr
  simpa [norm_mul] using mul_le_of_le_one_left (abs_nonneg (Λ n)) (DirichletCharacter.norm_le_one χ n)

end

/-- The terms `Λ(n) / n²` are absolutely summable. -/
theorem summable_norm_term_vonMangoldt : Summable fun n ↦ ‖term ↗Λ 2 n‖ :=
  summable_norm_iff.mpr (LSeriesSummable_vonMangoldt (by norm_num))

section
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- On `re s = 2`, `‖(L'/L)(s, χ)‖ ≤ ∑ Λ(n) / n²`. -/
theorem norm_neg_logDeriv_LFunction_le
    {s } (hs : s.re = 2) :
    ‖-(deriv (LFunction χ) s / LFunction χ s)‖ ≤ ∑' n, ‖term ↗Λ 2 n‖ := by
  have hle := norm_term_twist_vonMangoldt_le χ hs
  have hsum : Summable fun n ↦ ‖term (↗χ * ↗Λ) s n‖ :=
    summable_norm_term_vonMangoldt.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [neg_logDeriv_LFunction_eq χ (by linarith), LSeries]
  exact (norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum hle hsum summable_norm_term_vonMangoldt)

/-- On `re s = 2`, the Perron integrand is dominated by `x^s / (s (s + 1))`. -/
theorem norm_perronIntegrand_le (x t : ℝ) :
    ‖perronIntegrand χ x ((2 : ℝ) + t * I)‖ ≤
      (∑' n, ‖term ↗Λ 2 n‖) * ‖Perron.f x ((2 : ℝ) + t * I)‖ := by
  rw [perronIntegrand, norm_mul]
  gcongr
  exact norm_neg_logDeriv_LFunction_le χ (by simp)

/-- The smoothed Perron formula: the vertical integral of `perronIntegrand` on
`re s = 2` is `2πi` times the weighted sum. -/
theorem verticalIntegral_perronIntegrand
    {x : ℝ} (hx : 1 < x) (hxN : ∀ m : ℕ, (m : ℝ) ≠ x) :
    VerticalIntegral (perronIntegrand χ x) 2 =
      2 * Real.pi * I * ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Λ m : ℂ) * χ m * (1 - m / x) := by
  have hx0 : 0 < x := by linarith
  -- Expand the integrand as a Dirichlet series of Perron kernels.
  set g : ℕ → ℝ → ℂ := fun n t ↦
    term (↗χ * ↗Λ) ((2 : ℝ) + t * I) n * Perron.f x ((2 : ℝ) + t * I) with hg
  have hsum : ∀ t : ℝ, perronIntegrand χ x ((2 : ℝ) + t * I) = ∑' n, g n t := by
    intro t
    rw [perronIntegrand, neg_logDeriv_LFunction_eq χ (by simp), LSeries, ← tsum_mul_right]
  have hg_eq : ∀ n, n ≠ 0 → ∀ t,
      g n t = (↗χ * ↗Λ) n * Perron.f (x / n) ((2 : ℝ) + t * I) :=
    fun n hn t ↦ Erdos408.PrimeTwist.term_mul_perron_f_eq _ hx0 hn _
  -- Each term is integrable, and the integrals of the norms are summable.
  rw [VerticalIntegral, smul_eq_mul, funext hsum,
    ← integral_tsum_of_summable_integral_norm (by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [hg]
        · rw [funext (hg_eq n hn)]
          exact (Perron.isIntegrable (by positivity) (by norm_num) (by norm_num)).const_mul _) (by
              simp_rw [show ∀ n, ∫ t, ‖g n t‖ = ‖term (↗χ * ↗Λ) 2 n‖ * ∫ t : ℝ, ‖Perron.f x ((2 : ℝ) + t * I)‖ by
                  intro n
                  rw [← integral_const_mul]
                  congr 1 with t
                  rw [hg, norm_mul, norm_term_eq, norm_term_eq]
                  simp]
              exact (summable_norm_iff.mpr (LSeriesSummable_twist_vonMangoldt χ (by norm_num))).mul_right _), tsum_congr (show ∀ n, ∫ t, g n t = if n ∈ Finset.Icc 1 ⌊x⌋₊ then 2 * Real.pi * ((Λ n : ℂ) * χ n * (1 - n / x)) else 0 by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [hg]
        have hn0 : (0 : ℝ) < n := by positivity
        rw [funext (hg_eq n hn), integral_const_mul]
        split_ifs with hmem
        · have hnx : (n : ℝ) < x :=
            lt_of_le_of_ne ((Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hmem).2) (hxN n)
          rw [Erdos408.PrimeTwist.integral_perron_f_of_one_lt ((one_lt_div hn0).mpr hnx)]
          push_cast
          rw [one_div_div]
          simp only [Pi.mul_apply]
          ring
        · rw [Erdos408.IntegerKernel.integral_perron_f_of_lt_one (div_pos hx0 hn0) ((div_lt_one hn0).mpr ((Nat.floor_lt hx0.le).mp (by
                  grind))), mul_zero]),
    tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn ↦ ite_eq_right hn),
    Finset.sum_congr rfl (fun n hn ↦ ite_eq_left hn), ← Finset.mul_sum]
  ring

end

/-- Truncating the vertical integral at height `T` costs `O(x² / T)`. -/
theorem exists_norm_verticalIntegral_sub_le :
    ∃ C : ℝ, ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x T : ℝ}, 1 ≤ x → 1 ≤ T →
      ‖VerticalIntegral (perronIntegrand χ x) 2 -
          VIntegral (perronIntegrand χ x) 2 (-T) T‖ ≤ C * x ^ 2 / T := by
  refine ⟨2 * ∑' n, ‖term ↗Λ 2 n‖, fun χ x T hx hT ↦ ?_⟩
  set A := ∑' n, ‖term ↗Λ 2 n‖
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  set F : ℝ → ℂ := fun t ↦ perronIntegrand χ x (2 + t * I)
  have hF_int := by
      have hf : Integrable fun t : ℝ ↦ Perron.f x ((2 : ℝ) + t * I) :=
        Perron.isIntegrable hx0 (by norm_num) (by norm_num)
      have hline : Continuous fun t : ℝ ↦ (2 : ℝ) + t * I := by fun_prop
      exact (hf.norm.const_mul _).mono' (((((measurable_deriv (LFunction χ)).comp hline.measurable).div
            (show Continuous fun t : ℝ ↦ LFunction χ ((2 : ℝ) + t * I) by
                refine continuous_iff_continuousAt.mpr fun t ↦ ?_
                refine ((differentiableAt_LFunction χ _ (Or.inl fun h ↦ ?_)).continuousAt).comp
                  hline.continuousAt
                simpa using congrArg re h).measurable).neg.aestronglyMeasurable).mul hf.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ norm_perronIntegrand_le χ x t)
  have hF_le : ∀ t : ℝ, t ≠ 0 → ‖F t‖ ≤ A * x ^ 2 / t ^ 2 := by
    intro t ht
    rw [mul_div_assoc]
    exact (norm_perronIntegrand_le χ x t).trans
      (mul_le_mul_of_nonneg_left (Erdos408.PrimeTwist.norm_perron_f_le hx0 ht) (by positivity))
  -- Bound the two tails.
  have hlower : ‖∫ t in Iic (-T), F t‖ ≤ A * x ^ 2 / T := by
    rw [← integral_comp_neg_Ioi]
    refine Erdos408.PrimeTwist.norm_setIntegral_Ioi_le hT0 hF_int.comp_neg.integrableOn fun t ht ↦ ?_
    grind
  rw [verticalIntegral_split_three (-T) T hF_int, add_right_comm, add_sub_cancel_right]
  calc ‖I • (∫ t in Iic (-T), F t) + I • ∫ t in Ici T, F t‖
      ≤ ‖∫ t in Iic (-T), F t‖ + ‖∫ t in Ici T, F t‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        simp
    _ ≤ _ := add_le_add hlower (show ‖∫ t in Ici T, F t‖ ≤ A * x ^ 2 / T by
        rw [integral_Ici_eq_integral_Ioi]
        exact Erdos408.PrimeTwist.norm_setIntegral_Ioi_le hT0 hF_int.integrableOn
          fun t ht ↦ hF_le t (hT0.trans ht).ne')
    _ = _ := by ring

end

section

open Complex

section
variable {x : ℝ} (hx : 0 < x) {s : ℂ}
include hx

/-! ### Bounds on the kernel and on the edges -/

/-- To the right of `1/16`, `‖x^s / (s (s + 1))‖ ≤ 64 x^{re s} / (1 + |im s|)²`. -/
lemma norm_cpow_div_le (hs : 1 / 16 ≤ s.re) :
    ‖ x ^ s / (s * (s + 1))‖ ≤ 64 * x ^ s.re / (1 + |s.im|) ^ 2 := by
  have h := show (1 + |s.im|) ^ 2 ≤ 64 * ‖s * (s + 1)‖ by
      have h₁ : |s.im| ≤ ‖s‖ := abs_im_le_norm s
      have h₂ : s.re ≤ ‖s‖ := re_le_norm s
      have h₃ : |(s + 1).im| ≤ ‖s + 1‖ := abs_im_le_norm _
      have h₄ : (s + 1).re ≤ ‖s + 1‖ := re_le_norm _
      simp only [add_im, one_im, add_zero, add_re, one_re] at h₃ h₄
      have h₅ : 1 + |s.im| ≤ 32 * ‖s‖ := by linarith
      have h₆ : 1 + |s.im| ≤ 2 * ‖s + 1‖ := by linarith
      calc _ ≤ 32 * ‖s‖ * (2 * ‖s + 1‖) := by
            rw [sq]; gcongr
        _ = 64 * ‖s * (s + 1)‖ := by rw [norm_mul]; ring
  have hpos : 0 < ‖s * (s + 1)‖ := by
    have : 0 < (1 + |s.im|) ^ 2 := by positivity
    linarith
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx, div_le_div_iff₀ hpos (by positivity)]
  have := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le s.re)
  linarith

/-- Off the real axis, `‖x^s / (s (s + 1))‖ ≤ x^{re s} / (im s)²`. -/
lemma norm_cpow_div_le_of_im_ne_zero (hs : s.im ≠ 0) :
    ‖ x ^ s / (s * (s + 1))‖ ≤ x ^ s.re / s.im ^ 2 := by
  have h₁ : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have h₃ : |(s + 1).im| ≤ ‖s + 1‖ := abs_im_le_norm _
  simp only [add_im, one_im, add_zero] at h₃
  have h : s.im ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul, ← sq_abs, sq]
    gcongr
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx]
  gcongr

end

variable {F : ℂ → ℂ}

/-- A horizontal segment integral is at most the length times a pointwise bound. -/
lemma norm_hIntegral_le {a b y C : ℝ} (hab : a ≤ b)
    (hF : ∀ σ ∈ Set.Icc a b, ‖F (σ + y * I)‖ ≤ C) : ‖HIntegral F a b y‖ ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (f := fun σ ↦ F (σ + y * I)) fun σ hσ ↦ by
      rw [Set.uIoc_of_le hab] at hσ
      grind
  rwa [abs_of_nonneg (by linarith)] at h

/-- A vertical segment integral is at most `c ∫ (1 + |t|)^{-3/2} dt` when the integrand is
dominated by `c (1 + |t|)^{-3/2}`. -/
lemma norm_vIntegral_le {σ T c : ℝ} (hT : 0 ≤ T)
    (hF : ∀ t : ℝ, ‖F (σ + t * I)‖ ≤ c * (1 + |t|) ^ (-(3 / 2) : ℝ)) :
    ‖VIntegral F σ (-T) T‖ ≤ c * ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ) := by
  have hint : MeasureTheory.Integrable fun t ↦ c * (1 + |t|) ^ (-(3 / 2) : ℝ) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := MeasureTheory.volume) (r := 3 / 2)
      (by simp; norm_num)
    fun_prop
  have hc : 0 ≤ c := by simpa using (norm_nonneg _).trans (hF 0)
  rw [VIntegral, norm_smul, norm_I, one_mul, ← MeasureTheory.integral_const_mul]
  calc _
      ≤ _ :=
        intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Filter.Eventually.of_forall fun t _ ↦ hF t) hint.intervalIntegrable
    _ ≤ _ := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.setIntegral_le_integral hint
          (Filter.Eventually.of_forall fun t ↦ by positivity)

end

section

open Complex DirichletCharacter Metric

/-! ### Logarithmic derivatives near `s = 1` -/

/-- **Borel–Carathéodory near `s = 1`.** If `g` is entire and zero-free on `re s > 7/8`,
at most `M` on `29/32 < re s < 4`, `|im s| < 3`, and at least `1/2` on `re s = 2`,
`|im s| ≤ 1`, then `‖g'/g‖ ≤ 8832 log (2M)` on `15/16 ≤ re s ≤ 2`, `|im s| ≤ 1`. -/
lemma norm_logDeriv_le_of_near_one {g : ℂ → ℂ} {M } (hg : Differentiable ℂ g)
    (hg₀ : ∀ w, 7 / 8 < w.re → g w ≠ 0)
    (hM : ∀ w : ℂ, 29 / 32 < w.re → w.re < 4 → |w.im| < 3 → ‖g w‖ ≤ M)
    (hm : ∀ t : ℝ, |t| ≤ 1 → 1 / 2 ≤ ‖g (2 + t * I)‖) {z } (hz₁ : 15 / 16 ≤ z.re)
    (hz₂ : z.re ≤ 2) (hz : |z.im| ≤ 1) :
    ‖deriv g z / g z‖ ≤ 8832 * Real.log (2 * M) := by
  set c : ℂ := 2 + z.im * I
  -- the ball `ball c (35/32)` lies where `g` is bounded and zero-free
  have hball : ∀ w ∈ ball c (35 / 32), 29 / 32 < w.re ∧ w.re < 4 ∧ |w.im| < 3 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h₁ := (abs_re_le_norm (w - c)).trans_lt hw
    have h₂ := (abs_im_le_norm (w - c)).trans_lt hw
    simp only [c, sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_im, add_im,
      mul_im] at h₁ h₂
    norm_num at h₁ h₂
    obtain ⟨h₁, h₁'⟩ := abs_lt.mp h₁
    obtain ⟨h₂, h₂'⟩ := abs_lt.mp h₂
    obtain ⟨h₃, h₃'⟩ := abs_le.mp hz
    exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hcb : c ∈ ball c (35 / 32) := by simp
  have hgc : 1 / 2 ≤ ‖g c‖ := hm z.im hz
  have hgc₀ : g c ≠ 0 := by grind
  have hMc : ‖g c‖ ≤ M := by
    grind
  -- a holomorphic logarithm of `g / g c` on the ball
  obtain ⟨h, hh, he, hh₀⟩ := exists_holomorphic_log (c := c) (R := 35 / 32) (by norm_num)
    (hg.differentiableOn.div_const (g c))
    (fun w hw ↦ div_ne_zero (hg₀ w (by grind)) hgc₀) (div_self hgc₀)
  set B := Real.log M - Real.log ‖g c‖ with hB
  have hzc : z ∈ closedBall c (17 / 16) := by
    rw [mem_closedBall, dist_eq_norm, show z - c = (z.re - 2 : ℝ) by apply Complex.ext <;> simp [c], norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hzb : z ∈ ball c (35 / 32) := closedBall_subset_ball (by norm_num) hzc
  -- the derivative of the logarithm is `g' / g`
  rw [← show deriv h z = deriv g z / g z by
      have hev : (fun w ↦ Complex.exp (h w)) =ᶠ[nhds z] fun w ↦ g w / g c :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hzb) fun w hw ↦ he hw
      have h₁ := hev.deriv_eq
      rw [deriv_cexp (hh.differentiableAt (isOpen_ball.mem_nhds hzb)), deriv_div_const, show Complex.exp (h z) = g z / g c from he hzb] at h₁
      have hgz : g z ≠ 0 := by grind
      grind]
  refine (norm_deriv_le_of_re_le (by norm_num) (by norm_num) (sub_nonneg.mpr (Real.log_le_log (by linarith) hMc)) hh hh₀ (show ∀ w ∈ ball c (35 / 32), (h w).re ≤ B by
      intro w hw
      obtain ⟨h₁, h₂, h₃⟩ := hball w hw
      have hgw : g w ≠ 0 := by grind
      rw [show (h w).re = Real.log ‖g w‖ - Real.log ‖g c‖ by
          rw [← Real.log_exp (h w).re, ← Complex.norm_exp, show Complex.exp (h w) = g w / g c from he hw, norm_div,
            Real.log_div (norm_ne_zero_iff.mpr hgw) (norm_ne_zero_iff.mpr hgc₀)], hB]
      gcongr
      grind) hzc).trans ?_
  have hlog2 : B ≤ Real.log (2 * M) := by
    rw [Real.log_mul (by norm_num) (show 0 < M by linarith).ne', hB]
    have : Real.log (1 / 2) ≤ Real.log ‖g c‖ := by gcongr
    rw [one_div, Real.log_inv] at this
    linarith
  norm_num
  linarith

/-- The entire function `(s - 1) ζ(s)`, with its value `1` at `s = 1`. -/
noncomputable def zetaReg  :=
  Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

/-- `(s - 1) ζ(s)` is entire. -/
lemma differentiable_zetaReg : Differentiable ℂ zetaReg := by
  have hne : ∀ w : ℂ, w ≠ 1 → DifferentiableAt ℂ zetaReg w := by
    intro w hw
    have hev : zetaReg =ᶠ[nhds w] fun s ↦ (s - 1) * riemannZeta s := by
      filter_upwards [eventually_ne_nhds hw] with v hv
      simp [zetaReg, Function.update_of_ne hv]
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq hev
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · fun_prop
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with w hw using hne w hw
  · simpa only [zetaReg, continuousAt_update_same] using riemannZeta_residue_one

/-- The entire function `(s - 1) L(s, χ₀)` for the principal character `χ₀` mod `k`. -/
noncomputable def trivReg (k : ℕ)  :=
  fun s ↦ (∏ p ∈ k.primeFactors, (1 - (p : ℂ) ^ (-s))) * zetaReg s

/-- Away from `s = 1`, `trivReg k s = (s - 1) L(s, χ₀)`. -/
lemma trivReg_eq {k } [NeZero k] {s } (hs : s ≠ 1) :
    trivReg k s = (s - 1) * LFunction (1 : DirichletCharacter ℂ k) s := by
  have h := LFunctionTrivChar_eq_mul_riemannZeta (N := k) hs
  simp only [LFunctionTrivChar] at h
  rw [trivReg, zetaReg, Function.update_of_ne hs, h]
  ring

/-- `(s - 1) L(s, χ₀)` is entire. -/
lemma differentiable_trivReg (k) : Differentiable ℂ (trivReg k) := by
  intro s
  refine DifferentiableAt.mul (DifferentiableAt.fun_finsetProd fun p hp ↦ ?_)
    (differentiable_zetaReg s)
  exact (differentiableAt_neg_iff.mpr differentiableAt_id).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))
    |>.const_sub 1

variable {k : ℕ} [NeZero k] {s : ℂ}

/-- `(s - 1) L(s, χ₀)` has no zeros on `re s > 7/8`. -/
lemma trivReg_ne_zero (hs : 7 / 8 < s.re) : trivReg k s ≠ 0 := by
  rcases ne_or_eq s 1 with h | rfl
  · rw [trivReg_eq h]
    exact mul_ne_zero (sub_ne_zero.mpr h)
      (LFunction_ne_zero_of_seven_eighths_lt_re 1 hs fun h' ↦ h h'.2)
  · rw [trivReg, zetaReg, Function.update_self, mul_one]
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    rw [cpow_neg_one, sub_ne_zero]
    intro h
    have : (1 : ℂ) = p := by grind
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne (by exact_mod_cast this)

/-- Away from `s = 1`, `L'/L(s, χ₀) = g'/g(s) - 1/(s - 1)` for `g = trivReg k`. -/
lemma logDeriv_LFunction_one_eq (hs : s ≠ 1)
    (hL : LFunction (1 : DirichletCharacter ℂ k) s ≠ 0) :
    deriv (LFunction (1 : DirichletCharacter ℂ k)) s / LFunction (1 : DirichletCharacter ℂ k) s =
      deriv (trivReg k) s / trivReg k s - 1 / (s - 1) := by
  have hd : HasDerivAt (fun w ↦ (w - 1) * LFunction (1 : DirichletCharacter ℂ k) w)
      (1 * LFunction (1 : DirichletCharacter ℂ k) s +
        (s - 1) * deriv (LFunction (1 : DirichletCharacter ℂ k)) s) s :=
    ((hasDerivAt_id s).sub_const 1).mul
      (differentiableAt_LFunction 1 s (Or.inl hs)).hasDerivAt
  rw [(show trivReg k =ᶠ[nhds s] fun w ↦ (w - 1) * LFunction (1 : DirichletCharacter ℂ k) w by filter_upwards [eventually_ne_nhds hs] with w hw using trivReg_eq hw).deriv_eq, hd.deriv, trivReg_eq hs]
  grind

end

section

open Complex ArithmeticFunction DirichletCharacter

/-! ### The smoothed sum -/

/-- The rectangle integral recovers the right edge from the other three. -/
lemma vIntegral_eq_rectangleIntegral (F : ℂ → ℂ) (U) :
    VIntegral F 2 (-U) U = RectangleIntegral F (15 / 16 - U * I) (2 + U * I) -
      HIntegral F (15 / 16) 2 (-U) + HIntegral F (15 / 16) 2 U +
        VIntegral F (15 / 16) (-U) U := by
  simp only [RectangleIntegral, sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im]
  norm_num
  abel

/-- The rectangle `[15/16, 2] × [-U, U]` lies in the zero-free half-plane `re s > 7/8`. -/
lemma rectangle_subset_re_gt (U : ℝ) :
    Rectangle (15 / 16 - U * I) (2 + U * I) ⊆ {s : ℂ | 7 / 8 < s.re} := by
  intro s hs
  rw [Rectangle, mem_reProdIm] at hs
  have h := hs.1
  norm_num [Set.uIcc_of_le] at h
  grind

/-- Across the rectangle `[15/16, 2] × [-U, U]`, the Perron integrand picks up only the
residue `x / 2` of the principal character at `s = 1`. -/
theorem rectangleIntegral_perronIntegrand {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    {x } (hx : 0 < x) {U : ℝ} (hU : 0 < U) :
    RectangleIntegral (perronIntegrand χ x) (15 / 16 - U * I) (2 + U * I) =
      if χ = 1 then 2 * Real.pi * I * (x / 2) else 0 := by
  set K : ℂ → ℂ := fun s ↦ (x : ℂ) ^ s / (s * (s + 1))
  have hKd := show DifferentiableOn ℂ (fun s : ℂ ↦ (x : ℂ) ^ s / (s * (s + 1))) {s : ℂ | 0 < s.re} by
      intro s hs
      exact ((DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.mpr hx.ne'))).div (show DifferentiableAt ℂ (fun s ↦ s * (s + 1)) s by fun_prop) (mul_ne_zero (show s ≠ 0 from fun h ↦ by simp [h] at hs) (fun h ↦ by
            have := congrArg re h
            simp at this hs
            linarith))).differentiableWithinAt
  have hKΩ : ∀ s : ℂ, 7 / 8 < s.re → DifferentiableAt ℂ K s := fun s hs ↦
    hKd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (0 : ℝ) < s.re by linarith))
  split_ifs with hχ
  · subst hχ
    set g := trivReg k
    have hg := differentiable_trivReg k
    set H : ℂ → ℂ := fun s ↦ -(deriv g s / g s) * K s + dslope K 1 s
    have hre : (15 / 16 - U * I : ℂ).re ≤ (2 + U * I : ℂ).re := by simp; norm_num
    have him : (15 / 16 - U * I : ℂ).im ≤ (2 + U * I : ℂ).im := by simp; linarith
    have hnhds : Rectangle (15 / 16 - U * I) (2 + U * I) ∈ nhds (1 : ℂ) := by
      rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le hre, Set.uIoo_of_le him]
      simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, sub_im, add_im,
        mul_im, one_re, one_im]
      norm_num
      exact hU
    have h := ResidueTheoremOnRectangleWithSimplePole hre him hnhds (by
        intro s hs
        have hs' : 7 / 8 < s.re := rectangle_subset_re_gt U hs
        have hslope : DifferentiableAt ℂ (dslope K 1) s := ((differentiableOn_dslope ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))).mpr hKd).differentiableAt
            ((isOpen_lt continuous_const continuous_re).mem_nhds
              (show (0 : ℝ) < s.re by linarith))
        exact ((((show DifferentiableAt ℂ (deriv g) s by fun_prop).div (hg s) (trivReg_ne_zero hs')).neg.mul (hKΩ s hs')).add
          hslope).differentiableWithinAt) (show Set.EqOn (perronIntegrand (1 : DirichletCharacter ℂ k) x - fun s ↦ K 1 / (s - 1)) H (Rectangle (15 / 16 - U * I) (2 + U * I) \ {1}) by
        intro s ⟨hs, hs₁⟩
        have hs₁' := hs₁
        have hL : LFunction (1 : DirichletCharacter ℂ k) s ≠ 0 :=
          LFunction_ne_zero_of_seven_eighths_lt_re 1 (rectangle_subset_re_gt U hs) fun h ↦ hs₁' h.2
        simp only [Pi.sub_apply, perronIntegrand, H, logDeriv_LFunction_one_eq hs₁' hL,
          dslope_of_ne _ hs₁', slope_def_field]
        grind)
    rw [RectangleIntegral', smul_eq_mul] at h
    have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by simp
    have hK1 : K 1 = x / 2 := by simp [K]; ring
    grind
  · exact (show HolomorphicOn (perronIntegrand χ x) {s : ℂ | 7 / 8 < s.re} by
        intro s hs
        have hs' := hs
        exact (((show DifferentiableAt ℂ (deriv (LFunction χ)) s by fun_prop).div ((differentiable_LFunction hχ) s) (LFunction_ne_zero_of_seven_eighths_lt_re χ hs' fun h ↦ hχ h.1)).neg.mul (hKΩ s hs')).differentiableWithinAt).vanishesOnRectangle (rectangle_subset_re_gt U)

/-- The smoothed twisted prime sum:
`∑_{m ≤ x} Λ(m) χ(m) (1 - m / x) = [χ = 1] x / 2 + O(k x^{15/16})`. -/
theorem exists_norm_smoothed_sub_le : ∃ B : ℝ, ∀ (k : ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) (x : ℝ), 2 ≤ x → (∀ m : ℕ, m ≠ x) →
      ‖∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m * χ m * (1 - m / x) -
          (if χ = 1 then (x : ℂ) / 2 else 0)‖ ≤ B * k * x ^ (15 / 16 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_verticalIntegral_sub_le
  obtain ⟨C₂, hC₂⟩ := norm_logDeriv_LFunction_le
  obtain ⟨A, hA⟩ := show ∃ A : ℝ, ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (t : ℝ), ‖deriv (LFunction χ) (15 / 16 + t * I) / LFunction χ (15 / 16 + t * I)‖ ≤ A * k * (1 + |t|) ^ (1 / 2 : ℝ) by
      obtain ⟨C₁, hC₁⟩ := norm_logDeriv_LFunction_le
      obtain ⟨C₂, hC₂⟩ := show ∃ C : ℝ, ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (s : ℂ), 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ → ‖DirichletCharacter.LFunction χ s‖ ≤ C * k * (|s.im| + 3) from ⟨2, fun _ _ χ _ hs hs₁ ↦ norm_LFunction_le_two_mul χ hs hs₁⟩
      obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn
        differentiable_zetaReg.continuous.continuousOn
      set A₁ := 8832 * 2 * (36 * |C₂| + |M₀| + 1) + 16
      refine ⟨6 * |C₁| + 8832 * 16 + A₁, fun k _ χ t ↦ ?_⟩
      set s : ℂ := 15 / 16 + t * I
      have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
      have hr : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by simp)
        (by norm_num)
      have hre : s.re = 15 / 16 := by simp [s]
      have him : s.im = t := by simp [s]
      have hA₁ : 0 ≤ A₁ := by positivity
      by_cases hfar : 1 ≤ ‖s - 1‖
      · -- away from `s = 1`, use the logarithmic bound
        have h := hC₁ k χ s (by linarith) (by linarith) hfar
        rw [him] at h
        have hlog := show Real.log (↑k * (|t| + 3)) ≤ 6 * ↑k * (1 + |t|) ^ (1 / 2 : ℝ) by
            have h₁ := show 1 + Real.log (|t| + 3) ≤ 5 * (1 + |t|) ^ (1 / 2 : ℝ) by
                have hu : 1 ≤ 1 + |t| := by simp
                have h₁ : Real.log (|t| + 3) ≤ Real.log 3 + Real.log (1 + |t|) := by
                  rw [← Real.log_mul (by norm_num) (by linarith)]
                  exact Real.log_le_log (by positivity) (by linarith)
                have h₂ : Real.log 3 ≤ 2 := by
                  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
                  linarith
                have h₃ : Real.log (1 + |t|) ≤ (1 + |t|) ^ (1 / 2 : ℝ) / (1 / 2) :=
                  Real.log_le_rpow_div (by linarith) (by norm_num)
                have h₄ : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow hu (by norm_num)
                linarith
            have h₂ : Real.log (↑k) ≤ ↑k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
            have h₃ : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by simp)
              (by norm_num)
            rw [Real.log_mul (by linarith) (by positivity)]
            nlinarith
        have hlog₀ : 0 ≤ Real.log (k * (|t| + 3)) :=
          Real.log_nonneg (by nlinarith [abs_nonneg t])
        calc _ ≤ _ := h
          _ ≤ _ :=
              mul_le_mul (le_abs_self _) hlog hlog₀ (abs_nonneg _)
          _ ≤ (6 * |C₁| + 8832 * 16 + A₁) * k * (1 + |t|) ^ (1 / 2 : ℝ) := by
              nlinarith
      have ht : |t| ≤ 1 := by
        have := abs_im_le_norm (s - 1)
        rw [sub_im, him, one_im, sub_zero] at this
        linarith
      have hs₁ : s ≠ 1 := fun h ↦ by rw [h, one_re] at hre; norm_num at hre
      have hz₁ := hre.ge
      have hz₂ : s.re ≤ 2 := by linarith
      have hz : |s.im| ≤ 1 := by grind
      suffices hnear : ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ (8832 * 16 + A₁) * k by
        calc _ ≤ _ := hnear
          _ ≤ _ := by
              have : 0 ≤ (8832 * 16 + A₁) * k := by positivity
              have : 0 ≤ 6 * |C₁| * k := by positivity
              nlinarith
      by_cases hχ : χ = 1
      · subst hχ
        -- `g = (s - 1) L(s, χ₀)`
        have hB := norm_logDeriv_le_of_near_one (differentiable_trivReg k)
          (fun w hw ↦ trivReg_ne_zero hw) (show ∀ w : ℂ, 29 / 32 < w.re → w.re < 4 → |w.im| < 3 → ‖trivReg k w‖ ≤ (36 * |C₂| + |M₀| + 1) * k by
              intro w h₁ h₂ h₃
              by_cases hw : ‖w - 1‖ ≤ 1
              · rw [trivReg, norm_mul]
                have hP := show ‖∏ p ∈ k.primeFactors, (1 - (p : ℂ) ^ (-w))‖ ≤ k by
                    rw [norm_prod]
                    calc ∏ p ∈ k.primeFactors, ‖1 - (p : ℂ) ^ (-w)‖
                        ≤ ∏ p ∈ k.primeFactors, (p : ℝ) := by
                          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
                          have hp := Nat.prime_of_mem_primeFactors hp
                          have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
                          refine (norm_sub_le _ _).trans ?_
                          rw [norm_one, norm_natCast_cpow_of_pos hp.pos]
                          have : (p : ℝ) ^ (-w).re ≤ 1 :=
                            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simpa using by linarith)
                          linarith
                      _ ≤ k := by
                          rw [← Nat.cast_prod]
                          exact_mod_cast Nat.le_of_dvd (NeZero.pos k) (Nat.prod_primeFactors_dvd k)
                have hZ := (hM₀ w (by rwa [Metric.mem_closedBall, dist_eq_norm])).trans (le_abs_self M₀)
                calc _ ≤ (k : ℝ) * |M₀| := mul_le_mul hP hZ (norm_nonneg _) (by positivity)
                  _ ≤ (36 * |C₂| + |M₀| + 1) * k := by nlinarith [abs_nonneg C₂]
              · have hw₁ : w ≠ 1 := fun h ↦ hw (by simp [h])
                rw [trivReg_eq hw₁, norm_mul]
                have hL := hC₂ k 1 w (by linarith) (by linarith)
                have hn : ‖w - 1‖ ≤ 6 := by
                  refine (norm_le_abs_re_add_abs_im _).trans ?_
                  rw [sub_re, one_re, sub_im, one_im, sub_zero]
                  grind
                have hL' : ‖LFunction (1 : DirichletCharacter ℂ k) w‖ ≤ |C₂| * k * 6 := by
                  refine hL.trans ?_
                  have : C₂ * k ≤ |C₂| * k := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
                  have : 0 ≤ |C₂| * k := by positivity
                  nlinarith [abs_nonneg w.im]
                calc _ ≤ 6 * (|C₂| * k * 6) := mul_le_mul hn hL' (norm_nonneg _) (by norm_num)
                  _ ≤ (36 * |C₂| + |M₀| + 1) * k := by nlinarith [abs_nonneg M₀]) (show ∀ t : ℝ, |t| ≤ 1 → 1 / 2 ≤ ‖trivReg k (2 + t * I)‖ by
              intro t _
              have hne : (2 + t * I : ℂ) ≠ 1 := fun h ↦ by simpa using congrArg re h
              rw [trivReg_eq hne, norm_mul]
              have h₁ : 1 ≤ ‖(2 + t * I : ℂ) - 1‖ := by
                have := re_le_norm ((2 + t * I : ℂ) - 1)
                simp only [sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, one_re] at this
                norm_num at this
                linarith
              have h₂ := le_norm_LFunction (1 : DirichletCharacter ℂ k) (s := 2 + t * I) (by simp)
              have hre₂ : (2 + t * I : ℂ).re = 2 := by simp
              rw [hre₂] at h₂
              nlinarith) hz₁ hz₂ hz
        rw [logDeriv_LFunction_one_eq hs₁ (LFunction_ne_zero_of_seven_eighths_lt_re 1 (by grind) fun h ↦ hs₁ h.2)]
        have hinv : ‖1 / (s - 1)‖ ≤ 16 := by
          have h₁ : 1 / 16 ≤ ‖s - 1‖ := by
            have := abs_re_le_norm (s - 1)
            rw [sub_re, hre, one_re] at this
            nlinarith
          rw [norm_div, norm_one]
          exact (div_le_iff₀ (by linarith)).mpr (by linarith)
        have hlog : Real.log (2 * ((36 * |C₂| + |M₀| + 1) * k)) ≤ 2 * ((36 * |C₂| + |M₀| + 1) * k) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ 8832 * (2 * ((36 * |C₂| + |M₀| + 1) * k)) + 16 := by linarith
          _ ≤ (8832 * 16 + A₁) * k := by
              grind
      · -- `g = L(s, χ)` is entire
        have hB := norm_logDeriv_le_of_near_one (differentiable_LFunction hχ)
          (fun w hw ↦ LFunction_ne_zero_of_seven_eighths_lt_re χ hw fun h ↦ hχ h.1) (show ∀ w : ℂ, 29 / 32 < w.re → w.re < 4 → |w.im| < 3 → ‖LFunction χ w‖ ≤ 8 * k by
              intro w h₁ h₂ h₃
              refine (norm_LFunction_le_of_ne_one hχ (by linarith)).trans ?_
              rw [div_le_iff₀ (by linarith)]
              have hn : ‖w‖ ≤ 7 := by
                refine (norm_le_abs_re_add_abs_im _).trans ?_
                grind
              nlinarith) (by
              intro t _
              have h₂ := le_norm_LFunction χ (s := 2 + t * I) (by simp)
              rw [show (2 + t * I : ℂ).re = 2 by simp] at h₂
              grind) hz₁ hz₂ hz
        have hlog : Real.log (2 * (8 * k)) ≤ 2 * (8 * k) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        nlinarith
  set I₀ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ)
  have hI₀ : 0 ≤ I₀ := by positivity
  refine ⟨|C₁| + 12 * |C₂| + 64 * |A| * I₀, ?_⟩
  intro k _ χ x hx hxN
  set U := x ^ 2 with hUdef
  set L := LFunction χ
  set F := perronIntegrand χ x
  set Kx : ℂ → ℂ := fun s ↦ (x : ℂ) ^ s / (s * (s + 1))
  set S := ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m * χ m * (1 - m / x)
  set P : ℂ := if χ = 1 then (x : ℂ) / 2 else 0
  have hx₀ : 0 < x := by linarith
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  have hU : 4 ≤ U := by nlinarith
  have hnormF : ∀ s, ‖F s‖ = ‖deriv L s / L s‖ * ‖Kx s‖ := fun s ↦ by
    simp only [F, perronIntegrand, norm_mul, norm_neg, L, Kx]
  -- the rectangle picks up the residue
  have hR : RectangleIntegral F (15 / 16 - U * I) (2 + U * I) = 2 * Real.pi * I * P := by
    grind [rectangleIntegral_perronIntegrand]
  -- the horizontal edges at height `±U`
  have hH : ∀ τ ∈ ({U, -U} : Set ℝ), ‖HIntegral F (15 / 16) 2 τ‖ ≤ 6 * |C₂| * k := by
    intro τ hτ
    have hτ₂ : |τ| = U := by
      grind
    have hlog : Real.log (k * (U + 3)) ≤ 3 * k * U := by
      rw [Real.log_mul (by linarith) (by linarith)]
      have h₁ : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h₂ : Real.log (U + 3) ≤ U + 2 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith
    have hpt : ∀ σ ∈ Set.Icc (15 / 16 : ℝ) 2, ‖F (σ + τ * I)‖ ≤ 3 * |C₂| * k := by
      intro σ hσ
      have hre : (σ + τ * I : ℂ).re = σ := by simp
      have him : (σ + τ * I : ℂ).im = τ := by simp
      have hfar : 1 ≤ ‖(σ + τ * I : ℂ) - 1‖ := by
        have := abs_im_le_norm ((σ + τ * I : ℂ) - 1)
        rw [sub_im, him, one_im, sub_zero, hτ₂] at this
        linarith
      have h₁ := hC₂ k χ (σ + τ * I) (by grind) (by grind) hfar
      rw [him, hτ₂] at h₁
      have h₂ : ‖Kx (σ + τ * I)‖ ≤ 1 / U := by
        have h := norm_cpow_div_le_of_im_ne_zero hx₀ (s := σ + τ * I)
          (by rw [him]; intro h; rw [h, abs_zero] at hτ₂; linarith)
        rw [hre, him] at h
        have hxσ : x ^ σ ≤ x ^ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hσ.2
          rwa [Real.rpow_two] at this
        refine h.trans ?_
        rw [← sq_abs τ, hτ₂, hUdef, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hlog₀ : 0 ≤ Real.log (k * (U + 3)) := Real.log_nonneg (by nlinarith)
      rw [hnormF]
      calc ‖deriv L (σ + τ * I) / L (σ + τ * I)‖ * ‖Kx (σ + τ * I)‖
          ≤ |C₂| * (3 * k * U) * (1 / U) := by
            refine mul_le_mul (h₁.trans ?_) h₂ (norm_nonneg _) (by positivity)
            exact mul_le_mul (le_abs_self _) hlog hlog₀ (abs_nonneg _)
        _ = 3 * |C₂| * k := by field_simp
    refine (norm_hIntegral_le (by norm_num) hpt).trans ?_
    have : 0 ≤ |C₂| * k := by positivity
    nlinarith
  -- the left edge `re s = 15/16`
  have hV : ‖VIntegral F (15 / 16) (-U) U‖ ≤ 64 * |A| * k * x ^ (15 / 16 : ℝ) * I₀ := by
    refine norm_vIntegral_le (by linarith) fun t ↦ ?_
    have hre : (15 / 16 + t * I).re = 15 / 16 := by simp
    have h₂ := norm_cpow_div_le hx₀  (by rw [hre]; norm_num)
    rw [hre, show (15 / 16 + t * I : ℂ).im = t by simp] at h₂
    have hu : 0 < 1 + |t| := by positivity
    rw [show ((15 / 16 : ℝ) : ℂ) + t * I = 15 / 16 + t * I by
        push_cast
        ring, hnormF, show (1 + |t|) ^ (-(3 / 2) : ℝ) = (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 by
        rw [show (-(3 / 2) : ℝ) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub hu,
          Real.rpow_natCast]]
    calc _
        ≤ _ :=
          mul_le_mul ((hA k χ t).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)) (by positivity))) h₂ (norm_nonneg _) (by positivity)
      _ = _ := by
          ring
  -- truncating the vertical integral at height `U`
  have hS : VerticalIntegral F 2 = 2 * Real.pi * I * S :=
    verticalIntegral_perronIntegrand χ (by linarith) hxN
  have hnorm : ‖2 * Real.pi * I * (S - P)‖ = 2 * Real.pi * ‖S - P‖ := by
    simp
  have hle : ‖2 * Real.pi * I * (S - P)‖ ≤
      |C₁| + (6 * |C₂| * k + 6 * |C₂| * k + 64 * |A| * k * x ^ (15 / 16 : ℝ) * I₀) := by
    rw [show 2 * Real.pi * I * (S - P) = VerticalIntegral F 2 - VIntegral F 2 (-U) U + (-HIntegral F (15 / 16) 2 (-U) + HIntegral F (15 / 16) 2 U + VIntegral F (15 / 16) (-U) U) by
        rw [vIntegral_eq_rectangleIntegral, hR, hS]
        ring]
    refine (norm_add_le _ _).trans (add_le_add (show ‖VerticalIntegral F 2 - VIntegral F 2 (-U) U‖ ≤ |C₁| by
        refine (hC₁ χ (by linarith) (by linarith)).trans ?_
        rw [← hUdef, mul_div_assoc, div_self (by positivity), mul_one]
        exact le_abs_self _) ?_)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ (hH U (by simp)))) hV)
    rw [norm_neg]
    grind
  have hxr : 1 ≤ x ^ (15 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h₄ : ‖S - P‖ ≤ 2 * Real.pi * ‖S - P‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
  have h₅ : |C₁| ≤ |C₁| * k * x ^ (15 / 16 : ℝ) := by
    have : 1 ≤ k * x ^ (15 / 16 : ℝ) := one_le_mul_of_one_le_of_one_le hk hxr
    nlinarith [abs_nonneg C₁]
  have h₆ : 12 * |C₂| * k ≤ 12 * |C₂| * k * x ^ (15 / 16 : ℝ) := by
    have : 0 ≤ 12 * |C₂| * k := by positivity
    nlinarith
  grind

end

section

open Complex

/-! ### Removing the smoothing -/

/-- Differencing the weighted sums `W(z) = ∑_{n ≤ z} a(n) (z - n)` over a step `h` recovers
`h ∑_{n ≤ x} a(n)` up to `h² log (x + h)`, when `‖a(n)‖ ≤ log n`. -/
lemma norm_sum_sub_sum_sub_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Real.log n) {x : ℝ}
    (hx : 0 ≤ x) (h : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n) -
          h * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤ h ^ 2 * Real.log (x + h) := by
  have hI : ∀ n, Finset.Icc 1 n = Finset.Ioc 0 n := by grind
  have hmx : ⌊x⌋₊ ≤ x := Nat.floor_le hx
  have hxm : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  rw [Nat.floor_add_natCast hx, hI, hI]
  generalize ⌊x⌋₊ = m at hmx hxm ⊢
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) (Nat.le_add_right m h)]
  -- the sums over `n ≤ x` cancel
  rw [show ∀ A B C D : ℂ, A + B - C - D = A - C - D + B by intros; ring, show ∑ n ∈ Finset.Ioc 0 m, a n * ((x + h : ℝ) - n) - ∑ n ∈ Finset.Ioc 0 m, a n * (x - n) - h * ∑ n ∈ Finset.Ioc 0 m, a n = 0 by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      push_cast
      ring, zero_add]
  -- each new term is at most `h log (x + h)`
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (show ∀ n ∈ Finset.Ioc m (m + h), ‖a n * (((x + h : ℝ) : ℂ) - n)‖ ≤ h * Real.log (x + h) by
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ioc.mp hn
      have hn₁' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn₁
      have hn₂' : (n : ℝ) ≤ m + h := by exact_mod_cast hn₂
      have hn₀ : (0 : ℝ) < n := by linarith
      rw [norm_mul, mul_comm]
      have h₁ : ‖((x + h : ℝ) : ℂ) - n‖ ≤ h := by
        rw [show ((x + h : ℝ) : ℂ) - n = ((x + h - n : ℝ) : ℂ) by push_cast; ring, norm_real,
          Real.norm_eq_abs, abs_le]
        grind
      have h₂ : ‖a n‖ ≤ Real.log (x + h) :=
        (ha n).trans (Real.log_le_log hn₀ (by linarith))
      gcongr)).trans ?_)
  rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
  linarith

end

end PNT

open Complex PNT

/-- The prime number theorem in progressions with a power saving (AC0):
`∑_{n ≤ y} Λ(n) χ(n) = [χ = 1] y + O(k^C y^{1-c})`. -/
theorem sum_vonMangoldt_mul_char_sub_le : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (k : ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) (y : ℝ), 2 ≤ y →
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n * χ n -
        (if χ = 1 then (y : ℂ) else 0)‖ ≤ C * k ^ C * y ^ (1 - c) := by
  obtain ⟨B, hB⟩ := exists_norm_smoothed_sub_le
  set C₀ := 32 * |B| + 520
  refine ⟨1 / 64, by norm_num, C₀, fun k _ χ y hy ↦ ?_⟩
  set a : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  have ha : ∀ n, ‖a n‖ ≤ Real.log n := fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (DirichletCharacter.norm_le_one χ n)).trans ArithmeticFunction.vonMangoldt_le_log
  set I₁ : ℂ := if χ = 1 then 1 else 0
  have hI₁ : ‖I₁‖ ≤ 1 := by simp only [I₁]; split_ifs <;> simp
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  have hy₀ : 0 < y := by linarith
  -- powers of `r = y^{1/64}`
  set r := y ^ (1 / 64 : ℝ) with hr
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hy₀ _
  have hr₁ : 1 ≤ r := Real.one_le_rpow (by linarith) (by norm_num)
  have hpow : ∀ n : ℕ, y ^ ((n : ℝ) / 64) = r ^ n := fun n ↦ by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hy₀.le]
    congr 1
    ring
  have hy64 : y = r ^ 64 := by rw [← hpow 64]; norm_num
  have hy60 : y ^ (15 / 16 : ℝ) = r ^ 60 := by grind
  have hy62 : y ^ (31 / 32 : ℝ) = r ^ 62 := by grind
  have hy63 : y ^ (1 - 1 / 64 : ℝ) = r ^ 63 := by grind
  have hr62 : r ^ 62 ≤ r ^ 63 := pow_le_pow_right₀ hr₁ (by norm_num)
  have hr63 : r ^ 63 ≤ r ^ 64 := by nlinarith
  have hr1 : 1 ≤ r ^ 62 := one_le_pow₀ hr₁
  -- the evaluation points `x = ⌊y⌋ + 1/2` and `x + h`, with `h = ⌈y^{31/32}⌉`
  set m := ⌊y⌋₊
  set x : ℝ := m + 1 / 2
  have hmy : (m : ℝ) ≤ y := Nat.floor_le hy₀.le
  have hym : y < m + 1 := Nat.lt_floor_add_one y
  have hx : 2 ≤ x := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hy)
    grind
  have hxfloor : ⌊x⌋₊ = m := by
    rw [Nat.floor_eq_iff (by linarith)]
    grind
  set h := ⌈y ^ (31 / 32 : ℝ)⌉₊
  have hh₁ : r ^ 62 ≤ h := hy62 ▸ Nat.le_ceil _
  have hh₂ : (h : ℝ) ≤ 2 * r ^ 62 := by
    have h₁ : (h : ℝ) < y ^ (31 / 32 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (show 0 ≤ y ^ (31 / 32 : ℝ) by positivity)
    grind
  have hh₀ : (0 : ℝ) < h := by linarith
  have hhalf : ∀ n : ℕ, ∀ j : ℕ, (n : ℝ) ≠ j + 1 / 2 := by
    intro n j hn
    have : ((2 * n : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective this
    omega
  have hxN : ∀ n : ℕ, (n : ℝ) ≠ x := by grind
  have hxhN : ∀ n : ℕ, (n : ℝ) ≠ x + h := fun n hn ↦ hhalf n (m + h) (by grind)
  have hxh : x + h ≤ 4 * r ^ 64 := by
    grind
  -- the weighted sums `W(z) = ∑_{n ≤ z} a(n) (z - n)` are `I₁ z²/2 + O(k z^{31/16})`
  have hW : ∀ z : ℝ, 2 ≤ z → (∀ n : ℕ, (n : ℝ) ≠ z) → z ≤ 4 * r ^ 64 →
      ‖∑ n ∈ Finset.Icc 1 ⌊z⌋₊, a n * ((z : ℂ) - n) - I₁ * ((z : ℂ) ^ 2 / 2)‖ ≤
        16 * |B| * k * r ^ 124 := by
    intro z hz hzN hz₄
    have hz₀ : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have h₁ := hB k χ z hz hzN
    have heq : ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, a n * ((z : ℂ) - n) - I₁ * ((z : ℂ) ^ 2 / 2) =
        (z : ℂ) * (∑ m ∈ Finset.Icc 1 ⌊z⌋₊,
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ m * (1 - m / z) -
            if χ = 1 then (z : ℂ) / 2 else 0) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [a]
        field_simp
      · simp only [I₁]
        split_ifs <;> ring
    rw [heq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hz15 : z ^ (15 / 16 : ℝ) ≤ 4 * r ^ 60 := by
      calc z ^ (15 / 16 : ℝ) ≤ (4 * y) ^ (15 / 16 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by grind) (by norm_num)
        _ = 4 ^ (15 / 16 : ℝ) * r ^ 60 := by
            rw [Real.mul_rpow (by norm_num) hy₀.le, hy60]
        _ ≤ 4 * r ^ 60 := by
            gcongr
            calc (4 : ℝ) ^ (15 / 16 : ℝ) ≤ 4 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one 4
    have h₂ : ‖_‖ ≤ |B| * k * (4 * r ^ 60) :=
      h₁.trans (by gcongr; exact le_abs_self B)
    calc z * ‖_‖ ≤ 4 * r ^ 64 * (|B| * k * (4 * r ^ 60)) :=
          mul_le_mul hz₄ h₂ (norm_nonneg _) (by positivity)
      _ = 16 * |B| * k * r ^ 124 := by ring
  have hWx := hW x hx hxN (by linarith)
  have hWxh := hW (x + h) (by linarith) hxhN hxh
  -- the differencing error
  have hR := norm_sum_sub_sum_sub_le ha (by linarith : (0 : ℝ) ≤ x) h
  have hlog : Real.log (x + h) ≤ 256 * r := by
    have h₁ := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x + h) (by norm_num : (0 : ℝ) < 1 / 64)
    have h₂ : (x + h) ^ (1 / 64 : ℝ) ≤ 4 * r := by
      calc _ ≤ (4 * y) ^ (1 / 64 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by grind) (by norm_num)
        _ = _ := by rw [Real.mul_rpow (by norm_num) hy₀.le]
        _ ≤ 4 * r := by
            gcongr
            calc _ ≤ 4 ^ 1 :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one 4
    grind
  -- the identity behind the differencing
  set S := ∑ n ∈ Finset.Icc 1 m, a n
  set Wx := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n)
  set Wxh := ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * ((x + h : ℝ) - n)
  have hxy : ‖(x : ℂ) - y + h / 2‖ ≤ 1 / 2 + h / 2 := by
    rw [show x - y + h / 2 = ((x - y + h / 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_le]
    grind
  have hmain : h * ‖S - I₁ * y‖ ≤ 32 * |B| * k * r ^ 124 +
      h ^ 2 * (256 * r) + h * (1 / 2 + h / 2) := by
    rw [← show ‖(h : ℂ) * (S - I₁ * y)‖ = h * ‖S - I₁ * y‖ by simp, show (h : ℂ) * (S - I₁ * y) = Wxh - I₁ * (((x + h : ℝ) : ℂ) ^ 2 / 2) - (Wx - I₁ * ((x : ℂ) ^ 2 / 2)) - (Wxh - Wx - h * S) + I₁ * (h * ((x : ℂ) - y + h / 2)) by
        push_cast
        ring]
    have h₂ : ‖I₁ * (h * (x - y + h / 2))‖ ≤ h * (1 / 2 + h / 2) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc _ ≤ _ := by
            gcongr
        _ = _ := one_mul _
    have h₃ : ‖Wxh - Wx - h * S‖ ≤ h ^ 2 * (256 * r) := by
      rw [hxfloor] at hR
      refine hR.trans ?_
      gcongr
    linarith [norm_add_le (Wxh - I₁ * (((x + h : ℝ) : ℂ) ^ 2 / 2) - (Wx - I₁ * ((x : ℂ) ^ 2 / 2)) - (Wxh - Wx - h * S)) (I₁ * (h * ((x : ℂ) - y + h / 2))), norm_sub_le (Wxh - I₁ * (((x + h : ℝ) : ℂ) ^ 2 / 2) - (Wx - I₁ * ((x : ℂ) ^ 2 / 2))) (Wxh - Wx - h * S), norm_sub_le (Wxh - I₁ * (((x + h : ℝ) : ℂ) ^ 2 / 2)) (Wx - I₁ * ((x : ℂ) ^ 2 / 2))]
  -- dividing by `h ≥ r^62`
  have hfinal : ‖S - I₁ * y‖ ≤ C₀ * k * r ^ 63 := by
    refine le_of_mul_le_mul_left (hmain.trans ?_) hh₀
    have e₁ : 32 * |B| * k * r ^ 124 ≤ h * (32 * |B| * k * r ^ 63) := by
      have : r ^ 124 ≤ r ^ 62 * r ^ 63 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hr₁ (by norm_num)
      calc _ ≤ 32 * |B| * k * (r ^ 62 * r ^ 63) := by gcongr
        _ ≤ 32 * |B| * k * (h * r ^ 63) := by gcongr
        _ = _ := by ring
    have e₂ : h ^ 2 * (256 * r) ≤ h * (512 * r ^ 63) := by
      have : h * r ≤ 2 * r ^ 63 := by
        calc _ ≤ 2 * r ^ 62 * r := by gcongr
          _ = 2 * r ^ 63 := by ring
      nlinarith
    have e₃ : h * (1 / 2 + h / 2) ≤ h * (2 * r ^ 63) := by
      gcongr
      linarith
    calc _
        ≤ h * (32 * |B| * k * r ^ 63) + h * (512 * r ^ 63) + h * (2 * r ^ 63) := by
          linarith
      _ = h * (32 * |B| * k * r ^ 63 + 512 * r ^ 63 + 2 * r ^ 63) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (show 32 * |B| * k * r ^ 63 + 512 * r ^ 63 + 2 * r ^ 63 ≤ C₀ * k * r ^ 63 by
          have h₁ : (514 : ℝ) * r ^ 63 ≤ 520 * k * r ^ 63 := by
            have : 0 ≤ r ^ 63 := by positivity
            nlinarith
          grind) hh₀.le
  -- conclude
  have hkC : k ≤ (k : ℝ) ^ C₀ := by
    calc _ = _ := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk (show 1 ≤ C₀ by
          simp only [C₀]
          linarith [abs_nonneg B])
  rw [show ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n - (if χ = 1 then (y : ℂ) else 0) = S - I₁ * y by
      simp only [S, I₁, a, m]
      simp, hy63]
  calc _ ≤ _ := hfinal
    _ ≤ _ := by gcongr

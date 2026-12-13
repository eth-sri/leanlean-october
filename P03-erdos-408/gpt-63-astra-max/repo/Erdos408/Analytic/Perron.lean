module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import PrimeNumberTheoremAnd.PerronFormula

/-!
# A smoothed Perron formula for twisted L-series

The prime twist, the integer kernel and the prime number theorem all use
this formula, at coefficients `χ Λ`, `χ` and with shift `0` respectively.
-/

@[expose] public section

namespace Erdos408
open Complex LSeries MeasureTheory

/-- Each term of the L-series at `s - iu` times `Y^s / (s (s + 1))` is a Perron kernel at
`Y / n`. -/
theorem term_mul_perron_f_eq (f : ℕ → ℂ) (u : ℝ) {Y : ℝ}
    (hY : 0 < Y) {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    term f (s - u * I) n * Perron.f Y s =
      f n * (n : ℂ) ^ ((u : ℂ) * I) * Perron.f (Y / n) s := by
  have h := Perron.f_mul_eq_f hY (Nat.cast_pos.mpr <| Nat.pos_of_ne_zero hn) s
  rw [ofReal_natCast, cpow_neg] at h
  rw [term_of_ne_zero hn, ← h, cpow_sub _ _ <| Nat.cast_ne_zero.mpr hn]
  field_simp

/-- The line integral of the Perron kernel at `y > 1` is `2π (1 - 1/y)`. -/
theorem integral_perron_f_of_one_lt {y : ℝ} (hy : 1 < y) :
    ∫ t : ℝ, Perron.f y ((2 : ℝ) + t * I) = 2 * Real.pi * (1 - 1 / y) := by
  have h := Perron.formulaGtOne (σ := 2) hy <| by norm_num
  rw [VerticalIntegral', VerticalIntegral, smul_eq_mul, smul_eq_mul] at h
  change 1 / (2 * Real.pi * I) * (I * ∫ t : ℝ, Perron.f y ((2 : ℝ) + t * I)) = _ at h
  generalize ∫ t : ℝ, Perron.f y ((2 : ℝ) + t * I) = J at h ⊢
  rw [← h]
  field_simp

/-- The line integral of the Perron kernel at `0 < y < 1` vanishes. -/
theorem integral_perron_f_of_lt_one {y : ℝ} (hy0 : 0 < y) (hy : y < 1) :
    ∫ t : ℝ, Perron.f y ((2 : ℝ) + t * I) = 0 := by
  have h := Perron.formulaLtOne (σ := 2) hy0 hy <| by norm_num
  rw [VerticalIntegral, smul_eq_mul] at h
  simpa using h

/-- Twist the coefficients by `n^{iu}`, then take their Cesàro sum. -/
theorem verticalIntegral_perron {F : ℂ → ℂ} {f : ℕ → ℂ} (u : ℝ) {Y : ℝ}
    (hY : 1 < Y) (hYN : ∀ m : ℕ, (m : ℝ) ≠ Y)
    (hf : LSeriesSummable f 2)
    (hF : ∀ s : ℂ, 1 < s.re → F s = LSeries f (s - u * I) * Perron.f Y s) :
    VerticalIntegral F 2 = 2 * Real.pi * I * ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊,
        f m * (m : ℂ) ^ ((u : ℂ) * I) * (1 - m / Y) := by
  have hY0 : 0 < Y := zero_lt_one.trans hY
  -- Expand the integrand as a Dirichlet series of Perron kernels.
  set g : ℕ → ℝ → ℂ := fun n t ↦
    term f ((2 : ℝ) + t * I - u * I) n * Perron.f Y ((2 : ℝ) + t * I) with hg
  have hsum : ∀ t : ℝ, F ((2 : ℝ) + t * I) = ∑' n, g n t := by
    intro t
    rw [hF _ <| by simp, LSeries, ← tsum_mul_right]
  have hg_eq : ∀ n, n ≠ 0 → ∀ t,
      g n t = f n * (n : ℂ) ^ ((u : ℂ) * I) * Perron.f (Y / n) ((2 : ℝ) + t * I) :=
    fun n hn t ↦ term_mul_perron_f_eq f u hY0 hn _
  -- Each term is integrable, and the integrals of the norms are summable.
  have hg_int : ∀ n, Integrable <| g n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg]
    · rw [funext <| hg_eq n hn]
      exact Perron.isIntegrable (div_pos hY0 <| Nat.cast_pos.mpr <| Nat.pos_of_ne_zero hn) (by norm_num) (by norm_num) |>.const_mul _
  have hg_sum : Summable fun n ↦ ∫ t, ‖g n t‖ := by
    simp_rw [show ∀ n, ∫ t, ‖g n t‖ =
      ‖term f 2 n‖ * ∫ t : ℝ, ‖Perron.f Y <| (2 : ℝ) + t * I‖ by
      intro n
      rw [← integral_const_mul]
      congr 1 with t
      rw [hg, norm_mul, norm_term_eq, norm_term_eq]
      simp]
    exact summable_norm_iff.mpr hf |>.mul_right _
  -- Evaluate each term with the Perron formula.
  have hg_val : ∀ n, ∫ t, g n t = if n ∈ Finset.Icc 1 ⌊Y⌋₊ then
      2 * Real.pi * (f n * (n : ℂ) ^ ((u : ℂ) * I) * (1 - n / Y)) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero hn
    rw [funext <| hg_eq n hn, integral_const_mul]
    split_ifs with hmem
    · rw [integral_perron_f_of_one_lt <| one_lt_div hn0 |>.mpr <| lt_of_le_of_ne (Nat.le_floor_iff hY0.le |>.mp (Finset.mem_Icc.mp hmem).2) <| hYN n]
      push_cast
      rw [one_div_div]
      ring
    · rw [integral_perron_f_of_lt_one (div_pos hY0 hn0) <| div_lt_one hn0 |>.mpr <| Nat.floor_lt hY0.le |>.mp <| by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
          omega, mul_zero]
  -- Interchange the sum and the integral.
  rw [VerticalIntegral, smul_eq_mul, funext hsum,
    ← integral_tsum_of_summable_integral_norm hg_int hg_sum, tsum_congr hg_val,
    tsum_eq_sum (s := Finset.Icc 1 ⌊Y⌋₊) fun n hn ↦ ite_eq_right hn,
    Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn, ← Finset.mul_sum]
  ring

/-- Off the real axis, the Perron kernel is at most `Y^{re s} / (im s)²`. -/
theorem norm_perron_f_le_of_im {Y : ℝ} (hY : 0 < Y) {s : ℂ} (hs : s.im ≠ 0) :
    ‖Perron.f Y s‖ ≤ Y ^ s.re / s.im ^ 2 := by
  have h1 : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s + 1‖ := by simpa using abs_im_le_norm <| s + 1
  have h3 : s.im ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul, ← sq_abs]
    nlinarith [abs_nonneg s.im]
  rw [Perron.f, norm_div, norm_cpow_eq_rpow_re_of_pos hY]
  gcongr

/-- `j + 1/2` is not an integer. -/
theorem natCast_ne_add_half (j n : ℕ) : (n : ℝ) ≠ j + 1 / 2 := by
  intro h
  have h₂ : ((2 * n : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have := Nat.cast_injective h₂
  omega

end Erdos408

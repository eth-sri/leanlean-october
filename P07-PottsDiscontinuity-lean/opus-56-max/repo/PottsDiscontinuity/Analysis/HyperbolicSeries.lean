module

public import Mathlib

/-!
# Partial-fraction series for `coth`, `tanh` and `1 / sinh`

All identities are derived from Mathlib's Mittag-Leffler expansion of the cotangent
(`cot_series_rep'`).  For `a > 0`:

* `π coth (π a) = 1 / a + ∑_{n ≥ 1} 2 a / (a² + n²)` (`pi_coth_eq`);
* `∑_{k ≥ 0} 1 / (a² + (2k+1)²) = (π / (4a)) tanh (π a / 2)` (`hasSum_inv_sq_add_odd_sq`);
* `∑_{n ≥ 0} (-1)^n / (a² + n²) = π / (2a sinh (π a)) + 1 / (2a²)` (`hasSum_alt_inv_sq_add_sq`).
-/

@[expose] public section

open Real

namespace PottsDiscontinuity

theorem summable_inv_sq_add_succ_sq (a : ℝ) :
    Summable fun n : ℕ => 1 / (a ^ 2 + (n + 1) ^ 2) := by
  have h1 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    grind
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h1
  · positivity
  have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  apply one_div_le_one_div_of_le hp
  grind [sq_nonneg]

/-- The `coth` series, from Mathlib's `cot_series_rep'` evaluated at `i a`. -/
theorem pi_coth_eq (a : ℝ) (ha : 0 < a) :
    π * (Real.cosh (π * a) / Real.sinh (π * a)) =
      1 / a + ∑' n : ℕ, 2 * a / (a ^ 2 + (n + 1) ^ 2) := by
  have hx : (a * Complex.I) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have h := cot_series_rep' hx
  have hs : (Real.sinh (π * a) : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.2 (by positivity)).ne'
  have hcot : Complex.cot (π * (a * Complex.I)) =
      -(Complex.I * (Real.cosh (π * a) / Real.sinh (π * a))) := by
    rw [Complex.cot_eq_cos_div_sin,
      show (π) * (a * Complex.I) = (π * a) * Complex.I by push_cast; ring,
      Complex.cos_mul_I, Complex.sin_mul_I]
    have hs' : Complex.sinh ((π) * a) ≠ 0 := by
      simp_all
    push_cast
    grind [Complex.I_sq]
  have hterm : ∀ n : ℕ, (1 / (a * Complex.I - (n + 1)) +
      1 / (a * Complex.I + (n + 1))) =
      -(Complex.I * (2 * a / (a ^ 2 + (n + 1) ^ 2) : ℝ)) := by
    intro n
    have h1 : a ^ 2 + ((n : ℂ) + 1) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity)
    have h2 : a * Complex.I - (n + 1) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    have h3 : a * Complex.I + (n + 1) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    push_cast
    field_simp
    ring_nf
    simp
  simp_rw [hterm] at h
  rw [hcot] at h
  have h4 : ∑' n : ℕ, -(Complex.I * (2 * a / (a ^ 2 + (n + 1) ^ 2) : ℝ)) =
      -(Complex.I * (∑' n : ℕ, 2 * a / (a ^ 2 + (n + 1) ^ 2) : ℝ)) := by
    rw [Complex.ofReal_tsum, tsum_neg, tsum_mul_left]
  rw [h4] at h
  have h5 : 1 / (a * Complex.I) = -(Complex.I * (1 / a)) := by
    simp
  rw [h5] at h
  have h6  := h
  have h7 : (π * (Real.cosh (π * a) / Real.sinh (π * a))) =
      ((1 / a + ∑' n : ℕ, 2 * a / (a ^ 2 + (n + 1) ^ 2) : ℝ) : ℂ) := by
    have hI  := Complex.I_ne_zero
    push_cast at h6 ⊢
    grind
  exact_mod_cast h7

/-- The value `∑_{n ≥ 0} 1 / (a² + n²)`. -/
noncomputable def invSqSumValue (a : ℝ) : ℝ :=
  π * (Real.cosh (π * a) / Real.sinh (π * a)) / (2 * a) + 1 / (2 * a ^ 2)

theorem hasSum_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => 1 / (a ^ 2 + n ^ 2)) (invSqSumValue a) := by
  have h0 := pi_coth_eq a ha
  have hsum : HasSum (fun n : ℕ => 2 * a * (1 / (a ^ 2 + (n + 1) ^ 2)))
      (π * (Real.cosh (π * a) / Real.sinh (π * a)) - 1 / a) := by
    have := ((summable_inv_sq_add_succ_sq a).mul_left (2 * a)).hasSum
    grind
  have hsum2 := hsum.div_const (2 * a)
  have hne : (2 * a) ≠ 0 := by positivity
  have hsum3 : HasSum (fun n  => 1 / (a ^ 2 + (n + 1 : ℕ) ^ 2))
      ((π * (Real.cosh (π * a) / Real.sinh (π * a)) - 1 / a) / (2 * a)) := by
    grind
  have := (hasSum_nat_add_iff' (f := fun n  => 1 / (a ^ 2 + n ^ 2)) 1
    (g := invSqSumValue a)).1
  grind [invSqSumValue, Finset.sum_range_one]


theorem two_coth_two_mul_sub_coth (x : ℝ) (hx : 0 < x) :
    2 * (Real.cosh (2 * x) / Real.sinh (2 * x)) - x.cosh / x.sinh =
      x.sinh / x.cosh := by
  grind [Real.sinh_two_mul, Real.cosh_two_mul]

theorem coth_sub_coth_two_mul (x : ℝ) (hx : 0 < x) :
    x.cosh / x.sinh - Real.cosh (2 * x) / Real.sinh (2 * x) =
      1 / Real.sinh (2 * x) := by
  grind [Real.sinh_two_mul, Real.cosh_two_mul, Real.cosh_sq]

theorem hasSum_inv_sq_add_even {a : ℝ} (ha : 0 < a) :
    HasSum (fun k  => 1 / (a ^ 2 + (2 * k : ℕ) ^ 2)) (invSqSumValue (a / 2) / 4) := by
  have h := (hasSum_inv_sq_add_sq (half_pos ha)).div_const 4
  grind

theorem hasSum_inv_sq_add_odd {a : ℝ} (ha : 0 < a) :
    HasSum (fun k  => 1 / (a ^ 2 + (2 * k + 1 : ℕ) ^ 2))
      (invSqSumValue a - invSqSumValue (a / 2) / 4) := by
  have hf := hasSum_inv_sq_add_sq ha
  have hodd : Summable fun k  => 1 / (a ^ 2 + (2 * k + 1 : ℕ) ^ 2) :=
    hf.summable.comp_injective  fun x y h => by linarith
  have h3 := hf.unique (HasSum.even_add_odd 
      (hasSum_inv_sq_add_even ha) hodd.hasSum)
  have : ∑' k : ℕ, 1 / (a ^ 2 + (2 * k + 1 : ℕ) ^ 2) =
      invSqSumValue a - invSqSumValue (a / 2) / 4 := by linarith
  rw [← this]
  exact hodd.hasSum

/-- The `tanh` partial fractions: `∑_{k ≥ 0} 1 / (a² + (2k+1)²) = (π / (4a)) tanh (π a / 2)`. -/
theorem hasSum_inv_sq_add_odd_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => 1 / (a ^ 2 + (2 * k + 1) ^ 2))
      (π / (4 * a) * Real.tanh (π * a / 2)) := by
  have H := two_coth_two_mul_sub_coth (π * a / 2) (by positivity)
  rw [show 2 * (π * a / 2) = π * a by ring] at H
  rw [Real.tanh_eq_sinh_div_cosh, ← H]
  convert (hasSum_inv_sq_add_odd ha) using 1
  · simp
  simp  [invSqSumValue]
  ring

/-- The alternating series
`∑_{n ≥ 0} (-1)^n / (a² + n²) = π / (2a sinh (π a)) + 1 / (2a²)`. -/
theorem hasSum_alt_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => (-1) ^ n / (a ^ 2 + n ^ 2))
      (π / (2 * a * Real.sinh (π * a)) + 1 / (2 * a ^ 2)) := by
  convert (HasSum.even_add_odd (f := fun n  => (-1) ^ n / (a ^ 2 + n ^ 2))
      (by
        convert (hasSum_inv_sq_add_even ha) using 1
        simp)
      (by
        convert (hasSum_inv_sq_add_odd ha).neg using 1
        funext k
        simp [pow_succ, pow_mul]
        ring)) using 1
  have H := coth_sub_coth_two_mul (π * a / 2) (by positivity)
  rw [show 2 * (π * a / 2) = π * a by ring] at H
  simp  [invSqSumValue]
  grind

end PottsDiscontinuity
